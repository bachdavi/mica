//! The call graph of an AIR program: the relations each relation's
//! definitions read (a `call`, or the domain of a `forall`), and its readers.
//!
//! `Air.calls` is built once when analysis succeeds and once more after
//! `optimize` rewrote the definitions, so every later phase reads the same
//! graph instead of scanning the instructions again: which relations read
//! decisions (`Air.RelationMetadata.Properties.reads_decisions`), the observable closure
//! (`Air.reachable`), and the order the planner lowers rules in
//! (`components`). The analyzer's own dependency edges and the planner's
//! rule dependencies use `Graph` and `components` too.
//!
//! Lifetimes: a `Graph` and a `Components` live in the allocator they were
//! built with (an arena); nothing is freed piecewise.
const std = @import("std");
const assert = std.debug.assert;
const Air = @import("Air.zig");
const Ast = @import("Ast.zig");
const snaptest = @import("../testing/snaptest.zig");
const Allocator = std.mem.Allocator;
const RelationId = Air.RelationId;
const Calls = @This();

/// The relations each relation's definitions read; a relation read twice
/// is listed twice.
callees: Graph = .{},
/// The relations whose definitions read each relation.
callers: Graph = .{},

pub const Edge = struct { from: RelationId, to: RelationId };

/// Scratch queue for monotone analyses over dense relation or definition
/// IDs. Removing an item makes it eligible again, including on a self-edge.
pub const Worklist = struct {
    pending: std.ArrayList(u32),
    queued: []bool,

    pub fn init(a: Allocator, n: usize) Allocator.Error!Worklist {
        const queued = try a.alloc(bool, n);
        @memset(queued, false);
        return .{ .pending = try .initCapacity(a, n), .queued = queued };
    }

    pub fn add(w: *Worklist, id: u32) void {
        if (w.queued[id]) return;
        w.queued[id] = true;
        w.pending.appendAssumeCapacity(id);
    }

    pub fn pop(w: *Worklist) ?u32 {
        const id = w.pending.pop() orelse return null;
        w.queued[id] = false;
        return id;
    }
};

/// Adjacency in compressed rows: the neighbours of `id` are
/// `targets[starts[id]..starts[id + 1]]`.
pub const Graph = struct {
    starts: []const u32 = &.{0},
    targets: []const RelationId = &.{},

    /// The edges of `edges` (reversed with `reverse`) over `nodes` nodes, in
    /// the order given.
    pub fn init(a: Allocator, nodes: usize, edges: []const Edge, reverse: bool) Allocator.Error!Graph {
        const starts = try a.alloc(u32, nodes + 1);
        @memset(starts, 0);
        for (edges) |edge| starts[(if (reverse) edge.to else edge.from) + 1] += 1;
        for (1..starts.len) |i| starts[i] += starts[i - 1];
        assert(starts[nodes] == edges.len);
        const cursors = try a.dupe(u32, starts[0..nodes]);
        const targets = try a.alloc(RelationId, edges.len);
        for (edges) |edge| {
            const from = if (reverse) edge.to else edge.from;
            targets[cursors[from]] = if (reverse) edge.from else edge.to;
            cursors[from] += 1;
        }
        return .{ .starts = starts, .targets = targets };
    }

    pub fn count(graph: Graph) usize {
        return graph.starts.len - 1;
    }

    pub fn get(graph: Graph, id: RelationId) []const RelationId {
        return graph.targets[graph.starts[id]..graph.starts[id + 1]];
    }

    /// `roots` and every node reached from them, indexed by node.
    pub fn reach(graph: Graph, a: Allocator, roots: []const RelationId) Allocator.Error![]bool {
        const result = try a.alloc(bool, graph.count());
        @memset(result, false);
        // Each node is pushed at most once.
        var stack: std.ArrayList(RelationId) = try .initCapacity(a, graph.count());
        for (roots) |id| {
            if (result[id]) continue;
            result[id] = true;
            stack.appendAssumeCapacity(id);
        }
        while (stack.pop()) |id| for (graph.get(id)) |next| {
            if (result[next]) continue;
            result[next] = true;
            stack.appendAssumeCapacity(next);
        };
        return result;
    }
};

/// The graph of `definitions` over `relations` relations.
pub fn init(a: Allocator, relations: usize, definitions: []const Air.Definition, instructions: []const Air.Inst) Allocator.Error!Calls {
    var edges: std.ArrayList(Edge) = .empty;
    for (definitions) |definition| for (instructions[definition.start..definition.end]) |inst| switch (inst.data) {
        .call => |call| try edges.append(a, .{ .from = definition.relation, .to = call.relation }),
        .forall => |forall| try edges.append(a, .{ .from = definition.relation, .to = forall.relation }),
        else => {},
    };
    return .{ .callees = try .init(a, relations, edges.items, false), .callers = try .init(a, relations, edges.items, true) };
}

/// Strongly connected components of a graph of reader -> read edges.
pub const Components = struct {
    /// Each node's component: an index into `members`.
    of: []const u32,
    /// The components, dependencies first (a component follows everything it
    /// reads), each with its nodes ascending.
    members: []const []const RelationId,
};

/// The components of `graph` (Tarjan; a component is emitted after
/// everything it reaches, so the result is in dependency order).
pub fn components(a: Allocator, graph: Graph) Allocator.Error!Components {
    const n = graph.count();
    var tarjan: Tarjan = .{
        .a = a,
        .graph = graph,
        .index = try a.alloc(?u32, n),
        .low = try a.alloc(u32, n),
        .active = try a.alloc(bool, n),
        .of = try a.alloc(u32, n),
    };
    @memset(tarjan.index, null);
    @memset(tarjan.active, false);
    for (0..n) |id| if (tarjan.index[id] == null) try tarjan.visit(@intCast(id));
    return .{ .of = tarjan.of, .members = tarjan.members.items };
}

const Tarjan = struct {
    a: Allocator,
    graph: Graph,
    /// Discovery order; null before a node is visited.
    index: []?u32,
    low: []u32,
    active: []bool,
    of: []u32,
    next: u32 = 0,
    stack: std.ArrayList(RelationId) = .empty,
    members: std.ArrayList([]const RelationId) = .empty,

    fn visit(t: *Tarjan, id: RelationId) Allocator.Error!void {
        t.index[id] = t.next;
        t.low[id] = t.next;
        t.next += 1;
        try t.stack.append(t.a, id);
        t.active[id] = true;
        for (t.graph.get(id)) |dep| {
            if (t.index[dep] == null) {
                try t.visit(dep);
                t.low[id] = @min(t.low[id], t.low[dep]);
            } else if (t.active[dep]) t.low[id] = @min(t.low[id], t.index[dep].?);
        }
        if (t.low[id] != t.index[id].?) return;
        var members: std.ArrayList(RelationId) = .empty;
        while (t.stack.pop()) |member| {
            t.active[member] = false;
            t.of[member] = @intCast(t.members.items.len);
            try members.append(t.a, member);
            if (member == id) break;
        }
        std.mem.sort(RelationId, members.items, {}, std.sort.asc(RelationId));
        try t.members.append(t.a, members.items);
    }
};

test "readers, the read closure and components of a program" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tree = try Ast.parse(a, "define e { (1, 2) } define p(x: i64, y: i64) { (x, y) in e } define p(x: i64, z: i64) { exists y { (x, y) in p and (y, z) in q } } define q(x: i64, y: i64) { (x, y) in p and not x in lone } define lone { 7 }");
    var air = try Air.analyze(a, &tree);
    try std.testing.expectEqual(0, air.diagnostics.len);
    var out: std.Io.Writer.Allocating = .init(a);
    const sets = try components(a, air.calls.callees);
    for (sets.members) |members| {
        for (members, 0..) |id, i| try out.writer.print("{s}{s}", .{ if (i == 0) "" else " ", air.relations[id].name });
        try out.writer.writeAll("\n");
    }
    const e: RelationId = for (air.relations, 0..) |relation, id| {
        if (std.mem.eql(u8, relation.name, "e")) break @intCast(id);
    } else unreachable;
    try out.writer.writeAll("reads e:");
    for (try air.calls.callers.reach(a, &.{e}), 0..) |reads, id| if (reads) try out.writer.print(" {s}", .{air.relations[id].name});
    try out.writer.writeAll("\n");
    try snaptest.snap(@src(),
        \\e
        \\lone
        \\p q
        \\reads e: e p q
        \\
    ).diff(out.written());
}
