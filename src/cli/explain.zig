//! Saved-run navigation. Session indexes borrow the run; everything used to
//! answer a single question dies with that question's scratch arena.
const std = @import("std");
const Env = @import("Env.zig");
const Options = @import("commands.zig").Command.Explain;
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const results = @import("../storage/run_results.zig");
const affine_cache = @import("../storage/affine_cache.zig");
const Relation = @import("../storage/Relation.zig");
const execute = @import("../pipeline/execute.zig");
const solve = @import("../solver/solve.zig");
const Conflict = @import("../solver/Conflict.zig");
const query = @import("../query.zig");
const Model = @import("../solver/Model.zig");
const Solver = @import("../solver/Solver.zig");
const verify = @import("../solver/verify.zig");
const backend = @import("../solver/backend.zig");
const Ast = @import("../language/Ast.zig");
const Value = @import("../types.zig").Value;
const probes = @import("probes.zig");
const Allocator = std.mem.Allocator;
const Text = []const u8;
const fmt = std.fmt.allocPrint;
const eql = std.mem.eql;
pub const max_nodes = Options.max_nodes;

pub fn command(env: *const Env, options: Options, db: *const DatabaseFile, earlier: ?*const DatabaseFile) !u8 {
    var loaded = try results.fromSnapshot(env.gpa, db);
    defer loaded.deinit();
    var before = if (earlier) |base| try results.fromSnapshot(env.gpa, base) else null;
    defer if (before) |*b| b.deinit();
    var session: Session = .{ .db = db, .r = &loaded.results };
    var baseline: Session = if (earlier) |base| .{ .db = base, .r = &before.?.results } else undefined;
    var buffer: [16384]u8 = undefined;
    var input = std.Io.File.stdin().reader(env.io, &buffer);
    const prompt = options.target == null and !options.jsonl and (std.Io.File.stdin().isTty(env.io) catch false);
    while (true) {
        const target = options.target orelse blk: {
            if (prompt) {
                try env.err.writeAll("explain> ");
                try env.err.flush();
            }
            const line = input.interface.takeDelimiter('\n') catch |e| switch (e) {
                error.ReadFailed => return e,
                error.StreamTooLong => {
                    _ = input.interface.discardDelimiterInclusive('\n') catch |read_err| switch (read_err) {
                        error.EndOfStream => break,
                        else => return read_err,
                    };
                    try env.err.print("Target too long (maximum {d} bytes).\n", .{buffer.len - 1});
                    continue;
                },
            } orelse break;
            const trimmed = std.mem.trim(u8, line, " \t\r");
            if (trimmed.len == 0) continue;
            if (eql(u8, trimmed, "quit")) break;
            break :blk trimmed;
        };
        var scratch = std.heap.ArenaAllocator.init(env.gpa);
        defer scratch.deinit();
        var report: Report = .{ .env = env, .a = scratch.allocator(), .options = options };
        const ok = report.answer(&session, if (earlier != null) &baseline else null, target) catch |e| {
            if (options.target != null or e == error.OutOfMemory or e == error.WriteFailed) return e;
            try env.err.print("Cannot explain target: {t}\n", .{e});
            continue;
        };
        try env.out.flush();
        if (options.target != null) return if (ok) 0 else 1;
    }
    return 0;
}

const Edge = struct { row: u32, position: u32 };
const Index = struct {
    starts: []u32,
    edges: []Edge,

    fn init(a: Allocator, model: *const Model) !Index {
        const m = model.matrix;
        const starts = try a.alloc(u32, model.variables.len + 1);
        @memset(starts, 0);
        for (m.columns) |col| starts[col] += 1;
        var end: u32 = 0;
        for (starts) |*count| {
            end += count.*;
            count.* = end;
        }
        // Fill backwards, turning cumulative ends into starts in place.
        const edges = try a.alloc(Edge, m.columns.len);
        var row = m.roots.len;
        while (row != 0) {
            row -= 1;
            for (m.starts[row]..m.starts[row + 1]) |pos| {
                const col = m.columns[pos];
                starts[col] -= 1;
                edges[starts[col]] = .{ .row = @intCast(row), .position = @intCast(pos) };
            }
        }
        return .{ .starts = starts, .edges = edges };
    }
};

const Session = struct {
    db: *const DatabaseFile,
    r: *const results.Results,
    index: ?Index = null,
    inactive: ?std.DynamicBitSetUnmanaged = null,
    source: ?Ast = null,
    tables: std.StringHashMapUnmanaged(Relation) = .empty,
    variables: Families = .{},
    roots: Families = .{},
    sorted_rows: ?bool = null,

    fn table(s: *Session, a: Allocator, name: Text) !?Relation {
        if (s.tables.get(name)) |rel| return rel;
        const entry = s.db.find(name) orelse return null;
        const rel = try s.db.load(a, entry);
        try s.tables.put(a, entry.name, rel);
        return rel;
    }
};

/// Record spans rather than a hash entry for every grounded key. The common
/// case is a sorted family. Check order once, falling back to a filtered
/// scan for interleaved declarations, columns or lazy instances.
const Families = struct {
    const Span = struct {
        start: usize = 0,
        end: usize = 0,
        ordered: bool = true,
        width: ?usize = null,
        // Set only on the returned copy. The session never retains question data.
        keys: ?[]const Value = null,

        fn matches(span: Span, keys: []const Value) bool {
            return span.keys == null or query.keysEqual(keys, span.keys.?);
        }
    };
    names: std.StringHashMapUnmanaged(Span) = .empty,
    ready: bool = false,

    fn select(f: *Families, report: *Report, items: anytype, t: Target) !Span {
        if (t.name.len == 0) return .{};
        if (!f.ready) {
            var i: usize = 0;
            while (i < items.len) {
                const first = items[i];
                const entry = try f.names.getOrPut(report.env.arena, first.name);
                const span = entry.value_ptr;
                if (!entry.found_existing) span.* = .{ .start = i, .width = first.keys.len } else span.ordered = false;
                i += 1;
                while (i < items.len and items[i].declaration == first.declaration) : (i += 1) {
                    if (span.ordered and query.compareKeys(items[i - 1].keys, items[i].keys) == .gt) span.ordered = false;
                }
                span.end = i;
            }
            f.ready = true;
        }
        var span = f.names.get(t.name) orelse return .{};
        const args = t.args orelse return span;
        if (span.width != args.len) return .{ .width = span.width };
        span.keys = try t.typed(report.a, items[span.start].keys);
        if (!span.ordered) return span;
        const Item = @TypeOf(items[0]);
        const lo, const hi = std.sort.equalRange(Item, items[span.start..span.end], span.keys.?, struct {
            fn compare(key: []const Value, item: Item) std.math.Order {
                return query.compareKeys(key, item.keys);
            }
        }.compare);
        span.end = span.start + hi;
        span.start += lo;
        return span;
    }
};

const Node = struct {
    depth: u8,
    kind: Text,
    label: Text,
    detail: Text = "",
    value: ?f64 = null,
    coefficient: ?f64 = null,
    contribution: ?f64 = null,
    count: ?usize = null,
    slack: ?f64 = null,
};

pub const Target = struct {
    name: Text,
    tree: Ast,
    expression: Ast.Node.Index,
    args: ?[]const Text = null,
    op: ?Ast.Node.Tag = null,
    bound: f64 = 0,

    fn parse(a: Allocator, text: Text) !Target {
        const src = try std.mem.concatWithSentinel(a, u8, &.{ "define explainTarget -> bool { ", text, "\n}" }, 0);
        const tree = try Ast.parse(a, src);
        if (tree.errors.items.len != 0 or tree.rootDecls().len != 1) return error.InvalidExpression;
        var id = tree.fullDefinition(tree.rootDecls()[0]).?.body orelse return error.InvalidExpression;
        if (tree.nodeTag(id) != .equal) return error.InvalidExpression;
        id = tree.nodeData(id).node_and_node[1];
        var result: Target = .{ .name = "", .tree = tree, .expression = id };
        switch (tree.nodeTag(id)) {
            .equal, .greater_equal, .less_equal => |op| {
                const pair = tree.nodeData(id).node_and_node;
                result.bound = std.fmt.parseFloat(f64, tree.getNodeSource(pair[1])) catch return result;
                if (!std.math.isFinite(result.bound)) return error.InvalidBound;
                result.op = op;
                id = pair[0];
            },
            else => {},
        }
        if (tree.fullRead(id)) |read| {
            const args = try a.alloc(Text, read.arguments.len);
            for (read.arguments, args) |arg, *item| {
                switch (tree.nodeTag(arg)) {
                    .integer, .float, .string, .boolean, .negate => {},
                    else => return result,
                }
                item.* = tree.getNodeSource(arg);
            }
            if (args.len != 0) result.args = args;
            id = read.name;
        }
        result.name = tree.getNodeSource(id);
        result.name = std.mem.cutPrefix(u8, result.name, "model::") orelse result.name;
        return result;
    }

    fn typed(t: Target, a: Allocator, keys: []const Value) ![]const Value {
        const values = try a.alloc(Value, keys.len);
        for (t.args orelse &.{}, keys, values) |arg, key, *slot| {
            slot.* = switch (key) {
                .string => .{ .string = if (arg[0] == '"') try std.json.parseFromSliceLeaky(Text, a, arg, .{}) else return error.ExpectedStringKey },
                .bool => .{ .bool = if (eql(u8, arg, "true")) true else if (eql(u8, arg, "false")) false else return error.ExpectedBooleanKey },
                inline .f32, .f64 => |v, tag| @unionInit(Value, @tagName(tag), try std.fmt.parseFloat(@TypeOf(v), arg)),
                inline else => |v, tag| @unionInit(Value, @tagName(tag), try std.fmt.parseInt(@TypeOf(v), arg, 10)),
            };
        }
        return values;
    }
};

fn formatKeys(a: Allocator, keys: []const Value) !Text {
    var s: std.Io.Writer.Allocating = .init(a);
    for (keys, 0..) |key, i| {
        if (i != 0) try s.writer.writeAll(", ");
        switch (key) {
            inline else => |v| try std.json.Stringify.value(v, .{}, &s.writer),
        }
    }
    return s.written();
}

fn label(a: Allocator, item: anytype) !Text {
    // Alternative solves release their model before the report is printed.
    if (item.keys.len == 0) return a.dupe(u8, item.name);
    return fmt(a, "{s}[{s}]", .{ item.name, try formatKeys(a, item.keys) });
}

pub const Report = struct {
    a: Allocator,
    env: *const Env,
    options: Options,
    nodes: std.ArrayList(Node) = .empty,
    omitted: bool = false,
    start: usize = 0,

    pub fn limit(self: *Report) usize {
        return @min(self.options.limit, max_nodes);
    }

    pub fn add(self: *Report, node: Node) !void {
        if (node.depth > self.options.depth) return;
        if (self.nodes.items.len - self.start >= max_nodes) {
            self.omitted = true;
            return;
        }
        try self.nodes.append(self.a, node);
    }

    fn answer(self: *Report, session: *Session, baseline: ?*Session, text: Text) !bool {
        const t = try Target.parse(self.a, text);
        var previous: ?f64 = null;
        if (baseline) |base| {
            if (!try self.explain(base, text, t)) return false;
            if (self.nodes.items.len != 0) previous = self.nodes.items[0].value;
        }
        const split = self.nodes.items.len;
        self.start = split;
        if (!try self.explain(session, text, t)) return false;
        const current = self.nodes.items[split..];
        const delta = if (previous != null and current.len != 0 and current[0].value != null) current[0].value.? - previous.? else null;
        const w = self.env.out;
        if (self.options.jsonl) {
            try std.json.Stringify.value(.{
                .target = text,
                .run = session.db.id,
                .status = Solver.statusName(session.r.status),
                .baseline = if (baseline) |base| base.db.id else null,
                .before = self.nodes.items[0..split],
                .nodes = current,
                .delta = delta,
                .truncated = self.omitted,
            }, .{}, w);
            try w.writeByte('\n');
        } else {
            if (baseline) |base| try w.print("Baseline run {d}\n", .{base.db.id});
            for (self.nodes.items, 0..) |node, i| {
                if (i == split) try w.print("Run {d} · {s}\n", .{ session.db.id, Solver.statusName(session.r.status) });
                for (0..node.depth) |_| try w.writeAll("  ");
                try w.print("{s} {s}", .{ node.kind, node.label });
                if (node.value) |v| try w.print(" = {d}", .{v});
                if (node.count) |n| try w.print(" ({d})", .{n});
                if (node.coefficient) |v| try w.print("  coefficient {d}", .{v});
                if (node.contribution) |v| try w.print("  contribution {d}", .{v});
                if (node.slack) |v| try w.print("  slack {d}", .{v});
                if (node.detail.len != 0) try w.print("  {s}", .{node.detail});
                try w.writeByte('\n');
            }
            if (delta) |d| try w.print("Change: {d}\n", .{d});
            if (self.omitted) try w.writeAll("Additional results omitted (display limit).\n");
        }
        return true;
    }

    fn source(self: *Report, r: *const results.Results, declaration: u32) !void {
        if (self.options.depth == 0) return;
        for (r.sources) |s| {
            if (s.declaration != declaration) continue;
            const loc = try std.json.parseFromSliceLeaky(struct { file: Text, line: usize, text: Text }, self.a, s.json, .{ .ignore_unknown_fields = true });
            var end = @min(400, loc.text.len);
            while (end < loc.text.len and end > 0 and loc.text[end] & 0xc0 == 0x80) end -= 1;
            try self.add(.{ .depth = 1, .kind = "source", .label = try fmt(self.a, "{s}:{d}", .{ loc.file, loc.line }), .detail = loc.text[0..end] });
            break;
        }
    }

    fn cached(self: *Report, s: *Session, t: Target, text: Text) !bool {
        if (self.options.view == .source or t.op != null or t.name.len == 0) return false;
        const index = try s.table(self.env.arena, try std.mem.concat(self.a, u8, &.{ affine_cache.prefix, t.name })) orelse return false;
        const n = if (t.args) |args| args.len else 0;
        if (index.schema.len != n + 3 or !eql(Relation.Type, index.schema[n..], &.{ .f64, .u32, .u32 })) return false;
        const keys = try self.a.alloc(Value, n);
        var wanted: ?[]const Value = null;
        for (0..index.row_count) |i| {
            for (keys, 0..) |*key, j| key.* = index.value(i, j);
            if (wanted == null) wanted = try t.typed(self.a, keys);
            if (!query.keysEqual(keys, wanted.?)) continue;
            const data = try s.table(self.env.arena, try std.mem.concat(self.a, u8, &.{ affine_cache.terms, t.name })) orelse return false;
            const start = index.value(i, n + 1).u32;
            const end = index.value(i, n + 2).u32;
            if (start > end or end > data.row_count or !eql(Relation.Type, data.schema, &.{ .u32, .u32, .f64 })) return error.InvalidResults;
            const cols = data.column(1).u32[start..end];
            const cs = data.column(2).f64[start..end];
            const offset = index.value(i, n).f64;
            var total = offset;
            for (cols, cs) |col, c| {
                if (col >= s.r.model.variables.len) return error.InvalidResults;
                if (s.r.has_primal) total += s.r.values[col] * c;
            }
            try self.add(.{ .depth = 0, .kind = "grounded", .label = text, .value = if (s.r.has_primal) total else null, .count = cols.len, .detail = try fmt(self.a, "terms; constant {d}", .{offset}) });
            try self.terms(s.r, cols, cs, 1);
            return true;
        }
        return false;
    }

    fn explain(self: *Report, s: *Session, text: Text, t: Target) !bool {
        const r = s.r;
        const model = &r.model;
        const m = model.matrix;
        if (self.options.resolve) {
            // A bound on one numerical column preserves the grounded model.
            // Lazy cuts, entity choices and general predicates need the normal
            // compiler and solve loop, against the *saved* input tables.
            const lazy = for (r.metrics) |metric| {
                if (eql(u8, metric.name, "rounds")) break true;
            } else false;
            if (lazy or t.op == null or t.name.len == 0) return self.reground(s, text);
        }
        if (eql(u8, text, "infeasibility")) {
            try self.add(.{ .depth = 0, .kind = "diagnosis", .label = Solver.statusName(r.status), .detail = r.diagnosis_note orelse r.conflict_method orelse "", .count = r.conflict_roots.len });
            for (r.conflict_roots[0..@min(self.limit(), r.conflict_roots.len)]) |root| {
                if (root >= model.roots.len) return error.InvalidResults;
                try self.add(.{ .depth = 1, .kind = "conflict", .label = try label(self.a, model.roots[@intCast(root)]) });
            }
            self.omitted = self.omitted or r.conflict_roots.len > self.limit();
            if (r.status == Solver.Status.infeasible and self.options.depth > 0) {
                var lines = try query.diagnosisLines(self.a, r);
                while (lines.next()) |line| if (line.len != 0) try self.add(.{ .depth = 1, .kind = "proof", .label = line });
            }
            return true;
        }
        if (try self.cached(s, t, text)) return true;
        for (m.objectives) |obj| {
            const root = model.roots[obj.root];
            if (!eql(u8, root.name, t.name) or t.args != null or t.op != null) continue;
            if (self.options.view == .source) break;
            const saved = if (r.selected != null and @backingInt(r.selected.?) == obj.root) r.objective else null;
            var total = saved orelse obj.offset;
            if (r.has_primal and saved == null) for (m.objective_columns[obj.start..obj.end], m.objective_values[obj.start..obj.end]) |col, c| {
                total += c * r.values[col];
            };
            try self.add(.{ .depth = 0, .kind = if (obj.maximize) "maximize" else "minimize", .label = root.name, .value = if (r.has_primal) total else null, .count = obj.end - obj.start, .detail = try fmt(self.a, "terms; constant {d}", .{obj.offset}) });
            try self.source(r, root.declaration);
            try self.terms(r, m.objective_columns[obj.start..obj.end], m.objective_values[obj.start..obj.end], 1);
            return true;
        }
        const vars = try s.variables.select(self, model.variables, t);
        var sample: [max_nodes]u32 = undefined;
        var count: usize = 0;
        var nonzero: usize = 0;
        var fixed: usize = 0;
        for (model.variables[vars.start..vars.end], vars.start..) |v, i| {
            if (v.origin != .decision or !eql(u8, v.name, t.name)) continue;
            if (!vars.matches(v.keys)) continue;
            if (count < self.limit()) sample[count] = v.id;
            count += 1;
            nonzero += @intFromBool(r.has_primal and r.values[i] != 0);
            fixed += @intFromBool(v.lower == v.upper);
        }
        if (count != 0) {
            const v = model.variables[sample[0]];
            if (count == 1 and (t.args != null or v.keys.len == 0)) {
                try self.decision(s, v, t);
                return true;
            }
            if (self.options.resolve) return self.reground(s, text);
            if (t.op != null) return error.ExpectedSingleDecision;
            try self.add(.{ .depth = 0, .kind = "decision columns", .label = t.name, .count = count, .detail = if (r.has_primal) try fmt(self.a, "{d} nonzero, {d} fixed", .{ nonzero, fixed }) else "no assignment" });
            try self.source(r, v.declaration);
            for (sample[0..@min(count, self.limit())]) |id| try self.variable(r, model.variables[id], 1);
            self.omitted = self.omitted or count > self.limit();
            return true;
        }
        if (self.options.resolve) return self.reground(s, text);
        var known = vars.width != null and (t.args == null or vars.width == t.args.?.len);
        if (t.op == null) {
            const roots = try s.roots.select(self, model.roots, t);
            if (t.args) |args| {
                known = known or roots.width == args.len;
                if (!known and (vars.width != null or roots.width != null)) return error.WrongKeyCount;
            }
            if (try self.requirement(s, roots, t, text)) return true;
        }
        if (known) try self.add(.{ .depth = 0, .kind = "absent", .label = text, .detail = "no matching grounded instance" });
        if (s.source == null) s.source = try Ast.parse(self.env.arena, s.db.model);
        return probes.explain(self, &s.source.?, s.db, r, text, t, known) catch |e| {
            if (e != error.NoAssignment) return e;
            try self.add(.{ .depth = if (known) 1 else 0, .kind = "unavailable", .label = text, .detail = "no saved assignment" });
            return true;
        };
    }

    fn requirement(self: *Report, s: *Session, roots: Families.Span, t: Target, text: Text) !bool {
        const model = &s.r.model;
        const m = model.matrix;
        var count: usize = 0;
        var first: usize = 0;
        for (model.roots[roots.start..roots.end], roots.start..) |root, i| {
            if (root.kind != .requirement or !eql(u8, root.name, t.name) or !roots.matches(root.keys)) continue;
            if (count == 0) first = i;
            count += 1;
        }
        if (count == 0) return false;
        const root = model.roots[first];
        const family = t.args == null and root.keys.len != 0;
        if (s.sorted_rows == null) s.sorted_rows = std.sort.isSorted(u32, m.roots, {}, std.sort.asc(u32));
        const start = if (s.sorted_rows.?) lowerBound(m.roots, @intCast(first)) else 0;
        // Entity choices share their name with the exactly-one requirement.
        // Its columns are precisely this instance's candidate bits.
        if (!family and s.variables.names.contains(t.name)) {
            const row_id = std.mem.indexOfScalarPos(u32, m.roots, start, @intCast(first)) orelse return error.InvalidResults;
            const candidates = m.columns[m.starts[row_id]..m.starts[row_id + 1]];
            const selected = for (candidates) |col| {
                if (!s.r.has_primal or s.r.values[col] < 0.5) continue;
                const keys = model.variables[col].keys;
                if (keys.len <= root.keys.len) return error.InvalidResults;
                break try formatKeys(self.a, keys[root.keys.len..]);
            } else null;
            try self.add(.{ .depth = 0, .kind = "choice", .label = text, .count = candidates.len, .detail = if (selected) |key| try fmt(self.a, "candidates; selected {s}", .{key}) else "candidates; no assignment" });
        }
        try self.add(.{ .depth = 0, .kind = "requirement", .label = if (family) t.name else try label(self.a, root), .count = count, .detail = "instances" });
        try self.source(s.r, root.declaration);
        var rows: usize = 0;
        for (m.roots[start..], start..) |rid, row_id| {
            if (s.sorted_rows.? and rid >= roots.end) break;
            if (model.roots[rid].declaration != root.declaration or (!family and rid != first)) continue;
            rows += 1;
            if (rows > self.limit()) continue;
            try self.row(s, @intCast(row_id), null);
            if (!family) try self.terms(s.r, m.columns[m.starts[row_id]..m.starts[row_id + 1]], m.values[m.starts[row_id]..m.starts[row_id + 1]], 2);
        }
        try self.add(.{ .depth = 1, .kind = "comparisons", .label = t.name, .count = rows });
        self.omitted = self.omitted or rows > self.limit();
        return true;
    }

    fn variable(self: *Report, r: *const results.Results, v: Model.Variable, depth: u8) !void {
        try self.add(.{ .depth = depth, .kind = @tagName(v.kind), .label = try label(self.a, v), .value = if (r.has_primal) r.values[v.id] else null, .detail = try fmt(self.a, "column {d}, bounds [{d}, {d}]{s}", .{ v.column, v.lower, v.upper, if (v.lower == v.upper) " fixed" else if (!r.has_primal) " no assignment" else "" }) });
    }

    fn decision(self: *Report, s: *Session, v: Model.Variable, t: Target) !void {
        const r = s.r;
        const m = r.model.matrix;
        try self.variable(r, v, 0);
        if (t.op) |op| {
            const held = r.has_primal and switch (op) {
                .equal => r.values[v.id] == t.bound,
                .less_equal => r.values[v.id] <= t.bound,
                .greater_equal => r.values[v.id] >= t.bound,
                else => unreachable,
            };
            try self.add(.{ .depth = 0, .kind = "comparison", .label = if (!r.has_primal) "unavailable" else if (held) "true" else "false" });
            if (self.options.resolve) try self.resolve(r, v, t);
        }
        if (self.options.depth == 0) return;
        try self.source(r, v.declaration);
        if (r.reduced_costs) |rc| try self.add(.{ .depth = 1, .kind = "reduced cost", .label = v.name, .value = rc[v.id] });
        for (m.objectives) |obj| {
            const pos = obj.start + lowerBound(m.objective_columns[obj.start..obj.end], v.id);
            const coefficient = if (pos < obj.end and m.objective_columns[pos] == v.id) m.objective_values[pos] else 0;
            try self.add(.{ .depth = 1, .kind = "objective", .label = r.model.roots[obj.root].name, .coefficient = coefficient, .contribution = if (r.has_primal) coefficient * r.values[v.id] else null });
        }
        if (s.index == null) s.index = try Index.init(self.env.arena, &r.model);
        const index = s.index.?;
        const edges = index.edges[index.starts[v.id]..index.starts[v.id + 1]];
        try self.add(.{ .depth = 1, .kind = "participating rows", .label = v.name, .count = edges.len });
        for (edges[0..@min(edges.len, self.limit())]) |edge| try self.row(s, edge.row, m.values[edge.position]);
        self.omitted = self.omitted or edges.len > self.limit();
    }

    fn row(self: *Report, s: *Session, i: u32, coefficient: ?f64) !void {
        const r = s.r;
        const m = r.model.matrix;
        const lo = m.lower[i];
        const hi = m.upper[i];
        const activity = if (r.has_primal) m.activity(i, r.values) else null;
        var status: Text = if (m.contradicts(i)) "contradiction" else "no assignment";
        var slack: ?f64 = null;
        if (activity) |value| {
            if (s.inactive == null) s.inactive = try verify.inactiveRows(self.env.arena, &r.model, r.values);
            if (s.inactive.?.isSet(i)) {
                status = "inactive indicator";
            } else {
                const comparison = verify.Comparison.at(value, lo, hi);
                status = @tagName(comparison.rank);
                if (std.math.isFinite(comparison.slack)) slack = comparison.slack;
            }
        }
        try self.add(.{ .depth = 1, .kind = status, .label = try label(self.a, r.model.roots[m.roots[i]]), .value = activity, .slack = slack, .coefficient = coefficient, .count = m.starts[i + 1] - m.starts[i], .detail = try fmt(self.a, "terms; row {d} [{d}, {d}]", .{ i, lo, hi }) });
        if (r.shadow_prices) |prices| try self.add(.{ .depth = 2, .kind = "shadow price", .label = "", .value = prices[i] });
    }

    fn terms(self: *Report, r: *const results.Results, cols: []const u32, coeffs: []const f64, depth: u8) !void {
        if (self.options.depth < depth) return;
        const Group = struct { name: Text, count: usize = 0, total: f64 = 0 };
        var groups: std.AutoArrayHashMapUnmanaged(u32, Group) = .empty;
        var top: Top = .{ .limit = self.limit() };
        for (cols, coeffs, 0..) |col, c, i| {
            const value = if (r.has_primal) c * r.values[col] else c;
            if (self.options.view == .grouped) {
                const v = r.model.variables[col];
                const entry = try groups.getOrPut(self.a, v.declaration);
                if (!entry.found_existing) entry.value_ptr.* = .{ .name = v.name };
                entry.value_ptr.count += 1;
                entry.value_ptr.total += value;
            } else top.offer(i, @abs(value));
        }
        for (groups.values(), 0..) |g, i| top.offer(i, @abs(g.total));
        for (top.items[0..top.len]) |item| {
            if (self.options.view == .grouped) {
                const g = groups.values()[item.index];
                try self.add(.{ .depth = depth, .kind = if (r.has_primal) "contribution" else "coefficient sum", .label = g.name, .count = g.count, .value = g.total });
            } else {
                const v = r.model.variables[cols[item.index]];
                const c = coeffs[item.index];
                try self.add(.{ .depth = depth, .kind = "term", .label = try label(self.a, v), .value = if (r.has_primal) r.values[v.id] else null, .coefficient = c, .contribution = if (r.has_primal) c * r.values[v.id] else null, .detail = try fmt(self.a, "column {d}", .{v.column}) });
            }
        }
        self.omitted = self.omitted or top.len < (if (self.options.view == .grouped) groups.count() else cols.len);
    }

    const Comparison = struct {
        report: *Report,
        original: *const results.Results,

        fn accept(ctx: *anyopaque, run: results.Run) !void {
            const c: *Comparison = @ptrCast(@alignCast(ctx));
            try c.report.compare(c.original, run, "regrounded");
        }
    };

    fn reground(self: *Report, s: *Session, text: Text) !bool {
        const r = s.r;
        var context: Comparison = .{ .report = self, .original = r };
        try self.add(.{ .depth = 0, .kind = "requested", .label = text, .value = r.objective, .detail = "saved objective" });
        return execute.counterfactual(self.env.gpa, self.a, self.env.io, s.db, &.{
            .solver = backend.Kind.fromName(r.solver) orelse return error.UnknownSolver,
            .objective = if (r.selected) |sel| r.model.getRoot(sel).name else null,
        }, text, .{ .context = &context, .accept = Comparison.accept }, self.env.err);
    }

    fn resolve(self: *Report, r: *const results.Results, v: Model.Variable, t: Target) !void {
        var model = r.model;
        const variables = try self.a.dupe(Model.Variable, model.variables);
        model.variables = variables;
        const changed = &variables[v.id];
        if (t.op != .less_equal) changed.lower = @max(v.lower, t.bound);
        if (t.op != .greater_equal) changed.upper = @min(v.upper, t.bound);
        if (changed.lower > changed.upper) return self.add(.{ .depth = 0, .kind = "alternative", .label = "infeasible: contradicts saved bounds" });
        var instance = try backend.Instance.init(backend.Kind.fromName(r.solver) orelse return error.UnknownSolver, self.env.gpa, variables.len, self.env.err);
        defer instance.deinit();
        const solver = instance.interface();
        try solver.setOptions(&.{});
        const values = try self.a.alloc(f64, variables.len);
        const outcome = try solve.run(self.env.gpa, solver, &model, values, r.selected);
        if (outcome.result.has_primal and !outcome.verification.passed()) return error.InvalidAlternative;
        var conflict = if (outcome.result.status == Solver.Status.infeasible) try Conflict.analyze(self.env.gpa, &model, solver.vtable.diagnostics) else null;
        defer if (conflict) |*found| found.deinit(self.env.gpa);
        try self.compare(r, .{ .model = &model, .selected = r.selected, .values = values, .result = outcome.result, .diagnosis = if (conflict) |*found| results.diagnosis(found) else null }, "saved matrix");
    }

    fn compare(self: *Report, r: *const results.Results, run: results.Run, method: Text) !void {
        const solved = run.result;
        const variables = run.model.variables;
        const values = run.values;
        try self.add(.{ .depth = 0, .kind = "alternative", .label = Solver.statusName(solved.status), .value = solved.objective, .detail = method });
        if (solved.best_bound) |b| try self.add(.{ .depth = 1, .kind = "best bound", .label = "", .value = b });
        if (run.diagnosis) |diag| {
            var shown: usize = 0;
            for (diag.affected, run.model.roots) |affected, root| if (affected) {
                if (shown >= self.limit()) {
                    self.omitted = true;
                    break;
                }
                try self.add(.{ .depth = 1, .kind = "conflict", .label = try label(self.a, root) });
                shown += 1;
            };
        }
        if (!solved.has_primal) return;
        if (!r.has_primal) return;
        if (solved.objective != null and r.objective != null) try self.add(.{ .depth = 0, .kind = "objective change", .label = "vs saved assignment", .value = solved.objective.? - r.objective.? });
        var top: Top = .{ .limit = self.limit() };
        var count: usize = 0;
        for (variables, values) |item, new| {
            if (item.origin != .decision) continue;
            if (item.id >= r.model.variables.len) return self.add(.{ .depth = 1, .kind = "comparison", .label = "decision domain changed" });
            const original = r.model.variables[item.id];
            if (item.column != original.column or !eql(u8, item.name, original.name) or !query.keysEqual(item.keys, original.keys))
                return self.add(.{ .depth = 1, .kind = "comparison", .label = "decision order or domain changed" });
            const old = r.values[item.id];
            if (@abs(new - old) <= 1e-6) continue;
            top.offer(item.id, @abs(new - old));
            count += 1;
        }
        try self.add(.{ .depth = 1, .kind = "changed columns", .label = "", .count = count });
        for (top.items[0..top.len]) |item| try self.add(.{ .depth = 1, .kind = "alternative", .label = try label(self.a, variables[item.index]), .value = values[item.index], .detail = try fmt(self.a, "was {d}", .{r.values[item.index]}) });
        self.omitted = self.omitted or count > top.len;
    }
};

fn lowerBound(ids: []const u32, id: u32) usize {
    return std.sort.lowerBound(u32, ids, id, compareId);
}

fn compareId(a: u32, b: u32) std.math.Order {
    return std.math.order(a, b);
}

/// Stable top-k by score. Never allocate per term or format discarded keys.
pub const Top = struct {
    const Item = struct { index: usize, score: f64 };
    items: [max_nodes]Item = undefined,
    len: usize = 0,
    limit: usize,

    pub fn offer(self: *Top, i: usize, score: f64) void {
        var pos = self.len;
        while (pos > 0 and self.items[pos - 1].score < score) {
            if (pos < self.limit) self.items[pos] = self.items[pos - 1];
            pos -= 1;
        }
        if (pos < self.limit) {
            self.items[pos] = .{ .index = i, .score = score };
            self.len = @min(self.len + 1, self.limit);
        }
    }
};
