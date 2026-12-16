//! Dependency graphs, recursion checks and diagnostics for dependency paths.
const std = @import("std");
const Air = @import("../Air.zig");
const profile = @import("../../diagnostics/profile.zig");
const Calls = @import("../Calls.zig");
const RefMask = @import("../RefMask.zig");
const progress = @import("../../diagnostics/progress.zig");
const Analyzer = @import("Analyzer.zig");
const safety = @import("safety.zig");
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const Edge = Analyzer.Edge;
const Diagnostic = Air.Diagnostic;
const Ref = Air.Ref;
const RelationId = Air.RelationId;
const displayName = Air.displayName;

/// The dependency edges collected while lowering, as a graph.
pub fn dependencies(a: *Analyzer, reverse: bool) Allocator.Error!Calls.Graph {
    const edges = try a.scratch.alloc(Calls.Edge, a.builder.edges.items.len);
    for (edges, a.builder.edges.items) |*edge, source| edge.* = .{ .from = source.from, .to = source.to };
    return .init(a.scratch, a.builder.relations.items.len, edges, reverse);
}

pub fn checkRecursion(a: *Analyzer) Error!void {
    const status = progress.start("Checking recursion", 0);
    defer status.end();
    const block = profile.beginBlock("air.check_recursion");
    defer profile.endBlock(block);
    if (a.builder.edges.items.len == 0) return;

    // A negative edge is illegal exactly when both ends belong to one SCC.
    const components = (try Calls.components(a.scratch, try dependencies(a, false))).of;
    // Preserve the original source-order diagnostic when multiple edges fail.
    for (a.builder.edges.items) |edge| {
        if (components[edge.from] != components[edge.to]) continue;
        if (a.builder.relations.items[edge.to].metadata.properties.requires_binding)
            return a.fail(.recursion, edge.token, "cannot expand recursive function '{s}'", .{a.builder.relations.items[edge.to].name});
        if (!edge.negative) continue;
        const from = a.builder.relations.items[edge.from].name;
        const to = a.builder.relations.items[edge.to].name;
        if (edge.from == edge.to) return a.fail(.recursion, edge.token, "'{s}' reads itself under a negation or aggregate: such a recursion has no well-defined result; break the cycle", .{from});
        return a.fail(.recursion, edge.token, "'{s}' reads '{s}' under a negation or aggregate, and '{s}' depends on '{s}' again: such a recursion has no well-defined result; break the cycle", .{ from, to, to, from });
    }
    try checkValueInvention(a, components);
}

/// Recursion reaches a fixed point because rules only recombine values
/// that exist. A recursive rule that computes a head column from its own
/// rows (`n(j) and i = j + 1`) makes a new value each round and need not
/// stop, so each such column must be fenced: held by the rule's own
/// conjunction to a relation outside the recursion (`day(i)`), which has
/// finitely many values.
///
/// A computed column may stay open when the rounds themselves are
/// counted: the relation calls only itself, once per recursive rule, and
/// every recursive rule moves one fenced column by a positive constant in
/// one direction (`h = h0 + 1 and h in steps`). No chain of rounds is then
/// longer than that column's fence, so the values computed along the
/// chains (`c = c0 + w`) are finitely many.
/// `components` names each relation's strongly connected component.
fn checkValueInvention(a: *Analyzer, components: []const RelationId) Error!void {
    // Per relation, over its recursive rules: the columns every rule
    // steps up or down, whether each has one call into the recursion,
    // and the first computed parameter left open.
    const count = a.builder.relations.items.len;
    const up = try a.scratch.alloc(u64, count);
    defer a.scratch.free(up);
    const down = try a.scratch.alloc(u64, count);
    defer a.scratch.free(down);
    const linear = try a.scratch.alloc(bool, count);
    defer a.scratch.free(linear);
    const open = try a.scratch.alloc(?Ref, count);
    defer a.scratch.free(open);
    @memset(up, std.math.maxInt(u64));
    @memset(down, std.math.maxInt(u64));
    @memset(linear, true);
    @memset(open, null);
    var conjuncts: std.ArrayList(Ref) = .empty;
    defer conjuncts.deinit(a.scratch);
    for (a.builder.definitions.items) |definition| {
        const component = components[definition.relation];
        const instructions = a.builder.instructions.items[definition.start..definition.end];
        const recursive = for (instructions) |inst| {
            if (inst.data == .call and components[inst.data.call.relation] == component and inCycle(a, inst.data.call.relation, definition.relation)) break true;
        } else false;
        if (!recursive) continue;
        // `read`: variables holding values of the recursion's rows;
        // `made`: values computed from those, and variables equal to them.
        const read = try RefMask.init(a.scratch, definition.start, definition.end);
        defer read.deinit(a.scratch);
        const made = try RefMask.init(a.scratch, definition.start, definition.end);
        defer made.deinit(a.scratch);
        const Range = struct {
            start: Ref,
            end: Ref,
            fn in(range: @This(), mask: RefMask, ref: Ref) bool {
                return ref >= range.start and ref < range.end and mask.get(ref);
            }
        };
        const range: Range = .{ .start = definition.start, .end = definition.end };
        for (instructions) |inst| {
            if (inst.data != .call or components[inst.data.call.relation] != component) continue;
            for (inst.data.call.arguments) |argument| if (argument >= range.start and argument < range.end and safety.isVariable(a, argument)) read.set(argument, true);
        }
        var changed = true;
        while (changed) {
            changed = false;
            for (instructions, definition.start..) |inst, index| {
                const ref: Ref = @intCast(index);
                switch (inst.data) {
                    .add, .subtract, .multiply, .divide, .remainder => |pair| {
                        const derived = range.in(read, pair.lhs) or range.in(made, pair.lhs) or range.in(read, pair.rhs) or range.in(made, pair.rhs);
                        if (derived and !made.get(ref)) {
                            made.set(ref, true);
                            changed = true;
                        }
                    },
                    .math => |math| if (!made.get(ref) and (range.in(read, math.input) or range.in(made, math.input))) {
                        made.set(ref, true);
                        changed = true;
                    },
                    // The smaller or larger of two values is one of them.
                    .builtin => |builtin| if (builtin.function != .min and builtin.function != .max and !made.get(ref)) {
                        for (builtin.inputs) |input| if (range.in(read, input) or range.in(made, input)) {
                            made.set(ref, true);
                            changed = true;
                            break;
                        };
                    },
                    .equal => |pair| for ([_][2]Ref{ .{ pair.lhs, pair.rhs }, .{ pair.rhs, pair.lhs } }) |sides| {
                        const target, const source = sides;
                        if (target < range.start or target >= range.end or !safety.isVariable(a, target)) continue;
                        if (range.in(made, source) and !made.get(target)) {
                            made.set(target, true);
                            changed = true;
                        }
                        if (range.in(read, source) and safety.isVariable(a, source) and !read.get(target)) {
                            read.set(target, true);
                            changed = true;
                        }
                    },
                    else => {},
                }
            }
        }
        const fenced = try RefMask.init(a.scratch, definition.start, definition.end);
        defer fenced.deinit(a.scratch);
        while (try fence(a, definition.body, component, components, fenced)) {}
        for (definition.parameters) |parameter| {
            if (made.get(parameter) and !fenced.get(parameter) and open[definition.relation] == null) open[definition.relation] = parameter;
        }
        conjuncts.clearRetainingCapacity();
        try conjunctsOf(a, definition.body, &conjuncts);
        var self: ?Ref = null;
        var calls: u32 = 0;
        for (instructions, definition.start..) |inst, index| {
            if (inst.data != .call or components[inst.data.call.relation] != component) continue;
            calls += 1;
            if (inst.data.call.relation == definition.relation) self = @intCast(index);
        }
        var steps_up: u64 = 0;
        var steps_down: u64 = 0;
        if (calls == 1 and self != null and std.mem.indexOfScalar(Ref, conjuncts.items, self.?) != null) {
            const previous = a.builder.instructions.items[self.?].data.call.arguments;
            for (conjuncts.items) |conjunct| {
                const pair = switch (a.builder.instructions.items[conjunct].data) {
                    .equal => |pair| pair,
                    else => continue,
                };
                for ([_][2]Ref{ .{ pair.lhs, pair.rhs }, .{ pair.rhs, pair.lhs } }) |sides| {
                    const target, const source = sides;
                    const column = std.mem.indexOfScalar(Ref, definition.parameters, target) orelse continue;
                    if (column >= 64 or !fenced.get(target)) continue;
                    const flag = @as(u64, 1) << @intCast(column);
                    switch (a.builder.instructions.items[source].data) {
                        .add => |sum| {
                            if ((sum.lhs == previous[column] and positive(a, sum.rhs)) or (sum.rhs == previous[column] and positive(a, sum.lhs))) steps_up |= flag;
                        },
                        .subtract => |difference| {
                            if (difference.lhs == previous[column] and positive(a, difference.rhs)) steps_down |= flag;
                        },
                        else => {},
                    }
                }
            }
        } else linear[definition.relation] = false;
        up[definition.relation] &= steps_up;
        down[definition.relation] &= steps_down;
    }
    for (open, 0..) |parameter, id| {
        const invented = parameter orelse continue;
        var members: u32 = 0;
        for (components) |member| members += @intFromBool(member == components[id]);
        if (members == 1 and linear[id] and (up[id] | down[id]) != 0) continue;
        const name = a.builder.instructions.items[invented].data.arg;
        const failure = a.failAt(.unsafe_variable, a.builder.instructions.items[invented].location, "recursive '{s}' computes '{s}' from its own rows, so each round can make a new value and the recursion need not end", .{ a.builder.relations.items[id].name, name });
        if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "Hold it to a relation or range outside the recursion: `define steps {{ 0..100 }}` and `{s} in steps` in this rule. A computed value may stay open only when every recursive rule of '{s}' calls it once and steps one such column by a positive constant (`h = h0 + 1 and h in steps`).", .{ name, a.builder.relations.items[id].name });
        return failure;
    }
}

fn positive(a: *const Analyzer, ref: Ref) bool {
    return switch (a.builder.instructions.items[ref].data) {
        .constant => |value| switch (value) {
            .string, .bool => false,
            inline else => |number| number > 0,
        },
        else => false,
    };
}

/// Appends the atoms of the conjunction at `ref`: what holds of every row
/// of the rule, reached through `and` and `exists` only.
fn conjunctsOf(a: *Analyzer, ref: Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
    switch (a.builder.instructions.items[ref].data) {
        .logical_and => |pair| {
            try conjunctsOf(a, pair.lhs, out);
            try conjunctsOf(a, pair.rhs, out);
        },
        .exists => |exists| try conjunctsOf(a, exists.body, out),
        else => try out.append(a.scratch, ref),
    }
}

/// Marks in `fenced` the variables the formula at `ref` holds to finitely
/// many values: arguments of a relation outside `component`, variables
/// equal to a term of constants and fenced variables, and what both
/// branches of an `or` fence. Returns whether a mark was added, so the
/// caller repeats it until equalities have carried every fence.
fn fence(a: *Analyzer, ref: Ref, component: RelationId, components: []const RelationId, fenced: RefMask) Allocator.Error!bool {
    const end = fenced.start + fenced.bits.bit_length;
    var changed = false;
    switch (a.builder.instructions.items[ref].data) {
        .logical_and => |pair| {
            changed = try fence(a, pair.lhs, component, components, fenced);
            changed = try fence(a, pair.rhs, component, components, fenced) or changed;
        },
        .exists => |exists| changed = try fence(a, exists.body, component, components, fenced),
        .logical_or => |pair| {
            const left = try fenced.copy(a.scratch);
            defer left.deinit(a.scratch);
            const right = try fenced.copy(a.scratch);
            defer right.deinit(a.scratch);
            while (try fence(a, pair.lhs, component, components, left)) {}
            while (try fence(a, pair.rhs, component, components, right)) {}
            for (fenced.start..end) |index| {
                const variable: Ref = @intCast(index);
                if (fenced.get(variable) or !left.get(variable) or !right.get(variable)) continue;
                fenced.set(variable, true);
                changed = true;
            }
        },
        .call, .external => {
            const arguments = switch (a.builder.instructions.items[ref].data) {
                .call => |call| if (components[call.relation] == component) return false else call.arguments,
                .external => |external| external.arguments,
                else => unreachable,
            };
            for (arguments) |argument| {
                if (argument < fenced.start or argument >= end or !safety.isVariable(a, argument) or fenced.get(argument)) continue;
                fenced.set(argument, true);
                changed = true;
            }
        },
        .equal => |pair| for ([_][2]Ref{ .{ pair.lhs, pair.rhs }, .{ pair.rhs, pair.lhs } }) |sides| {
            const target, const source = sides;
            if (target < fenced.start or target >= end or !safety.isVariable(a, target) or fenced.get(target)) continue;
            if (!finite(a, source, fenced)) continue;
            fenced.set(target, true);
            changed = true;
        },
        else => {},
    }
    return changed;
}

/// Whether the term at `ref` takes finitely many values given `fenced`.
fn finite(a: *const Analyzer, ref: Ref, fenced: RefMask) bool {
    return switch (a.builder.instructions.items[ref].data) {
        .constant => true,
        .arg, .variable => ref >= fenced.start and ref < fenced.start + fenced.bits.bit_length and fenced.get(ref),
        .add, .subtract, .multiply, .divide, .remainder => |pair| finite(a, pair.lhs, fenced) and finite(a, pair.rhs, fenced),
        .math => |math| finite(a, math.input, fenced),
        .convert => |conv| finite(a, conv.input, fenced),
        .builtin => |builtin| for (builtin.inputs) |input| {
            if (!finite(a, input, fenced)) break false;
        } else true,
        else => false,
    };
}

/// Whether `from` and `to` are on one cycle of calls: in one strongly
/// connected component, which for a single relation needs a self call.
fn inCycle(a: *const Analyzer, from: RelationId, to: RelationId) bool {
    if (from != to) return true;
    for (a.builder.edges.items) |edge| if (edge.from == from and edge.to == to) return true;
    return false;
}

/// Why `start` is decision-dependent, as notes along a shortest chain of
/// reads (`edges`) from it to a decision; `Air.decisionChain` before AIR
/// exists. Notes are owned by AIR.
pub fn edgeChain(a: *Analyzer, start: RelationId) Error![]const Diagnostic.Note {
    const parents = try a.scratch.alloc(?Edge, a.builder.relations.items.len);
    @memset(parents, null);
    var queue: std.ArrayList(RelationId) = .empty;
    try queue.append(a.scratch, start);
    var head: usize = 0;
    const found: ?RelationId = search: while (head < queue.items.len) : (head += 1) {
        const id = queue.items[head];
        if (a.builder.relations.items[id].kind == .variable) break :search id;
        for (a.builder.edges.items) |edge| {
            if (edge.from != id or edge.to == start or parents[edge.to] != null) continue;
            parents[edge.to] = edge;
            try queue.append(a.scratch, edge.to);
        }
    } else null;
    const decision = found orelse return &.{};
    var notes: std.ArrayList(Diagnostic.Note) = .empty;
    var to = decision;
    while (parents[to]) |edge| : (to = edge.from) {
        const from_name = displayName(a.builder.relations.items[edge.from].name);
        const to_name = displayName(a.builder.relations.items[to].name);
        if (from_name.len == 0 or std.mem.eql(u8, from_name, to_name)) continue;
        try notes.append(a.gpa, .{ .location = a.locations[edge.token], .message = if (to == decision)
            try std.fmt.allocPrint(a.gpa, "'{s}' reads '{s}', a decision", .{ from_name, to_name })
        else
            try std.fmt.allocPrint(a.gpa, "'{s}' reads '{s}'", .{ from_name, to_name }) });
    }
    std.mem.reverse(Diagnostic.Note, notes.items);
    return notes.items;
}
