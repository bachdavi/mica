//! Row properties of the relational plan (keys, guards, value bounds), owned
//! by the Plan arena.
//! Keys concern physical rows/handles, not solved numeric values. Symbolic
//! comparisons cannot prove a many-to-one join, even when their handles are keys.
const std = @import("std");
const Plan = @import("Plan.zig");
const types = @import("../types.zig");
const Allocator = std.mem.Allocator;
const Properties = @This();
pub const Facts = struct {
    /// null is unknown; an empty key means at most one row, including its guard.
    key: ?[]const u32 = null,
    /// The operator's stream has no two equal rows. Streams are bags: a
    /// `project` that drops a key keys its rows by every column (`key`, a
    /// fact of the relation they define) but may repeat them. With
    /// `distinct`, `key` holds of the stream too (`distinctOn`).
    distinct: bool = false,
    unconditional: bool = false,
    /// Conservative concrete value intervals, owned by the Plan arena. An empty
    /// slice means unknown for every column; null means unknown for one column.
    bounds: []const ?Bounds = &.{},
};
pub const Bounds = struct { min: types.Value, max: types.Value };
a: Allocator,
plan: *const Plan,
operators: []Facts,
relations: []Facts,

pub fn init(a: Allocator, plan: *const Plan) Allocator.Error!Properties {
    const operators = try a.alloc(Facts, plan.graph.operators.len);
    const relations = try a.alloc(Facts, plan.relations.len);
    @memset(operators, .{});
    @memset(relations, .{});
    return .{ .a = a, .plan = plan, .operators = operators, .relations = relations };
}
/// Row facts for every operator and relation, inferred in schedule order.
pub const Result = struct {
    operators: []Facts,
    relations: []Facts,
};

pub fn run(a: Allocator, plan: *const Plan) Allocator.Error!Result {
    var facts = try init(a, plan);
    for (plan.stages) |stage| {
        for (stage.initial_rules) |rule_id| {
            const rule = plan.rules[rule_id];
            for (rule.start..rule.end) |id| _ = try facts.infer(@intCast(id));
        }
        for (stage.relations) |rel| {
            if (stage.recursive) {
                facts.relations[rel] = .{ .key = try facts.allColumns(plan.relations[rel].columns.len), .unconditional = true };
                try facts.declaredKey(rel);
            } else _ = try facts.commit(rel, stage.initial_rules);
        }
    }
    return .{ .operators = facts.operators, .relations = facts.relations };
}

pub fn allColumns(p: *Properties, count: usize) Allocator.Error![]const u32 {
    const key = try p.a.alloc(u32, count);
    for (key, 0..) |*col, i| col.* = @intCast(i);
    return key;
}
/// Whether no two rows of the stream `facts` describes agree on `columns`:
/// it repeats no row and `columns` cover its key.
pub fn distinctOn(facts: Facts, columns: []const u32) bool {
    return facts.distinct and preserves(facts.key, columns);
}

pub fn preserves(key: ?[]const u32, indices: []const u32) bool {
    for (key orelse return false) |col| if (std.mem.indexOfScalar(u32, indices, col) == null) return false;
    return true;
}

fn less(lhs: types.Value, rhs: types.Value) bool {
    if (std.meta.activeTag(lhs) != std.meta.activeTag(rhs)) return false;
    return switch (lhs) {
        .string => |v| std.mem.order(u8, v, rhs.string) == .lt,
        .bool => |v| !v and rhs.bool,
        inline else => |v, tag| v < @field(rhs, @tagName(tag)),
    };
}
fn bound(facts: Facts, col: usize) ?Bounds {
    return if (col < facts.bounds.len) facts.bounds[col] else null;
}

/// Disjoint intervals prove that the two inputs cannot contribute the same
/// tuple. Preserve their keys plus a distinguishing column instead of requiring
/// all payload columns as a key. This is linear in schema width, not row count.
/// Null without such a column.
fn disjointKey(p: *Properties, op: *const Plan.Operator, u: Plan.Operator.Union) Allocator.Error!?[]const u32 {
    const left = p.operators[u.left];
    const right = p.operators[u.right];
    if (left.key != null and right.key != null) {
        for (op.columns, 0..) |col, i| {
            if (col.symbolic) continue;
            const l = bound(left, i) orelse continue;
            const r = bound(right, i) orelse continue;
            if (!less(l.max, r.min) and !less(r.max, l.min)) continue;
            var key: std.ArrayList(u32) = .empty;
            try key.ensureTotalCapacity(p.a, op.columns.len);
            key.appendAssumeCapacity(@intCast(i));
            for (left.key.?) |c| if (std.mem.indexOfScalar(u32, key.items, c) == null) {
                key.appendAssumeCapacity(c);
            };
            for (right.key.?) |c| if (std.mem.indexOfScalar(u32, key.items, c) == null) {
                key.appendAssumeCapacity(c);
            };
            return key.items;
        }
    }
    return null;
}

fn inferBounds(p: *Properties, op: *const Plan.Operator) Allocator.Error![]const ?Bounds {
    switch (op.data) {
        .filter, .guard => |f| return p.operators[f.input].bounds,
        .select => |s| return p.operators[s.input].bounds,
        .extend => |e| if (p.operators[e.input].bounds.len == 0 and (e.operation != .identity or e.value != .constant)) return &.{},
        .project => |q| if (p.operators[q.input].bounds.len == 0) return &.{},
        .union_set => |u| if (p.operators[u.left].bounds.len == 0 or p.operators[u.right].bounds.len == 0) return &.{},
        .scan => |scan| switch (scan.source) {
            .relation => |rel| if (p.relations[rel].bounds.len == 0) return &.{},
            .range => {},
            else => return &.{},
        },
        else => return &.{},
    }
    const out = try p.a.alloc(?Bounds, op.columns.len);
    @memset(out, null);
    switch (op.data) {
        .extend => |e| {
            const input = p.operators[e.input];
            @memcpy(out[0..input.bounds.len], input.bounds);
            if (e.operation == .identity and !op.columns[out.len - 1].symbolic) out[out.len - 1] = switch (e.value) {
                .constant => |v| .{ .min = v, .max = v },
                .column => |c| bound(input, c),
            };
        },
        .project => |q| for (q.indices, out) |col, *dest| {
            dest.* = bound(p.operators[q.input], col);
        },
        .union_set => |u| for (out, 0..) |*dest, i| {
            const l = bound(p.operators[u.left], i) orelse continue;
            const r = bound(p.operators[u.right], i) orelse continue;
            if (std.meta.activeTag(l.min) != std.meta.activeTag(r.min)) continue;
            dest.* = .{ .min = if (less(l.min, r.min)) l.min else r.min, .max = if (less(l.max, r.max)) r.max else l.max };
        },
        .scan => |scan| switch (scan.source) {
            .range => |r| out[0] = .{ .min = r.start, .max = r.end },
            .relation => |rel| for (scan.arguments, 0..) |arg, i| {
                if (arg == .column and !op.columns[arg.column].symbolic) out[arg.column] = bound(p.relations[rel], i);
            },
            else => unreachable,
        },
        else => unreachable,
    }
    return out;
}

/// Additional uniqueness proof for requested expression operands. A decision
/// leaf handle determines its whole variable row, including domain keys. Carry
/// that fact through projections and concrete equijoins without assuming that
/// symbolic equality implies equality of expression handles.
pub fn uniqueOn(p: *Properties, id: Plan.OpId, selected: []const bool, budget: *usize) Allocator.Error!bool {
    if (budget.* == 0) return false;
    budget.* -= 1;
    const op = p.plan.graph.get(id);
    if (p.operators[id].key) |key| {
        var covered = true;
        for (key) |col| covered = covered and selected[col];
        if (covered) return true;
    }
    switch (op.data) {
        .decisions => |d| {
            for (selected[d.key_count..]) |value| if (value) return true;
        },
        .scan => |scan| if (scan.source == .relation) {
            const rel = p.plan.relations[scan.source.relation];
            if (rel.kind != .variable) return false;
            for (scan.arguments, 0..) |arg, col| {
                if (col < rel.key_count or arg != .column or !selected[arg.column]) continue;
                // The first argument binding supplies the physical output.
                var first = true;
                for (scan.arguments[0..col]) |previous| if (previous == .column and previous.column == arg.column) {
                    first = false;
                };
                if (first) return true;
            }
        },
        .project => |project| {
            const mapped = try p.a.alloc(bool, p.plan.graph.get(project.input).columns.len);
            @memset(mapped, false);
            for (selected, project.indices) |yes, col| if (yes) {
                mapped[col] = true;
            };
            return p.uniqueOn(project.input, mapped, budget);
        },
        .extend => |e| return p.uniqueOn(e.input, selected[0..p.plan.graph.get(e.input).columns.len], budget),
        .filter, .guard => |f| return p.uniqueOn(f.input, selected, budget),
        .select => |s| return p.uniqueOn(s.input, selected, budget),
        .join => |j| {
            const left_op = p.plan.graph.get(j.left);
            const right_op = p.plan.graph.get(j.right);
            const left = try p.a.dupe(bool, selected[0..left_op.columns.len]);
            const right = try p.a.alloc(bool, right_op.columns.len);
            @memset(right, false);
            for (j.right_columns, selected[left.len..]) |col, yes| right[col] = yes;
            var left_unique = false;
            var right_unique = false;
            for (0..3) |_| {
                for (j.keys) |key| {
                    if (left_op.columns[key.left].symbolic or right_op.columns[key.right].symbolic) continue;
                    const known = left[key.left] or right[key.right];
                    left[key.left] = known;
                    right[key.right] = known;
                }
                if (!left_unique) left_unique = try p.uniqueOn(j.left, left, budget);
                if (!right_unique) right_unique = try p.uniqueOn(j.right, right, budget);
                if (left_unique and right_unique) return true;
                if (left_unique) @memset(left, true);
                if (right_unique) @memset(right, true);
            }
        },
        else => {},
    }
    return false;
}
pub fn infer(p: *Properties, id: Plan.OpId) Allocator.Error!Facts {
    const op = p.plan.graph.get(id);
    var result: Facts = switch (op.data) {
        .scan => |scan| blk: {
            switch (scan.source) {
                .unit, .empty => break :blk .{ .key = &.{}, .unconditional = true, .distinct = true },
                .range => break :blk .{ .key = try p.allColumns(op.columns.len), .unconditional = true, .distinct = true },
                // Literal rows and external rows may repeat.
                .literals => |l| break :blk .{ .key = try p.allColumns(if (l.row_count <= 1) 0 else op.columns.len), .unconditional = true, .distinct = l.row_count <= 1 },
                .external => break :blk .{ .unconditional = true },
                .relation => |rel| {
                    const source = p.relations[rel];
                    var key: std.ArrayList(u32) = .empty;
                    var valid = source.key != null;
                    if (source.key) |columns| for (columns) |col| switch (scan.arguments[col]) {
                        .constant => if (p.plan.relations[rel].symbolic[col]) {
                            valid = false;
                        },
                        .column => |out| if (std.mem.indexOfScalar(u32, key.items, out) == null) {
                            try key.append(p.a, out);
                        },
                    };
                    var unconditional = source.unconditional;
                    for (scan.arguments, p.plan.relations[rel].symbolic, 0..) |arg, symbolic, i| {
                        if (symbolic and arg == .constant) unconditional = false;
                        if (arg == .column) for (scan.arguments[0..i], p.plan.relations[rel].symbolic[0..i]) |previous, previous_symbolic| {
                            if (previous == .column and previous.column == arg.column and (symbolic or previous_symbolic)) {
                                unconditional = false;
                                // The output keeps the first binding's handle.
                                // A later concrete key can vary behind that same
                                // handle, guarded by symbolic equality.
                                valid = false;
                            }
                        };
                    }
                    // A stored relation is a set, and each of its columns is
                    // an output column or a constant: rows stay distinct.
                    break :blk .{ .key = if (valid) key.items else null, .unconditional = unconditional, .distinct = true };
                },
            }
        },
        .extend => |e| p.operators[e.input],
        .filter => |f| p.operators[f.input],
        .select => |s| p.operators[s.input],
        .guard => |f| .{ .key = p.operators[f.input].key, .distinct = p.operators[f.input].distinct },
        .project => |q| blk: {
            const input = p.operators[q.input];
            var key = try p.allColumns(op.columns.len);
            const kept = preserves(input.key, q.indices);
            if (kept) {
                const mapped = try p.a.alloc(u32, input.key.?.len);
                for (input.key.?, mapped) |col, *dest| dest.* = @intCast(std.mem.indexOfScalar(u32, q.indices, col).?);
                key = mapped;
            }
            // Evaluation removes the repeats of a distinct projection whose
            // output is data (`operators.Graph.openProject`).
            const input_columns = p.plan.graph.get(q.input).columns;
            const deduplicated = q.distinct and !op.guarded and for (q.indices, op.columns) |index, column| {
                if (column.symbolic and !input_columns[index].symbolic) break false;
            } else true;
            break :blk .{ .key = key, .unconditional = input.unconditional, .distinct = (input.distinct and kept) or deduplicated };
        },
        .decisions => |d| .{ .key = try p.allColumns(d.key_count), .unconditional = true, .distinct = true },
        .reduce => |r| .{ .key = try p.allColumns(r.groups.len), .unconditional = true, .distinct = true },
        .union_set => |u| blk: {
            const disjoint = try p.disjointKey(op, u);
            break :blk .{
                .key = disjoint orelse try p.allColumns(op.columns.len),
                .unconditional = p.operators[u.left].unconditional and p.operators[u.right].unconditional,
                .distinct = disjoint != null and p.operators[u.left].distinct and p.operators[u.right].distinct,
            };
        },
        inline .join, .anti_join => |j, tag| blk: {
            const left = p.operators[j.left];
            const right = p.operators[j.right];
            const left_cols = p.plan.graph.get(j.left).columns;
            const right_cols = p.plan.graph.get(j.right).columns;
            var left_matches: std.ArrayList(u32) = .empty;
            var right_matches: std.ArrayList(u32) = .empty;
            var unconditional = left.unconditional and right.unconditional;
            // A row of a join is a pair of input rows, which its columns
            // determine; an anti join keeps left rows.
            const distinct = left.distinct and (tag == .anti_join or right.distinct);
            for (j.keys) |key| {
                if (left_cols[key.left].symbolic or right_cols[key.right].symbolic) {
                    unconditional = false;
                    continue;
                }
                try left_matches.append(p.a, key.left);
                try right_matches.append(p.a, key.right);
            }
            if (tag == .anti_join) break :blk .{ .key = left.key, .unconditional = unconditional, .distinct = distinct };
            if (left.key != null and preserves(right.key, right_matches.items)) break :blk .{ .key = left.key, .unconditional = unconditional, .distinct = distinct };
            var mapped_right: std.ArrayList(u32) = .empty;
            var mapped = right.key != null;
            if (right.key) |columns| for (columns) |col| {
                if (std.mem.indexOfScalar(u32, j.right_columns, col)) |index| {
                    try mapped_right.append(p.a, @intCast(left_cols.len + index));
                } else {
                    const index = std.mem.indexOfScalar(u32, right_matches.items, col) orelse {
                        mapped = false;
                        break;
                    };
                    try mapped_right.append(p.a, left_matches.items[index]);
                }
            };
            if (mapped and preserves(left.key, left_matches.items)) break :blk .{ .key = mapped_right.items, .unconditional = unconditional, .distinct = distinct };
            if (mapped and left.key != null) {
                var combined: std.ArrayList(u32) = .empty;
                try combined.appendSlice(p.a, left.key.?);
                for (mapped_right.items) |col| if (std.mem.indexOfScalar(u32, combined.items, col) == null) {
                    try combined.append(p.a, col);
                };
                break :blk .{ .key = combined.items, .unconditional = unconditional, .distinct = distinct };
            }
            break :blk .{ .unconditional = unconditional, .distinct = distinct };
        },
    };
    result.bounds = try p.inferBounds(op);
    p.operators[id] = result;
    return result;
}
pub fn commit(p: *Properties, rel: Plan.RelationId, rules: []const Plan.RuleId) Allocator.Error!Facts {
    var result: Facts = .{ .key = try p.allColumns(p.plan.relations[rel].columns.len), .unconditional = true };
    var count: usize = 0;
    var only: Facts = .{};
    for (rules) |id| {
        const rule = p.plan.rules[id];
        if (rule.target != rel) continue;
        only = p.operators[rule.root];
        result.unconditional = result.unconditional and only.unconditional;
        count += 1;
    }
    if (count == 1) {
        if (only.key != null) result.key = only.key;
        result.bounds = only.bounds;
    }
    p.relations[rel] = result;
    try p.declaredKey(rel);
    return p.relations[rel];
}

/// A key the program declares for `rel` (`key` columns, or the prefix it
/// is read by), where it is shorter than the inferred one. Evaluation
/// checks it once the relation's stage is complete (`evaluator.checkKeys`)
/// and fails the run on two rows with the same key, so whatever reads the
/// relation may rely on it; collecting every duplicate before failing
/// evaluates later stages too, but their rows are never used. Rows of a
/// guarded relation hold under conditions on decisions and are not checked.
fn declaredKey(p: *Properties, rel: Plan.RelationId) Allocator.Error!void {
    const relation = p.plan.relations[rel];
    if (relation.guarded) return;
    const declared: []const u32 = if (relation.read_prefix) |width|
        try p.allColumns(width)
    else if (relation.key_columns.len != 0)
        relation.key_columns
    else
        return;
    const facts = &p.relations[rel];
    if (facts.key == null or declared.len < facts.key.?.len) facts.key = declared;
}

