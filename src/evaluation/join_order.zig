//! Cost-based order of a join region (`operators.Graph.openRegion`): the
//! leaves of a tree of natural inner joins, concrete filters and projections,
//! joined left-deep. Ordering happens when a rule is opened, at stage
//! execution, so the sizes of stored relations (earlier stages, or the
//! current round's delta) are exact; distinct counts are estimated from a
//! sample of the stored rows (`sampleDistinct`).
//!
//! Cost of an order: the estimated rows of every intermediate result plus
//! the rows of every leaf built into a hash table (all but the first, which
//! streams). Intermediate estimates are independent of the order (System R):
//! the product of the leaves' rows, times the selectivity of every predicate
//! whose variables are joined, divided, for each class of variables equated
//! by keys or `x = y`, by the distinct counts of all but the smallest member.
//! Up to `exhaustive` leaves, dynamic programming over subsets finds the
//! cheapest left-deep order; beyond, a greedy order adds the cheapest leaf.
//!
//! All memory is scratch: the caller passes an arena and owns the result in it.
const std = @import("std");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Plan = @import("../planning/Plan.zig");
const Relation = @import("../storage/Relation.zig");
const kernels = @import("kernels.zig");
const snaptest = @import("../testing/snaptest.zig");

/// Leaves ordered by dynamic programming; more are ordered greedily.
pub const exhaustive = 10;

pub const Leaf = struct {
    /// Estimated rows, after the leaf's own predicates.
    rows: f64,
    /// Variables of its columns, distinct.
    variables: []const Plan.VariableId,
    /// Estimated distinct values per variable, at most `rows`.
    distinct: []const f64,
};

pub const Predicate = struct {
    /// The variables it reads (one or two; none for constants only).
    variables: []const Plan.VariableId,
    selectivity: f64,
    /// `x = y` of two variables, usable as a join key: it equates their
    /// classes rather than filtering with `selectivity`.
    equates: bool = false,
};

/// Leaf indices in join order; a permutation of `0..leaves.len`.
pub fn order(scratch: Allocator, leaves: []const Leaf, predicates: []const Predicate) Allocator.Error![]u32 {
    assert(leaves.len >= 1);
    var model = try Model.init(scratch, leaves, predicates);
    const result = try scratch.alloc(u32, leaves.len);
    if (leaves.len <= exhaustive) try model.dynamic(scratch, result) else try model.greedy(scratch, result);
    if (std.debug.runtime_safety) {
        var seen: [64]bool = @splat(false);
        for (result) |leaf| if (leaf < seen.len) {
            assert(!seen[leaf]);
            seen[leaf] = true;
        };
    }
    return result;
}

const Model = struct {
    leaves: []const Leaf,
    predicates: []const Predicate,
    /// Distinct variables of all leaves.
    variables: []const Plan.VariableId,
    /// Equivalence class (a variable index) of each variable.
    class: []u32,
    /// Per leaf: a bit per variable index it binds, for predicates.
    leaf_bits: []std.DynamicBitSetUnmanaged,

    fn init(scratch: Allocator, leaves: []const Leaf, predicates: []const Predicate) Allocator.Error!Model {
        var variables: std.ArrayList(Plan.VariableId) = .empty;
        for (leaves) |leaf| for (leaf.variables) |variable| {
            if (std.mem.indexOfScalar(Plan.VariableId, variables.items, variable) == null) try variables.append(scratch, variable);
        };
        const class = try scratch.alloc(u32, variables.items.len);
        for (class, 0..) |*c, i| c.* = @intCast(i);
        var model: Model = .{ .leaves = leaves, .predicates = predicates, .variables = variables.items, .class = class, .leaf_bits = try scratch.alloc(std.DynamicBitSetUnmanaged, leaves.len) };
        for (predicates) |predicate| {
            if (!predicate.equates) continue;
            assert(predicate.variables.len == 2);
            const a = model.index(predicate.variables[0]) orelse continue;
            const b = model.index(predicate.variables[1]) orelse continue;
            model.merge(a, b);
        }
        for (model.leaf_bits, leaves) |*bits, leaf| {
            bits.* = try .initEmpty(scratch, variables.items.len);
            for (leaf.variables) |variable| bits.set(model.index(variable).?);
        }
        return model;
    }

    fn index(model: *const Model, variable: Plan.VariableId) ?u32 {
        const i = std.mem.indexOfScalar(Plan.VariableId, model.variables, variable) orelse return null;
        return @intCast(i);
    }

    fn find(model: *const Model, i: u32) u32 {
        var current = i;
        while (model.class[current] != current) current = model.class[current];
        return current;
    }

    fn merge(model: *Model, a: u32, b: u32) void {
        const ra = model.find(a);
        const rb = model.find(b);
        if (ra != rb) model.class[@max(ra, rb)] = @min(ra, rb);
    }

    /// Natural log of the estimated rows of joining the leaves in `set`
    /// (a bit per leaf).
    fn estimate(model: *const Model, set: u64) f64 {
        var log_rows: f64 = 0;
        for (model.leaves, 0..) |leaf, i| if (set & bit(i) != 0) {
            log_rows += @log(@max(leaf.rows, 1));
        };
        // Per class: every member leaf's distinct count (the largest of the
        // leaf's variables in the class); divide by all but the smallest.
        for (model.variables, 0..) |_, v| {
            if (model.find(@intCast(v)) != v) continue;
            var count: usize = 0;
            var sum: f64 = 0;
            var smallest: f64 = std.math.inf(f64);
            for (model.leaves, 0..) |leaf, i| {
                if (set & bit(i) == 0) continue;
                var largest: ?f64 = null;
                var members: usize = 0;
                for (leaf.variables, leaf.distinct) |variable, distinct| {
                    if (model.find(model.index(variable).?) != v) continue;
                    members += 1;
                    largest = @max(largest orelse 0, distinct);
                }
                const d = @log(@max(largest orelse continue, 1));
                // Equated columns of one leaf: an equality within the leaf.
                if (members > 1) log_rows -= d;
                count += 1;
                sum += d;
                smallest = @min(smallest, d);
            }
            if (count >= 2) log_rows -= sum - smallest;
        }
        for (model.predicates) |predicate| {
            if (predicate.equates) continue;
            if (!model.covers(set, predicate.variables)) continue;
            log_rows += @log(@max(predicate.selectivity, 1e-9));
        }
        return @max(log_rows, 0);
    }

    fn covers(model: *const Model, set: u64, variables: []const Plan.VariableId) bool {
        for (variables) |variable| {
            const v = model.index(variable) orelse return false;
            const bound = for (model.leaf_bits, 0..) |bits, i| {
                if (set & bit(i) != 0 and bits.isSet(v)) break true;
            } else false;
            if (!bound) return false;
        }
        return true;
    }

    /// Sets of leaves are bits, so leaves past the 64th are never in one:
    /// `greedy` appends them in their given order.
    fn bit(i: usize) u64 {
        if (i >= 64) return 0;
        return @as(u64, 1) << @intCast(i);
    }

    /// Cost of adding leaf `j` to a prefix that becomes `set`: the rows of
    /// the result and of `j`'s hash table.
    fn step(model: *const Model, set: u64, j: usize) f64 {
        return @exp(model.estimate(set)) + @max(model.leaves[j].rows, 1);
    }

    /// Neighbours sharing a natural key or an explicit equality. Multiple
    /// correlated predicates can make the estimated prefix shrink to one
    /// row. In that case a product can look cheaper than building a large
    /// keyed table even though the prefix actually has millions of rows.
    fn neighbours(model: *const Model, i: usize) u64 {
        var mask: u64 = 0;
        for (model.leaves, 0..) |leaf, j| {
            if (i == j) continue;
            for (leaf.variables) |v| if (model.leaf_bits[i].isSet(model.index(v).?)) {
                mask |= bit(j);
                break;
            };
            for (model.predicates) |p| {
                if (!p.equates) continue;
                const x = model.index(p.variables[0]) orelse continue;
                const y = model.index(p.variables[1]) orelse continue;
                const l = model.leaf_bits[i];
                const r = model.leaf_bits[j];
                if ((l.isSet(x) and r.isSet(y)) or (l.isSet(y) and r.isSet(x))) mask |= bit(j);
            }
        }
        return mask;
    }

    /// `bit(i)` as an index of `dynamic`'s tables, which hold every subset
    /// of at most `exhaustive` leaves.
    fn subsetBit(i: usize) usize {
        assert(i < exhaustive);
        return @as(usize, 1) << @intCast(i);
    }

    fn dynamic(model: *const Model, scratch: Allocator, result: []u32) Allocator.Error!void {
        const n = model.leaves.len;
        assert(n <= exhaustive);
        const subsets = @as(usize, 1) << @intCast(n);
        const cost = try scratch.alloc(f64, subsets);
        const last = try scratch.alloc(u8, subsets);
        const products = try scratch.alloc(u8, subsets);
        @memset(products, std.math.maxInt(u8));
        const edges = try scratch.alloc(u64, n);
        for (edges, 0..) |*edge, i| edge.* = model.neighbours(i);
        @memset(cost, std.math.inf(f64));
        for (0..n) |i| {
            cost[subsetBit(i)] = 0;
            products[subsetBit(i)] = 0;
            last[subsetBit(i)] = @intCast(i);
        }
        for (1..subsets) |set| {
            if (@popCount(set) < 2) continue;
            var added: f64 = 0;
            var first = true;
            for (0..n) |j| {
                if (set & subsetBit(j) == 0) continue;
                const rest = set & ~subsetBit(j);
                if (first) {
                    added = @exp(model.estimate(set));
                    first = false;
                }
                // A connected component can always be built without a
                // product. Minimize products first, then estimated work.
                const count = products[rest] + @as(u8, @intFromBool(edges[j] & rest == 0));
                const candidate = cost[rest] + added + @max(model.leaves[j].rows, 1);
                if (count < products[set] or (count == products[set] and candidate < cost[set])) {
                    products[set] = count;
                    cost[set] = candidate;
                    last[set] = @intCast(j);
                }
            }
        }
        var set: usize = subsets - 1;
        var position = n;
        while (position > 0) {
            position -= 1;
            const j = last[set];
            result[position] = j;
            set &= ~subsetBit(j);
        }
    }

    fn greedy(model: *const Model, scratch: Allocator, result: []u32) Allocator.Error!void {
        const n = model.leaves.len;
        const used = try scratch.alloc(bool, n);
        @memset(used, false);
        // Sets are tracked as bits, so only the first 64 leaves are ordered;
        // the rest follow in their given order.
        const ordered = @min(n, 64);
        var edges: [64]u64 = undefined;
        for (edges[0..ordered], 0..) |*edge, i| edge.* = model.neighbours(i);
        var best_pair: [2]usize = .{ 0, if (n > 1) 1 else 0 };
        var best_cost = std.math.inf(f64);
        for (0..ordered) |i| for (0..ordered) |j| {
            if (i == j) continue;
            if (edges[i] != 0 and edges[i] & bit(j) == 0) continue;
            const c = model.step(bit(i) | bit(j), j);
            if (c < best_cost) {
                best_cost = c;
                best_pair = .{ i, j };
            }
        };
        var set: u64 = 0;
        var count: usize = 0;
        for (best_pair[0..@min(n, 2)]) |leaf| {
            result[count] = @intCast(leaf);
            used[leaf] = true;
            set |= bit(leaf);
            count += 1;
        }
        while (count < ordered) {
            var frontier: u64 = 0;
            for (edges[0..ordered], 0..) |edge, i| if (set & bit(i) != 0) {
                frontier |= edge & ~set;
            };
            var pick: usize = 0;
            var pick_cost = std.math.inf(f64);
            for (0..ordered) |j| {
                if (used[j]) continue;
                if (frontier != 0 and frontier & bit(j) == 0) continue;
                const c = model.step(set | bit(j), j);
                if (c < pick_cost) {
                    pick_cost = c;
                    pick = j;
                }
            }
            result[count] = @intCast(pick);
            used[pick] = true;
            set |= bit(pick);
            count += 1;
        }
        for (ordered..n) |j| {
            result[count] = @intCast(j);
            count += 1;
        }
    }
};

/// Estimated distinct values of `column` of `relation`, from up to `sample`
/// rows, one per stride: for the leading column of sorted rows, from how many
/// equal their successor; else from the values' frequencies (all distinct:
/// unique; otherwise GEE, values seen once scale by √(rows/sample)). Exact
/// when the relation has at most `sample` rows.
pub fn sampleDistinct(scratch: Allocator, relation: *const Relation, column: usize) Allocator.Error!f64 {
    const sample = 256;
    const rows = relation.row_count;
    if (rows == 0) return 0;
    const count = @min(rows, sample);
    const picked = try scratch.alloc(usize, count);
    // One row per stride, jittered so that periodic data cannot alias.
    var random = std.Random.DefaultPrng.init(0x5eed);
    for (picked, 0..) |*row, i| {
        const start = i * rows / count;
        const end = (i + 1) * rows / count;
        row.* = start + random.random().uintLessThan(usize, end - start);
    }
    const slice = relation.column(column);
    // Sorted rows group a leading column's values: the fraction of sampled
    // rows equal to their successor is the fraction that repeat a value.
    if (relation.sorted_unique and column == 0 and rows > count) {
        var same: usize = 0;
        for (picked) |row| {
            if (row + 1 < rows and kernels.compareCells(slice, row, slice, row + 1) == .eq) same += 1;
        }
        const repeated = @as(f64, @floatFromInt(same)) / @as(f64, @floatFromInt(count));
        return @max(1, @as(f64, @floatFromInt(rows)) * (1 - repeated));
    }
    std.mem.sort(usize, picked, slice, struct {
        fn less(values: Relation.ColumnSlice, a: usize, b: usize) bool {
            return kernels.compareCells(values, a, values, b) == .lt;
        }
    }.less);
    var once: f64 = 0;
    var more: f64 = 0;
    var start: usize = 0;
    while (start < count) {
        var end = start + 1;
        while (end < count and kernels.compareCells(slice, picked[start], slice, picked[end]) == .eq) end += 1;
        if (end - start == 1) once += 1 else more += 1;
        start = end;
    }
    if (count == rows) return once + more;
    // No value repeats in the sample: take the column as unique.
    if (more == 0) return @floatFromInt(rows);
    const scale = @sqrt(@as(f64, @floatFromInt(rows)) / @as(f64, @floatFromInt(count)));
    return @min(@as(f64, @floatFromInt(rows)), once * scale + more);
}

fn render(gpa: Allocator, leaves: []const Leaf, predicates: []const Predicate) ![]u8 {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const result = try order(arena.allocator(), leaves, predicates);
    var out: std.Io.Writer.Allocating = .init(gpa);
    errdefer out.deinit();
    for (result) |leaf| try out.writer.print("{d} ", .{leaf});
    return out.toOwnedSlice();
}

test "join order: correlated keys never split a connected component" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const columns = [_]Plan.VariableId{ 1, 2, 3, 4, 5 };
    const counts = [_]f64{ 400000, 400000, 400000, 400000, 1921 };
    var leaves: [exhaustive + 2]Leaf = undefined;
    for (&leaves) |*leaf| leaf.* = .{ .rows = 400000, .variables = columns[0..4], .distinct = counts[0..4] };
    leaves[0] = .{ .rows = 1921, .variables = columns[4..], .distinct = counts[4..] };
    leaves[1] = .{ .rows = 410000, .variables = &columns, .distinct = &counts };
    for ([_]usize{ 4, leaves.len }) |n| {
        const ordered = try order(arena.allocator(), leaves[0..n], &.{});
        const isolated = std.mem.indexOfScalar(u32, ordered, 0).?;
        const bridge = std.mem.indexOfScalar(u32, ordered, 1).?;
        try std.testing.expect(bridge < isolated or (isolated == 0 and bridge == 1));
    }
}

test "join order: selective dimension first, products last, equated variables connect" {
    const gpa = std.testing.allocator;
    // fact(a, b) large, da(a) unique and small, db(b) unique and medium.
    const star = [_]Leaf{
        .{ .rows = 1_000_000, .variables = &.{ 1, 2 }, .distinct = &.{ 100, 1000 } },
        .{ .rows = 1000, .variables = &.{2}, .distinct = &.{1000} },
        .{ .rows = 2, .variables = &.{1}, .distinct = &.{2} },
    };
    const first = try render(gpa, &star, &.{});
    defer gpa.free(first);
    // p(x) and q(y) and x = y, with r(z) unrelated and tiny.
    const equated = [_]Leaf{
        .{ .rows = 10_000, .variables = &.{1}, .distinct = &.{10_000} },
        .{ .rows = 10_000, .variables = &.{2}, .distinct = &.{10_000} },
        .{ .rows = 3, .variables = &.{3}, .distinct = &.{3} },
    };
    const second = try render(gpa, &equated, &.{.{ .variables = &.{ 1, 2 }, .selectivity = 1, .equates = true }});
    defer gpa.free(second);
    // A chain a-b-c-d-e written from the large end, with a selective filter on e.
    const chain = [_]Leaf{
        .{ .rows = 100_000, .variables = &.{ 4, 5 }, .distinct = &.{ 1000, 100_000 } },
        .{ .rows = 10_000, .variables = &.{ 3, 4 }, .distinct = &.{ 10_000, 1000 } },
        .{ .rows = 10_000, .variables = &.{ 2, 3 }, .distinct = &.{ 10_000, 10_000 } },
        .{ .rows = 10, .variables = &.{ 1, 2 }, .distinct = &.{ 10, 10 } },
    };
    const third = try render(gpa, &chain, &.{});
    defer gpa.free(third);
    const text = try std.fmt.allocPrint(gpa, "star: {s}\nequated: {s}\nchain: {s}\n", .{ first, second, third });
    defer gpa.free(text);
    try snaptest.snap(@src(),
        \\star: 0 2 1 
        \\equated: 1 0 2 
        \\chain: 2 3 1 0 
        \\
    ).diff(text);
}

test "join order: leaves past the 64th follow in their given order" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    var leaves: [70]Leaf = undefined;
    for (&leaves) |*leaf| leaf.* = .{ .rows = 10, .variables = &.{}, .distinct = &.{} };
    const result = try order(arena.allocator(), &leaves, &.{});
    for (result[64..], 64..) |leaf, i| try std.testing.expectEqual(@as(u32, @intCast(i)), leaf);
}

test "join order: distinct counts are sampled from stored rows" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{ .i64, .i64 });
    defer relation.deinit(gpa);
    for (0..10_000) |i| try relation.appendRow(gpa, &.{ .{ .i64 = @intCast(i) }, .{ .i64 = @intCast(i % 7) } });
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const unique = try sampleDistinct(arena.allocator(), &relation, 0);
    const few = try sampleDistinct(arena.allocator(), &relation, 1);
    try std.testing.expect(unique > 1000);
    try std.testing.expectEqual(@as(f64, 7), few);
    // A sorted leading column with every value on 20 rows.
    var grouped = try Relation.init(gpa, &.{ .i64, .i64 });
    defer grouped.deinit(gpa);
    for (0..100_000) |i| try grouped.appendRow(gpa, &.{ .{ .i64 = @intCast(i / 20) }, .{ .i64 = @intCast(i) } });
    try grouped.sortAndDeduplicate(gpa);
    const groups = try sampleDistinct(arena.allocator(), &grouped, 0);
    try std.testing.expect(groups > 2_000 and groups < 10_000);
}
