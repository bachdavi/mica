//! Backend-independent rows. All slices borrow grounding storage until
//! `prepare` copies them into the solver model's arena. Rows of a guarded
//! alternative contain only the stated terms and one finite bound.
const std = @import("std");
const Model = @import("Model.zig");
const assert = std.debug.assert;
const Constraints = @This();

matrix: Model.Matrix,
alternatives: []const Alternative,

pub const Alternative = struct {
    root: u32,
    indicator: u32,
    active: bool,
    literal: bool,
    start: u32,
    end: u32,
    /// Maximum violation per comparison, possibly infinite. No solver
    /// coefficient has been chosen yet.
    violations: []const f64 = &.{},
};

pub const Policy = union(enum) {
    linear,
    native_from: f64,

    fn native(policy: Policy, violation: f64) bool {
        return switch (policy) {
            .linear => false,
            .native_from => |threshold| violation >= threshold,
        };
    }
};

pub const Prepared = struct {
    matrix: Model.Matrix,
    alternatives: []const Model.Alternative,
    largest_big_m: @FieldType(Model, "largest_big_m") = .{},
};

test "native and linear guards admit the same assignments in either polarity" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const inf = std.math.inf(f64);
    // z = 1 implies x >= 2; z = 0 implies x <= 1. The unconditional
    // middle row limits x to [0, 4]. Alternatives are not in row order.
    var lower = [_]f64{ 2, 0, -inf };
    var upper = [_]f64{ inf, 4, 1 };
    var starts = [_]u32{ 0, 1, 2, 3 };
    var columns = [_]u32{ 1, 1, 1 };
    var values = [_]f64{ 1, 1, 1 };
    var roots = [_]u32{ 0, 0, 0 };
    const input: Constraints = .{
        .matrix = .{ .lower = &lower, .upper = &upper, .starts = &starts, .columns = &columns, .values = &values, .roots = &roots, .objectives = &.{}, .objective_columns = &.{}, .objective_values = &.{} },
        .alternatives = &.{
            .{ .root = 0, .indicator = 0, .active = false, .literal = false, .start = 2, .end = 3, .violations = &.{3} },
            .{ .root = 0, .indicator = 0, .active = true, .literal = false, .start = 0, .end = 1, .violations = &.{2} },
        },
    };
    for ([_]Policy{ .linear, .{ .native_from = 3 }, .{ .native_from = 0 } }) |policy| {
        var failed: ?u32 = null;
        const result = try input.prepare(arena.allocator(), policy, &failed);
        const m = result.matrix;
        try m.validate(2, 1);
        for (0..2) |z| for (0..6) |x| {
            const assignment = [_]f64{ @floatFromInt(z), @floatFromInt(x) };
            var holds = true;
            rows: for (0..3) |row| {
                for (result.alternatives) |alt| {
                    if (alt.start == row and alt.native(row) and alt.active != (z == 1)) continue :rows;
                }
                const activity = m.activity(row, &assignment);
                if (activity < m.lower[row] or activity > m.upper[row]) holds = false;
            }
            try std.testing.expectEqual(x <= 4 and (x >= 2) == (z == 1), holds);
        };
    }
}

/// Plan all insertions first. Alternatives are in diagnostic order, which
/// need not match the order of their ranges in the matrix. `starts` holds
/// one extra slot per linearized row, then its final CSR offsets.
pub fn prepare(input: Constraints, arena: std.mem.Allocator, policy: Policy, failed_root: *?u32) !Prepared {
    const src = input.matrix;
    const starts = try arena.dupe(u32, src.starts);
    const lower = try arena.dupe(f64, src.lower);
    const upper = try arena.dupe(f64, src.upper);
    const alternatives = try arena.alloc(Model.Alternative, input.alternatives.len);
    var largest: @FieldType(Model, "largest_big_m") = .{};
    var extra: u32 = 0;
    for (input.alternatives, alternatives) |alt, *dest| {
        const comparisons = try arena.alloc(Model.Alternative.Comparison, alt.violations.len);
        dest.* = .{ .root = alt.root, .indicator = alt.indicator, .active = alt.active, .literal = alt.literal, .start = alt.start, .end = alt.end, .comparisons = comparisons };
        for (alt.start..alt.end, alt.violations, comparisons) |row, violation, *cmp| {
            const high = std.math.isFinite(upper[row]);
            const bound = if (high) upper[row] else lower[row];
            const native = policy.native(violation);
            cmp.* = .{ .upper = high, .bound = bound, .encoding = if (native) .native else .big_m };
            if (native) continue;
            // For an active-low switch substitute 1-z for z, cancelling
            // the shift in the bound but reversing the sign of M.
            const shift = if (alt.active) violation else 0;
            const shifted = if (high) bound + shift else bound - shift;
            if (!std.math.isFinite(violation) or !std.math.isFinite(shifted)) {
                failed_root.* = alt.root;
                return error.UnboundedDisjunct;
            }
            if (high) upper[row] = shifted else lower[row] = shifted;
            if (violation > largest.value) largest = .{ .value = violation, .root = alt.root };
            if (extra == std.math.maxInt(u32) - src.values.len) return error.TooManyAffineValues;
            extra += 1;
            starts[row + 1] += 1;
        }
    }
    const count = src.values.len + extra;
    const columns = try arena.alloc(u32, count);
    const values = try arena.alloc(f64, count);
    if (extra == 0) {
        @memcpy(columns, src.columns);
        @memcpy(values, src.values);
    } else {
        // Copy runs of unmodified rows in bulk. Leave one slot at the
        // end of each switched row for its indicator.
        var offset: u32 = 0;
        var first: u32 = 0;
        for (starts[1..], src.starts[1..]) |*end, old| {
            if (end.* != old) {
                @memcpy(columns[first + offset .. old + offset], src.columns[first..old]);
                @memcpy(values[first + offset .. old + offset], src.values[first..old]);
                offset += 1;
                first = old;
            }
            end.* = old + offset;
        }
        assert(offset == extra);
        @memcpy(columns[first + offset ..], src.columns[first..]);
        @memcpy(values[first + offset ..], src.values[first..]);
        for (input.alternatives, alternatives) |alt, prepared| {
            for (alt.start..alt.end, alt.violations, prepared.comparisons) |row, violation, cmp| {
                if (cmp.encoding == .native) continue;
                var at = starts[row + 1] - 1;
                while (at > starts[row] and columns[at - 1] > alt.indicator) : (at -= 1) {
                    columns[at] = columns[at - 1];
                    values[at] = values[at - 1];
                }
                assert(at == starts[row] or columns[at - 1] != alt.indicator);
                columns[at] = alt.indicator;
                values[at] = if (cmp.upper == alt.active) violation else -violation;
            }
        }
    }
    return .{
        .alternatives = alternatives,
        .largest_big_m = largest,
        .matrix = .{
            .lower = lower,
            .upper = upper,
            .starts = starts,
            .columns = columns,
            .values = values,
            .roots = try arena.dupe(u32, src.roots),
            .objectives = try arena.dupe(Model.Matrix.Objective, src.objectives),
            .objective_columns = try arena.dupe(u32, src.objective_columns),
            .objective_values = try arena.dupe(f64, src.objective_values),
        },
    };
}
