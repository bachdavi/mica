//! Statistics of data contributions: `argmin`, `argmax`, `median`,
//! `quantile`, `stddev` and `stringAgg` (`Air.Aggregate.Kind.dataOnly`).
//! A monoid for `Reduce.Reducer` like those of `aggregates.zig`.
//!
//! - `argmin { result, criterion ... }`: the result term of the contribution
//!   with the least criterion; among ties, the least result.
//! - `median` and `quantile { value, p ... }`: linear interpolation between
//!   the closest ranks (`p * (n - 1)`, 0-based), computed in f64.
//! - `stddev`: the sample standard deviation (divisor `n - 1`), in f64,
//!   summing the values in ascending order; a group of one contribution
//!   has none.
//! - `stringAgg { value, separator ... }`: the values in ascending byte
//!   order, joined by the separator. Contributions are assignments, so a
//!   value occurs once per assignment that has it.
//!
//! Memory: contributions are collected per group in lists the caller
//! clears; copied strings and string results live in `arena`, which the
//! caller keeps as long as the graph (a result row may be read until then).
const std = @import("std");
const assert = std.debug.assert;
const Relation = @import("../storage/Relation.zig");
const Air = @import("../language/Air.zig");
const aggregates = @import("aggregates.zig");
const kernels = @import("kernels.zig");
const types = @import("../types.zig");
const Allocator = std.mem.Allocator;
const Value = types.Value;

/// What every statistic keeps per group, and the caller clears.
pub const Shared = struct {
    /// The quantile (f64) or separator (string), `Air.Aggregate.parameter`.
    parameter: ?Value,
    arena: Allocator,
    /// Numeric contributions of median, quantile and stddev; empty at a
    /// group's start.
    numbers: *std.ArrayList(f64),
    /// String contributions of stringAgg, copied into `arena`; empty at a
    /// group's start.
    texts: *std.ArrayList([]const u8),
};

/// `median`, `quantile` or `stddev` of contributions of type `T`: each
/// collected as f64 by a loop compiled for the kind and type.
pub fn Numbers(comptime kind: Air.Aggregate.Kind, comptime T: type) type {
    comptime assert(kind == .median or kind == .quantile or kind == .stddev);
    return struct {
        pub const State = Shared;
        pub const Input = []const T;
        pub const Output = f64;

        pub fn bind(batch: Relation.Batch) Input {
            return @field(batch.columns[batch.columns.len - 1], @typeName(T));
        }

        pub inline fn add(state: *State, input: Input, row: usize, _: Allocator) aggregates.Error!void {
            try state.numbers.append(state.arena, number(input[row]));
        }

        pub fn addRange(state: *State, input: Input, start: usize, end: usize, _: Allocator) aggregates.Error!void {
            try state.numbers.ensureUnusedCapacity(state.arena, end - start);
            for (input[start..end]) |value| state.numbers.appendAssumeCapacity(number(value));
        }

        inline fn number(value: T) f64 {
            return if (@typeInfo(T) == .float) value else @floatFromInt(value);
        }

        pub fn finish(state: *State, _: Allocator) aggregates.Error!aggregates.Result {
            const numbers = state.numbers.items;
            if (numbers.len == 0) return .empty;
            if (kind == .stddev) {
                if (numbers.len == 1) return .undefined;
                // Summed in ascending order, so the result does not depend on
                // the order the contributions arrive in.
                std.mem.sortUnstable(f64, numbers, {}, std.sort.asc(f64));
                const count: f64 = @floatFromInt(numbers.len);
                var total: f64 = 0;
                for (numbers) |x| total += x;
                const mean = total / count;
                var squares: f64 = 0;
                for (numbers) |x| squares += (x - mean) * (x - mean);
                return real(@sqrt(squares / (count - 1)));
            }
            std.mem.sortUnstable(f64, numbers, {}, std.sort.asc(f64));
            const p = if (kind == .median) 0.5 else state.parameter.?.f64;
            assert(p >= 0 and p <= 1);
            const rank = p * @as(f64, @floatFromInt(numbers.len - 1));
            const lower: usize = @intFromFloat(@floor(rank));
            const upper = @min(lower + 1, numbers.len - 1);
            const fraction = rank - @floor(rank);
            // Interpolate from the lower rank: exact when the ranks are equal.
            return real(numbers[lower] + (numbers[upper] - numbers[lower]) * fraction);
        }
    };
}

/// `stringAgg`: the values, copied (batch strings are reused), joined in
/// ascending byte order.
pub const Strings = struct {
    pub const State = Shared;
    pub const Input = []const Relation.String;

    pub fn bind(batch: Relation.Batch) Input {
        return batch.columns[batch.columns.len - 1].string;
    }

    pub inline fn add(state: *State, input: Input, row: usize, _: Allocator) aggregates.Error!void {
        try state.texts.append(state.arena, try state.arena.dupe(u8, input[row].slice()));
    }

    pub fn addRange(state: *State, input: Input, start: usize, end: usize, _: Allocator) aggregates.Error!void {
        try state.texts.ensureUnusedCapacity(state.arena, end - start);
        for (input[start..end]) |*value| state.texts.appendAssumeCapacity(try state.arena.dupe(u8, value.slice()));
    }

    pub fn finish(state: *State, _: Allocator) aggregates.Error!aggregates.Result {
        const texts = state.texts.items;
        if (texts.len == 0) return .empty;
        std.mem.sortUnstable([]const u8, texts, {}, lessThan);
        return .{ .value = .{ .string = try std.mem.join(state.arena, state.parameter.?.string, texts) } };
    }
};

/// `argmin` (`better` `.lt`) or `argmax` (`.gt`) with a criterion of type
/// `B`: the result of the contribution with the best criterion, among ties
/// the least result. Criteria compare typed; a result is read (and copied,
/// batch strings are reused) once per range, from the best row.
pub fn Arg(comptime better: std.math.Order, comptime B: type) type {
    return struct {
        pub const State = struct {
            shared: Shared,
            best: ?Value = null,
            best_by: ?B = null,
        };
        pub const Input = struct { results: Relation.ColumnSlice, by: []const B };

        pub fn bind(batch: Relation.Batch) Input {
            const columns = batch.columns;
            return .{ .results = columns[columns.len - 2], .by = criterion(columns[columns.len - 1]) };
        }

        fn criterion(column: Relation.ColumnSlice) []const B {
            return if (B == Relation.String) column.string else @field(column, @typeName(B));
        }

        pub inline fn add(state: *State, input: Input, row: usize, gpa: Allocator) aggregates.Error!void {
            return addRange(state, input, row, row + 1, gpa);
        }

        pub fn addRange(state: *State, input: Input, start: usize, end: usize, _: Allocator) aggregates.Error!void {
            // The best row of the range, against the best so far.
            var best_row: ?usize = null;
            var best_by = state.best_by;
            for (input.by[start..end], start..) |by, row| {
                if (best_by) |current| switch (order(by, current)) {
                    .eq => {
                        const result = kernels.cellValue(input.results, row);
                        const incumbent = if (best_row) |r| kernels.cellValue(input.results, r) else state.best.?;
                        if (compare(result, incumbent) != .lt) continue;
                    },
                    else => |o| if (o != better) continue,
                };
                best_row = row;
                best_by = by;
            }
            const row = best_row orelse return;
            state.best = try own(state.shared.arena, kernels.cellValue(input.results, row));
            state.best_by = if (B == Relation.String) .{ .text = try state.shared.arena.dupe(u8, input.by[row].slice()) } else input.by[row];
        }

        fn order(a: B, b: B) std.math.Order {
            if (B == Relation.String) return std.mem.order(u8, a.slice(), b.slice());
            if (B == bool) return std.math.order(@intFromBool(a), @intFromBool(b));
            return std.math.order(a, b);
        }

        pub fn finish(state: *State, _: Allocator) aggregates.Error!aggregates.Result {
            return if (state.best) |best| .{ .value = best } else .empty;
        }
    };
}

fn real(value: f64) aggregates.Result {
    if (!std.math.isFinite(value)) return .undefined;
    return .{ .value = .{ .f64 = if (value == 0) 0 else value } };
}

fn lessThan(_: void, lhs: []const u8, rhs: []const u8) bool {
    return std.mem.order(u8, lhs, rhs) == .lt;
}

/// Order of two values of one type.
fn compare(lhs: Value, rhs: Value) std.math.Order {
    assert(lhs.ty() == rhs.ty());
    return switch (lhs) {
        .string => |text| std.mem.order(u8, text, rhs.string),
        .bool => |b| std.math.order(@intFromBool(b), @intFromBool(rhs.bool)),
        inline else => |v, tag| std.math.order(v, @field(rhs, @tagName(tag))),
    };
}

/// `value`, with a string copied into `arena`: batch strings are reused.
fn own(arena: Allocator, value: Value) Allocator.Error!Value {
    return switch (value) {
        .string => |text| .{ .string = try arena.dupe(u8, text) },
        else => value,
    };
}

fn fold(kind: Air.Aggregate.Kind, parameter: ?Value, columns: []const Relation.ColumnSlice, rows: usize) !aggregates.Result {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    var numbers: std.ArrayList(f64) = .empty;
    var texts: std.ArrayList([]const u8) = .empty;
    const shared: Shared = .{ .parameter = parameter, .arena = arena.allocator(), .numbers = &numbers, .texts = &texts };
    const batch: Relation.Batch = .{ .columns = @constCast(columns), .row_count = rows };
    const result = switch (kind) {
        inline .median, .quantile, .stddev => |k| try run(Numbers(k, i64), shared, batch),
        .stringAgg => try run(Strings, shared, batch),
        inline .argmin, .argmax => |k| try run(Arg(if (k == .argmin) .lt else .gt, f64), .{ .shared = shared }, batch),
        else => unreachable,
    };
    // Results are checked before the arena is freed.
    return switch (result) {
        .value => |v| switch (v) {
            .string => |text| .{ .value = .{ .string = try std.testing.allocator.dupe(u8, text) } },
            else => result,
        },
        else => result,
    };
}

/// One group of `batch`: its first row alone, the rest as one range.
fn run(comptime M: type, initial: M.State, batch: Relation.Batch) !aggregates.Result {
    var state = initial;
    const input = M.bind(batch);
    if (batch.row_count != 0) try M.add(&state, input, 0, std.testing.allocator);
    if (batch.row_count > 1) try M.addRange(&state, input, 1, batch.row_count, std.testing.allocator);
    return M.finish(&state, std.testing.allocator);
}

test "argmin and argmax take the least result among ties" {
    const items = [_]i64{ 3, 1, 2, 4 };
    const costs = [_]f64{ 5, 7, 5, 9 };
    const columns = [_]Relation.ColumnSlice{ .{ .i64 = &items }, .{ .f64 = &costs } };
    try std.testing.expectEqual(aggregates.Result{ .value = .{ .i64 = 2 } }, try fold(.argmin, null, &columns, 4));
    try std.testing.expectEqual(aggregates.Result{ .value = .{ .i64 = 4 } }, try fold(.argmax, null, &columns, 4));
    try std.testing.expectEqual(aggregates.Result.empty, try fold(.argmin, null, &columns, 0));
}

test "median, quantile and stddev" {
    const values = [_]i64{ 4, 1, 3, 2 };
    const columns = [_]Relation.ColumnSlice{.{ .i64 = &values }};
    try std.testing.expectEqual(aggregates.Result{ .value = .{ .f64 = 2.5 } }, try fold(.median, null, &columns, 4));
    try std.testing.expectEqual(aggregates.Result{ .value = .{ .f64 = 3 } }, try fold(.median, null, &columns, 3));
    try std.testing.expectEqual(aggregates.Result{ .value = .{ .f64 = 1 } }, try fold(.quantile, .{ .f64 = 0 }, &columns, 4));
    try std.testing.expectEqual(aggregates.Result{ .value = .{ .f64 = 4 } }, try fold(.quantile, .{ .f64 = 1 }, &columns, 4));
    try std.testing.expectEqual(aggregates.Result{ .value = .{ .f64 = 3.25 } }, try fold(.quantile, .{ .f64 = 0.75 }, &columns, 4));
    const deviation = (try fold(.stddev, null, &columns, 4)).value.f64;
    try std.testing.expectApproxEqAbs(@sqrt(5.0 / 3.0), deviation, 1e-12);
    try std.testing.expectEqual(aggregates.Result.undefined, try fold(.stddev, null, &columns, 1));
    try std.testing.expectEqual(aggregates.Result.empty, try fold(.median, null, &columns, 0));
}

test "stringAgg joins sorted values" {
    const names = [_]Relation.String{ .{ .text = "b" }, .{ .text = "a" }, .{ .text = "b" } };
    const columns = [_]Relation.ColumnSlice{.{ .string = &names }};
    const result = try fold(.stringAgg, .{ .string = ", " }, &columns, 3);
    defer std.testing.allocator.free(result.value.string);
    try std.testing.expectEqualStrings("a, b, b", result.value.string);
}
