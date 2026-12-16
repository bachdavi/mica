//! Aggregates as exact monoids. The last contribution column supplies the
//! value; preceding columns are distinctness discriminators handled by the
//! caller (Reduce folds each distinct contribution once).
//!
//! The semantics totals contributions exactly over ℚ and converts once
//! (`semantics/Mica/Exec.lean`: `totalD`, `aggValueD`): an integer total
//! out of its type's range or an f64 total that rounds to infinity has no
//! value, whatever the order of the contributions. So every state here is
//! exact:
//!
//! - `State` and `identity(storage)`: the state of no contributions.
//! - `add(state, input, row, gpa)`: fold one contribution.
//! - `finish(state, gpa)`: the one conversion to the result type.
//! - `Output`: the result's type, so a caller writes results into a typed
//!   column without a switch per group.
//! - `addRange(state, input, start, end, gpa)` (optional): fold rows
//!   `start..end` at once, a loop compiled for the monoid.
//!
//! `gpa` allocates the slow-path storage of a float sum when `identity` got
//! none (owned by `gpa`, so callers pass an arena) and temporaries of a mean
//! (freed before returning).
const std = @import("std");
const Relation = @import("../storage/Relation.zig");
const Grounding = @import("Grounding.zig");
const exact = @import("exact.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;

pub const Error = error{NonFiniteAggregate} || Allocator.Error;

/// The result of `finish`: a value, no contributions (min, max and avg have
/// no value then), or a total out of range (`undefined`, decision 1).
pub const Result = union(enum) { value: Relation.Value, empty, undefined };

/// Storage a state may keep across groups (the slow path of a float sum).
pub const Storage = ?*exact.Digits;

fn NumericInput(comptime T: type) type {
    return struct {
        pub fn bind(batch: Relation.Batch) []const T {
            return @field(batch.columns[batch.columns.len - 1], @typeName(T));
        }
    };
}

/// Exact integer total `wide + narrow`. Contributions add to `narrow` in i64
/// (`@addWithOverflow`); one that would overflow it first moves `narrow` into
/// `wide`, so the common case is one add and an untaken branch, and no
/// intermediate total is ever lost: overflow is decided once, on the exact
/// total (`finish`). `wide` cannot overflow: |values| < 2^128, times fewer
/// than 2^64 contributions, stays far below 2^319.
const IntegerTotal = struct {
    narrow: i64 = 0,
    wide: i320 = 0,

    inline fn add(state: *IntegerTotal, value: anytype) void {
        const v: i64 = std.math.cast(i64, value) orelse {
            state.wide += value; // A u64 or u128 above maxInt(i64).
            return;
        };
        const sum = @addWithOverflow(state.narrow, v);
        if (sum[1] == 0) {
            state.narrow = sum[0];
            return;
        }
        state.wide += state.narrow;
        state.narrow = v;
    }

    pub fn exact(state: *const IntegerTotal) i320 {
        return state.wide + state.narrow;
    }
};

/// Exact total of numeric contributions: floats sum in an `exact.FloatSum`
/// (f32 values are exact f64 values), integers in an `IntegerTotal`.
fn Total(comptime T: type) type {
    const float = @typeInfo(T) == .float;
    return struct {
        pub const State = if (float) exact.FloatSum else IntegerTotal;

        pub fn identity(storage: Storage) State {
            return if (float) .{ .digits = storage } else .{};
        }

        pub inline fn add(state: *State, value: T, gpa: Allocator) Error!void {
            if (float) {
                if (!std.math.isFinite(value)) return error.NonFiniteAggregate;
                return state.add(value, gpa);
            }
            state.add(value);
        }

        /// The total in `T`, or null out of range.
        pub fn finish(state: *State) ?T {
            if (T == f64) return state.round();
            if (T == f32) return state.roundF32();
            return std.math.cast(T, state.exact());
        }
    };
}

pub fn Sum(comptime T: type) type {
    return struct {
        const Inner = Total(T);
        pub const State = Inner.State;
        pub const Input = []const T;
        pub const Output = T;
        pub const bind = NumericInput(T).bind;
        pub const identity = Inner.identity;

        pub inline fn add(state: *State, input: Input, row: usize, gpa: Allocator) Error!void {
            return Inner.add(state, input[row], gpa);
        }

        pub fn addRange(state: *State, input: Input, start: usize, end: usize, gpa: Allocator) Error!void {
            for (input[start..end]) |value| try Inner.add(state, value, gpa);
        }

        /// An empty group sums to zero.
        pub fn finish(state: *State, _: Allocator) Error!Result {
            const total = Inner.finish(state) orelse return .undefined;
            return .{ .value = @unionInit(Relation.Value, @typeName(T), total) };
        }
    };
}

/// Fewer than 2^64 rows, so a count never overflows.
pub const Count = struct {
    pub const State = u64;
    pub const Input = void;
    pub const Output = u64;

    pub fn bind(_: Relation.Batch) Input {}

    pub fn identity(_: Storage) State {
        return 0;
    }

    pub inline fn add(state: *State, _: Input, _: usize, _: Allocator) Error!void {
        state.* += 1;
    }

    pub fn addRange(state: *State, _: Input, start: usize, end: usize, _: Allocator) Error!void {
        state.* += end - start;
    }

    /// An empty group counts zero.
    pub fn finish(state: *State, _: Allocator) Error!Result {
        return .{ .value = .{ .u64 = state.* } };
    }
};

pub fn Min(comptime T: type) type {
    return Extremum(T, .lt);
}

pub fn Max(comptime T: type) type {
    return Extremum(T, .gt);
}

fn Extremum(comptime T: type, comptime order: std.math.Order) type {
    return struct {
        pub const State = ?T;
        pub const Input = []const T;
        pub const Output = T;
        pub const bind = NumericInput(T).bind;

        pub fn identity(_: Storage) State {
            return null;
        }

        pub inline fn add(state: *State, input: Input, row: usize, _: Allocator) Error!void {
            const value = input[row];
            if (@typeInfo(T) == .float and !std.math.isFinite(value)) return error.NonFiniteAggregate;
            const previous = state.* orelse {
                state.* = value;
                return;
            };
            if (std.math.order(value, previous) == order) state.* = value;
        }

        pub fn addRange(state: *State, input: Input, start: usize, end: usize, _: Allocator) Error!void {
            if (start == end) return;
            var best = state.* orelse input[start];
            for (input[start..end]) |value| {
                if (@typeInfo(T) == .float and !std.math.isFinite(value)) return error.NonFiniteAggregate;
                best = if (order == .lt) @min(best, value) else @max(best, value);
            }
            state.* = best;
        }

        pub fn finish(state: *State, _: Allocator) Error!Result {
            const value = state.* orelse return .empty;
            return .{ .value = @unionInit(Relation.Value, @typeName(T), if (@typeInfo(T) == .float and value == 0) 0 else value) };
        }
    };
}

/// The exact total divided by the count, rounded once to f64.
pub fn Avg(comptime T: type) type {
    return struct {
        const Inner = Total(T);
        pub const State = struct { total: Inner.State, count: u64 };
        pub const Input = []const T;
        pub const Output = f64;
        pub const bind = NumericInput(T).bind;

        pub fn identity(storage: Storage) State {
            return .{ .total = Inner.identity(storage), .count = 0 };
        }

        pub inline fn add(state: *State, input: Input, row: usize, gpa: Allocator) Error!void {
            try Inner.add(&state.total, input[row], gpa);
            state.count += 1;
        }

        pub fn addRange(state: *State, input: Input, start: usize, end: usize, gpa: Allocator) Error!void {
            for (input[start..end]) |value| try Inner.add(&state.total, value, gpa);
            state.count += end - start;
        }

        pub fn finish(state: *State, gpa: Allocator) Error!Result {
            if (state.count == 0) return .empty;
            const mean = if (@typeInfo(T) == .float)
                try state.total.quotient(state.count, gpa)
            else
                try exact.integerQuotient(gpa, state.total.exact(), state.count);
            return .{ .value = .{ .f64 = mean orelse return .undefined } };
        }
    };
}

/// Sum (or mean) of decision-valued contributions, exactly (Grounding forms
/// have exact coefficients). Contributions are collected first and summed in
/// `finish`, because pulling the input may itself build forms in Grounding
/// (which accumulates one form at a time).
pub fn FormSum(comptime mean: bool) type {
    return struct {
        pub const State = struct { grounding: *Grounding, members: *std.ArrayList(u64) };
        pub const Input = []const u64;
        pub const Output = u64;
        pub const bind = NumericInput(u64).bind;

        pub inline fn add(state: *State, input: Input, row: usize, gpa: Allocator) Error!void {
            try state.members.append(gpa, input[row]);
        }

        /// An empty sum is the zero form; an empty mean has no value.
        pub fn finish(state: *State, _: Allocator) Grounding.Error!Result {
            const members = state.members.items;
            defer state.members.clearRetainingCapacity();
            if (mean and members.len == 0) return .empty;
            const g = state.grounding;
            g.begin();
            errdefer g.abort();
            var data = true;
            for (members) |form| {
                data = data and Grounding.isData(form);
                try g.addForm(form, 1);
            }
            if (mean) try g.divide(members.len);
            return .{ .value = .{ .u64 = if (data) try g.finishData() else try g.finish() } };
        }
    };
}

fn testFold(comptime M: type, values: anytype) !Result {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var state = M.identity(null);
    for (0..values.len) |row| try M.add(&state, &values, row, arena.allocator());
    return M.finish(&state, arena.allocator());
}

test "aggregates total exactly and convert once" {
    // An intermediate overflow does not matter, only the exact total.
    const big: i64 = std.math.maxInt(i64);
    try std.testing.expectEqual(Result{ .value = .{ .i64 = big } }, try testFold(Sum(i64), [_]i64{ big, 1, -1 }));
    try std.testing.expectEqual(Result.undefined, try testFold(Sum(i64), [_]i64{ big, 1 }));
    try std.testing.expectEqual(Result{ .value = .{ .f64 = 0 } }, try testFold(Sum(f64), [_]f64{ 0.1, 0.2, -0.3, -0.1, -0.2, 0.3 }));
    try std.testing.expectEqual(Result{ .value = .{ .f64 = 0x1p-55 } }, try testFold(Sum(f64), [_]f64{ 0.1, 0.2, -0.3 }));
    try std.testing.expectEqual(Result.empty, try testFold(Avg(f64), [_]f64{}));
    try std.testing.expectEqual(Result{ .value = .{ .f64 = 0x1p62 } }, try testFold(Avg(i64), [_]i64{ big, 1 }));
    // Spilled more than once, in both directions, and u64 values above maxInt(i64).
    const small: i64 = std.math.minInt(i64);
    try std.testing.expectEqual(Result{ .value = .{ .i64 = -1 } }, try testFold(Sum(i64), [_]i64{ big, big, big, small, small, small, 2 }));
    const huge: u64 = std.math.maxInt(u64);
    try std.testing.expectEqual(Result{ .value = .{ .u64 = huge } }, try testFold(Sum(u64), [_]u64{ huge - 7, 3, 4 }));
    try std.testing.expectEqual(Result.undefined, try testFold(Sum(u64), [_]u64{ huge - 7, 8 }));
    try std.testing.expectEqual(Result{ .value = .{ .f64 = 0x1p64 - 0x1p11 } }, try testFold(Avg(u64), [_]u64{ huge, huge - 4096 }));
    try std.testing.expectEqual(Result{ .value = .{ .f64 = -2 } }, try testFold(Min(f64), [_]f64{ 3, -2, 5 }));
    try std.testing.expectEqual(Result.empty, try testFold(Max(u64), [_]u64{}));
}
