//! Typed batch arithmetic. Operation, type, and operand shapes are dispatched
//! before the loop; no scalar expression tree or tagged operands enter it.
const std = @import("std");
const Plan = @import("../planning/Plan.zig");
const Relation = @import("../storage/Relation.zig");
const kernels = @import("kernels.zig");
const vectors = @import("vector.zig");

pub const Error = error{ ArithmeticOverflow, DivisionByZero, NonFiniteArithmetic };

const vectorLength = vectors.length;

test "arithmetic SIMD shapes and batch boundaries" {
    inline for (.{ u8, u32, u64, u128, i32, i64, f32, f64 }) |T| {
        const lanes = vectorLength(T);
        var left: [2 * lanes + 1]T = undefined;
        var right: [left.len]T = undefined;
        var output: [left.len]T = undefined;
        for (&left, &right, 0..) |*l, *r, i| {
            l.* = if (comptime isFloat(T)) @floatFromInt(i + 10) else @intCast(i + 10);
            r.* = 2;
        }
        inline for (.{ Plan.Arithmetic.add, .subtract, .multiply, .divide, .remainder }) |op| {
            if (comptime op == .remainder and isFloat(T)) continue;
            inline for (.{ false, true }) |left_constant| {
                inline for (.{ false, true }) |right_constant| {
                    for (0..output.len + 1) |count| {
                        @memset(&output, 99);
                        const lhs: kernels.Operand = if (left_constant)
                            .{ .constant = @unionInit(Relation.Value, @typeName(T), 10) }
                        else
                            .{ .column = @unionInit(Relation.ColumnSlice, @typeName(T), left[0..count]) };
                        const rhs: kernels.Operand = if (right_constant)
                            .{ .constant = @unionInit(Relation.Value, @typeName(T), 2) }
                        else
                            .{ .column = @unionInit(Relation.ColumnSlice, @typeName(T), right[0..count]) };
                        var defined: [left.len]bool = @splat(true);
                        try std.testing.expectEqual(0, apply(op, lhs, rhs, @unionInit(Relation.ColumnSlice, @typeName(T), &output), count, &defined));
                        for (0..count) |i| try std.testing.expectEqual(try calculate(T, op, if (left_constant) 10 else left[i], right[i]), output[i]);
                        for (output[count..]) |value| try std.testing.expectEqual(@as(T, 99), value);
                    }
                }
            }
        }
    }
}

test "rows without a result are marked, in vector chunks and scalar tails" {
    const lanes = vectorLength(f64);
    var left: [2 * lanes + 1]f64 = @splat(6);
    var right: [left.len]f64 = @splat(2);
    var output: [left.len]f64 = undefined;
    var defined: [left.len]bool = @splat(true);
    left[0] = std.math.inf(f64);
    right[1] = 0;
    right[left.len - 1] = 0;
    try std.testing.expectEqual(3, apply(.divide, .{ .column = .{ .f64 = &left } }, .{ .column = .{ .f64 = &right } }, .{ .f64 = &output }, output.len, &defined));
    for (output, defined, 0..) |value, ok, i| {
        const bad = i == 0 or i == 1 or i == left.len - 1;
        try std.testing.expectEqual(!bad, ok);
        try std.testing.expectEqual(@as(f64, if (bad) 0 else 3), value);
    }
    @memset(&left, -0.0);
    @memset(&defined, true);
    try std.testing.expectEqual(0, apply(.multiply, .{ .column = .{ .f64 = &left } }, .{ .constant = .{ .f64 = 1 } }, .{ .f64 = &output }, output.len, &defined));
    for (output) |value| try std.testing.expectEqual(@as(u64, 0), @as(u64, @bitCast(value)));
    try std.testing.expectEqual(output.len, apply(.divide, .{ .constant = .{ .f64 = 1 } }, .{ .constant = .{ .f64 = 0 } }, .{ .f64 = &output }, output.len, &defined));
    for (defined) |ok| try std.testing.expect(!ok);

    inline for (.{ u8, u32, u64, u128, i32, i64 }) |T| {
        const width = vectorLength(T);
        var input: [2 * width + 1]T = @splat(1);
        var result: [input.len]T = undefined;
        inline for (.{ Plan.Arithmetic.add, .subtract, .multiply }) |op| {
            for (0..input.len) |bad| {
                @memset(&input, 2);
                input[bad] = if (op == .subtract) std.math.minInt(T) else std.math.maxInt(T);
                var ok: [input.len]bool = @splat(true);
                try std.testing.expectEqual(1, apply(op, .{ .column = @unionInit(Relation.ColumnSlice, @typeName(T), &input) }, .{ .constant = @unionInit(Relation.Value, @typeName(T), 2) }, @unionInit(Relation.ColumnSlice, @typeName(T), &result), result.len, &ok));
                for (ok, result, 0..) |row_ok, value, i| {
                    try std.testing.expectEqual(i != bad, row_ok);
                    if (i != bad) try std.testing.expectEqual(try calculate(T, op, 2, 2), value);
                }
            }
        }
    }
}

/// Compute `count` rows into `output`. A row without a result (overflow,
/// division by zero, a non-finite float) clears `defined[row]`, which must
/// start true, and gets zero. Returns the number of such rows.
pub fn apply(op: Plan.Arithmetic, lhs: kernels.Operand, rhs: kernels.Operand, output: Relation.ColumnSlice, count: usize, defined: []bool) usize {
    switch (output) {
        // Zig compiles all the `inline else` s.t. `run` below can take
        // comptime arguments generating effcient machine code for the actual
        // loop. We do a runtime dispatch selecting which function to call.
        // This dispatch gets amortised over the batch size.
        inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |items| {
            const T = @typeInfo(@TypeOf(items)).pointer.child;
            switch (op) {
                // Typing restricts `%` to integers.
                .remainder => if (comptime isFloat(T)) unreachable else switch (bind(T, lhs)) {
                    inline else => |left| switch (bind(T, rhs)) {
                        inline else => |right| return run(T, .remainder, left, right, @constCast(items[0..count]), defined[0..count]),
                    },
                },
                inline else => |operation| switch (bind(T, lhs)) {
                    inline else => |left| switch (bind(T, rhs)) {
                        inline else => |right| return run(T, operation, left, right, @constCast(items[0..count]), defined[0..count]),
                    },
                },
            }
        },
        else => unreachable,
    }
}

fn Input(comptime T: type) type {
    return union(enum) { column: []const T, constant: T };
}

fn bind(comptime T: type, input: kernels.Operand) Input(T) {
    return switch (input) {
        .column => |column| .{ .column = @field(column, @typeName(T)) },
        .constant => |value| .{ .constant = @field(value, @typeName(T)) },
    };
}

inline fn at(comptime T: type, input: anytype, row: usize) T {
    return if (@TypeOf(input) == T) input else input[row];
}

fn run(comptime T: type, comptime op: Plan.Arithmetic, lhs: anytype, rhs: anytype, output: []T, defined: []bool) usize {
    if (output.len == 0) return 0;
    if (@TypeOf(lhs) == T and @TypeOf(rhs) == T) {
        @memset(output, calculate(T, op, lhs, rhs) catch {
            @memset(output, 0);
            @memset(defined, false);
            return output.len;
        });
        return 0;
    }
    const Kernel = struct {
        left: @TypeOf(lhs),
        right: @TypeOf(rhs),
        pub const ErrorSet = Error;

        pub inline fn scalar(self: @This(), row: usize) Error!T {
            return calculate(T, op, at(T, self.left, row), at(T, self.right, row));
        }

        pub inline fn vector(self: @This(), comptime lanes: comptime_int, row: usize) Error!@Vector(lanes, T) {
            return calculateVector(T, lanes, op, vectors.load(T, lanes, self.left, row), vectors.load(T, lanes, self.right, row));
        }
    };
    // Integer division and remainder have no vector form; u128 lanes lower to
    // library calls.
    const vectorize = comptime (isFloat(T) or (op != .divide and op != .remainder)) and T != u128;
    return vectors.map(T, vectorize, Kernel{ .left = lhs, .right = rhs }, output, defined);
}

fn isFloat(comptime T: type) bool {
    return @typeInfo(T) == .float;
}

inline fn calculateVector(comptime T: type, comptime lanes: comptime_int, comptime op: Plan.Arithmetic, lhs: @Vector(lanes, T), rhs: @Vector(lanes, T)) Error!@Vector(lanes, T) {
    if (comptime isFloat(T)) {
        const zero: @Vector(lanes, T) = @splat(0);
        if (op == .divide and @reduce(.Or, rhs == zero)) return error.DivisionByZero;
        const result = switch (op) {
            .add => lhs + rhs,
            .subtract => lhs - rhs,
            .multiply => lhs * rhs,
            .divide => lhs / rhs,
            .remainder => comptime unreachable,
        };
        return vectors.finite(lanes, result);
    }
    const result = switch (op) {
        .add => @addWithOverflow(lhs, rhs),
        .subtract => @subWithOverflow(lhs, rhs),
        .multiply => @mulWithOverflow(lhs, rhs),
        .divide, .remainder => unreachable,
    };
    if (@reduce(.Or, result[1]) != 0) return error.ArithmeticOverflow;
    return result[0];
}

/// No runtime dispatch. Compiles to effcient code computing the arithmetic operation.
inline fn calculate(comptime T: type, comptime op: Plan.Arithmetic, lhs: T, rhs: T) Error!T {
    if ((op == .divide or op == .remainder) and rhs == 0) return error.DivisionByZero;
    if (comptime isFloat(T)) {
        const result = switch (op) {
            .add => lhs + rhs,
            .subtract => lhs - rhs,
            .multiply => lhs * rhs,
            .divide => lhs / rhs,
            .remainder => comptime unreachable,
        };
        if (!std.math.isFinite(result)) return error.NonFiniteArithmetic;
        return if (result == 0) 0 else result;
    }
    return switch (op) {
        .add => std.math.add(T, lhs, rhs) catch error.ArithmeticOverflow,
        .subtract => std.math.sub(T, lhs, rhs) catch error.ArithmeticOverflow,
        .multiply => std.math.mul(T, lhs, rhs) catch error.ArithmeticOverflow,
        .divide => blk: {
            if (std.math.minInt(T) != 0 and lhs == std.math.minInt(T) and rhs == -1) return error.ArithmeticOverflow;
            break :blk @divTrunc(lhs, rhs);
        },
        // minInt % -1 is 0, but the hardware division behind @rem traps.
        .remainder => if (std.math.minInt(T) != 0 and rhs == -1) 0 else @rem(lhs, rhs),
    };
}
