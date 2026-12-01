//! Unary numeric functions: dispatch once per batch, then map typed values.
const std = @import("std");
const types = @import("../types.zig");
const kernels = @import("kernels.zig");
const Arithmetic = @import("arithmetic.zig");
const vectors = @import("vector.zig");
const Relation = @import("../storage/Relation.zig");
const Error = Arithmetic.Error;

/// Apply the function over the input to the output slice. A row without a
/// finite result clears `defined[row]`, which must start true, and gets zero.
/// Returns the number of such rows.
pub fn apply(function: types.MathFunction, input: kernels.Operand, output: []f64, defined: []bool) usize {
    switch (function) {
        inline else => |operation| switch (input) {
            .constant => |value| switch (value) {
                inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |number| {
                    if (output.len == 0) return 0;
                    @memset(output, calculate(operation, number) catch {
                        @memset(output, 0);
                        @memset(defined[0..output.len], false);
                        return output.len;
                    });
                    return 0;
                },
                else => unreachable,
            },
            .column => |column| switch (column) {
                inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |items| return run(operation, items[0..output.len], output, defined[0..output.len]),
                else => unreachable,
            },
        },
    }
}

fn run(comptime function: types.MathFunction, input: anytype, output: []f64, defined: []bool) usize {
    const Kernel = struct {
        items: @TypeOf(input),
        pub const ErrorSet = Error;

        pub inline fn scalar(self: @This(), row: usize) Error!f64 {
            return calculate(function, self.items[row]);
        }

        pub inline fn vector(self: @This(), comptime lanes: comptime_int, row: usize) Error!@Vector(lanes, f64) {
            const T = @typeInfo(@TypeOf(self.items)).pointer.child;
            const raw = vectors.load(T, lanes, self.items, row);
            const value: @Vector(lanes, f64) = if (@typeInfo(T) == .float) @floatCast(raw) else @floatFromInt(raw);
            const result = switch (function) {
                .sin => @sin(value),
                .cos => @cos(value),
                .tan => @tan(value),
                .sqrt => @sqrt(value),
                .exp => @exp(value),
                .ln => @log(value),
                .log10 => @log10(value),
                .floor => @floor(value),
                .ceil => @ceil(value),
                .round => @round(value),
                .trunc => @trunc(value),
                .degrees_to_radians => value * @as(@Vector(lanes, f64), @splat(std.math.pi / 180.0)),
                .radians_to_degrees => value * @as(@Vector(lanes, f64), @splat(180.0 / std.math.pi)),
                // The inverse trigonometric functions are scalar; keep them on the scalar map path.
                .asin, .acos, .atan => unreachable,
            };
            return vectors.finite(lanes, result);
        }
    };
    const scalar_only = function == .asin or function == .acos or function == .atan;
    // u128 lanes lower to library calls; keep them scalar.
    const vectorize = comptime !scalar_only and @typeInfo(@TypeOf(input)).pointer.child != u128;
    return vectors.map(f64, vectorize, Kernel{ .items = input }, output, defined);
}

/// `function` of one constant, as evaluation computes it for a constant
/// operand; null without a finite result.
pub fn constant(function: types.MathFunction, value: types.Value) ?f64 {
    return switch (function) {
        inline else => |operation| switch (value) {
            inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |number| calculate(operation, number) catch null,
            else => unreachable,
        },
    };
}

/// No runtime dispatch. Compiles to efficient code execution the `function`.
inline fn calculate(comptime function: types.MathFunction, number: anytype) Error!f64 {
    const value: f64 = if (@typeInfo(@TypeOf(number)) == .float) @floatCast(number) else @floatFromInt(number);
    const result = switch (function) {
        .sin => @sin(value),
        .cos => @cos(value),
        .tan => @tan(value),
        .asin => std.math.asin(value),
        .acos => std.math.acos(value),
        .atan => std.math.atan(value),
        .sqrt => @sqrt(value),
        .exp => @exp(value),
        .ln => @log(value),
        .log10 => @log10(value),
        .floor => @floor(value),
        .ceil => @ceil(value),
        // Halves round away from zero.
        .round => @round(value),
        .trunc => @trunc(value),
        .degrees_to_radians => value * (std.math.pi / 180.0),
        .radians_to_degrees => value * (180.0 / std.math.pi),
    };
    if (!std.math.isFinite(result)) return error.NonFiniteArithmetic;
    return if (result == 0) 0 else result;
}

test "math vector operand types and batch boundaries" {
    const size = 2 * vectors.length(f64) + 1;
    inline for (.{ i64, u64, f64 }) |T| {
        var input: [size]T = undefined;
        var output: [size]f64 = undefined;
        inline for (comptime std.meta.tags(types.MathFunction)) |function| {
            // Logarithms are finite on [1, 2]; every other function on [0, 1].
            const offset: T = if (comptime logarithm(function)) 1 else 0;
            for (&input, 0..) |*value, i| {
                value.* = offset + if (T == f64) @as(f64, @floatFromInt(i % 5)) / 4 else @as(T, @intCast(i % 2));
            }
            for (0..size + 1) |count| {
                @memset(&output, 99);
                var defined: [size]bool = @splat(true);
                try std.testing.expectEqual(0, apply(function, .{ .column = @unionInit(Relation.ColumnSlice, @typeName(T), input[0..count]) }, output[0..count], &defined));
                for (0..count) |i| try std.testing.expectApproxEqAbs(try calculate(function, input[i]), output[i], 1e-14);
                for (output[count..]) |value| try std.testing.expectEqual(@as(f64, 99), value);
                try std.testing.expectEqual(0, apply(function, .{ .constant = @unionInit(Relation.Value, @typeName(T), 1) }, output[0..count], &defined));
                for (output[0..count]) |value| try std.testing.expectApproxEqAbs(try calculate(function, @as(T, 1)), value, 1e-14);
            }
        }
    }
}

test "math rows without a finite result are marked; zeros are normalized" {
    const size = 2 * vectors.length(f64) + 1;
    var input: [size]f64 = undefined;
    var output: [size]f64 = undefined;
    var defined: [size]bool = undefined;
    inline for (comptime std.meta.tags(types.MathFunction)) |function| {
        const invalid: f64 = switch (function) {
            .sqrt, .ln, .log10 => -1,
            .asin, .acos => 2,
            // atan(inf) is pi/2.
            .atan => std.math.nan(f64),
            else => std.math.inf(f64),
        };
        const valid: f64 = if (comptime logarithm(function)) 1 else 0;
        for (0..size) |bad| {
            @memset(&input, valid);
            @memset(&defined, true);
            input[bad] = invalid;
            try std.testing.expectEqual(1, apply(function, .{ .column = .{ .f64 = &input } }, &output, &defined));
            for (output, defined, 0..) |value, ok, i| {
                try std.testing.expectEqual(i != bad, ok);
                try std.testing.expectEqual(if (i == bad) 0 else try calculate(function, valid), value);
            }
        }
        @memset(&defined, true);
        try std.testing.expectEqual(0, apply(function, .{ .constant = .{ .f64 = invalid } }, output[0..0], &defined));
        try std.testing.expectEqual(size, apply(function, .{ .constant = .{ .f64 = invalid } }, &output, &defined));
        @memset(&input, std.math.nan(f64));
        @memset(&defined, true);
        try std.testing.expectEqual(size, apply(function, .{ .column = .{ .f64 = &input } }, &output, &defined));
        // A logarithm of a zero is not finite (checked above with `invalid`).
        if (comptime logarithm(function)) continue;
        @memset(&input, -0.0);
        @memset(&defined, true);
        try std.testing.expectEqual(0, apply(function, .{ .column = .{ .f64 = &input } }, &output, &defined));
        const expected: f64 = switch (function) {
            .cos, .exp => 1,
            .acos => std.math.pi / 2.0,
            else => 0,
        };
        for (output) |value| try std.testing.expectEqual(@as(u64, @bitCast(expected)), @as(u64, @bitCast(value)));
    }
}

fn logarithm(function: types.MathFunction) bool {
    return function == .ln or function == .log10;
}

test "math rounding and inverse trigonometry" {
    const cases = .{
        .{ types.MathFunction.round, 2.5, 3.0 },      .{ .round, -2.5, -3.0 },            .{ .round, 1.4, 1.0 },
        .{ .ceil, 1.2, 2.0 },                         .{ .ceil, -1.2, -1.0 },             .{ .trunc, -1.7, -1.0 },
        .{ .trunc, 1.7, 1.0 },                        .{ .exp, 0.0, 1.0 },                .{ .ln, 1.0, 0.0 },
        .{ .log10, 1000.0, 3.0 },                     .{ .atan, 1.0, std.math.pi / 4.0 }, .{ .acos, 1.0, 0.0 },
        .{ .radians_to_degrees, std.math.pi, 180.0 },
    };
    inline for (cases) |c| try std.testing.expectApproxEqAbs(@as(f64, c[2]), constant(c[0], .{ .f64 = c[1] }).?, 1e-12);
    try std.testing.expectEqual(null, constant(.ln, .{ .f64 = 0 }));
    try std.testing.expectEqual(null, constant(.acos, .{ .i64 = 2 }));
    try std.testing.expectEqual(null, constant(.exp, .{ .f64 = 1000 }));
}
