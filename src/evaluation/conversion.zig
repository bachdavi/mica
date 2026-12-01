//! `std::numeric::to*` conversions. Dispatch once per batch, then convert typed
//! values. A value converts only if it is exactly representable in the target
//! (finite and integral for float -> integer, in range for every integer
//! target, and round-tripping for integer -> float and f64 -> f32).
const std = @import("std");
const assert = std.debug.assert;
const types = @import("../types.zig");
const Relation = @import("../storage/Relation.zig");
const kernels = @import("kernels.zig");
const vectors = @import("vector.zig");

pub const Error = error{InexactConversion};

/// Convert `count` values of `input` into the target-typed `output` column.
/// A value without an exact representation clears `defined[row]`, which must
/// start true, and converts to zero. Returns the number of such rows.
pub fn apply(function: types.NumericConversion, input: kernels.Operand, output: Relation.ColumnSlice, count: usize, defined: []bool) usize {
    assert(output.columnType() == function.target());
    switch (function) {
        inline else => |conversion| {
            const Target = @FieldType(types.Value, @tagName(conversion.target()));
            const destination = @constCast(@field(output, @tagName(conversion.target()))[0..count]);
            switch (input) {
                .constant => |value| switch (value) {
                    inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |number| {
                        @memset(destination, convert(Target, number) catch {
                            @memset(destination, 0);
                            @memset(defined[0..count], false);
                            return count;
                        });
                        return 0;
                    },
                    else => unreachable,
                },
                .column => |column| switch (column) {
                    inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |items| {
                        const Source = @typeInfo(@TypeOf(items)).pointer.child;
                        const Kernel = struct {
                            items: []const Source,
                            pub inline fn scalar(k: @This(), row: usize) Error!Target {
                                return convert(Target, k.items[row]);
                            }
                            pub inline fn vector(k: @This(), comptime lanes: comptime_int, row: usize) Error!@Vector(lanes, Target) {
                                return convertVector(Target, lanes, vectors.load(Source, lanes, k.items, row));
                            }
                        };
                        return vectors.map(Target, comptime vectorizable(Source, Target), Kernel{ .items = items[0..count] }, destination, defined[0..count]);
                    },
                    else => unreachable,
                },
            }
        },
    }
}

/// `function` of one constant; null without an exact representation.
pub fn constant(function: types.NumericConversion, value: types.Value) ?types.Value {
    return switch (function) {
        inline else => |conversion| switch (value) {
            inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |number| @unionInit(
                types.Value,
                @tagName(conversion.target()),
                convert(@FieldType(types.Value, @tagName(conversion.target())), number) catch return null,
            ),
            else => unreachable,
        },
    };
}

pub fn convert(comptime Target: type, value: anytype) Error!Target {
    const Source = @TypeOf(value);
    const source_float = @typeInfo(Source) == .float;
    const target_float = @typeInfo(Target) == .float;
    if (Source == Target) return if (target_float) (if (value == 0) 0 else value) else value;
    if (source_float and target_float) {
        const result: Target = @floatCast(value);
        if (@as(Source, @floatCast(result)) != value) return error.InexactConversion;
        return if (result == 0) 0 else result;
    }
    if (target_float) {
        const result: Target = @floatFromInt(value);
        // Rounding may leave Source's range (e.g. u64 max -> 2^64).
        if (!inRange(Source, result)) return error.InexactConversion;
        if (@as(Source, @intFromFloat(result)) != value) return error.InexactConversion;
        return result;
    }
    if (source_float) {
        if (!std.math.isFinite(value) or @floor(value) != value) return error.InexactConversion;
        if (!inRange(Target, value)) return error.InexactConversion;
        return @intFromFloat(value);
    }
    return std.math.cast(Target, value) orelse error.InexactConversion;
}

/// Whether `convertVector` handles `Source` to `Target`: not 128-bit
/// integers (library calls per lane), not an integer narrowing (a scalar
/// range check), and not bounds a float cannot hold.
fn vectorizable(comptime Source: type, comptime Target: type) bool {
    if (Source == u128 or Target == u128) return false;
    const source_float = @typeInfo(Source) == .float;
    const target_float = @typeInfo(Target) == .float;
    if (!source_float and !target_float) return std.math.minInt(Target) <= std.math.minInt(Source) and std.math.maxInt(Target) >= std.math.maxInt(Source);
    if (source_float and !target_float) return magnitudeBits(Target) <= std.math.floatExponentMax(Source);
    if (!source_float and target_float) return magnitudeBits(Source) <= std.math.floatExponentMax(Target);
    return true;
}

fn magnitudeBits(comptime Int: type) comptime_int {
    return @bitSizeOf(Int) - if (std.math.minInt(Int) != 0) 1 else 0;
}

/// `convert` of `lanes` values at once; an error when any lane has no
/// exact representation (the caller replays the chunk lane by lane).
inline fn convertVector(comptime Target: type, comptime lanes: comptime_int, value: anytype) Error!@Vector(lanes, Target) {
    const Source = @typeInfo(@TypeOf(value)).vector.child;
    const source_float = @typeInfo(Source) == .float;
    const target_float = @typeInfo(Target) == .float;
    if (!source_float and !target_float) return @intCast(value);
    if (source_float and target_float) {
        const result: @Vector(lanes, Target) = @floatCast(value);
        const back: @Vector(lanes, Source) = @floatCast(result);
        if (!@reduce(.And, back == value)) return error.InexactConversion;
        return vectors.finite(lanes, result) catch error.InexactConversion;
    }
    if (target_float) {
        const result: @Vector(lanes, Target) = @floatFromInt(value);
        if (!@reduce(.And, inRangeVector(Source, lanes, result))) return error.InexactConversion;
        const back: @Vector(lanes, Source) = @intFromFloat(result);
        if (!@reduce(.And, back == value)) return error.InexactConversion;
        return result;
    }
    const finite = @abs(value) < @as(@Vector(lanes, Source), @splat(std.math.inf(Source)));
    if (!@reduce(.And, finite) or !@reduce(.And, @floor(value) == value) or !@reduce(.And, inRangeVector(Target, lanes, value)))
        return error.InexactConversion;
    return @intFromFloat(value);
}

/// `inRange` per lane, for bounds the float type holds (`vectorizable`).
inline fn inRangeVector(comptime Int: type, comptime lanes: comptime_int, value: anytype) @Vector(lanes, bool) {
    const Float = @typeInfo(@TypeOf(value)).vector.child;
    const signed = comptime std.math.minInt(Int) != 0;
    const upper: Float = comptime std.math.pow(Float, 2, magnitudeBits(Int));
    const lower: Float = if (signed) -upper else 0;
    const above = value >= @as(@Vector(lanes, Float), @splat(lower));
    const below = value < @as(@Vector(lanes, Float), @splat(upper));
    return @select(bool, above, below, @as(@Vector(lanes, bool), @splat(false)));
}

/// Whether the integral float `value` lies in `Int`'s range. Both bounds are
/// powers of two, so they are exact in any float type that reaches them.
fn inRange(comptime Int: type, value: anytype) bool {
    const Float = @TypeOf(value);
    const signed = comptime std.math.minInt(Int) != 0;
    const magnitude_bits = @bitSizeOf(Int) - if (signed) 1 else 0;
    // 2^128 (u128's bound) exceeds every finite f32: only the sign can fail.
    if (magnitude_bits > std.math.floatExponentMax(Float)) return std.math.isFinite(value) and (signed or value >= 0);
    const upper: Float = std.math.pow(Float, 2, magnitude_bits);
    const lower: Float = if (signed) -upper else 0;
    return value >= lower and value < upper;
}

test "conversions accept exactly representable values only" {
    try std.testing.expectEqual(@as(i64, 3), try convert(i64, @as(f64, 3)));
    try std.testing.expectEqual(@as(u64, 3), try convert(u64, @as(i64, 3)));
    try std.testing.expectEqual(@as(f64, 9007199254740992), try convert(f64, @as(i64, 9007199254740992)));
    try std.testing.expectEqual(@as(i64, std.math.minInt(i64)), try convert(i64, @as(f64, -0x1p63)));
    try std.testing.expectEqual(@as(u64, 0x1p63), try convert(u64, @as(f64, 0x1p63)));
    try std.testing.expectEqual(@as(f64, 0), try convert(f64, @as(f64, -0.0)));
    const rejected = .{
        convert(i64, @as(f64, 2.5)),
        convert(i64, std.math.inf(f64)),
        convert(i64, @as(f64, 0x1p63)),
        convert(u64, @as(f64, -1)),
        convert(u64, @as(f64, 0x1p64)),
        convert(u64, @as(i64, -1)),
        convert(i64, @as(u64, std.math.maxInt(u64))),
    };
    inline for (rejected) |result| try std.testing.expectError(error.InexactConversion, result);
    try std.testing.expectError(error.InexactConversion, convert(f64, @as(i64, 9007199254740993)));
    try std.testing.expectError(error.InexactConversion, convert(f64, @as(u64, std.math.maxInt(u64))));
}

test "narrow and wide targets convert exactly" {
    try std.testing.expectEqual(@as(u8, 255), try convert(u8, @as(i64, 255)));
    try std.testing.expectEqual(@as(i32, -7), try convert(i32, @as(f32, -7)));
    try std.testing.expectEqual(@as(u128, 1) << 100, try convert(u128, @as(f64, 0x1p100)));
    try std.testing.expectEqual(@as(f32, 0.5), try convert(f32, @as(f64, 0.5)));
    try std.testing.expectEqual(@as(f64, 0x1p127), try convert(f64, @as(u128, 1) << 127));
    const rejected = .{
        convert(u8, @as(i64, 256)),
        convert(i32, @as(f64, 0x1p31)),
        convert(u128, @as(f64, -1)),
        convert(f32, @as(f64, 0.1)),
        convert(f32, @as(u32, 16777217)),
        convert(u128, @as(f32, std.math.inf(f32))),
    };
    inline for (rejected) |result| try std.testing.expectError(error.InexactConversion, result);
}

test "batch conversion writes typed output" {
    var output: [3]i64 = undefined;
    var defined: [3]bool = @splat(true);
    try std.testing.expectEqual(0, apply(.to_i64, .{ .column = .{ .f64 = &.{ 1, -2, 0 } } }, .{ .i64 = &output }, 3, &defined));
    try std.testing.expectEqualSlices(i64, &.{ 1, -2, 0 }, &output);
    try std.testing.expectEqual(0, apply(.to_i64, .{ .constant = .{ .u64 = 7 } }, .{ .i64 = &output }, 2, &defined));
    try std.testing.expectEqualSlices(i64, &.{ 7, 7 }, output[0..2]);
    try std.testing.expectEqual(1, apply(.to_i64, .{ .column = .{ .f64 = &.{ 1, 0.5 } } }, .{ .i64 = &output }, 2, &defined));
    try std.testing.expectEqualSlices(bool, &.{ true, false }, defined[0..2]);
}

test "a column converts in vector chunks; a chunk with an inexact value is replayed per row" {
    var input: [37]f64 = undefined;
    for (&input, 0..) |*value, i| value.* = @floatFromInt(@as(i64, @intCast(i)) - 18);
    input[20] = 0.5;
    var output: [input.len]i64 = undefined;
    var defined: [input.len]bool = @splat(true);
    const missing = apply(.to_i64, .{ .column = .{ .f64 = &input } }, .{ .i64 = &output }, input.len, &defined);
    try std.testing.expectEqual(1, missing);
    for (output, defined, 0..) |value, ok, i| {
        if (i == 20) {
            try std.testing.expect(!ok);
            try std.testing.expectEqual(0, value);
        } else {
            try std.testing.expect(ok);
            try std.testing.expectEqual(@as(i64, @intCast(i)) - 18, value);
        }
    }
}
