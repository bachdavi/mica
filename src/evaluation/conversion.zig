//! `x as <type>` conversions. Dispatch once per batch on the target and the
//! input's shape, then convert typed values. Every conversion keeps the
//! value or has none:
//! - a number converts only if it is exactly representable in the target
//!   (finite and integral for float -> integer, in range for every integer
//!   target, and round-tripping for integer -> float and f64 -> f32);
//! - text converts if it spells a value of the target as Zig's `std.fmt`
//!   reads it (`parse`): an integer (`_`, `0x`, `0o`, `0b` allowed), a
//!   finite float, or `true` / `false` in any case;
//! - a bool is 1 or 0, and only 0 and 1 are bools;
//! - every value converts to text (`format`), which reads back as the same
//!   value.
const std = @import("std");
const assert = std.debug.assert;
const types = @import("../types.zig");
const Relation = @import("../storage/Relation.zig");
const kernels = @import("kernels.zig");
const vectors = @import("vector.zig");
const Allocator = std.mem.Allocator;

pub const Error = error{InexactConversion};

/// Convert `count` values of `input` into the target-typed `output` column.
/// A value without a result clears `defined[row]`, which must start true,
/// and converts to zero (`false`, `""`). Returns the number of such rows.
/// Text written by `as string` is allocated in `strings`, which must
/// outlive every reader of the column (it is null for other targets).
pub fn apply(function: types.Conversion, input: kernels.Operand, output: Relation.ColumnSlice, count: usize, defined: []bool, strings: ?Allocator) Allocator.Error!usize {
    assert(output.columnType() == function.target());
    switch (function) {
        .to_string => {
            try format(input, @constCast(output.string[0..count]), strings.?);
            return 0;
        },
        inline else => |conversion| {
            const Target = @FieldType(types.Value, @tagName(conversion.target()));
            const destination = @constCast(@field(output, @tagName(conversion.target()))[0..count]);
            switch (input) {
                .constant => |value| {
                    const result = constantInto(Target, value) orelse {
                        @memset(destination, zero(Target));
                        @memset(defined[0..count], false);
                        return count;
                    };
                    @memset(destination, result);
                    return 0;
                },
                .column => |column| switch (column) {
                    inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |items| {
                        const Source = @typeInfo(@TypeOf(items)).pointer.child;
                        if (Target == bool) return perRow(Target, destination, defined[0..count], struct {
                            items: []const Source,
                            fn at(k: @This(), row: usize) ?Target {
                                return into(Target, k.items[row]);
                            }
                        }{ .items = items[0..count] });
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
                    .bool => |items| return perRow(Target, destination, defined[0..count], struct {
                        items: []const bool,
                        fn at(k: @This(), row: usize) ?Target {
                            return into(Target, k.items[row]);
                        }
                    }{ .items = items[0..count] }),
                    .string, .string_ids => switch (kernels.Text.of(input)) {
                        inline else => |text, shape| return perRow(Target, destination, defined[0..count], struct {
                            text: @TypeOf(text),
                            fn at(k: @This(), row: usize) ?Target {
                                return parse(Target, kernels.textAt(shape, k.text, row));
                            }
                        }{ .text = text }),
                    },
                },
            }
        },
    }
}

/// `function` of one constant; null without a result, and for `as string`
/// of a number, whose text evaluation writes.
pub fn constant(function: types.Conversion, value: types.Value) ?types.Value {
    return switch (function) {
        .to_string => switch (value) {
            .string => value,
            .bool => |b| .{ .string = if (b) "true" else "false" },
            else => null,
        },
        inline else => |conversion| @unionInit(
            types.Value,
            @tagName(conversion.target()),
            constantInto(@FieldType(types.Value, @tagName(conversion.target())), value) orelse return null,
        ),
    };
}

fn constantInto(comptime Target: type, value: types.Value) ?Target {
    return switch (value) {
        inline else => |v| into(Target, v),
    };
}

/// `value` (a number, a bool or text) as a `Target` (a number or a bool);
/// null without an exact counterpart.
fn into(comptime Target: type, value: anytype) ?Target {
    const Source = @TypeOf(value);
    if (Source == []const u8) return parse(Target, value);
    if (Source == bool) {
        if (Target == bool) return value;
        return if (@typeInfo(Target) == .float) @as(Target, if (value) 1 else 0) else @as(Target, @intFromBool(value));
    }
    if (Target == bool) return if (value == 0) false else if (value == 1) true else null;
    return convert(Target, value) catch null;
}

/// The value `text` spells in `Target`, as Zig's `std.fmt` reads it: an
/// integer with an optional sign, `_` between digits and a `0x`, `0o` or
/// `0b` prefix, in range (`parseInt`, base 0); a float also with a point,
/// an exponent or in hexadecimal (`parseFloat`), finite (not `inf`, `nan`
/// or out of range); `true` or `false` in any case. No whitespace, and no
/// float text for an integer (`3.0`).
pub fn parse(comptime Target: type, text: []const u8) ?Target {
    if (Target == bool) {
        if (std.ascii.eqlIgnoreCase(text, "true")) return true;
        if (std.ascii.eqlIgnoreCase(text, "false")) return false;
        return null;
    }
    if (@typeInfo(Target) == .float) {
        const value = std.fmt.parseFloat(Target, text) catch return null;
        if (!std.math.isFinite(value)) return null;
        return if (value == 0) 0 else value;
    }
    return std.fmt.parseInt(Target, text, 0) catch null;
}

/// Text is borrowed from the value or allocated in `strings`.
pub fn constantAlloc(strings: Allocator, function: types.Conversion, value: types.Value) Allocator.Error!?types.Value {
    if (function != .to_string) return constant(function, value);
    return .{ .string = try formatValue(strings, value) };
}

fn formatValue(strings: Allocator, value: types.Value) Allocator.Error![]const u8 {
    return switch (value) {
        .string => |text| text,
        .bool => |b| if (b) "true" else "false",
        inline else => |v| try std.fmt.allocPrint(strings, "{d}", .{v}),
    };
}

/// Each value of `input` as text: a number in decimal (the shortest digits
/// that read back as it), `true` or `false`, and text unchanged.
fn format(input: kernels.Operand, output: []Relation.String, strings: Allocator) Allocator.Error!void {
    switch (input) {
        .constant => |value| @memset(output, .{ .text = try formatValue(strings, value) }),
        .column => |column| switch (column) {
            .string, .string_ids => switch (kernels.Text.of(input)) {
                inline else => |text, shape| for (output, 0..) |*result, row| {
                    result.* = .{ .text = kernels.textAt(shape, text, row) };
                },
            },
            .bool => |items| for (items[0..output.len], output) |b, *result| {
                result.* = .{ .text = if (b) "true" else "false" };
            },
            inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |items| for (items[0..output.len], output) |v, *result| {
                result.* = .{ .text = try std.fmt.allocPrint(strings, "{d}", .{v}) };
            },
        },
    }
}

/// `context.at(row)` for each row; a row without one gets zero and a
/// cleared `defined`. Returns the number of such rows.
fn perRow(comptime Target: type, destination: []Target, defined: []bool, context: anytype) usize {
    var missing: usize = 0;
    for (destination, defined, 0..) |*result, *ok, row| {
        if (context.at(row)) |value| {
            result.* = value;
        } else {
            result.* = zero(Target);
            ok.* = false;
            missing += 1;
        }
    }
    return missing;
}

fn zero(comptime T: type) T {
    return if (T == bool) false else 0;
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
    try std.testing.expectEqual(0, try apply(.to_i64, .{ .column = .{ .f64 = &.{ 1, -2, 0 } } }, .{ .i64 = &output }, 3, &defined, null));
    try std.testing.expectEqualSlices(i64, &.{ 1, -2, 0 }, &output);
    try std.testing.expectEqual(0, try apply(.to_i64, .{ .constant = .{ .u64 = 7 } }, .{ .i64 = &output }, 2, &defined, null));
    try std.testing.expectEqualSlices(i64, &.{ 7, 7 }, output[0..2]);
    try std.testing.expectEqual(1, try apply(.to_i64, .{ .column = .{ .f64 = &.{ 1, 0.5 } } }, .{ .i64 = &output }, 2, &defined, null));
    try std.testing.expectEqualSlices(bool, &.{ true, false }, defined[0..2]);
}

test "a column converts in vector chunks; a chunk with an inexact value is replayed per row" {
    var input: [37]f64 = undefined;
    for (&input, 0..) |*value, i| value.* = @floatFromInt(@as(i64, @intCast(i)) - 18);
    input[20] = 0.5;
    var output: [input.len]i64 = undefined;
    var defined: [input.len]bool = @splat(true);
    const missing = try apply(.to_i64, .{ .column = .{ .f64 = &input } }, .{ .i64 = &output }, input.len, &defined, null);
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

test "text converts when it spells a value of the target" {
    try std.testing.expectEqual(@as(?i64, -42), parse(i64, "-42"));
    try std.testing.expectEqual(@as(?u8, 255), parse(u8, "255"));
    try std.testing.expectEqual(@as(?f64, 1.5e3), parse(f64, "1.5e3"));
    try std.testing.expectEqual(@as(?f32, 0.1), parse(f32, "0.1"));
    try std.testing.expectEqual(@as(?bool, true), parse(bool, "true"));
    try std.testing.expectEqual(@as(?f64, 0), parse(f64, "-0.0"));
    try std.testing.expectEqual(@as(?i64, 1000), parse(i64, "1_000"));
    try std.testing.expectEqual(@as(?i64, -31), parse(i64, "-0x1F"));
    try std.testing.expectEqual(@as(?u8, 15), parse(u8, "0o17"));
    try std.testing.expectEqual(@as(?u32, 5), parse(u32, "0b101"));
    try std.testing.expectEqual(@as(?f64, 1000.5), parse(f64, "1_000.5"));
    try std.testing.expectEqual(@as(?f64, 12), parse(f64, "0x1.8p3"));
    try std.testing.expectEqual(@as(?bool, false), parse(bool, "FALSE"));
    const rejected = .{
        parse(i64, " 42"),  parse(i64, "1,000"), parse(i64, "9223372036854775808"),
        parse(u8, "256"),   parse(u64, "-1"),    parse(i64, "3.0"),
        parse(i64, "1e3"),  parse(f64, "inf"),   parse(f64, "-Infinity"),
        parse(f64, "NaN"),  parse(f64, "1e999"), parse(f64, ""),
        parse(f64, "1.5 "), parse(bool, "yes"),  parse(bool, "1"),
    };
    inline for (rejected) |result| try std.testing.expectEqual(null, result);
}

test "bools are 0 and 1, and every value has text" {
    try std.testing.expectEqual(@as(?i64, 1), into(i64, true));
    try std.testing.expectEqual(@as(?f64, 0), into(f64, false));
    try std.testing.expectEqual(@as(?bool, true), into(bool, @as(f64, 1)));
    try std.testing.expectEqual(@as(?bool, null), into(bool, @as(i64, 2)));
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    var output: [4]Relation.String = undefined;
    try format(.{ .column = .{ .f64 = &.{ 2.5, 3, -0.125, 1e20 } } }, &output, arena.allocator());
    for (output, [_][]const u8{ "2.5", "3", "-0.125", "100000000000000000000" }) |text, expected| try std.testing.expectEqualStrings(expected, text.text);
    try format(.{ .column = .{ .bool = &.{ true, false, true, false } } }, &output, arena.allocator());
    try std.testing.expectEqualStrings("false", output[1].text);
    try std.testing.expectEqualStrings("-7", constant(.to_string, .{ .string = "-7" }).?.string);
    try std.testing.expectEqual(@as(?types.Value, .{ .i32 = -7 }), constant(.to_i32, .{ .string = "-7" }));
    try std.testing.expectEqual(@as(?types.Value, null), constant(.to_string, .{ .i64 = 3 }));
}
