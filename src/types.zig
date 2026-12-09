//! Scalar types used by the compiler.
const std = @import("std");
const assert = std.debug.assert;

/// Scalar types supported by values and relation columns. Saved runs persist
/// the tag values, so reordering must bump `run_results.format_version`.
pub const Type = enum {
    u8,
    u32,
    u64,
    u128,
    i32,
    i64,
    f32,
    f64,
    string,
    bool,
    unknown,

    pub const integers = [_]Type{ .u8, .u32, .u64, .u128, .i32, .i64 };
    pub const floats = [_]Type{ .f32, .f64 };
    pub const numerics = integers ++ floats;

    pub fn isInteger(ty: Type) bool {
        return switch (ty) {
            .u8, .u32, .u64, .u128, .i32, .i64 => true,
            else => false,
        };
    }

    pub fn isFloat(ty: Type) bool {
        return ty == .f32 or ty == .f64;
    }

    pub fn isNumeric(ty: Type) bool {
        return ty.isInteger() or ty.isFloat();
    }

    /// The Zig type of a numeric or bool cell.
    pub fn Native(comptime ty: Type) type {
        return switch (ty) {
            .u8 => u8,
            .u32 => u32,
            .u64 => u64,
            .u128 => u128,
            .i32 => i32,
            .i64 => i64,
            .f32 => f32,
            .f64 => f64,
            .bool => bool,
            .string, .unknown => @compileError("no native cell type for " ++ @tagName(ty)),
        };
    }
};

/// Unary `std::math` functions: numeric input, `f64` output.
pub const MathFunction = enum {
    sin,
    cos,
    tan,
    asin,
    acos,
    atan,
    sqrt,
    exp,
    ln,
    log10,
    floor,
    ceil,
    round,
    trunc,
    degrees_to_radians,
    radians_to_degrees,
};

/// `x as <type>`, one per scalar type: numbers convert exactly, text is
/// read as a literal of the type and written as one, and a bool is 0 or 1
/// (`evaluation/conversion.zig`).
pub const Conversion = enum {
    to_u8,
    to_u32,
    to_u64,
    to_u128,
    to_i32,
    to_i64,
    to_f32,
    to_f64,
    to_string,
    to_bool,

    pub fn target(self: Conversion) Type {
        return switch (self) {
            inline else => |conversion| @field(Type, @tagName(conversion)[3..]),
        };
    }

    /// The conversion as written, e.g. `as f64`.
    pub fn syntax(self: Conversion) []const u8 {
        return switch (self) {
            inline else => |conversion| "as " ++ @tagName(conversion)[3..],
        };
    }

    /// The conversion into scalar type `ty`.
    pub fn into(ty: Type) Conversion {
        assert(ty != .unknown);
        return switch (ty) {
            .unknown => unreachable,
            inline else => |t| @field(Conversion, "to_" ++ @tagName(t)),
        };
    }
};
pub const StringFunction = enum { contains, starts_with, ends_with, like };

/// Data-only standard library functions with any number of inputs and one
/// output of any type, evaluated per batch (`evaluation/builtins.zig`). The
/// last argument of a call binds the output; `Air` types each signature.
pub const Builtin = enum {
    // std::math
    abs,
    min,
    max,
    pow,
    atan2,
    // std::string
    length,
    lower,
    upper,
    trim,
    concat,
    substring,
    replace,
    split_part,
    // std::date
    parse_date,
    format_date,
    make_date,
    year,
    month,
    day,
    weekday,
    day_of_year,
    iso_week,
    iso_year,

    pub const Module = enum { math, string, date };

    pub fn module(function: Builtin) Module {
        return switch (function) {
            .abs, .min, .max, .pow, .atan2 => .math,
            .length, .lower, .upper, .trim, .concat, .substring, .replace, .split_part => .string,
            .parse_date, .format_date, .make_date, .year, .month, .day, .weekday, .day_of_year, .iso_week, .iso_year => .date,
        };
    }

    /// Inputs (the output argument excluded); null for `concat`, which
    /// takes two or more.
    pub fn arity(function: Builtin) ?usize {
        return switch (function) {
            .concat => null,
            .abs, .length, .lower, .upper, .trim => 1,
            .parse_date, .format_date, .year, .month, .day, .weekday, .day_of_year, .iso_week, .iso_year => 1,
            .min, .max, .pow, .atan2 => 2,
            .substring, .replace, .split_part, .make_date => 3,
        };
    }
};

/// The Mica name of a standard library function (`MathFunction`,
/// `StringFunction`, `Builtin`): its snake_case tag in
/// lowerCamel case, as relations are named (`to_f64` → `toF64`).
pub fn stdName(function: anytype) []const u8 {
    return switch (function) {
        inline else => |tag| comptime lowerCamel(@tagName(tag)),
    };
}

/// The standard library function of `Function` that Mica calls `name`.
pub fn stdFunction(comptime Function: type, name: []const u8) ?Function {
    inline for (comptime std.meta.tags(Function)) |tag| {
        if (std.mem.eql(u8, name, comptime lowerCamel(@tagName(tag)))) return tag;
    }
    return null;
}

fn lowerCamel(comptime snake: []const u8) []const u8 {
    comptime {
        var out: [snake.len]u8 = undefined;
        var len: usize = 0;
        var upper = false;
        for (snake) |c| {
            if (c == '_') {
                upper = true;
                continue;
            }
            out[len] = if (upper) std.ascii.toUpper(c) else c;
            len += 1;
            upper = false;
        }
        const result = out[0..len].*;
        return &result;
    }
}

/// Strings here are borrowed UTF-8; AIR owns its copies.
pub const Value = union(enum) {
    u8: u8,
    u32: u32,
    u64: u64,
    u128: u128,
    i32: i32,
    i64: i64,
    f32: f32,
    f64: f64,
    string: []const u8,
    bool: bool,

    pub fn ty(value: Value) Type {
        return switch (value) {
            inline else => |_, tag| @field(Type, @tagName(tag)),
        };
    }

    /// The value as f64, when it is numeric. Wide integers may round.
    pub fn toF64(value: Value) ?f64 {
        return switch (value) {
            inline .u8, .u32, .u64, .u128, .i32, .i64 => |v| @floatFromInt(v),
            .f32 => |v| v,
            .f64 => |v| v,
            .string, .bool => null,
        };
    }
};

test "conversions name their targets" {
    try std.testing.expectEqual(Type.u128, Conversion.to_u128.target());
    try std.testing.expectEqual(Type.string, Conversion.to_string.target());
    inline for (Type.numerics ++ [_]Type{ .string, .bool }) |ty| try std.testing.expectEqual(ty, Conversion.into(ty).target());
    try std.testing.expectEqualStrings("as u128", Conversion.to_u128.syntax());
    inline for (Type.numerics) |ty| _ = Type.Native(ty);
}

test "standard library names are lowerCamel" {
    try std.testing.expectEqualStrings("splitPart", stdName(Builtin.split_part));
    try std.testing.expectEqualStrings("degreesToRadians", stdName(MathFunction.degrees_to_radians));
    try std.testing.expectEqualStrings("sqrt", stdName(MathFunction.sqrt));
    try std.testing.expectEqual(Builtin.split_part, stdFunction(Builtin, "splitPart").?);
    try std.testing.expectEqual(null, stdFunction(Builtin, "split_part"));
}

test "every builtin has a module and an arity" {
    inline for (comptime std.meta.tags(Builtin)) |function| {
        _ = function.module();
        if (function.arity()) |n| try std.testing.expect(n >= 1 and n <= 4) else try std.testing.expectEqual(Builtin.concat, function);
    }
}
