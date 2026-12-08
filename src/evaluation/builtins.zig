//! Data-only standard library functions (`types.Builtin`): `std::math`
//! functions of several inputs, `std::string` functions that compute a
//! value, and `std::date`.
//!
//! Evaluation is per batch (`apply`): the function is dispatched once, each
//! operand is brought once into a typed slice (`Scratch`: numbers widened to
//! `f64` or `i128`, strings decoded, a constant broadcast), and a loop
//! specialized at compile time for the function computes every row. `abs`,
//! `min` and `max` keep their operands' type and run as selects the
//! compiler vectorizes; the others are scalar per row (`pow`, dates and
//! strings have no vector form) but never interpreted.
//!
//! Inputs have the types `Air.lowerBuiltin` admits. A function without a
//! result for its inputs (an invalid date, a failed parse, a non-finite
//! float, an index out of range) has none for that row: `apply` clears
//! `defined[row]`, writes a zero and counts the row (*Partial operations*).
//!
//! Strings are UTF-8. Lengths and indexes count code points; `lower` and
//! `upper` map ASCII letters only, and `trim` removes ASCII whitespace.
//!
//! Dates are `i64` day numbers: days since 1970-01-01 in the proleptic
//! Gregorian calendar, for years 1 to 9999.
const std = @import("std");
const assert = std.debug.assert;
const types = @import("../types.zig");
const kernels = @import("kernels.zig");
const Relation = @import("../storage/Relation.zig");
const Allocator = std.mem.Allocator;
const Builtin = types.Builtin;
const Operand = kernels.Operand;
const String = Relation.String;

/// Per operand, a batch of its values in each normalized form, allocated
/// once per operator for `batch_size` rows; owned by the caller's arena.
pub const Scratch = struct {
    reals: [][]f64,
    integers: [][]i128,
    texts: [][][]const u8,

    pub fn init(a: Allocator, operands: usize, batch_size: usize) Allocator.Error!Scratch {
        const scratch: Scratch = .{
            .reals = try a.alloc([]f64, operands),
            .integers = try a.alloc([]i128, operands),
            .texts = try a.alloc([][]const u8, operands),
        };
        for (scratch.reals, scratch.integers, scratch.texts) |*real_rows, *integer_rows, *text_rows| {
            real_rows.* = try a.alloc(f64, batch_size);
            integer_rows.* = try a.alloc(i128, batch_size);
            text_rows.* = try a.alloc([]const u8, batch_size);
        }
        return scratch;
    }
};

/// `function` of `operands` for the `defined.len` rows of a batch, into
/// `output` (of the function's result type). `defined` must start true; a
/// row without a result is cleared, gets zero, and is counted. String
/// results borrow an input or are allocated in `arena`, which the caller
/// keeps alive as long as the output.
pub fn apply(function: Builtin, operands: []const Operand, output: Relation.ColumnSlice, defined: []bool, scratch: Scratch, arena: Allocator) Allocator.Error!usize {
    if (function.arity()) |count| assert(operands.len == count) else assert(operands.len >= 2);
    const rows = defined.len;
    switch (function) {
        .abs => return absolute(operands[0], output, defined),
        inline .min, .max => |extreme| return extremum(if (extreme == .min) .lt else .gt, operands[0], operands[1], output, defined, scratch),
        inline .pow, .atan2 => |binary| {
            const x = reals(operands[0], scratch.reals[0][0..rows]);
            const y = reals(operands[1], scratch.reals[1][0..rows]);
            return produce(f64, out(f64, output, rows), defined, struct {
                x: []const f64,
                y: []const f64,
                inline fn at(c: @This(), row: usize) !?f64 {
                    return real(switch (binary) {
                        .pow => std.math.pow(f64, c.x[row], c.y[row]),
                        .atan2 => std.math.atan2(c.x[row], c.y[row]),
                        else => comptime unreachable,
                    });
                }
            }{ .x = x, .y = y });
        },
        inline .length, .parse_i64, .parse_f64, .parse_date => |parse| {
            const Out = if (parse == .parse_f64) f64 else i64;
            return produce(Out, out(Out, output, rows), defined, struct {
                text: []const []const u8,
                inline fn at(c: @This(), row: usize) !?Out {
                    const text = c.text[row];
                    return switch (parse) {
                        .length => @intCast(std.unicode.utf8CountCodepoints(text) catch return null),
                        .parse_i64 => if (plainNumber(text)) std.fmt.parseInt(i64, text, 10) catch null else null,
                        .parse_f64 => if (plainNumber(text)) real(std.fmt.parseFloat(f64, text) catch return null) else null,
                        .parse_date => parseDate(text),
                        else => comptime unreachable,
                    };
                }
            }{ .text = texts(operands[0], scratch.texts[0][0..rows]) });
        },
        inline .lower, .upper, .trim => |case| return produce(String, out(String, output, rows), defined, struct {
            text: []const []const u8,
            arena: Allocator,
            inline fn at(c: @This(), row: usize) !?String {
                return .{ .text = switch (case) {
                    .lower => try std.ascii.allocLowerString(c.arena, c.text[row]),
                    .upper => try std.ascii.allocUpperString(c.arena, c.text[row]),
                    .trim => std.mem.trim(u8, c.text[row], &std.ascii.whitespace),
                    else => comptime unreachable,
                } };
            }
        }{ .text = texts(operands[0], scratch.texts[0][0..rows]), .arena = arena }),
        .concat => {
            for (operands, scratch.texts[0..operands.len]) |operand, buffer| _ = texts(operand, buffer[0..rows]);
            return produce(String, out(String, output, rows), defined, struct {
                parts: []const [][]const u8,
                arena: Allocator,
                inline fn at(c: @This(), row: usize) !?String {
                    var size: usize = 0;
                    for (c.parts) |part| size += part[row].len;
                    const result = try c.arena.alloc(u8, size);
                    var offset: usize = 0;
                    for (c.parts) |part| {
                        @memcpy(result[offset..][0..part[row].len], part[row]);
                        offset += part[row].len;
                    }
                    return .{ .text = result };
                }
            }{ .parts = scratch.texts[0..operands.len], .arena = arena });
        },
        inline .substring, .split_part, .replace => |cut| {
            const text = texts(operands[0], scratch.texts[0][0..rows]);
            const second = if (cut == .substring) integers(operands[1], scratch.integers[1][0..rows]) else texts(operands[1], scratch.texts[1][0..rows]);
            const third = if (cut == .replace) texts(operands[2], scratch.texts[2][0..rows]) else integers(operands[2], scratch.integers[2][0..rows]);
            return produce(String, out(String, output, rows), defined, struct {
                text: []const []const u8,
                second: @TypeOf(second),
                third: @TypeOf(third),
                arena: Allocator,
                inline fn at(c: @This(), row: usize) !?String {
                    const result = switch (cut) {
                        .substring => substring(c.text[row], c.second[row], c.third[row]),
                        .split_part => splitPart(c.text[row], c.second[row], c.third[row]),
                        .replace => try replace(c.text[row], c.second[row], c.third[row], c.arena),
                        else => comptime unreachable,
                    } orelse return null;
                    return .{ .text = result };
                }
            }{ .text = text, .second = second, .third = third, .arena = arena });
        },
        .to_string => return toString(operands[0], out(String, output, rows), defined, arena),
        .format_date => return produce(String, out(String, output, rows), defined, struct {
            days: []const i128,
            arena: Allocator,
            inline fn at(c: @This(), row: usize) !?String {
                return .{ .text = try formatDate(c.days[row], c.arena) orelse return null };
            }
        }{ .days = integers(operands[0], scratch.integers[0][0..rows]), .arena = arena }),
        .make_date => return produce(i64, out(i64, output, rows), defined, struct {
            year: []const i128,
            month: []const i128,
            day: []const i128,
            inline fn at(c: @This(), row: usize) !?i64 {
                return makeDate(c.year[row], c.month[row], c.day[row]);
            }
        }{
            .year = integers(operands[0], scratch.integers[0][0..rows]),
            .month = integers(operands[1], scratch.integers[1][0..rows]),
            .day = integers(operands[2], scratch.integers[2][0..rows]),
        }),
        inline .year, .month, .day, .weekday, .day_of_year, .iso_week, .iso_year => |part| return produce(i64, out(i64, output, rows), defined, struct {
            days: []const i128,
            inline fn at(c: @This(), row: usize) !?i64 {
                return datePart(part, c.days[row]);
            }
        }{ .days = integers(operands[0], scratch.integers[0][0..rows]) }),
    }
}

/// Whether the function may have no result for some inputs.
pub fn partial(function: Builtin) bool {
    return switch (function) {
        .min, .max, .lower, .upper, .trim, .concat, .replace, .to_string => false,
        else => true,
    };
}

/// The rows of `output`, of type `T`, writable.
fn out(comptime T: type, output: Relation.ColumnSlice, rows: usize) []T {
    const name = if (T == String) "string" else @typeName(T);
    return @constCast(@field(output, name)[0..rows]);
}

/// Each row's value from `kernel.at(row)`, or a zero and a cleared
/// `defined` for a row without one; their number. One loop per kernel,
/// specialized at compile time.
fn produce(comptime T: type, output: []T, defined: []bool, kernel: anytype) Allocator.Error!usize {
    var missing: usize = 0;
    for (output, defined, 0..) |*result, *ok, row| {
        if (try kernel.at(row)) |value| {
            result.* = value;
        } else {
            result.* = if (T == String) .{ .text = "" } else 0;
            ok.* = false;
            missing += 1;
        }
    }
    return missing;
}

/// The operand's numbers as `f64`, converted once (a constant broadcast).
fn reals(operand: Operand, buffer: []f64) []const f64 {
    switch (operand) {
        .constant => |value| @memset(buffer, value.toF64().?),
        .column => |column| switch (column) {
            inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |items| for (items[0..buffer.len], buffer) |item, *result| {
                result.* = if (@typeInfo(@TypeOf(item)) == .float) item else @floatFromInt(item);
            },
            else => unreachable,
        },
    }
    return buffer;
}

/// The operand's integers as `i128`, widened once. A `u128` above
/// maxInt(i128) is out of every range these functions accept.
fn integers(operand: Operand, buffer: []i128) []const i128 {
    switch (operand) {
        .constant => |value| @memset(buffer, switch (value) {
            inline .u8, .u32, .u64, .i32, .i64 => |v| v,
            .u128 => |v| std.math.cast(i128, v) orelse std.math.maxInt(i128),
            else => unreachable,
        }),
        .column => |column| switch (column) {
            inline .u8, .u32, .u64, .i32, .i64 => |items| for (items[0..buffer.len], buffer) |item, *result| {
                result.* = item;
            },
            .u128 => |items| for (items[0..buffer.len], buffer) |item, *result| {
                result.* = std.math.cast(i128, item) orelse std.math.maxInt(i128);
            },
            else => unreachable,
        },
    }
    return buffer;
}

/// The operand's strings, decoded once; they borrow the batch.
fn texts(operand: Operand, buffer: [][]const u8) []const []const u8 {
    switch (operand) {
        .constant => |value| @memset(buffer, value.string),
        .column => |column| switch (column) {
            .string => |items| for (items[0..buffer.len], buffer) |*item, *result| {
                result.* = item.slice();
            },
            .string_ids => |encoded| for (encoded.ids[0..buffer.len], buffer) |id, *result| {
                result.* = encoded.table.get(id);
            },
            else => unreachable,
        },
    }
    return buffer;
}

fn real(value: f64) ?f64 {
    if (!std.math.isFinite(value)) return null;
    return if (value == 0) 0 else value;
}

/// `abs` in the operand's type; the least signed integer has none.
fn absolute(operand: Operand, output: Relation.ColumnSlice, defined: []bool) usize {
    const rows = defined.len;
    switch (output) {
        inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |_, tag| {
            const T = @FieldType(types.Value, @tagName(tag));
            const result = out(T, output, rows);
            const input: []const T = switch (operand) {
                .constant => |value| {
                    const v = @field(value, @tagName(tag));
                    const bad = if (comptime hasUnrepresentable(T)) v == std.math.minInt(T) else false;
                    @memset(result, if (bad) 0 else magnitude(T, v));
                    if (bad) @memset(defined, false);
                    return if (bad) rows else 0;
                },
                .column => |column| @field(column, @tagName(tag))[0..rows],
            };
            if (comptime !hasUnrepresentable(T)) {
                for (input, result) |v, *r| r.* = magnitude(T, v);
                return 0;
            }
            var missing: usize = 0;
            for (input, result, defined) |v, *r, *ok| {
                const bad = v == std.math.minInt(T);
                r.* = if (bad) 0 else magnitude(T, v);
                ok.* = ok.* and !bad;
                missing += @intFromBool(bad);
            }
            return missing;
        },
        else => unreachable,
    }
}

inline fn magnitude(comptime T: type, v: T) T {
    return switch (@typeInfo(T)) {
        .float => @abs(v),
        .int => |info| if (info.signedness == .unsigned) v else if (v < 0) -%v else v,
        else => comptime unreachable,
    };
}

/// Whether `T` has a value without a magnitude: the least signed integer.
fn hasUnrepresentable(comptime T: type) bool {
    return switch (@typeInfo(T)) {
        .int => |info| info.signedness == .signed,
        else => false,
    };
}

/// `min` or `max` of two operands of one type: the first when it is
/// `keep` of the second, otherwise the second.
fn extremum(comptime keep: std.math.Order, lhs: Operand, rhs: Operand, output: Relation.ColumnSlice, defined: []bool, scratch: Scratch) usize {
    const rows = defined.len;
    switch (output) {
        .string => {
            const left = texts(lhs, scratch.texts[0][0..rows]);
            const right = texts(rhs, scratch.texts[1][0..rows]);
            for (left, right, out(String, output, rows)) |a, b, *r| {
                r.* = .{ .text = if (std.mem.order(u8, a, b) == keep) a else b };
            }
            return 0;
        },
        inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |_, tag| {
            const T = @FieldType(types.Value, @tagName(tag));
            const result = out(T, output, rows);
            switch (bind(T, @tagName(tag), lhs, rows)) {
                inline else => |a, a_shape| switch (bind(T, @tagName(tag), rhs, rows)) {
                    inline else => |b, b_shape| for (result, 0..) |*r, row| {
                        const x = if (a_shape == .many) a[row] else a;
                        const y = if (b_shape == .many) b[row] else b;
                        r.* = if (if (keep == .lt) x < y else x > y) x else y;
                    },
                },
            }
            return 0;
        },
        else => unreachable,
    }
}

fn Bound(comptime T: type) type {
    return union(enum) { many: []const T, one: T };
}

fn bind(comptime T: type, comptime field: []const u8, operand: Operand, rows: usize) Bound(T) {
    return switch (operand) {
        .constant => |value| .{ .one = @field(value, field) },
        .column => |column| .{ .many = @field(column, field)[0..rows] },
    };
}

/// Decimal text of numbers, `true`/`false`, or the string itself.
fn toString(operand: Operand, output: []String, defined: []bool, arena: Allocator) Allocator.Error!usize {
    switch (operand) {
        .constant => |value| {
            const text: []const u8 = switch (value) {
                .string => |text| text,
                .bool => |b| if (b) "true" else "false",
                inline else => |v| try std.fmt.allocPrint(arena, "{d}", .{v}),
            };
            @memset(output, .{ .text = text });
        },
        .column => |column| switch (column) {
            .string, .string_ids => {
                const buffer = try arena.alloc([]const u8, output.len);
                for (texts(operand, buffer), output) |text, *r| r.* = .{ .text = text };
            },
            .bool => |items| for (items[0..output.len], output) |b, *r| {
                r.* = .{ .text = if (b) "true" else "false" };
            },
            inline else => |items| for (items[0..output.len], output) |v, *r| {
                r.* = .{ .text = try std.fmt.allocPrint(arena, "{d}", .{v}) };
            },
        },
    }
    _ = defined;
    return 0;
}

/// Byte offset of code point `index`, or null past the end (`index` equal
/// to the length gives `text.len`).
fn codepointOffset(text: []const u8, index: i128) ?usize {
    if (index < 0) return null;
    var offset: usize = 0;
    var remaining = index;
    while (remaining > 0) : (remaining -= 1) {
        if (offset >= text.len) return null;
        offset += std.unicode.utf8ByteSequenceLength(text[offset]) catch return null;
    }
    return if (offset <= text.len) offset else null;
}

/// `count` code points from `start` (0-based), fewer at the end of `text`.
fn substring(text: []const u8, start: i128, count: i128) ?[]const u8 {
    if (count < 0) return null;
    const begin = codepointOffset(text, start) orelse return null;
    const rest = text[begin..];
    const end = codepointOffset(rest, count) orelse rest.len;
    return rest[0..end];
}

/// Every occurrence of `from` replaced by `to`; `text` itself when `from`
/// is empty.
fn replace(text: []const u8, from: []const u8, to: []const u8, arena: Allocator) Allocator.Error!?[]const u8 {
    if (from.len == 0) return text;
    const result = try arena.alloc(u8, std.mem.replacementSize(u8, text, from, to));
    _ = std.mem.replace(u8, text, from, to, result);
    return result;
}

/// Part `index` (0-based) of `text` split at every `separator`.
fn splitPart(text: []const u8, separator: []const u8, index: i128) ?[]const u8 {
    if (separator.len == 0 or index < 0) return null;
    var parts = std.mem.splitSequence(u8, text, separator);
    var remaining = index;
    while (parts.next()) |part| : (remaining -= 1) {
        if (remaining == 0) return part;
    }
    return null;
}

/// Decimal digits, a sign, a point and an exponent only: no digit
/// separators, hexadecimal, `inf` or `nan`, and no surrounding whitespace.
fn plainNumber(text: []const u8) bool {
    if (text.len == 0) return false;
    for (text) |c| switch (c) {
        '0'...'9', '+', '-', '.', 'e', 'E' => {},
        else => return false,
    };
    return true;
}

// Dates: Howard Hinnant's days-from-civil algorithm, over 400-year eras.

const Civil = struct { year: i64, month: u8, day: u8 };

const min_day = daysFromCivil(1, 1, 1);
const max_day = daysFromCivil(9999, 12, 31);

fn daysFromCivil(year: i64, month: u8, day: u8) i64 {
    const y = if (month <= 2) year - 1 else year;
    const era = @divFloor(y, 400);
    const yoe = y - era * 400;
    const m: i64 = month;
    const doy = @divFloor(153 * (if (m > 2) m - 3 else m + 9) + 2, 5) + day - 1;
    const doe = yoe * 365 + @divFloor(yoe, 4) - @divFloor(yoe, 100) + doy;
    return era * 146097 + doe - 719468;
}

fn civilFromDays(days: i64) Civil {
    const z = days + 719468;
    const era = @divFloor(z, 146097);
    const doe = z - era * 146097;
    const yoe = @divFloor(doe - @divFloor(doe, 1460) + @divFloor(doe, 36524) - @divFloor(doe, 146096), 365);
    const doy = doe - (365 * yoe + @divFloor(yoe, 4) - @divFloor(yoe, 100));
    const mp = @divFloor(5 * doy + 2, 153);
    const day = doy - @divFloor(153 * mp + 2, 5) + 1;
    const month = if (mp < 10) mp + 3 else mp - 9;
    return .{ .year = yoe + era * 400 + @intFromBool(month <= 2), .month = @intCast(month), .day = @intCast(day) };
}

fn daysInMonth(year: i64, month: u8) u8 {
    return switch (month) {
        2 => if (@mod(year, 4) == 0 and (@mod(year, 100) != 0 or @mod(year, 400) == 0)) 29 else 28,
        4, 6, 9, 11 => 30,
        else => 31,
    };
}

fn makeDate(year: i128, month: i128, day: i128) ?i64 {
    if (year < 1 or year > 9999 or month < 1 or month > 12 or day < 1) return null;
    if (day > daysInMonth(@intCast(year), @intCast(month))) return null;
    return daysFromCivil(@intCast(year), @intCast(month), @intCast(day));
}

/// Exactly `YYYY-MM-DD`.
fn parseDate(text: []const u8) ?i64 {
    if (text.len != 10 or text[4] != '-' or text[7] != '-') return null;
    const year = digits(text[0..4]) orelse return null;
    const month = digits(text[5..7]) orelse return null;
    const day = digits(text[8..10]) orelse return null;
    return makeDate(year, month, day);
}

fn digits(text: []const u8) ?i128 {
    var result: i128 = 0;
    for (text) |c| {
        if (c < '0' or c > '9') return null;
        result = result * 10 + (c - '0');
    }
    return result;
}

fn formatDate(days: i128, arena: Allocator) Allocator.Error!?[]const u8 {
    if (days < min_day or days > max_day) return null;
    const civil = civilFromDays(@intCast(days));
    return try std.fmt.allocPrint(arena, "{d:0>4}-{d:0>2}-{d:0>2}", .{ @as(u64, @intCast(civil.year)), civil.month, civil.day });
}

/// ISO weekday: 1 for Monday to 7 for Sunday. 1970-01-01 was a Thursday.
fn weekday(days: i64) i64 {
    return @mod(days + 3, 7) + 1;
}

fn dayOfYear(days: i64, year: i64) i64 {
    return days - daysFromCivil(year, 1, 1) + 1;
}

fn datePart(comptime function: Builtin, days: i128) ?i64 {
    if (days < min_day or days > max_day) return null;
    const d: i64 = @intCast(days);
    const civil = civilFromDays(d);
    return switch (function) {
        .year => civil.year,
        .month => civil.month,
        .day => civil.day,
        .weekday => weekday(d),
        .day_of_year => dayOfYear(d, civil.year),
        // The ISO week belongs to the year of its Thursday.
        .iso_week, .iso_year => blk: {
            const thursday = d - weekday(d) + 4;
            const year = civilFromDays(thursday).year;
            break :blk if (function == .iso_year) year else @divFloor(dayOfYear(thursday, year) - 1, 7) + 1;
        },
        else => comptime unreachable,
    };
}

/// `function` of constant `inputs`, for a result of type `result` that is
/// an integer or a bool, computed as evaluation computes it; null without a
/// result. (A string result would need storage the caller owns; a float one
/// is left to evaluation, whose vector kernels may round differently.)
pub fn constant(gpa: Allocator, function: Builtin, inputs: []const types.Value, result: types.Type) Allocator.Error!?types.Value {
    switch (result) {
        .u8, .u32, .u64, .u128, .i32, .i64, .bool => {},
        else => return null,
    }
    var arena: std.heap.ArenaAllocator = .init(gpa);
    defer arena.deinit();
    return evaluateRow(function, inputs, result, arena.allocator());
}

/// `function` of one row of constant inputs, through `apply`; null without
/// a result.
fn evaluateRow(function: Builtin, inputs: []const types.Value, result: types.Type, arena: Allocator) !?types.Value {
    const operands = try arena.alloc(Operand, inputs.len);
    for (operands, inputs) |*operand, input| operand.* = .{ .constant = input };
    var buffer = try kernels.Buffer.init(arena, &.{result}, 1);
    var defined = [_]bool{true};
    const scratch = try Scratch.init(arena, inputs.len, 1);
    const output = buffer.batch(1).columns[0];
    if (try apply(function, operands, output, &defined, scratch, arena) != 0) return null;
    return kernels.cellValue(output, 0);
}

fn expectValue(expected: ?types.Value, function: Builtin, inputs: []const types.Value) !void {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const result_type: types.Type = if (expected) |value| value.ty() else switch (function) {
        .abs, .min, .max => inputs[0].ty(),
        .pow, .atan2, .parse_f64 => .f64,
        .lower, .upper, .trim, .concat, .substring, .replace, .split_part, .to_string, .format_date => .string,
        else => .i64,
    };
    const actual = try evaluateRow(function, inputs, result_type, arena.allocator());
    if (expected == null or actual == null) return std.testing.expectEqual(expected == null, actual == null);
    switch (expected.?) {
        .string => |text| try std.testing.expectEqualStrings(text, actual.?.string),
        .f64 => |v| try std.testing.expectApproxEqRel(v, actual.?.f64, 1e-12),
        else => try std.testing.expectEqual(expected.?, actual.?),
    }
}

test "math builtins" {
    try expectValue(.{ .i64 = 3 }, .abs, &.{.{ .i64 = -3 }});
    try expectValue(null, .abs, &.{.{ .i64 = std.math.minInt(i64) }});
    try expectValue(.{ .f64 = 2.5 }, .abs, &.{.{ .f64 = -2.5 }});
    try expectValue(.{ .u64 = 7 }, .abs, &.{.{ .u64 = 7 }});
    try expectValue(.{ .i64 = -2 }, .min, &.{ .{ .i64 = 5 }, .{ .i64 = -2 } });
    try expectValue(.{ .string = "b" }, .max, &.{ .{ .string = "a" }, .{ .string = "b" } });
    try expectValue(.{ .f64 = 8 }, .pow, &.{ .{ .i64 = 2 }, .{ .f64 = 3 } });
    try expectValue(null, .pow, &.{ .{ .f64 = 0 }, .{ .f64 = -1 } });
    try expectValue(null, .pow, &.{ .{ .f64 = -8 }, .{ .f64 = 0.5 } });
    try expectValue(.{ .f64 = std.math.pi / 2.0 }, .atan2, &.{ .{ .f64 = 1 }, .{ .f64 = 0 } });
}

test "math builtins over columns: one dispatch per batch, every row" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const left = [_]i64{ -3, std.math.minInt(i64), 4, -1 };
    const right = [_]i64{ 1, 2, 3, 4 };
    var buffer = try kernels.Buffer.init(a, &.{ .i64, .f64 }, left.len);
    const scratch = try Scratch.init(a, 2, left.len);
    var defined: [left.len]bool = @splat(true);
    const output = buffer.batch(left.len).columns;
    try std.testing.expectEqual(1, try apply(.abs, &.{.{ .column = .{ .i64 = &left } }}, output[0], &defined, scratch, a));
    try std.testing.expectEqualSlices(i64, &.{ 3, 0, 4, 1 }, output[0].i64);
    try std.testing.expectEqualSlices(bool, &.{ true, false, true, true }, &defined);
    @memset(&defined, true);
    try std.testing.expectEqual(0, try apply(.max, &.{ .{ .column = .{ .i64 = &left } }, .{ .column = .{ .i64 = &right } } }, output[0], &defined, scratch, a));
    try std.testing.expectEqualSlices(i64, &.{ 1, 2, 4, 4 }, output[0].i64);
    try std.testing.expectEqual(0, try apply(.pow, &.{ .{ .column = .{ .i64 = &right } }, .{ .constant = .{ .i64 = 2 } } }, output[1], &defined, scratch, a));
    try std.testing.expectEqualSlices(f64, &.{ 1, 4, 9, 16 }, output[1].f64);
}

test "string builtins count code points" {
    try expectValue(.{ .i64 = 3 }, .length, &.{.{ .string = "é😀a" }});
    try expectValue(.{ .string = "north depot é" }, .lower, &.{.{ .string = "NORTH Depot é" }});
    try expectValue(.{ .string = "ABC" }, .upper, &.{.{ .string = "aBc" }});
    try expectValue(.{ .string = "a b" }, .trim, &.{.{ .string = " \t a b\r\n" }});
    try expectValue(.{ .string = "a-b-c" }, .concat, &.{ .{ .string = "a-" }, .{ .string = "b" }, .{ .string = "-c" } });
    try expectValue(.{ .string = "😀a" }, .substring, &.{ .{ .string = "é😀ab" }, .{ .i64 = 1 }, .{ .i64 = 2 } });
    try expectValue(.{ .string = "b" }, .substring, &.{ .{ .string = "ab" }, .{ .i64 = 1 }, .{ .i64 = 10 } });
    try expectValue(.{ .string = "" }, .substring, &.{ .{ .string = "ab" }, .{ .i64 = 2 }, .{ .i64 = 1 } });
    try expectValue(null, .substring, &.{ .{ .string = "ab" }, .{ .i64 = 3 }, .{ .i64 = 1 } });
    try expectValue(null, .substring, &.{ .{ .string = "ab" }, .{ .i64 = -1 }, .{ .i64 = 1 } });
    try expectValue(null, .substring, &.{ .{ .string = "ab" }, .{ .i64 = 0 }, .{ .i64 = -1 } });
    try expectValue(.{ .string = "a+b+" }, .replace, &.{ .{ .string = "a--b--" }, .{ .string = "--" }, .{ .string = "+" } });
    try expectValue(.{ .string = "ab" }, .replace, &.{ .{ .string = "ab" }, .{ .string = "" }, .{ .string = "x" } });
    try expectValue(.{ .string = "b" }, .split_part, &.{ .{ .string = "a,b,,c" }, .{ .string = "," }, .{ .i64 = 1 } });
    try expectValue(.{ .string = "" }, .split_part, &.{ .{ .string = "a,b,,c" }, .{ .string = "," }, .{ .i64 = 2 } });
    try expectValue(null, .split_part, &.{ .{ .string = "a,b" }, .{ .string = "," }, .{ .i64 = 2 } });
    try expectValue(null, .split_part, &.{ .{ .string = "a,b" }, .{ .string = "" }, .{ .i64 = 0 } });
}

test "parsing and formatting values" {
    try expectValue(.{ .i64 = -42 }, .parse_i64, &.{.{ .string = "-42" }});
    try expectValue(null, .parse_i64, &.{.{ .string = " 42" }});
    try expectValue(null, .parse_i64, &.{.{ .string = "1_000" }});
    try expectValue(null, .parse_i64, &.{.{ .string = "9223372036854775808" }});
    try expectValue(.{ .f64 = 1.5e3 }, .parse_f64, &.{.{ .string = "1.5e3" }});
    try expectValue(null, .parse_f64, &.{.{ .string = "inf" }});
    try expectValue(null, .parse_f64, &.{.{ .string = "1e999" }});
    try expectValue(null, .parse_f64, &.{.{ .string = "" }});
    try expectValue(.{ .string = "-7" }, .to_string, &.{.{ .i32 = -7 }});
    try expectValue(.{ .string = "2.5" }, .to_string, &.{.{ .f64 = 2.5 }});
    try expectValue(.{ .string = "3" }, .to_string, &.{.{ .f64 = 3 }});
    try expectValue(.{ .string = "true" }, .to_string, &.{.{ .bool = true }});
}

test "dates are day numbers" {
    try expectValue(.{ .i64 = 0 }, .parse_date, &.{.{ .string = "1970-01-01" }});
    try expectValue(.{ .i64 = 20784 }, .parse_date, &.{.{ .string = "2026-11-27" }});
    try expectValue(null, .parse_date, &.{.{ .string = "2026-02-29" }});
    try expectValue(.{ .i64 = 11016 }, .parse_date, &.{.{ .string = "2000-02-29" }});
    try expectValue(null, .parse_date, &.{.{ .string = "2026-1-27" }});
    try expectValue(null, .parse_date, &.{.{ .string = "0000-01-01" }});
    try expectValue(.{ .string = "2026-11-27" }, .format_date, &.{.{ .i64 = 20784 }});
    try expectValue(.{ .string = "0001-01-01" }, .format_date, &.{.{ .i64 = min_day }});
    try expectValue(null, .format_date, &.{.{ .i64 = max_day + 1 }});
    try expectValue(.{ .i64 = 20784 }, .make_date, &.{ .{ .i64 = 2026 }, .{ .i64 = 11 }, .{ .i64 = 27 } });
    try expectValue(null, .make_date, &.{ .{ .i64 = 2026 }, .{ .i64 = 13 }, .{ .i64 = 1 } });
    try expectValue(.{ .i64 = 2026 }, .year, &.{.{ .i64 = 20784 }});
    try expectValue(.{ .i64 = 11 }, .month, &.{.{ .i64 = 20784 }});
    try expectValue(.{ .i64 = 27 }, .day, &.{.{ .i64 = 20784 }});
    // 2026-11-27 is a Friday, day 331 of its year.
    try expectValue(.{ .i64 = 5 }, .weekday, &.{.{ .i64 = 20784 }});
    try expectValue(.{ .i64 = 331 }, .day_of_year, &.{.{ .i64 = 20784 }});
    try expectValue(.{ .i64 = 48 }, .iso_week, &.{.{ .i64 = 20784 }});
    // 2027-01-01 (a Friday) is in week 53 of ISO year 2026.
    try expectValue(.{ .i64 = 53 }, .iso_week, &.{.{ .i64 = 20819 }});
    try expectValue(.{ .i64 = 2026 }, .iso_year, &.{.{ .i64 = 20819 }});
    // 2024-12-30 (a Monday) starts week 1 of ISO year 2025.
    try expectValue(.{ .i64 = 1 }, .iso_week, &.{.{ .i64 = 20087 }});
    try expectValue(.{ .i64 = 2025 }, .iso_year, &.{.{ .i64 = 20087 }});
}

test "dates round-trip over the whole range" {
    var days: i64 = min_day;
    while (days <= max_day) : (days += 1) {
        const civil = civilFromDays(days);
        try std.testing.expectEqual(days, daysFromCivil(civil.year, civil.month, civil.day));
        try std.testing.expect(civil.day <= daysInMonth(civil.year, civil.month));
    }
}
