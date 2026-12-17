//! Aligned text tables: the default `query` output, and how snapshot tests
//! show relations, so both read the same.
//!
//!     taken:
//!     k | size
//!     --+-----
//!     0 | 1
//!     (1 row)

const std = @import("std");
const assert = std.debug.assert;
const types = @import("types.zig");
const Relation = @import("storage/Relation.zig");
const snaptest = @import("testing/snaptest.zig");
const Allocator = std.mem.Allocator;
const Value = types.Value;

/// Bound displayed text without splitting a UTF-8 character.
pub fn clip(a: Allocator, text: []const u8, max_bytes: usize) ![]const u8 {
    if (text.len <= max_bytes) return text;
    assert(max_bytes >= "...".len);
    const edge = (max_bytes - "...".len) / 2;
    var end = edge;
    while (end > 0 and text[end] & 0xc0 == 0x80) end -= 1;
    var start = text.len - edge;
    while (start < text.len and text[start] & 0xc0 == 0x80) start += 1;
    return std.mem.concat(a, u8, &.{ text[0..end], "...", text[start..] });
}

pub const Options = struct {
    /// Print floats with this many significant digits (rounded) instead of
    /// the shortest exact representation.
    significant_digits: ?u8 = null,
};

/// Text of one cell; strings verbatim but for control characters (see
/// `escapeControl`). Allocated in `a`, or static.
pub fn cell(a: Allocator, value: Value, options: Options) Allocator.Error![]const u8 {
    return switch (value) {
        inline .u8, .u32, .u64, .u128, .i32, .i64 => |v| std.fmt.allocPrint(a, "{d}", .{v}),
        inline .f32, .f64 => |v| {
            var out: std.Io.Writer.Allocating = .init(a);
            writeFloat(&out.writer, v, options.significant_digits) catch return error.OutOfMemory;
            return out.written();
        },
        .bool => |v| if (v) "true" else "false",
        .string => |text| escapeControl(a, text),
    };
}

/// `text` with each control character written as an escape (`\n`, `\r`,
/// `\t`, else `\xHH`), so a line break in a value cannot break a table's
/// rows. Allocated in `a`.
pub fn escapeControl(a: Allocator, text: []const u8) Allocator.Error![]const u8 {
    const control = for (text) |byte| {
        if (std.ascii.isControl(byte)) break true;
    } else false;
    if (!control) return a.dupe(u8, text);
    var out: std.Io.Writer.Allocating = try .initCapacity(a, text.len + 8);
    for (text) |byte| {
        const written = switch (byte) {
            '\n' => out.writer.writeAll("\\n"),
            '\r' => out.writer.writeAll("\\r"),
            '\t' => out.writer.writeAll("\\t"),
            else => if (std.ascii.isControl(byte)) out.writer.print("\\x{x:0>2}", .{byte}) else out.writer.writeByte(byte),
        };
        written catch return error.OutOfMemory;
    }
    return out.written();
}

/// Shortest representation (see `writeShortest`), optionally of the value
/// rounded to `significant_digits` (so 5.0 still prints as 5).
pub fn writeFloat(writer: *std.Io.Writer, value: anytype, significant_digits: ?u8) std.Io.Writer.Error!void {
    const wide: f64 = value;
    const digits = significant_digits orelse return writeShortest(writer, value);
    assert(digits > 0);
    var buffer: [64]u8 = undefined;
    var rounded: std.Io.Writer = .fixed(&buffer);
    rounded.printFloat(wide, .{ .mode = .scientific, .precision = digits - 1 }) catch return writeShortest(writer, wide);
    const parsed = std.fmt.parseFloat(f64, rounded.buffered()) catch wide;
    try writeShortest(writer, parsed);
}

/// The shortest text that reads back as `value`: in decimal notation, or in
/// scientific notation from magnitude 1e21 and below 1e-6 (as JavaScript
/// prints numbers), so 1e300 is not 301 digits. Negative zero prints as 0.
/// Both notations are valid CSV and JSON numbers.
fn writeShortest(writer: *std.Io.Writer, value: anytype) std.Io.Writer.Error!void {
    if (value == 0) return writer.writeByte('0');
    const magnitude = @abs(value);
    if (magnitude >= 1e21 or magnitude < 1e-6) return writer.print("{e}", .{value});
    try writer.print("{d}", .{value});
}

/// Columns `text` takes in a terminal: its code points (one each), or its
/// bytes if it is not UTF-8.
fn displayWidth(text: []const u8) usize {
    return std.unicode.utf8CountCodepoints(text) catch text.len;
}

/// The header, a rule, and one line per row of `cells` (row-major,
/// `columns.len` per row), each column padded to its widest text. A table
/// without columns prints nothing.
pub fn write(a: Allocator, out: *std.Io.Writer, columns: []const []const u8, cells: []const []const u8) !void {
    const width = columns.len;
    if (width == 0) return;
    assert(cells.len % width == 0);
    const widths = try a.alloc(usize, width);
    defer a.free(widths);
    for (widths, columns) |*w, name| w.* = displayWidth(name);
    for (cells, 0..) |text, i| widths[i % width] = @max(widths[i % width], displayWidth(text));
    try line(out, columns, widths);
    for (widths, 0..) |w, col| {
        if (col != 0) try out.writeAll("-+-");
        try out.splatByteAll('-', w);
    }
    try out.writeByte('\n');
    var row: usize = 0;
    while (row < cells.len) : (row += width) try line(out, cells[row..][0..width], widths);
}

/// The row count closing a table: `(1 row)`, `(3 rows)`.
pub fn footer(out: *std.Io.Writer, rows: usize) !void {
    try out.print("({d} row{s})\n", .{ rows, if (rows == 1) "" else "s" });
}

/// `title:`, then `relation` as a table in its sorted order, then its row
/// count. `columns` names the relation's columns.
pub fn writeRelation(a: Allocator, out: *std.Io.Writer, title: []const u8, columns: []const []const u8, relation: *const Relation, options: Options) !void {
    assert(relation.sorted_unique);
    assert(columns.len == relation.schema.len);
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const scratch = arena.allocator();
    const width = columns.len;
    const cells = try scratch.alloc([]const u8, relation.row_count * width);
    for (0..relation.row_count) |row| for (0..width) |col| {
        cells[row * width + col] = try cell(scratch, relation.value(row, col), options);
    };
    try out.print("{s}:\n", .{title});
    try write(scratch, out, columns, cells);
    try footer(out, relation.row_count);
}

fn line(out: *std.Io.Writer, texts: []const []const u8, widths: []const usize) !void {
    assert(texts.len == widths.len);
    for (texts, widths, 0..) |text, w, col| {
        if (col != 0) try out.writeAll(" | ");
        try out.writeAll(text);
        if (col + 1 != texts.len) try out.splatByteAll(' ', w - displayWidth(text));
    }
    try out.writeByte('\n');
}

test "relations print as aligned tables with a row count" {
    const a = std.testing.allocator;
    var relation = try Relation.init(a, &.{ .string, .f64 });
    defer relation.deinit(a);
    try relation.appendRow(a, &.{ .{ .string = "widget" }, .{ .f64 = 1.0 / 3.0 } });
    try relation.appendRow(a, &.{ .{ .string = "a" }, .{ .f64 = -0.0 } });
    try relation.appendRow(a, &.{ .{ .string = "Zürich" }, .{ .f64 = 1e300 } });
    try relation.appendRow(a, &.{ .{ .string = "line\nbreak\x01" }, .{ .f64 = -2.5e-7 } });
    try relation.sortAndDeduplicate(a);
    var empty = try Relation.init(a, &.{});
    defer empty.deinit(a);
    try empty.appendRow(a, &.{});
    try empty.sortAndDeduplicate(a);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    try writeRelation(a, &out.writer, "cost", &.{ "item", "c" }, &relation, .{ .significant_digits = 4 });
    try writeRelation(a, &out.writer, "unit", &.{}, &empty, .{});
    try snaptest.snap(@src(),
        \\cost:
        \\item            | c
        \\----------------+--------
        \\Zürich          | 1e300
        \\a               | 0
        \\line\nbreak\x01 | -2.5e-7
        \\widget          | 0.3333
        \\(4 rows)
        \\unit:
        \\(1 row)
        \\
    ).diff(out.written());
}
