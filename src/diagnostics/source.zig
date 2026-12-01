//! Source excerpts shared by parser and analyzer diagnostics. Borrows all text.
const std = @import("std");

pub fn render(out: *std.Io.Writer, path: []const u8, source: []const u8, start_offset: usize, end_offset: usize, message: []const u8, color: bool) !void {
    try renderLabel(out, path, source, start_offset, end_offset, message, color, .err);
}

pub fn renderNote(out: *std.Io.Writer, path: []const u8, source: []const u8, start_offset: usize, end_offset: usize, message: []const u8, color: bool) !void {
    try renderLabel(out, path, source, start_offset, end_offset, message, color, .note);
}

pub fn renderWarning(out: *std.Io.Writer, path: []const u8, source: []const u8, start_offset: usize, end_offset: usize, message: []const u8, color: bool) !void {
    try renderLabel(out, path, source, start_offset, end_offset, message, color, .warning);
}

/// Structured analyzer diagnostics borrow AIR-owned notes; the renderer only
/// borrows source while printing, so retained diagnostics need no source buffer.
pub fn renderDiagnostic(out: *std.Io.Writer, path: []const u8, source: []const u8, diagnostic: anytype, color: bool) !void {
    try render(out, path, source, diagnostic.location.start, diagnostic.location.end, diagnostic.message, color);
    for (diagnostic.notes) |note| try renderLabel(out, path, source, note.location.start, note.location.end, note.message, color, .note);
    if (diagnostic.help) |help| try out.print("help: {s}\n", .{help});
}

fn renderLabel(out: *std.Io.Writer, path: []const u8, source: []const u8, start_offset: usize, end_offset: usize, message: []const u8, color: bool, kind: enum { err, note, warning }) !void {
    const start = @min(start_offset, source.len);
    const end = @max(start, @min(end_offset, source.len));
    var line: usize = 1;
    var line_start: usize = 0;
    for (source[0..start], 0..) |ch, i| if (ch == '\n') {
        line += 1;
        line_start = i + 1;
    };
    const line_end = std.mem.indexOfScalarPos(u8, source, start, '\n') orelse source.len;
    const red = if (!color) "" else switch (kind) {
        .err => "\x1b[1;31m",
        .note => "\x1b[1;36m",
        .warning => "\x1b[1;33m",
    };
    const reset = if (color) "\x1b[0m" else "";
    try out.print("{s}:{d}:{d}: {s}{s}:{s} {s}\n", .{ path, line, start - line_start + 1, red, switch (kind) {
        .err => "error",
        .note => "note",
        .warning => "warning",
    }, reset, message });
    var number: [32]u8 = undefined;
    const label = try std.fmt.bufPrint(&number, "{d}", .{line});
    try out.splatByteAll(' ', label.len);
    try out.writeAll(" |\n");
    try out.print("{s} | ", .{label});
    var column: usize = 0;
    for (source[line_start..line_end], line_start..) |ch, i| {
        if (i == start) try out.writeAll(red);
        if (i == end) try out.writeAll(reset);
        if (ch == '\t') {
            const spaces = 4 - column % 4;
            try out.splatByteAll(' ', spaces);
            column += spaces;
        } else if (ch != '\r') {
            try out.writeByte(ch);
            if (ch & 0xc0 != 0x80) column += 1;
        }
    }
    try out.writeAll(reset);
    try out.writeByte('\n');
    const prefix = width(source[line_start..start], 0);
    const marked = width(source[start..@min(end, line_end)], prefix);
    try out.splatByteAll(' ', label.len);
    try out.writeAll(" | ");
    try out.splatByteAll(' ', prefix);
    try out.print("{s}^", .{red});
    try out.splatByteAll('~', @max(1, marked) - 1);
    try out.writeAll(reset);
    if (end > line_end) try out.writeAll(" (continues on next line)");
    try out.writeByte('\n');
}

fn width(text: []const u8, initial: usize) usize {
    var col = initial;
    for (text) |ch| {
        if (ch == '\t') col += 4 - col % 4 else if (ch != '\r' and ch & 0xc0 != 0x80) col += 1;
    }
    return col - initial;
}

test "source diagnostic expands tabs and marks EOF without ANSI when redirected" {
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try render(&out.writer, "model.neon", "\tbad\r\n", 1, 4, "unknown name", false);
    try std.testing.expectEqualStrings("model.neon:1:2: error: unknown name\n  |\n1 |     bad\n  |     ^~~\n", out.written());
    var eof: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer eof.deinit();
    try render(&eof.writer, "empty.neon", "", 0, 0, "expected declaration", true);
    try std.testing.expect(std.mem.indexOf(u8, eof.written(), "\x1b[1;31m^") != null);
}
