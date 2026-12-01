//! Fuzzing of CSV inputs, without the Lean oracle: part of
//! `zig build test-fuzz-engine`.
//!
//! Every drawn text is read by `csv.parse` and by `Reference`, a reader
//! written independently from the format described in `connector/csv.zig`
//! (RFC 4180 quoting, LF or CRLF, blank lines skipped, a leading byte order
//! mark, unquoted fields and typed cells trimmed of spaces and tabs, a
//! record that repeats an earlier one rejected, a first line that reads as
//! data rejected). They must agree on the
//! distinct rows, or on the error: malformed text or a field count (line),
//! or a cell that does not read as its type (line and column).
//!
//! Texts: tables of edge values written in a drawn dialect (quoting, CRLF,
//! padding, blank lines, unread columns), sometimes very wide (up to 3000
//! columns), long (up to 20000 rows) or with long fields (up to 70 KB), read
//! with their written types or with other ones; the same with a targeted
//! defect (an unterminated or stray quote, a lone carriage return, a missing
//! or extra field, invalid UTF-8, a NUL byte, a byte order mark past the
//! start, an empty file, a header only); random edits of a valid text; and
//! arbitrary bytes.
//!
//! End to end, a third of the texts are files of a model's CSV source: the
//! header (`csv.header`, which reads a growing prefix) must be the
//! reference's first record, analysis and the input snapshot must accept
//! exactly the texts the reference reads, and evaluation (at several batch
//! sizes and small disk buffers) must give the reference's rows and their
//! count by a reducer.
//!
//! Triage a failure: run with CSV_FAILURES=<dir>, then
//!   CSV_CASE=<dir>/<hash> zig build test-fuzz-engine -Dtest-filter='fuzz csv replays a saved case'
//! (run the test binary directly to rerun it: `zig build` caches passing runs).
const std = @import("std");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Ast = @import("../language/Ast.zig");
const Air = @import("../language/Air.zig");
const Plan = @import("../planning/Plan.zig");
const Relation = @import("../storage/Relation.zig");
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const NativeDatabase = @import("../evaluation/Database.zig");
const Evaluator = @import("../evaluation/evaluator.zig");
const Inputs = @import("../connector/Inputs.zig");
const csv = @import("../connector/csv.zig");
const external = @import("../connector/external.zig");
const text_table = @import("../text_table.zig");
const types = @import("../types.zig");
const Smith = std.testing.Smith;

const render_options: text_table.Options = .{ .significant_digits = 17 };
const column_types = [_]types.Type{ .string, .string, .bool, .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 };
const strings = [_][]const u8{ "a", "b", "", " a ", "a,b", "\"q\"", "line\nbreak", "cr\r\nlf", "é", "日本", "true", "1", "_", "a\"\"b", " 7 ", "1e3", "\t" };

/// Draws: every choice takes a full u64 and reduces it, so any bytes are
/// meaningful (see `differential_fuzz.Generator.draw`).
const Draw = struct {
    smith: *Smith,

    fn below(d: Draw, n: u64) u64 {
        assert(n > 0);
        return d.smith.value(u64) % n;
    }

    fn coin(d: Draw) bool {
        return d.below(2) == 1;
    }

    /// True about once in `n` draws.
    fn rarely(d: Draw, n: u64) bool {
        return d.below(n) == 0;
    }

    fn range(d: Draw, low: u64, high: u64) u64 {
        return low + d.below(high - low + 1);
    }
};

// ---------------------------------------------------------------------------
// The reference reader.

const Failure = struct {
    kind: enum { malformed, invalid },
    line: usize,
    column: ?u32 = null,
};

/// The format of `connector/csv.zig`, read one byte at a time: a record is
/// fields separated by `,` and ended by LF, CRLF or the end of the text; a
/// quoted field holds anything but a lone `"` (`""` is one quote) and must
/// be followed by a separator; lines with no bytes are skipped. Lines count
/// LF bytes, also inside quoted fields.
const Reference = struct {
    text: []const u8,
    pos: usize = 0,
    line: usize = 1,

    fn init(text: []const u8) Reference {
        const bom = "\xEF\xBB\xBF";
        return .{ .text = if (std.mem.startsWith(u8, text, bom)) text[bom.len..] else text };
    }

    /// The next record's fields (in `a`) and its first line; null at the end.
    fn next(r: *Reference, a: Allocator) !?struct { fields: []const []const u8, line: usize } {
        // Skip empty lines.
        while (r.pos < r.text.len) {
            if (r.text[r.pos] == '\n') {
                r.pos += 1;
                r.line += 1;
            } else if (r.text[r.pos] == '\r' and r.pos + 1 < r.text.len and r.text[r.pos + 1] == '\n') {
                r.pos += 2;
                r.line += 1;
            } else break;
        }
        if (r.pos >= r.text.len) return null;
        const start_line = r.line;
        var fields: std.ArrayList([]const u8) = .empty;
        while (true) {
            var value: std.ArrayList(u8) = .empty;
            const quoted = r.pos < r.text.len and r.text[r.pos] == '"';
            if (quoted) {
                r.pos += 1;
                while (true) {
                    if (r.pos >= r.text.len) return error.Malformed;
                    const c = r.text[r.pos];
                    if (c == '"') {
                        if (r.pos + 1 < r.text.len and r.text[r.pos + 1] == '"') {
                            try value.append(a, '"');
                            r.pos += 2;
                            continue;
                        }
                        r.pos += 1;
                        break;
                    }
                    if (c == '\n') r.line += 1;
                    try value.append(a, c);
                    r.pos += 1;
                }
                if (r.pos < r.text.len and !(r.text[r.pos] == ',' or r.text[r.pos] == '\n' or r.text[r.pos] == '\r')) return error.Malformed;
            } else {
                while (r.pos < r.text.len) {
                    const c = r.text[r.pos];
                    if (c == ',' or c == '\n' or c == '\r') break;
                    if (c == '"') return error.Malformed;
                    try value.append(a, c);
                    r.pos += 1;
                }
            }
            // Unquoted text is trimmed of spaces and tabs; a quoted field
            // keeps them.
            try fields.append(a, if (quoted) value.items else std.mem.trim(u8, value.items, " \t"));
            if (r.pos >= r.text.len) break;
            const c = r.text[r.pos];
            if (c == ',') {
                r.pos += 1;
                continue;
            }
            if (c == '\n') {
                r.pos += 1;
                r.line += 1;
                break;
            }
            assert(c == '\r');
            if (r.pos + 1 >= r.text.len or r.text[r.pos + 1] != '\n') return error.Malformed;
            r.pos += 2;
            r.line += 1;
            break;
        }
        return .{ .fields = fields.items, .line = start_line };
    }
};

/// A cell read as `ty`: strings as written (valid UTF-8), others trimmed of
/// spaces and tabs; numbers in base 10, floats finite.
fn referenceCell(ty: types.Type, text: []const u8) ?types.Value {
    const trimmed = std.mem.trim(u8, text, " \t");
    return switch (ty) {
        .string => if (std.unicode.utf8ValidateSlice(text)) .{ .string = text } else null,
        .bool => if (std.ascii.eqlIgnoreCase(trimmed, "true")) .{ .bool = true } else if (std.ascii.eqlIgnoreCase(trimmed, "false")) .{ .bool = false } else null,
        inline .u8, .u32, .u64, .u128, .i32, .i64 => |t| @unionInit(types.Value, @tagName(t), std.fmt.parseInt(types.Type.Native(t), trimmed, 10) catch return null),
        inline .f32, .f64 => |t| blk: {
            const x = std.fmt.parseFloat(types.Type.Native(t), trimmed) catch return null;
            if (!std.math.isFinite(x)) return null;
            break :blk @unionInit(types.Value, @tagName(t), x);
        },
        .unknown => unreachable,
    };
}

const Expected = union(enum) {
    /// Distinct rows, rendered, and how many.
    rows: struct { text: []const u8, count: usize },
    failure: Failure,
};

/// What reading `text` as `source` must give.
fn expect(gpa: Allocator, a: Allocator, text: []const u8, source: external.Source, names: []const []const u8) !Expected {
    var reader: Reference = .init(text);
    const header = (reader.next(a) catch return .{ .failure = .{ .kind = .malformed, .line = reader.line } }) orelse
        return .{ .failure = .{ .kind = .malformed, .line = 1 } };
    // A first line whose typed cells all read as their types is data: the
    // file has no header. Strings say nothing, so they are not asked.
    if (header.fields.len == source.width) {
        var typed: ?u32 = null;
        const data = for (source.columns, source.types) |column, ty| {
            if (ty == .string) continue;
            if (referenceCell(ty, header.fields[column]) == null) break false;
            if (typed == null) typed = column;
        } else typed != null;
        if (data) return .{ .failure = .{ .kind = .malformed, .line = 1, .column = typed } };
    }
    var relation = try Relation.init(gpa, source.types);
    defer relation.deinit(gpa);
    const row = try a.alloc(types.Value, source.columns.len);
    // The records read so far, each as its fields joined by a byte no field
    // boundary is confused with: a record that repeats one is malformed.
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    while (true) {
        const record = (reader.next(a) catch return .{ .failure = .{ .kind = .malformed, .line = reader.line } }) orelse break;
        var joined: std.ArrayList(u8) = .empty;
        for (record.fields) |text_field| {
            try joined.print(a, "{d}:", .{text_field.len});
            try joined.appendSlice(a, text_field);
        }
        if ((try seen.fetchPut(a, joined.items, {})) != null) return .{ .failure = .{ .kind = .malformed, .line = record.line } };
        if (record.fields.len != source.width) return .{ .failure = .{ .kind = .malformed, .line = record.line } };
        for (row, source.columns, source.types) |*value, column, ty| {
            value.* = referenceCell(ty, record.fields[column]) orelse return .{ .failure = .{ .kind = .invalid, .line = record.line, .column = column } };
        }
        try relation.appendRow(gpa, row);
    }
    try relation.sortAndDeduplicate(gpa);
    return .{ .rows = .{ .text = try render(a, &relation, names), .count = relation.row_count } };
}

/// The header (first record) the reference reads, or null when it reads
/// none.
fn expectHeader(a: Allocator, text: []const u8) !?[]const []const u8 {
    var reader: Reference = .init(text);
    const record = (reader.next(a) catch return null) orelse return null;
    return record.fields;
}

fn render(a: Allocator, relation: *const Relation, names: []const []const u8) ![]const u8 {
    var out: std.Io.Writer.Allocating = .init(a);
    try text_table.writeRelation(a, &out.writer, "t", names, relation, render_options);
    return out.written();
}

// ---------------------------------------------------------------------------
// Texts.

fn typedValue(d: Draw, a: Allocator, ty: types.Type) !types.Value {
    return switch (ty) {
        .string => .{ .string = if (d.rarely(30)) try longString(d, a) else strings[d.below(strings.len)] },
        .bool => .{ .bool = d.coin() },
        inline .u8, .u32, .u64, .u128, .i32, .i64 => |t| blk: {
            const T = types.Type.Native(t);
            const edges = [_]T{ 0, 1, 2, std.math.maxInt(T), std.math.maxInt(T) - 1, std.math.minInt(T), std.math.minInt(T) +| 1, 10, 100 };
            const v: T = if (d.coin()) edges[d.below(edges.len)] else @bitCast(@as(@Int(.unsigned, @bitSizeOf(T)), @truncate(@as(u128, d.smith.value(u64)) * if (d.coin()) d.smith.value(u64) else 1)));
            break :blk @unionInit(types.Value, @tagName(t), v);
        },
        inline .f32, .f64 => |t| blk: {
            const T = types.Type.Native(t);
            const edges = [_]T{ 0.0, -0.0, 0.1, -2.5, 1e-30, std.math.floatMax(T), -std.math.floatMax(T), std.math.floatTrueMin(T), std.math.floatMin(T), 16777217.0, 1.0 / 3.0 };
            var v: T = if (d.coin()) edges[d.below(edges.len)] else @bitCast(@as(@Int(.unsigned, @bitSizeOf(T)), @truncate(d.smith.value(u64))));
            if (!std.math.isFinite(v)) v = 1.5;
            break :blk @unionInit(types.Value, @tagName(t), v);
        },
        .unknown => unreachable,
    };
}

/// A string of up to 70 KB of a repeated pattern, separators included.
fn longString(d: Draw, a: Allocator) ![]const u8 {
    const patterns = [_][]const u8{ "x", "ab,", "\"", "a\nb", "é日", "\r\n", " " };
    const pattern = patterns[d.below(patterns.len)];
    const length = d.range(1, 70_000);
    const out = try a.alloc(u8, length - length % pattern.len + pattern.len);
    for (0..out.len / pattern.len) |i| @memcpy(out[i * pattern.len ..][0..pattern.len], pattern);
    return out;
}

/// The cell spelling a value: padded numbers, signs and leading zeros,
/// booleans in any case, shortest round-trip floats.
fn cell(d: Draw, a: Allocator, v: types.Value) ![]const u8 {
    const text = switch (v) {
        .string => |s| return s,
        .bool => |b| blk: {
            const word = try a.dupe(u8, if (b) "true" else "false");
            for (word) |*c| if (d.coin()) {
                c.* = std.ascii.toUpper(c.*);
            };
            break :blk word;
        },
        inline .u8, .u32, .u64, .u128, .i32, .i64 => |n| blk: {
            const sign: []const u8 = if (n >= 0 and d.rarely(6)) "+" else "";
            const zeros: []const u8 = if (n >= 0 and d.rarely(6)) "00" else "";
            break :blk try std.fmt.allocPrint(a, "{s}{s}{d}", .{ sign, zeros, n });
        },
        inline .f32, .f64 => |x| if (d.coin()) try std.fmt.allocPrint(a, "{e}", .{x}) else try std.fmt.allocPrint(a, "{d}", .{x}),
    };
    if (!d.rarely(4)) return text;
    return std.fmt.allocPrint(a, "{s}{s}{s}", .{ if (d.coin()) " " else "", text, if (d.coin()) "\t" else "" });
}

fn field(d: Draw, out: *std.Io.Writer, text: []const u8, only: bool) !void {
    const special = text.len == 0 and only or std.mem.indexOfAny(u8, text, ",\"\r\n") != null;
    if (!special and !d.rarely(4)) return out.writeAll(text);
    try out.writeByte('"');
    for (text) |c| {
        if (c == '"') try out.writeByte('"');
        try out.writeByte(c);
    }
    try out.writeByte('"');
}

/// A table written as CSV and how a model reads it (`source`: the read
/// columns, with the written types or other ones).
fn table(d: Draw, a: Allocator) !struct { text: []const u8, source: external.Source } {
    const many_columns = d.rarely(20);
    const many_rows = !many_columns and d.rarely(25);
    const read: usize = if (many_columns) d.range(100, 3000) else d.range(1, 4);
    const written = try a.alloc(types.Type, read);
    for (written) |*ty| ty.* = column_types[d.below(column_types.len)];
    // Columns in the file, with unread ones among them.
    const columns = try a.alloc(u32, read);
    var width: u32 = 0;
    for (columns) |*column| {
        width += @intCast(d.below(3) / 2);
        column.* = width;
        width += 1;
    }
    if (d.rarely(3)) width += 1;
    const rows: usize = if (many_rows) d.range(2000, 20000) else if (many_columns) d.range(0, 4) else d.below(24);

    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    const newline: []const u8 = if (d.coin()) "\r\n" else "\n";
    if (d.rarely(4)) try w.writeAll("\xEF\xBB\xBF");
    if (d.rarely(6)) try w.writeAll(newline);
    for (0..width) |column| {
        if (column != 0) try w.writeByte(',');
        const name = if (d.rarely(20)) try std.fmt.allocPrint(a, "{s}{d}", .{ try longString(d, a), column }) else try std.fmt.allocPrint(a, "{s}{d}", .{ if (d.rarely(5)) "col, " else "c", column });
        try field(d, w, name, width == 1);
    }
    var previous = false;
    const values = try a.alloc(types.Value, read);
    for (0..rows) |_| {
        try w.writeAll(newline);
        if (d.rarely(8)) try w.writeAll(newline);
        // Repeat the previous row now and then: reading keeps distinct rows.
        if (!previous or !d.rarely(5)) {
            for (values, written) |*v, ty| v.* = try typedValue(d, a, ty);
            previous = true;
        }
        var next: usize = 0;
        for (0..width) |column| {
            if (column != 0) try w.writeByte(',');
            if (next < columns.len and columns[next] == column) {
                try field(d, w, try cell(d, a, values[next]), width == 1);
                next += 1;
            } else try field(d, w, strings[d.below(strings.len)], width == 1);
        }
    }
    if (d.coin()) try w.writeAll(newline);
    const declared = try a.dupe(types.Type, written);
    if (d.rarely(3)) for (declared) |*ty| {
        if (d.coin()) ty.* = column_types[d.below(column_types.len)];
    };
    return .{ .text = out.written(), .source = .{ .table = "csv://t", .width = width, .columns = columns, .types = declared } };
}

/// The text with a defect the format usually rejects (the reference
/// decides).
fn defect(d: Draw, a: Allocator, text: []const u8) ![]const u8 {
    const at = d.below(text.len + 1);
    return switch (d.below(11)) {
        0 => insert(a, text, at, "\""), // a stray or unterminated quote
        1 => insert(a, text, at, "\r"), // a lone carriage return
        2 => insert(a, text, at, ","), // an extra field
        3 => if (std.mem.lastIndexOfScalar(u8, text[0..at], ',')) |i| std.mem.concat(a, u8, &.{ text[0..i], text[i + 1 ..] }) else text, // a missing field
        4 => insert(a, text, at, "\xff\xfe"), // invalid UTF-8
        5 => insert(a, text, at, "\x00"),
        6 => insert(a, text, at, "\xEF\xBB\xBF"), // a byte order mark past the start
        7 => "",
        8 => if (std.mem.indexOfScalar(u8, text, '\n')) |i| text[0..i] else text, // the header only
        9 => "\n\r\n\n",
        else => insert(a, text, at, "\"x\"y"), // text after a closing quote
    };
}

fn insert(a: Allocator, text: []const u8, at: usize, bytes: []const u8) ![]const u8 {
    return std.mem.concat(a, u8, &.{ text[0..at], bytes, text[at..] });
}

/// A few random edits.
fn mutate(d: Draw, a: Allocator, text: []const u8) ![]const u8 {
    var bytes: std.ArrayList(u8) = .empty;
    try bytes.appendSlice(a, text);
    const alphabet = ",\"\r\n \t0-+.e_xé\xff";
    for (0..1 + d.below(4)) |_| {
        const at = d.below(bytes.items.len + 1);
        const byte = alphabet[d.below(alphabet.len)];
        switch (d.below(3)) {
            0 => if (at < bytes.items.len) {
                bytes.items[at] = byte;
            },
            1 => try bytes.insert(a, at, byte),
            else => if (at < bytes.items.len) {
                _ = bytes.orderedRemove(at);
            },
        }
    }
    return bytes.items;
}

fn arbitrary(d: Draw, a: Allocator) ![]const u8 {
    const bytes = try a.alloc(u8, d.below(160));
    const alphabet = "a1,\"\r\n -.\xEF\xBB\xBF\t";
    for (bytes) |*byte| byte.* = if (d.rarely(8)) @truncate(d.smith.value(u64)) else alphabet[d.below(alphabet.len)];
    return bytes;
}

// ---------------------------------------------------------------------------
// Checks.

fn show(text: []const u8) void {
    if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_SHOW")) std.debug.print("--- csv\n{s}\n---\n", .{text});
}

fn one(smith: *Smith) !void {
    const gpa = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const d: Draw = .{ .smith = smith };
    const generated = try table(d, a);
    const text = switch (d.below(8)) {
        0, 1 => try defect(d, a, generated.text),
        2 => try mutate(d, a, generated.text),
        3 => try arbitrary(d, a),
        else => generated.text,
    };
    const end_to_end = d.rarely(3);
    checkText(gpa, a, d, text, generated.source, end_to_end) catch |err| {
        save(a, text, generated.source) catch |save_err| std.debug.print("could not save the case: {t}\n", .{save_err});
        return err;
    };
}

/// Checks one text read as `source`; see the file comment.
fn checkText(gpa: Allocator, a: Allocator, d: Draw, text: []const u8, source: external.Source, end_to_end: bool) !void {
    show(text);
    const names = try a.alloc([]const u8, source.columns.len);
    for (names, 0..) |*name, i| name.* = try std.fmt.allocPrint(a, "v{d}", .{i});
    errdefer std.debug.print("csv fuzz failure for {d} columns of {d}, declared {any}, text ({d} bytes):\n{s}\n", .{ source.columns.len, source.width, source.types[0..@min(source.types.len, 8)], text.len, text[0..@min(text.len, 2000)] });
    const want = try expect(gpa, a, text, source, names);
    try parses(gpa, a, text, source, names, want);
    if (end_to_end) try endToEnd(gpa, a, d, text, source, want);
}

/// Saves a failing case under `$CSV_FAILURES` or `.zig-cache/fuzz-failures/csv`
/// (named by the text's hash): `t.csv` and `schema.txt` (the width, then a line per read
/// column: its position and declared type). Fuzz inputs do not always
/// replay the same case; saved ones do (`CSV_CASE`).
fn save(a: Allocator, text: []const u8, source: external.Source) !void {
    const io = std.testing.io;
    // The fuzzer's test processes may not see the environment.
    const root = std.process.Environ.getAlloc(std.testing.environ, a, "CSV_FAILURES") catch ".zig-cache/fuzz-failures/csv";
    const path = try std.fmt.allocPrint(a, "{s}/{x:0>16}", .{ root, std.hash.Wyhash.hash(0, text) });
    var dir = try std.Io.Dir.cwd().createDirPathOpen(io, path, .{});
    defer dir.close(io);
    try dir.writeFile(io, .{ .sub_path = "t.csv", .data = text });
    var schema: std.Io.Writer.Allocating = .init(a);
    try schema.writer.print("{d}\n", .{source.width});
    for (source.columns, source.types) |column, ty| try schema.writer.print("{d} {t}\n", .{ column, ty });
    try dir.writeFile(io, .{ .sub_path = "schema.txt", .data = schema.written() });
    std.debug.print("saved to {s}\n", .{path});
}

/// A case saved by `save`.
fn load(a: Allocator, path: []const u8) !struct { text: []const u8, source: external.Source } {
    const io = std.testing.io;
    var dir = try std.Io.Dir.cwd().openDir(io, path, .{});
    defer dir.close(io);
    const text = try dir.readFileAlloc(io, "t.csv", a, .unlimited);
    var lines = std.mem.tokenizeScalar(u8, try dir.readFileAlloc(io, "schema.txt", a, .unlimited), '\n');
    const width = try std.fmt.parseInt(u32, lines.next() orelse return error.BadSchema, 10);
    var columns: std.ArrayList(u32) = .empty;
    var declared: std.ArrayList(types.Type) = .empty;
    while (lines.next()) |line| {
        var parts = std.mem.tokenizeScalar(u8, line, ' ');
        try columns.append(a, try std.fmt.parseInt(u32, parts.next() orelse return error.BadSchema, 10));
        try declared.append(a, std.meta.stringToEnum(types.Type, parts.next() orelse return error.BadSchema) orelse return error.BadSchema);
    }
    return .{ .text = text, .source = .{ .table = "csv://t", .width = width, .columns = columns.items, .types = declared.items } };
}

/// `csv.parse` must agree with the reference.
fn parses(gpa: Allocator, a: Allocator, text: []const u8, source: external.Source, names: []const []const u8, want: Expected) !void {
    var diagnostic: external.Diagnostic = .{};
    var parsed = csv.parse(gpa, text, source, &diagnostic) catch |err| {
        const got: Failure = switch (err) {
            error.MalformedCsv => .{ .kind = .malformed, .line = diagnostic.line orelse 0, .column = diagnostic.column },
            error.InvalidSourceValue => .{ .kind = .invalid, .line = diagnostic.line orelse 0, .column = diagnostic.column },
            else => return err,
        };
        if (diagnostic.message.len == 0) return error.MissingDiagnostic;
        switch (want) {
            .rows => {
                std.debug.print("parse failed ({t}: {f}) where the reference reads the rows\n", .{ err, diagnostic });
                return error.CsvMismatch;
            },
            .failure => |f| if (f.kind != got.kind or f.line != got.line or (f.kind == .invalid and !std.meta.eql(f.column, got.column))) {
                std.debug.print("parse failed with {t} at line {d} column {?d} ({s}); the reference with {t} at line {d} column {?d}\n", .{ got.kind, got.line, got.column, diagnostic.message, f.kind, f.line, f.column });
                return error.CsvMismatch;
            },
        }
        return;
    };
    defer parsed.deinit(gpa);
    switch (want) {
        .failure => |f| {
            std.debug.print("parse read {d} rows; the reference fails with {t} at line {d} column {?d}\n", .{ parsed.row_count, f.kind, f.line, f.column });
            return error.CsvMismatch;
        },
        .rows => |rows| try std.testing.expectEqualStrings(rows.text, try render(a, &parsed, names)),
    }
}

/// The text as a model's CSV source: the header, analysis, the snapshot
/// and evaluation must agree with the reference.
fn endToEnd(gpa: Allocator, a: Allocator, d: Draw, text: []const u8, source: external.Source, want: Expected) !void {
    const io = std.testing.io;
    if (source.columns.len > 400) return;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "t.csv", .data = text });
    var buffer: [4096]u8 = undefined;
    const directory = buffer[0..try tmp.dir.realPath(io, &buffer)];
    const csv_path = try std.fmt.allocPrint(a, "{s}/t.csv", .{directory});
    const db_path = try std.fmt.allocPrint(a, "{s}/inputs.db", .{directory});

    // The header reads only a prefix of the file.
    var header_diagnostic: external.Diagnostic = .{};
    const want_header = try expectHeader(a, text);
    if (csv.header(a, io, csv_path, &header_diagnostic)) |header| {
        const expected = want_header orelse {
            std.debug.print("header read {d} names where the reference reads none\n", .{header.len});
            return error.CsvMismatch;
        };
        if (header.len != expected.len) {
            std.debug.print("header has {d} names; the reference {d}\n", .{ header.len, expected.len });
            return error.CsvMismatch;
        }
        for (header, expected) |x, y| try std.testing.expectEqualStrings(y, x);
    } else |err| switch (err) {
        error.MalformedCsv => if (want_header != null) {
            std.debug.print("header failed ({f}) where the reference reads one\n", .{header_diagnostic});
            return error.CsvMismatch;
        },
        else => return err,
    }

    // `t` reads the file; `n` counts its distinct rows (`count`). The
    // variables are not named like the header's columns (`c<i>`): one named
    // after another column of the source is an error.
    var model: std.Io.Writer.Allocating = .init(a);
    const w = &model.writer;
    try w.writeAll("def t(");
    for (source.types, 0..) |ty, i| try w.print("{s}v{d}: {t}", .{ if (i == 0) "" else ", ", i, ty });
    try w.writeAll(") { @\"csv://t\"(");
    var next: usize = 0;
    for (0..source.width) |column| {
        if (column != 0) try w.writeAll(", ");
        if (next < source.columns.len and source.columns[next] == column) {
            try w.print("v{d}", .{next});
            next += 1;
        } else try w.writeAll("_");
    }
    try w.writeAll(") }\ndef n(k: u64) { k = std::count { for ");
    for (0..source.types.len) |i| try w.print("{s}v{d}", .{ if (i == 0) "" else ", ", i });
    try w.writeAll(" where t(");
    for (0..source.types.len) |i| try w.print("{s}v{d}", .{ if (i == 0) "" else ", ", i });
    try w.writeAll(") } }\n");
    const program = try a.dupeSentinel(u8, model.written(), 0);

    var tree = try Ast.parse(gpa, program);
    defer tree.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    var inputs: Inputs = .{ .io = io, .csv_files = &.{.{ .name = "t", .path = csv_path }} };
    var air = try Air.analyzeWithCatalog(gpa, &tree, inputs.catalog());
    defer air.deinit();
    if (air.diagnostics.len != 0) {
        // Analysis reads the header: it fails when there is none or it has
        // another width.
        if (want_header) |header| if (header.len == source.width) {
            std.debug.print("analysis: {s}\n", .{air.diagnostics[0].message});
            return error.AnalysisFailed;
        };
        return;
    }
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    const sources = try external.sources(gpa, &plan);
    defer external.freeSources(gpa, sources);
    var diagnostic: external.Diagnostic = .{};
    inputs.snapshot(gpa, sources, db_path, &diagnostic) catch |err| switch (err) {
        error.MalformedCsv, error.InvalidSourceValue => {
            if (want == .rows) {
                std.debug.print("snapshot {t}: {f} where the reference reads the rows\n", .{ err, diagnostic });
                return error.CsvMismatch;
            }
            return;
        },
        else => return err,
    };
    const rows = switch (want) {
        .rows => |rows| rows,
        .failure => |f| {
            std.debug.print("the snapshot read the file; the reference fails with {t} at line {d}\n", .{ f.kind, f.line });
            return error.CsvMismatch;
        },
    };
    var snapshot = try DatabaseFile.open(gpa, io, db_path);
    defer snapshot.deinit();
    const id_t = for (plan.relations, 0..) |relation, id| {
        if (std.mem.eql(u8, relation.name, "t")) break id;
    } else unreachable;
    const id_n = for (plan.relations, 0..) |relation, id| {
        if (std.mem.eql(u8, relation.name, "n")) break id;
    } else unreachable;
    for ([_]usize{ 1, 2, 1024 }) |batch_size| {
        var state = try NativeDatabase.init(gpa, &plan);
        defer state.deinit(gpa);
        try state.attach(gpa, &plan, &snapshot, null);
        const disk_buffer: Relation.DiskIterator.BufferOptions = if (d.coin()) .{} else .{ .column_bytes = 1 + d.below(64), .total_bytes = 1 + d.below(256) };
        try Evaluator.execute(gpa, &plan, &state, .{ .batch_size = batch_size, .disk_buffer = disk_buffer });
        try std.testing.expectEqualStrings(rows.text, try render(a, &state.relations[id_t], try air.columnNames(a, @intCast(id_t))));
        // A global count has one row, 0 for no rows.
        const counted = &state.relations[id_n];
        const count: u64 = if (counted.row_count == 0) 0 else counted.value(0, 0).u64;
        if (counted.row_count != 1 or count != rows.count) {
            std.debug.print("count of {d} distinct rows: {d} rows, first {d}\n", .{ rows.count, counted.row_count, count });
            return error.CountMismatch;
        }
    }
}

fn target(_: void, smith: *Smith) !void {
    try one(smith);
}

test "fuzz csv" {
    try std.testing.fuzz({}, target, .{});
}

// Triage: `CSV_CASE=<dir>` rechecks a case saved on a failure (see `save`),
// end to end.
test "fuzz csv replays a saved case" {
    const path = std.process.Environ.getAlloc(std.testing.environ, std.testing.allocator, "CSV_CASE") catch return;
    defer std.testing.allocator.free(path);
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const case = try load(arena.allocator(), path);
    var smith: Smith = .{ .in = &.{} };
    try checkText(std.testing.allocator, arena.allocator(), .{ .smith = &smith }, case.text, case.source, true);
}

// Triage: `CSV_REPLAY=<file>` reruns a saved fuzz input; add `FUZZ_SHOW=1`
// to print the CSV text. The coverage-guided fuzzer does not always replay
// the same case from its saved input; prefer `CSV_CASE`.
test "fuzz csv replays a saved input" {
    const path = std.process.Environ.getAlloc(std.testing.environ, std.testing.allocator, "CSV_REPLAY") catch return;
    defer std.testing.allocator.free(path);
    const bytes = try std.Io.Dir.cwd().readFileAlloc(std.testing.io, path, std.testing.allocator, .unlimited);
    defer std.testing.allocator.free(bytes);
    var smith: Smith = .{ .in = bytes };
    try one(&smith);
}

test "fuzz csv deterministic tables" {
    var random = std.Random.DefaultPrng.init(0x637376);
    var bytes: [4096]u8 = undefined;
    for (0..300) |_| {
        random.random().bytes(&bytes);
        var smith: Smith = .{ .in = &bytes };
        try one(&smith);
    }
}

test "csv reference reader splits documented examples" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var reader: Reference = .init("\xEF\xBB\xBFa,b\r\n\n\"x,\"\"y\"\"\",\"multi\nline\"\n1,");
    var lines: std.ArrayList(usize) = .empty;
    var fields: std.ArrayList([]const u8) = .empty;
    while (try reader.next(a)) |record| {
        try lines.append(a, record.line);
        try fields.appendSlice(a, record.fields);
    }
    try std.testing.expectEqualSlices(usize, &.{ 1, 3, 5 }, lines.items);
    const expected = [_][]const u8{ "a", "b", "x,\"y\"", "multi\nline", "1", "" };
    try std.testing.expectEqual(expected.len, fields.items.len);
    for (expected, fields.items) |x, y| try std.testing.expectEqualStrings(x, y);
}
