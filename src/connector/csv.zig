//! CSV import connector: reads a configured CSV file (`csv://<name>`) as an
//! external source. The first record is the header; it names the columns and
//! fixes their count, and every later record must have as many fields.
//! References are positional and typed, so each read cell is parsed as the
//! type its reference declares; unread (`_`) columns are only counted.
//!
//! Format (RFC 4180): fields separated by `,`, records by LF or CRLF; a field
//! in double quotes may hold `,`, line breaks and `""` (one quote). Blank
//! lines are skipped and a leading UTF-8 byte order mark is ignored.
//! Spaces and tabs around an unquoted field are not part of it (so `A, B`
//! holds the key `B`, as `A,B` does); a quoted field is kept as written.
//! Cells read as numbers or booleans must not be empty. Booleans are `true`
//! or `false` (any case). Text must be UTF-8.
//!
//! Two mistakes that would otherwise change results silently are rejected:
//! a first line that reads as data (a file without a header would lose that
//! row), and a record that repeats an earlier one exactly (relations are
//! sets, so it would count once).
//!
//! Lifetimes: `load` reads the whole file into `gpa`, frees it before
//! returning, and returns a frozen set the caller owns. `header` returns
//! names in the caller's scratch allocator.
const std = @import("std");
const ProjectConfig = @import("../ProjectConfig.zig");
const assert = std.debug.assert;
const Relation = @import("../storage/Relation.zig");
const types = @import("../types.zig");
const profile = @import("../diagnostics/profile.zig");
const snaptest = @import("../testing/snaptest.zig");
const external = @import("external.zig");
const Allocator = std.mem.Allocator;
const Value = types.Value;

pub const Error = Allocator.Error || Relation.Error || error{ ReadFailed, MalformedCsv, InvalidSourceValue };

/// Records of a CSV text. Returned fields borrow the text or the iterator and
/// stay valid until the next call to `next`.
pub const Records = struct {
    text: []const u8,
    pos: usize = 0,
    line: usize = 1,
    /// Line on which the last returned record starts.
    record_line: usize = 1,
    /// Why `next` failed with `error.MalformedCsv`.
    message: []const u8 = "",
    fields: std.ArrayList([]const u8) = .empty,
    quoted_fields: std.ArrayList(bool) = .empty,
    /// Text of quoted fields that held `""`, for the current record.
    unescaped: std.ArrayList(u8) = .empty,
    pending: std.ArrayList(Pending) = .empty,

    const Pending = struct { field: usize, start: usize, end: usize };

    pub fn init(text: []const u8) Records {
        const bom = "\xEF\xBB\xBF";
        return .{ .text = if (std.mem.startsWith(u8, text, bom)) text[bom.len..] else text };
    }

    pub fn deinit(self: *Records, gpa: Allocator) void {
        self.fields.deinit(gpa);
        self.quoted_fields.deinit(gpa);
        self.unescaped.deinit(gpa);
        self.pending.deinit(gpa);
    }

    /// The fields of the next nonblank record; null at the end of the text.
    pub fn next(self: *Records, gpa: Allocator) (Allocator.Error || error{MalformedCsv})!?[]const []const u8 {
        const text = self.text;
        while (true) {
            if (self.pos >= text.len) return null;
            if (text[self.pos] == '\n') {
                self.pos += 1;
            } else if (std.mem.startsWith(u8, text[self.pos..], "\r\n")) {
                self.pos += 2;
            } else break;
            self.line += 1;
        }
        self.fields.clearRetainingCapacity();
        self.quoted_fields.clearRetainingCapacity();
        self.unescaped.clearRetainingCapacity();
        self.pending.clearRetainingCapacity();
        self.record_line = self.line;
        while (true) {
            const is_quoted = self.pos < text.len and text[self.pos] == '"';
            try self.quoted_fields.append(gpa, is_quoted);
            if (is_quoted) {
                self.pos += 1;
                const start = self.pos;
                var escaped = false;
                while (true) {
                    if (self.pos >= text.len) return self.fail("unterminated quoted field");
                    switch (text[self.pos]) {
                        '"' => {
                            if (self.pos + 1 < text.len and text[self.pos + 1] == '"') {
                                escaped = true;
                                self.pos += 2;
                                continue;
                            }
                            break;
                        },
                        '\n' => self.line += 1,
                        else => {},
                    }
                    self.pos += 1;
                }
                const quoted = text[start..self.pos];
                self.pos += 1;
                if (self.pos < text.len and text[self.pos] != ',' and text[self.pos] != '\n' and text[self.pos] != '\r')
                    return self.fail("text after a closing quote");
                if (escaped) {
                    const begin = self.unescaped.items.len;
                    var rest = quoted;
                    while (std.mem.indexOf(u8, rest, "\"\"")) |index| {
                        try self.unescaped.appendSlice(gpa, rest[0 .. index + 1]);
                        rest = rest[index + 2 ..];
                    }
                    try self.unescaped.appendSlice(gpa, rest);
                    try self.pending.append(gpa, .{ .field = self.fields.items.len, .start = begin, .end = self.unescaped.items.len });
                }
                try self.fields.append(gpa, quoted);
            } else {
                const start = self.pos;
                while (self.pos < text.len) : (self.pos += 1) switch (text[self.pos]) {
                    ',', '\n', '\r' => break,
                    '"' => return self.fail("quote inside an unquoted field"),
                    else => {},
                };
                try self.fields.append(gpa, std.mem.trim(u8, text[start..self.pos], " \t"));
            }
            if (self.pos >= text.len) break;
            switch (text[self.pos]) {
                ',' => self.pos += 1,
                '\n' => {
                    self.pos += 1;
                    self.line += 1;
                    break;
                },
                '\r' => {
                    if (self.pos + 1 >= text.len or text[self.pos + 1] != '\n') return self.fail("carriage return without a line feed");
                    self.pos += 2;
                    self.line += 1;
                    break;
                },
                else => unreachable,
            }
        }
        for (self.pending.items) |pending| self.fields.items[pending.field] = self.unescaped.items[pending.start..pending.end];
        return self.fields.items;
    }

    fn fail(self: *Records, message: []const u8) error{MalformedCsv} {
        self.message = message;
        return error.MalformedCsv;
    }
};

/// The header of the CSV file at `path` (relative to `dir`), read only as
/// far as its first record. Names live in `scratch`.
pub fn header(scratch: Allocator, io: std.Io, dir: std.Io.Dir, path: []const u8, diagnostic: *external.Diagnostic) Error![]const []const u8 {
    const file = dir.openFile(io, path, .{}) catch |e| return readFailed(diagnostic, e);
    defer file.close(io);
    var buffer = try scratch.alloc(u8, 4096);
    while (true) {
        const length = file.readPositionalAll(io, buffer, 0) catch |e| return readFailed(diagnostic, e);
        const complete = length < buffer.len;
        var records: Records = .init(buffer[0..length]);
        const fields = records.next(scratch) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            // An open quote may close past the end of the prefix.
            error.MalformedCsv => if (complete) return malformed(diagnostic, &records) else null,
        };
        if (complete or (fields != null and records.pos < records.text.len)) {
            const names = fields orelse {
                diagnostic.* = .{ .line = 1, .message = "the file is empty; a CSV source needs a header" };
                return error.MalformedCsv;
            };
            const result = try scratch.alloc([]const u8, names.len);
            for (result, names) |*name, field| name.* = try scratch.dupe(u8, field);
            return result;
        }
        buffer = try scratch.realloc(buffer, buffer.len * 2);
    }
}

/// Read `source`'s columns of the CSV file at `path` (relative to `dir`) as a
/// frozen set.
pub fn load(gpa: Allocator, io: std.Io, dir: std.Io.Dir, path: []const u8, source: external.Source, diagnostic: ?*external.Diagnostic) Error!Relation {
    const block = profile.beginBlock("connector.csv_load");
    defer profile.endBlock(block);
    var ignored: external.Diagnostic = .{};
    const d = diagnostic orelse &ignored;
    const text = dir.readFileAlloc(io, path, gpa, .unlimited) catch |e| switch (e) {
        error.OutOfMemory => return error.OutOfMemory,
        else => return readFailed(d, e),
    };
    defer gpa.free(text);
    return parse(gpa, text, source, d);
}

/// Parse `text` (header first) as `source`'s columns; see `load`.
pub fn parse(gpa: Allocator, text: []const u8, source: external.Source, diagnostic: *external.Diagnostic) Error!Relation {
    return parseFile(gpa, text, source, diagnostic, .{ .name = "", .path = "" });
}

pub fn parseFile(gpa: Allocator, text: ?[]const u8, source: external.Source, diagnostic: *external.Diagnostic, file: ProjectConfig.CsvFile) Error!Relation {
    assert(source.columns.len == source.types.len);
    var relation = try Relation.init(gpa, source.types);
    errdefer relation.deinit(gpa);
    if (text == null) {
        assert(file.optional);
        try relation.freeze(gpa);
        return relation;
    }
    var records: Records = .init(text.?);
    defer records.deinit(gpa);
    const names = (records.next(gpa) catch |e| switch (e) {
        error.OutOfMemory => return error.OutOfMemory,
        error.MalformedCsv => return malformed(diagnostic, &records),
    }) orelse {
        diagnostic.* = .{ .table = source.table, .line = 1, .message = "the file is empty; a CSV source needs a header" };
        return error.MalformedCsv;
    };
    const width = if (file.columns.len == 0) source.width else names.len;
    const mapping = try gpa.alloc(?usize, source.columns.len);
    defer gpa.free(mapping);
    for (mapping, source.columns) |*at, column| {
        if (file.columns.len == 0) {
            at.* = column;
            continue;
        }
        const wanted = file.columns[column];
        at.* = null;
        for (names, 0..) |name, pos| {
            if (!std.mem.eql(u8, name, wanted)) continue;
            if (at.* != null) {
                diagnostic.* = .{ .table = source.table, .line = 1, .column = @intCast(pos), .message = "ambiguous CSV column name" };
                return error.MalformedCsv;
            }
            at.* = pos;
        }
        if (at.* == null and !file.missing_as_empty) {
            var buffer: [256]u8 = undefined;
            diagnostic.* = .{ .table = source.table, .line = 1 };
            diagnostic.setMessage(std.fmt.bufPrint(&buffer, "missing CSV column '{s}'", .{wanted}) catch "missing CSV column");
            return error.MalformedCsv;
        }
    }
    if (file.columns.len == 0 and names.len == source.width) if (dataLike(source, names)) |column| {
        diagnostic.* = .{ .table = source.table, .line = 1, .column = column, .message = "the first line reads as data, not as a header; a CSV source starts with a line naming its columns" };
        return error.MalformedCsv;
    };
    // The line of each record by a 128-bit hash of its fields, to find
    // repeats (`north,3` and `north, 3` are one record).
    var seen: std.AutoHashMapUnmanaged(u128, usize) = .empty;
    defer seen.deinit(gpa);
    try seen.ensureTotalCapacity(gpa, @intCast(std.mem.count(u8, records.text[records.pos..], "\n") + 1));
    // Records are at most lines, so this bounds the row count.
    try relation.ensureTotalCapacityPrecise(gpa, std.mem.count(u8, records.text[records.pos..], "\n") + 1);
    const row = try gpa.alloc(Value, source.columns.len);
    defer gpa.free(row);
    rows: while (true) {
        const fields = (records.next(gpa) catch |e| switch (e) {
            error.OutOfMemory => return error.OutOfMemory,
            error.MalformedCsv => {
                diagnostic.* = .{ .table = source.table, .line = records.line, .message = records.message };
                return error.MalformedCsv;
            },
        }) orelse break;
        if (fields.len != width) {
            diagnostic.* = .{ .table = source.table, .line = records.record_line, .message = if (fields.len < width) "fewer fields than the header" else "more fields than the header" };
            return error.MalformedCsv;
        }
        if (file.skip_nulls) for (mapping) |at| {
            const pos = at orelse continue :rows;
            if (fields[pos].len == 0 and !records.quoted_fields.items[pos]) continue :rows;
        };
        const entry = seen.getOrPutAssumeCapacity(recordHash(fields));
        if (entry.found_existing) {
            var buffer: [160]u8 = undefined;
            diagnostic.* = .{ .table = source.table, .line = records.record_line };
            diagnostic.setMessage(std.fmt.bufPrint(&buffer, "this line repeats line {d}; relations are sets, so it would count once. Remove it, or add a column that tells the two apart", .{entry.value_ptr.*}) catch unreachable);
            return error.MalformedCsv;
        }
        entry.value_ptr.* = records.record_line;
        for (row, mapping, source.types) |*value, at, ty| {
            const field = if (at) |pos| fields[pos] else "";
            value.* = cell(ty, field) orelse {
                diagnostic.* = .{ .table = source.table, .line = records.record_line, .column = if (at) |pos| @intCast(pos) else null, .message = invalidMessage(ty, field) };
                return error.InvalidSourceValue;
            };
        }
        try relation.appendRow(gpa, row);
    }
    try relation.sortAndDeduplicate(gpa);
    try relation.freeze(gpa);
    return relation;
}

/// Identifies a record by its fields; lengths keep `ab,c` from `a,bc`.
fn recordHash(fields: []const []const u8) u128 {
    var low: std.hash.Wyhash = .init(0);
    var high: std.hash.Wyhash = .init(0x9e3779b97f4a7c15);
    for (fields) |field| {
        const length = std.mem.asBytes(&@as(u64, field.len));
        inline for (.{ &low, &high }) |hash| {
            hash.update(length);
            hash.update(field);
        }
    }
    return @as(u128, high.final()) << 64 | low.final();
}

/// The first read column whose header cell is a value of its (numeric or
/// Boolean) type, when every such read column's is: the line is then a row
/// of data. Null for a header, and when only text columns are read (any
/// text names a column).
fn dataLike(source: external.Source, names: []const []const u8) ?u32 {
    var first: ?u32 = null;
    for (source.columns, source.types) |column, ty| {
        if (ty == .string) continue;
        if (cell(ty, names[column]) == null) return null;
        if (first == null) first = column;
    }
    return first;
}

/// `text` read as `ty`, borrowing it for strings; null when it does not parse.
fn cell(ty: types.Type, text: []const u8) ?Value {
    const trimmed = std.mem.trim(u8, text, " \t");
    return switch (ty) {
        .string => if (std.unicode.utf8ValidateSlice(text)) .{ .string = text } else null,
        .bool => if (std.ascii.eqlIgnoreCase(trimmed, "true")) .{ .bool = true } else if (std.ascii.eqlIgnoreCase(trimmed, "false")) .{ .bool = false } else null,
        inline .u8, .u32, .u64, .u128, .i32, .i64 => |t| @unionInit(Value, @tagName(t), std.fmt.parseInt(types.Type.Native(t), trimmed, 10) catch return null),
        inline .f32, .f64 => |t| blk: {
            const number = std.fmt.parseFloat(types.Type.Native(t), trimmed) catch return null;
            if (!std.math.isFinite(number)) return null;
            break :blk @unionInit(Value, @tagName(t), number);
        },
        .unknown => unreachable,
    };
}

fn invalidMessage(ty: types.Type, text: []const u8) []const u8 {
    if (ty != .string and std.mem.trim(u8, text, " \t").len == 0) return "empty value";
    return switch (ty) {
        .string => "text is not valid UTF-8",
        .bool => "not a boolean (true or false)",
        .u8, .u32, .u64, .u128 => "not an unsigned integer in range",
        .i32, .i64 => "not an integer in range",
        .f32, .f64 => "not a finite number",
        .unknown => unreachable,
    };
}

fn readFailed(diagnostic: *external.Diagnostic, err: anyerror) error{ReadFailed} {
    diagnostic.message = @errorName(err);
    return error.ReadFailed;
}

fn malformed(diagnostic: *external.Diagnostic, records: *const Records) error{MalformedCsv} {
    diagnostic.line = records.line;
    diagnostic.message = records.message;
    return error.MalformedCsv;
}

fn render(writer: *std.Io.Writer, relation: *const Relation) !void {
    for (0..relation.row_count) |row| {
        for (0..relation.schema.len) |col| {
            if (col != 0) try writer.writeAll(" ");
            switch (relation.value(row, col)) {
                .string => |text| try writer.print("\"{s}\"", .{text}),
                inline else => |value| try writer.print("{}", .{value}),
            }
        }
        try writer.writeAll("\n");
    }
}

fn drain(gpa: Allocator, records: *Records) !void {
    while (try records.next(gpa)) |_| {}
}

test "CSV named projection distinguishes missing files, nulls and quoted empty strings" {
    const gpa = std.testing.allocator;
    const file: ProjectConfig.CsvFile = .{ .name = "items", .path = "items.csv", .columns = &.{ "name", "qty" }, .optional = true, .skip_nulls = true };
    const source: external.Source = .{ .table = "csv://items", .width = 2, .columns = &.{ 0, 1 }, .types = &.{ .string, .i64 } };
    var d: external.Diagnostic = .{};
    var missing = try parseFile(gpa, null, source, &d, file);
    defer missing.deinit(gpa);
    try std.testing.expectEqual(0, missing.row_count);
    var rows = try parseFile(gpa, "qty,extra,name\n3,x,\n4,y,\"\"\n,z,n\n", source, &d, file);
    defer rows.deinit(gpa);
    try std.testing.expectEqual(1, rows.row_count);
    try std.testing.expectEqualStrings("", rows.value(0, 0).string);
    try std.testing.expectEqual(4, rows.value(0, 1).i64);
    try std.testing.expectError(error.MalformedCsv, parseFile(gpa, "qty\n4\n", source, &d, file));
}

test "csv records follow RFC 4180 quoting and line endings" {
    const gpa = std.testing.allocator;
    var records: Records = .init("\xEF\xBB\xBFa,b,c\r\n\n\"x,\"\"y\"\"\",,\"multi\nline\"\r\n1,\"\",3");
    defer records.deinit(gpa);
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    while (try records.next(gpa)) |fields| {
        try out.writer.print("line {d}:", .{records.record_line});
        for (fields) |field| try out.writer.print(" [{s}]", .{field});
        try out.writer.writeByte('\n');
    }
    for ([_][]const u8{ "a,\"b", "a,b\"c", "\"a\"b", "a\rb" }) |text| {
        var bad: Records = .init(text);
        defer bad.deinit(gpa);
        try std.testing.expectError(error.MalformedCsv, drain(gpa, &bad));
        try out.writer.print("{s}\n", .{bad.message});
    }
    try snaptest.snap(@src(),
        \\line 1: [a] [b] [c]
        \\line 3: [x,"y"] [] [multi
        \\line]
        \\line 5: [1] [] [3]
        \\unterminated quoted field
        \\quote inside an unquoted field
        \\text after a closing quote
        \\carriage return without a line feed
        \\
    ).diff(out.written());
}

test "csv parse reads typed columns, skips unread ones, and deduplicates" {
    const gpa = std.testing.allocator;
    var diagnostic: external.Diagnostic = .{};
    var relation = try parse(gpa,
        \\store,ignored,qty,open,label
        \\north,x, 12 ,TRUE,"N, 1"
        \\south,y,-3,false,S
        \\north,z,12,true,"N, 1"
        \\
    , .{ .table = "csv://demand", .width = 5, .columns = &.{ 0, 2, 3, 4 }, .types = &.{ .string, .i64, .bool, .string } }, &diagnostic);
    defer relation.deinit(gpa);
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    try render(&out.writer, &relation);
    const failures = [_]struct { text: []const u8, ty: types.Type }{
        .{ .text = "a,b\n1,2\n3\n", .ty = .i64 },
        .{ .text = "a,b\n1,2\n3,4,5\n", .ty = .i64 },
        .{ .text = "a,b\n1,2\nx,4\n", .ty = .i64 },
        .{ .text = "a,b\n,2\n", .ty = .f64 },
        .{ .text = "a,b\n300,2\n", .ty = .u8 },
        .{ .text = "a,b\ninf,2\n", .ty = .f64 },
        .{ .text = "a,b\nyes,2\n", .ty = .bool },
        .{ .text = "", .ty = .i64 },
    };
    for (failures) |failure| {
        diagnostic = .{};
        const result = parse(gpa, failure.text, .{ .table = "csv://t", .width = 2, .columns = &.{0}, .types = &.{failure.ty} }, &diagnostic);
        try std.testing.expect(std.meta.isError(result));
        try out.writer.print("{f}\n", .{diagnostic});
    }
    try snaptest.snap(@src(),
        \\"north" 12 true "N, 1"
        \\"south" -3 false "S"
        \\csv://t line 3: fewer fields than the header
        \\csv://t line 3: more fields than the header
        \\csv://t line 3 column 1: not an integer in range
        \\csv://t line 2 column 1: empty value
        \\csv://t line 2 column 1: not an unsigned integer in range
        \\csv://t line 2 column 1: not a finite number
        \\csv://t line 2 column 1: not a boolean (true or false)
        \\csv://t line 1: the file is empty; a CSV source needs a header
        \\
    ).diff(out.written());
}

test "csv parse trims unquoted text and rejects headerless files and repeated records" {
    const gpa = std.testing.allocator;
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    const Case = struct { text: []const u8, types: []const types.Type };
    for ([_]Case{
        // Spaces around an unquoted field are not part of it; quotes keep them.
        .{ .text = "store,qty\n north ,1\n\" south\",2\n", .types = &.{ .string, .i64 } },
        // A first line of data: without a header that row would be lost.
        .{ .text = "north,3\nsouth,4\n", .types = &.{ .string, .i64 } },
        .{ .text = "true,3\nfalse,4\n", .types = &.{ .bool, .f64 } },
        // Text columns alone cannot tell a header from data.
        .{ .text = "north,3\nsouth,4\n", .types = &.{ .string, .string } },
        // A repeated record would count once.
        .{ .text = "store,qty\nnorth,3\nsouth,4\nnorth,3\n", .types = &.{ .string, .i64 } },
        .{ .text = "store,qty\nnorth,3\nnorth, 3\n", .types = &.{ .string, .string } },
    }) |case| {
        var diagnostic: external.Diagnostic = .{};
        var relation = parse(gpa, case.text, .{ .table = "csv://t", .width = 2, .columns = &.{ 0, 1 }, .types = case.types }, &diagnostic) catch |e| {
            try out.writer.print("{t}: {f}\n", .{ e, diagnostic });
            continue;
        };
        defer relation.deinit(gpa);
        try render(&out.writer, &relation);
    }
    try snaptest.snap(@src(),
        \\" south" 2
        \\"north" 1
        \\MalformedCsv: csv://t line 1 column 2: the first line reads as data, not as a header; a CSV source starts with a line naming its columns
        \\MalformedCsv: csv://t line 1 column 1: the first line reads as data, not as a header; a CSV source starts with a line naming its columns
        \\"south" "4"
        \\MalformedCsv: csv://t line 4: this line repeats line 2; relations are sets, so it would count once. Remove it, or add a column that tells the two apart
        \\MalformedCsv: csv://t line 3: this line repeats line 2; relations are sets, so it would count once. Remove it, or add a column that tells the two apart
        \\
    ).diff(out.written());
}

test "csv header reads only the first record, across buffer growth" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var arena: std.heap.ArenaAllocator = .init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const long = try a.alloc(u8, 6000);
    @memset(long, 'n');
    try tmp.dir.writeFile(io, .{ .sub_path = "wide.csv", .data = try std.fmt.allocPrint(a, "id,\"{s}\nname\"\n1,2\n", .{long}) });
    try tmp.dir.writeFile(io, .{ .sub_path = "short.csv", .data = "a,b" });
    const directory = try tmp.dir.realPathFileAlloc(io, ".", a);
    var diagnostic: external.Diagnostic = .{};
    const wide = try header(a, io, .cwd(), try std.fs.path.join(a, &.{ directory, "wide.csv" }), &diagnostic);
    try std.testing.expectEqual(@as(usize, 2), wide.len);
    try std.testing.expectEqual(@as(usize, long.len + 5), wide[1].len);
    // A byte-order mark must not make an unquoted field cut at the end of
    // the prefix look complete.
    try tmp.dir.writeFile(io, .{ .sub_path = "bom.csv", .data = try std.fmt.allocPrint(a, "\xEF\xBB\xBFid,{s},last\n1,2,3\n", .{long}) });
    const bom = try header(a, io, .cwd(), try std.fs.path.join(a, &.{ directory, "bom.csv" }), &diagnostic);
    try std.testing.expectEqual(@as(usize, 3), bom.len);
    try std.testing.expectEqualStrings("last", bom[2]);
    const short = try header(a, io, .cwd(), try std.fs.path.join(a, &.{ directory, "short.csv" }), &diagnostic);
    try std.testing.expectEqualStrings("b", short[1]);
    try std.testing.expectError(error.ReadFailed, header(a, io, .cwd(), try std.fs.path.join(a, &.{ directory, "absent.csv" }), &diagnostic));
    try std.testing.expectEqualStrings("FileNotFound", diagnostic.message);
}
