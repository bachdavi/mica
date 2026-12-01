//! DuckDB table-name validation and quoting for catalog binding and input
//! snapshots.
const std = @import("std");

/// Parse table, schema.table, or database.schema.table and quote each identifier.
/// SQL quotes inside quoted components are doubled. The caller owns the result.
pub fn quote(gpa: std.mem.Allocator, input: []const u8) (std.mem.Allocator.Error || error{InvalidName})![]const u8 {
    var out: std.Io.Writer.Allocating = .init(gpa);
    errdefer out.deinit();
    var pos: usize = 0;
    var components: usize = 0;
    while (true) {
        while (pos < input.len and std.ascii.isWhitespace(input[pos])) : (pos += 1) {}
        if (pos == input.len or components == 3) return error.InvalidName;
        if (components > 0) out.writer.writeByte('.') catch return error.OutOfMemory;
        out.writer.writeByte('"') catch return error.OutOfMemory;
        var length: usize = 0;
        if (input[pos] == '"') {
            pos += 1;
            while (true) {
                if (pos == input.len or input[pos] == 0) return error.InvalidName;
                const ch = input[pos];
                pos += 1;
                if (ch == '"') {
                    if (pos == input.len or input[pos] != '"') break;
                    pos += 1;
                    out.writer.writeByte('"') catch return error.OutOfMemory;
                }
                out.writer.writeByte(ch) catch return error.OutOfMemory;
                length += 1;
            }
        } else {
            const start = pos;
            while (pos < input.len and input[pos] != '.') : (pos += 1) {
                if (input[pos] == 0 or input[pos] == '"') return error.InvalidName;
            }
            const part = std.mem.trim(u8, input[start..pos], " \t\r\n");
            length = part.len;
            out.writer.writeAll(part) catch return error.OutOfMemory;
        }
        if (length == 0) return error.InvalidName;
        out.writer.writeByte('"') catch return error.OutOfMemory;
        components += 1;
        while (pos < input.len and std.ascii.isWhitespace(input[pos])) : (pos += 1) {}
        if (pos == input.len) return out.toOwnedSlice();
        if (input[pos] != '.') return error.InvalidName;
        pos += 1;
    }
}

test "DuckDB qualified identifier quoting" {
    const cases = .{
        .{ "db.schema.table", "\"db\".\"schema\".\"table\"" },
        .{ "\"db.name\".\"a\"\"b\"", "\"db.name\".\"a\"\"b\"" },
        .{ "t; DROP TABLE t;--", "\"t; DROP TABLE t;--\"" },
        .{ "  \"db.name\" . schema . table  ", "\"db.name\".\"schema\".\"table\"" },
    };
    inline for (cases) |case| {
        const actual = try quote(std.testing.allocator, case[0]);
        defer std.testing.allocator.free(actual);
        try std.testing.expectEqualStrings(case[1], actual);
    }
    for ([_][]const u8{ "", "a.", ".a", "a..b", "a.b.c.d", "\"unfinished", "\"a\" junk", "a\x00b", "a\"b", "\"\"", "a.  " }) |input|
        try std.testing.expectError(error.InvalidName, quote(std.testing.allocator, input));
}
