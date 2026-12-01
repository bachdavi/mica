//! Case-sensitive string predicates. LIKE matches the entire input, without
//! allocating or recursively backtracking. `_` consumes one UTF-8 code point.
const std = @import("std");
const types = @import("../types.zig");

pub fn matches(function: types.StringFunction, text: []const u8, pattern: []const u8) bool {
    return switch (function) {
        inline else => |known| match(known, text, pattern),
    };
}

/// `matches` for a function known at compile time, for loops over a batch.
pub inline fn match(comptime function: types.StringFunction, text: []const u8, pattern: []const u8) bool {
    return switch (function) {
        .contains => std.mem.indexOf(u8, text, pattern) != null,
        .starts_with => std.mem.startsWith(u8, text, pattern),
        .ends_with => std.mem.endsWith(u8, text, pattern),
        .like => like(text, pattern),
    };
}

fn next(text: []const u8, at: usize) usize {
    var end = at + 1;
    while (end < text.len and text[end] & 0xc0 == 0x80) : (end += 1) {}
    return end;
}

fn like(text: []const u8, pattern: []const u8) bool {
    var t: usize = 0;
    var p: usize = 0;
    var wildcard: ?usize = null;
    var retry: usize = 0;
    while (true) {
        if (p < pattern.len and pattern[p] == '%') {
            p += 1;
            wildcard = p;
            retry = t;
            continue;
        }
        if (t == text.len and p == pattern.len) return true;
        if (t < text.len and p < pattern.len) {
            if (pattern[p] == '_') {
                t = next(text, t);
                p += 1;
                continue;
            }
            const start = if (pattern[p] == '\\' and p + 1 < pattern.len) p + 1 else p;
            const end = next(pattern, start);
            if (std.mem.startsWith(u8, text[t..], pattern[start..end])) {
                t += end - start;
                p = end;
                continue;
            }
        }
        if (wildcard) |restart| {
            if (retry < text.len) {
                retry = next(text, retry);
                t = retry;
                p = restart;
                continue;
            }
        }
        return false;
    }
}

test "LIKE wildcard, escaping, Unicode and whole-string semantics" {
    const cases = .{
        .{ "", "", true },               .{ "", "%", true },             .{ "", "_", false },
        .{ "abc", "b", false },          .{ "abc", "%b%", true },        .{ "abc", "a_c", true },
        .{ "abc", "a__c", false },       .{ "a\nb", "a_b", true },
        .{ "é😀", "__", true },
        .{ "é😀", "_", false },
        .{ "é😀", "%😀", true },
        .{ "a%b_c", "a\\%b\\_c", true }, .{ "a\\b", "a\\\\b", true },    .{ "a\\", "a\\", true },
        .{ "ababc", "%ab%c", true },     .{ "aaaaab", "%a%a%c", false }, .{ "abc", "%%a%%c%%", true },
        .{ "ABC", "abc", false },        .{ "a\x00b", "a_b", true },
    };
    inline for (cases) |c| try std.testing.expectEqual(c[2], matches(.like, c[0], c[1]));
    try std.testing.expect(matches(.contains, "abc", ""));
    try std.testing.expect(matches(.starts_with, "abc", ""));
    try std.testing.expect(matches(.ends_with, "abc", "bc"));
    try std.testing.expect(!matches(.ends_with, "abc", "ab"));
    try std.testing.expect(!matches(.contains, "ABC", "a"));
}
