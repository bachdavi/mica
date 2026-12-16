const std = @import("std");
const profile = @import("../diagnostics/profile.zig");

const Tokenizer = @This();
buffer: [:0]const u8,
index: usize,

pub const Token = struct {
    tag: Tag,
    loc: Loc,

    // Half-open byte offsets into the source, including quotes for strings.
    pub const Loc = struct {
        start: usize,
        end: usize,
    };

    pub const Tag = enum {
        identifier,
        double_colon,
        keyword_module,
        keyword_use,
        integer,
        float,
        string,
        keyword_define,
        keyword_function,
        keyword_let,
        keyword_if,
        keyword_orelse,
        keyword_choose,
        keyword_require,
        keyword_minimize,
        keyword_maximize,
        keyword_output,
        arrow,
        at,
        keyword_and,
        keyword_or,
        keyword_not,
        keyword_exists,
        keyword_forall,
        keyword_in,
        keyword_for,
        keyword_where,
        keyword_else,
        keyword_true,
        keyword_false,
        keyword_implies,
        keyword_entity,
        keyword_expect,
        keyword_insert,
        keyword_remove,
        keyword_update,
        keyword_as,
        brace_open,
        brace_close,
        paren_open,
        paren_close,
        bracket_open,
        bracket_close,
        comma,
        semicolon,
        colon,
        equal,
        not_equal,
        less,
        less_equal,
        greater,
        greater_equal,
        range,
        /// `.` of field access, `d.storage`.
        period,
        plus,
        minus,
        star,
        slash,
        percent,
        invalid,
        eof,
    };
};

const keywords = std.StaticStringMap(Token.Tag).initComptime(.{
    .{ "define", .keyword_define },
    .{ "function", .keyword_function },
    .{ "let", .keyword_let },
    .{ "if", .keyword_if },
    .{ "orelse", .keyword_orelse },
    .{ "choose", .keyword_choose },
    .{ "require", .keyword_require },
    .{ "minimize", .keyword_minimize },
    .{ "maximize", .keyword_maximize },
    .{ "output", .keyword_output },
    .{ "module", .keyword_module },
    .{ "use", .keyword_use },
    .{ "and", .keyword_and },
    .{ "or", .keyword_or },
    .{ "not", .keyword_not },
    .{ "exists", .keyword_exists },
    .{ "forall", .keyword_forall },
    .{ "in", .keyword_in },
    .{ "for", .keyword_for },
    .{ "where", .keyword_where },
    .{ "else", .keyword_else },
    .{ "true", .keyword_true },
    .{ "false", .keyword_false },
    .{ "implies", .keyword_implies },
    .{ "entity", .keyword_entity },
    .{ "expect", .keyword_expect },
    .{ "insert", .keyword_insert },
    .{ "remove", .keyword_remove },
    .{ "update", .keyword_update },
    .{ "as", .keyword_as },
});

pub fn init(buffer: [:0]const u8) Tokenizer {
    return .{
        .buffer = buffer,
        .index = if (std.mem.startsWith(u8, buffer, "\xEF\xBB\xBF")) 3 else 0,
    };
}

pub fn next(self: *Tokenizer) Token {
    while (self.index < self.buffer.len) {
        switch (self.buffer[self.index]) {
            ' ', '\t', '\r', '\n' => self.index += 1,
            '/' => {
                if (self.buffer[self.index + 1] != '/') break;
                self.index += 2;
                while (self.index < self.buffer.len and
                    self.buffer[self.index] != '\n' and self.buffer[self.index] != '\r')
                {
                    self.index += 1;
                }
            },
            else => break,
        }
    }

    const start = self.index;
    if (start == self.buffer.len) return self.token(start, .eof);
    const c = self.buffer[self.index];
    self.index += 1;
    const tag: Token.Tag = switch (c) {
        '{' => .brace_open,
        '}' => .brace_close,
        '(' => .paren_open,
        ')' => .paren_close,
        '[' => .bracket_open,
        ']' => .bracket_close,
        ',' => .comma,
        ';' => .semicolon,
        '@' => .at,
        ':' => if (self.match(':')) .double_colon else .colon,
        '=' => .equal,
        '!' => if (self.match('=')) .not_equal else .invalid,
        '<' => if (self.match('=')) .less_equal else .less,
        '>' => if (self.match('=')) .greater_equal else .greater,
        '.' => if (self.match('.')) .range else .period,
        '"' => self.string(),
        'a'...'z', 'A'...'Z', '_' => blk: {
            while (std.ascii.isAlphanumeric(self.buffer[self.index]) or
                self.buffer[self.index] == '_') self.index += 1;
            break :blk keywords.get(self.buffer[start..self.index]) orelse .identifier;
        },
        '0'...'9' => self.number(),
        '+' => .plus,
        '*' => .star,
        '/' => .slash,
        '%' => .percent,
        '-' => if (self.match('>')) .arrow else .minus,
        else => .invalid,
    };
    return self.token(start, tag);
}

fn token(self: *Tokenizer, start: usize, tag: Token.Tag) Token {
    return .{ .tag = tag, .loc = .{ .start = start, .end = self.index } };
}

fn match(self: *Tokenizer, expected: u8) bool {
    if (self.index == self.buffer.len or self.buffer[self.index] != expected) return false;
    self.index += 1;
    return true;
}

// Keep number text intact; conversion and overflow checks belong to the parser.
fn number(self: *Tokenizer) Token.Tag {
    var tag: Token.Tag = .integer;
    if (!self.digits(self.index > 0 and std.ascii.isDigit(self.buffer[self.index - 1]))) return .invalid;
    if (self.buffer[self.index] == '.' and self.buffer[self.index + 1] != '.') {
        self.index += 1;
        if (!std.ascii.isDigit(self.buffer[self.index])) return .invalid;
        tag = .float;
        if (!self.digits(false)) return .invalid;
    }
    if (self.buffer[self.index] == 'e' or self.buffer[self.index] == 'E') {
        self.index += 1;
        tag = .float;
        if (!self.match('+')) _ = self.match('-');
        if (!std.ascii.isDigit(self.buffer[self.index])) return .invalid;
        if (!self.digits(false)) return .invalid;
    }
    return tag;
}

fn digits(self: *Tokenizer, preceding: bool) bool {
    var digit = preceding;
    while (true) {
        const c = self.buffer[self.index];
        if (std.ascii.isDigit(c)) {
            digit = true;
            self.index += 1;
        } else if (c == '_') {
            self.index += 1;
            if (!digit or !std.ascii.isDigit(self.buffer[self.index])) return false;
            digit = false;
        } else return digit;
    }
}

// JSON-style escapes; decoding and string size checks happen later.
// A malformed string consumes through its closing quote or the end of its line.
fn string(self: *Tokenizer) Token.Tag {
    var valid = true;
    while (self.index < self.buffer.len) {
        const c = self.buffer[self.index];
        if (c == '\n' or c == '\r') return .invalid;
        self.index += 1;
        switch (c) {
            '"' => return if (valid) .string else .invalid,
            '\\' => {
                if (self.index == self.buffer.len) return .invalid;
                const escape = self.buffer[self.index];
                if (escape == '\n' or escape == '\r') return .invalid;
                self.index += 1;
                switch (escape) {
                    '"', '\\', '/', 'b', 'f', 'n', 'r', 't' => {},
                    'u' => {
                        for (0..4) |_| {
                            if (!std.ascii.isHex(self.buffer[self.index])) {
                                valid = false;
                                break;
                            }
                            self.index += 1;
                        }
                    },
                    else => valid = false,
                }
            },
            else => if (c < 0x20) {
                valid = false;
            },
        }
    }
    return .invalid;
}

pub fn consume(self: *Tokenizer, expected: []const u8) !void {
    const actual = self.next();
    if (actual.tag == .invalid or actual.tag == .eof or
        !std.mem.eql(u8, self.buffer[actual.loc.start..actual.loc.end], expected))
        return error.UnexpectedToken;
}

pub fn consumeTag(self: *Tokenizer, expected: Token.Tag) !void {
    if (self.next().tag != expected) return error.UnexpectedToken;
}
fn testTokenize(source: [:0]const u8, expected: []const Tokenizer.Token.Tag) !void {
    var tokenizer = Tokenizer.init(source);
    for (expected) |tag| {
        const actual = tokenizer.next();
        try std.testing.expectEqual(tag, actual.tag);
        try std.testing.expect(actual.loc.start < actual.loc.end);
        try std.testing.expect(actual.loc.end <= source.len);
    }
    for (0..2) |_| {
        const last = tokenizer.next();
        try std.testing.expectEqual(Tokenizer.Token.Tag.eof, last.tag);
        try std.testing.expectEqual(source.len, last.loc.start);
        try std.testing.expectEqual(source.len, last.loc.end);
    }
}

test "definitions and literal rows" {
    try testTokenize("define family[:parent](x, y) { (\"alice\", \"bob\"); (\"bob\", \"carol\") }", &.{
        .keyword_define, .identifier,  .bracket_open, .colon,       .identifier, .bracket_close, .paren_open,
        .identifier,     .comma,       .identifier,   .paren_close, .brace_open, .paren_open,    .string,
        .comma,          .string,      .paren_close,  .semicolon,   .paren_open, .string,        .comma,
        .string,         .paren_close, .brace_close,
    });
    try testTokenize("define p(x) { 0; 1; -2; } define empty(x) {}", &.{
        .keyword_define, .identifier, .paren_open, .identifier,  .paren_close,
        .brace_open,     .integer,    .semicolon,  .integer,     .semicolon,
        .minus,          .integer,    .semicolon,  .brace_close, .keyword_define,
        .identifier,     .paren_open, .identifier, .paren_close, .brace_open,
        .brace_close,
    });
}

test "formulas and keywords" {
    try testTokenize("exists y: (parent(x,y) and not q(y) or x != y)", &.{
        .keyword_exists, .identifier,  .colon,      .paren_open, .identifier,
        .paren_open,     .identifier,  .comma,      .identifier, .paren_close,
        .keyword_and,    .keyword_not, .identifier, .paren_open, .identifier,
        .paren_close,    .keyword_or,  .identifier, .not_equal,  .identifier,
        .paren_close,
    });
    try testTokenize("forall x in family[:person]: (true and false)", &.{
        .keyword_forall, .identifier,    .keyword_in, .identifier, .bracket_open, .colon,
        .identifier,     .bracket_close, .colon,      .paren_open, .keyword_true, .keyword_and,
        .keyword_false,  .paren_close,
    });
    try testTokenize("defined andy origin notable exists1 forall_ inner true_value False _x X2", &.{
        .identifier, .identifier, .identifier, .identifier, .identifier, .identifier,
        .identifier, .identifier, .identifier, .identifier, .identifier,
    });
    try testTokenize("= != < <= > >= : ::", &.{
        .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .colon, .double_colon,
    });
}

test "numbers and ranges" {
    try testTokenize("1_000_000 -9_223 1_000..2_000", &.{ .integer, .minus, .integer, .integer, .range, .integer });
    try testTokenize("1_000.0 1.0_0 1e1_0 1_0e2", &.{ .float, .float, .float, .float });
    try testTokenize("1_ 1.5_ 1.5e1_", &.{ .invalid, .invalid, .invalid });
    try testTokenize("0 -42 18446744073709551615 -9223372036854775808 1.25 -0.5 1e3 2E-4 3e+2 1..2 -2..-1", &.{
        .integer, .minus, .integer, .integer, .minus,   .integer, .float, .minus,   .float, .float, .float, .float,
        .integer, .range, .integer, .minus,   .integer, .range,   .minus, .integer,
    });
    try testTokenize("- 1. 1e 1e+ .", &.{ .minus, .invalid, .invalid, .invalid, .period });
}

test "module keywords and qualified names" {
    try testTokenize("module app { use std::math::{sqrt,exp}; } std::math::sqrt(x,s) @", &.{
        .keyword_module, .identifier,   .brace_open,  .keyword_use, .identifier,   .double_colon,
        .identifier,     .double_colon, .brace_open,  .identifier,  .comma,        .identifier,
        .brace_close,    .semicolon,    .brace_close, .identifier,  .double_colon, .identifier,
        .double_colon,   .identifier,   .paren_open,  .identifier,  .comma,        .identifier,
        .paren_close,    .at,
    });
}

test "strings and malformed input" {
    try testTokenize("\"\" \"// not a comment\" \"escaped \\\" quote \\n \\t \\\\ \\u0041\" \"café\"", &.{ .string, .string, .string, .string });
    try testTokenize("\"unterminated", &.{.invalid});
    try testTokenize("\"trailing\\", &.{.invalid});
    try testTokenize("\"bad\\q\" ; \"bad\\u12\"", &.{ .invalid, .semicolon, .invalid });
    try testTokenize("\"line\ntrue", &.{ .invalid, .keyword_true });
    try testTokenize("\"nul\x00\"", &.{.invalid});
    try testTokenize("[] / % ! @ \x00 true", &.{ .bracket_open, .bracket_close, .slash, .percent, .invalid, .at, .invalid, .keyword_true });
}

test "trivia and source locations" {
    try testTokenize("", &.{});
    try testTokenize("\xEF\xBB\xBF \t\r\n// comment at EOF", &.{});
    try testTokenize("// comment\rtrue// next\nfalse// final", &.{ .keyword_true, .keyword_false });
    const source = "\xEF\xBB\xBF // comment\n  define foo[:bar](x) { \"a\\\"b\"; -12 }";
    var tokenizer = Tokenizer.init(source);
    const lexemes = [_][]const u8{ "define", "foo", "[", ":", "bar", "]", "(", "x", ")", "{", "\"a\\\"b\"", ";", "-", "12", "}" };
    var offset: usize = 0;
    for (lexemes) |lexeme| {
        const actual = tokenizer.next();
        const start = std.mem.indexOfPos(u8, source, offset, lexeme).?;
        try std.testing.expectEqual(start, actual.loc.start);
        try std.testing.expectEqual(start + lexeme.len, actual.loc.end);
        offset = actual.loc.end;
    }
}

test "consume helpers" {
    var tokenizer = Tokenizer.init("define p !");
    try tokenizer.consume("define");
    try tokenizer.consumeTag(.identifier);
    try std.testing.expectError(error.UnexpectedToken, tokenizer.consume("!"));
    try std.testing.expectError(error.UnexpectedToken, tokenizer.consume(""));
    try tokenizer.consumeTag(.eof);
    tokenizer = Tokenizer.init("define p");
    try std.testing.expectError(error.UnexpectedToken, tokenizer.consume("exists"));
    try std.testing.expectError(error.UnexpectedToken, tokenizer.consumeTag(.integer));
}

test "model declarations arrows and external references" {
    try testTokenize("choose require minimize maximize output binary integer continuous -> -1 x-1 @\"t\"", &.{
        .keyword_choose, .keyword_require, .keyword_minimize, .keyword_maximize, .keyword_output,
        .identifier,     .identifier,      .identifier,       .arrow,            .minus,
        .integer,        .identifier,      .minus,            .integer,          .at,
        .string,
    });
    try testTokenize("variable required minimized maximized", &.{ .identifier, .identifier, .identifier, .identifier });
}
