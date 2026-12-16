//! Syntax-only, deterministic formatting. Comments and literal spellings survive.
const std = @import("std");
const Ast = @import("Ast.zig");
const Tokenizer = @import("Tokenizer.zig");
const snaptest = @import("../testing/snaptest.zig");
const Air = @import("Air.zig");
const Allocator = std.mem.Allocator;
const assert = std.debug.assert;

/// A reducer whose closing `}` would land past this column is laid out over
/// several lines.
const max_reducer_width = 100;

const Printer = struct {
    gpa: Allocator,
    output: std.ArrayList(u8) = .empty,
    indent: usize = 0,

    fn trim(p: *Printer) void {
        while (p.output.items.len > 0 and p.output.items[p.output.items.len - 1] == ' ') p.output.items.len -= 1;
    }
    fn newline(p: *Printer) !void {
        p.trim();
        if (p.output.items.len > 0 and p.output.items[p.output.items.len - 1] != '\n') try p.output.append(p.gpa, '\n');
    }
    fn space(p: *Printer) !void {
        if (p.output.items.len > 0 and std.mem.indexOfScalar(u8, " \n", p.output.items[p.output.items.len - 1]) == null) try p.output.append(p.gpa, ' ');
    }
    fn write(p: *Printer, text: []const u8) !void {
        if (text.len == 0) return;
        if (p.output.items.len == 0 or p.output.items[p.output.items.len - 1] == '\n') try p.output.appendNTimes(p.gpa, ' ', p.indent * 4);
        try p.output.appendSlice(p.gpa, text);
    }
    fn blankLine(p: *Printer) !void {
        if (p.output.items.len == 0) return;
        try p.newline();
        if (!std.mem.endsWith(u8, p.output.items, "\n\n")) try p.output.append(p.gpa, '\n');
    }
    fn trivia(p: *Printer, text: []const u8, preserve_blank: bool) !void {
        var offset: usize = 0;
        while (std.mem.indexOfPos(u8, text, offset, "//")) |start| {
            var end = start;
            while (end < text.len and text[end] != '\n' and text[end] != '\r') end += 1;
            const inline_comment = std.mem.indexOfAny(u8, text[offset..start], "\r\n") == null and p.output.items.len > 0;
            if (inline_comment) {
                if (p.output.items[p.output.items.len - 1] == '\n') p.output.items.len -= 1;
                try p.space();
            } else if (preserve_blank and hasBlankLine(text[offset..start])) try p.blankLine() else try p.newline();
            try p.write(std.mem.trimEnd(u8, text[start..end], " \t"));
            try p.newline();
            offset = end;
        }
        if (preserve_blank and hasBlankLine(text[offset..])) try p.blankLine();
    }
};

fn hasBlankLine(text: []const u8) bool {
    var lines: usize = 0;
    var i: usize = 0;
    while (i < text.len) : (i += 1) {
        if (text[i] == '\r') {
            if (i + 1 < text.len and text[i + 1] == '\n') i += 1;
            lines += 1;
        } else if (text[i] == '\n') lines += 1;
        if (lines >= 2) return true;
    }
    return false;
}

fn groupNegations(gpa: Allocator, tree: *const Ast) !?[:0]u8 {
    var tokens: std.ArrayList(Ast.TokenIndex) = .empty;
    defer tokens.deinit(gpa);
    for (tree.nodes.items(.tag), tree.nodes.items(.data), tree.nodes.items(.main_token)) |tag, data, token| {
        if (tag != .logical_not) continue;
        switch (tree.nodeTag(data.node)) {
            .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .range_binding => {
                try tokens.append(gpa, token);
                try tokens.append(gpa, tree.lastToken(data.node));
            },
            else => {},
        }
    }
    if (tokens.items.len == 0) return null;
    // Nested comparisons can occur in conditionals inside either operand.
    std.mem.sort(Ast.TokenIndex, tokens.items, {}, std.sort.asc(Ast.TokenIndex));
    var text = try std.ArrayList(u8).initCapacity(gpa, tree.source.len + tokens.items.len + 1);
    defer text.deinit(gpa);
    var start: usize = 0;
    for (tokens.items) |index| {
        const token = tree.tokens.items[index];
        text.appendSliceAssumeCapacity(tree.source[start..token.loc.end]);
        text.appendAssumeCapacity(if (token.tag == .keyword_not) '(' else ')');
        start = token.loc.end;
    }
    text.appendSliceAssumeCapacity(tree.source[start..]);
    return try text.toOwnedSliceSentinel(gpa, 0);
}

pub fn format(gpa: Allocator, input: [:0]const u8, path: []const u8, diagnostics: *std.Io.Writer) ![]u8 {
    var tree = try Ast.parse(gpa, input);
    defer tree.deinit(gpa);
    if (tree.errors.items.len != 0) {
        for (tree.errors.items) |err| {
            const location = tree.tokenLocation(err.token);
            try diagnostics.print("{s}:{d}:{d}: ", .{ path, location.line + 1, location.column + 1 });
            try tree.renderError(err, diagnostics);
            try diagnostics.writeByte('\n');
        }
        return error.InvalidSource;
    }
    // Insert groups before layout so indentation, comments and line breaking
    // see the same tokens on the first and subsequent formatting passes.
    const grouped = try groupNegations(gpa, &tree);
    defer if (grouped) |text| gpa.free(text);
    const source = grouped orelse input;
    if (grouped != null) {
        const parsed = try Ast.parse(gpa, source);
        tree.deinit(gpa);
        tree = parsed;
        assert(tree.errors.items.len == 0);
    }
    var p: Printer = .{ .gpa = gpa };
    errdefer p.output.deinit(gpa);
    // `spaced`: on one line, with a space inside each brace.
    const Block = struct { list: bool, empty: bool, spaced: bool = false };
    var entity_header = false;
    var blocks: std.ArrayList(Block) = .empty;
    defer blocks.deinit(gpa);
    var bracket_depth: usize = 0;
    var using = false;
    var previous: Tokenizer.Token.Tag = .eof;
    var external_name = false;
    var paren_depth: usize = 0;
    var end: usize = 0;
    // Everything the loop below carries from token to token, apart from the
    // stacks: restoring it (and truncating the stacks) rewinds the formatter.
    const State = struct { token: usize, output: usize, indent: usize, blocks: usize, bracket_depth: usize, paren_depth: usize, end: usize, using: bool, external_name: bool, previous: Tokenizer.Token.Tag };
    // One entry per open reducer (`sum {`). Its braces count as parentheses
    // (`paren_depth`), not as a block: `parens` and `blocks` are the depths
    // just inside its `{`, `indent` the indentation around it.
    // A reducer is first written on one line (`broken` false). If that line
    // gets a line break or grows past `max_reducer_width`, the formatter
    // rewinds to `start` and lays the outermost such reducer out broken:
    //     sum {
    //         value
    //         for variables
    //         where
    //             predicate and
    //             predicate
    //     } else default
    const Reducer = struct { parens: usize, blocks: usize, indent: usize, broken: bool, start: State };
    var reducers: std.ArrayList(Reducer) = .empty;
    defer reducers.deinit(gpa);
    // The token of the `{` that must open a broken reducer, set by a rewind.
    var break_at: ?usize = null;
    // Marks the `{` and `}` of every reducer.
    const reducer_brace = try gpa.alloc(bool, tree.tokens.items.len);
    defer gpa.free(reducer_brace);
    @memset(reducer_brace, false);
    for (tree.nodes.items(.tag), tree.nodes.items(.data), tree.nodes.items(.main_token)) |node_tag, data, main_token| {
        if (node_tag != .reducer and node_tag != .comprehension) continue;
        reducer_brace[if (node_tag == .comprehension) main_token else aggregateBrace(&tree, main_token)] = true;
        reducer_brace[data.reducer.end] = true;
    }
    // Marks the brackets of every read without keys, `total[]`, written
    // `total`: one form for a read of a relation without keys. Not where a
    // bare name would mean something else: a variable of that name
    // (declared anywhere in the file, which errs toward keeping them), or
    // before `orelse`, which a bare identifier does not take.
    var variables: std.StringHashMapUnmanaged(void) = .empty;
    defer variables.deinit(gpa);
    for (tree.nodes.items(.tag), tree.nodes.items(.data)) |node_tag, data| switch (node_tag) {
        .typed_binding => try variables.put(gpa, tree.tokenSlice(tree.nodeMainToken(data.binding.name)), {}),
        .local_binding => if (tree.nodeTag(data.binding.name) == .identifier) try variables.put(gpa, tree.tokenSlice(tree.nodeMainToken(data.binding.name)), {}),
        .variables => for (tree.extra_data.items[data.extra_range.start..data.extra_range.end]) |item| {
            if (tree.nodeTag(item) == .identifier) try variables.put(gpa, tree.tokenSlice(tree.nodeMainToken(item)), {});
        },
        .key_binding => if (tree.nodeTag(data.node) == .identifier) try variables.put(gpa, tree.tokenSlice(tree.nodeMainToken(data.node)), {}),
        else => {},
    };
    const empty_read = try gpa.alloc(bool, tree.tokens.items.len);
    defer gpa.free(empty_read);
    @memset(empty_read, false);
    for (tree.nodes.items(.tag), tree.nodes.items(.data)) |node_tag, data| {
        if (node_tag != .read or data.call.arguments.start != data.call.arguments.end) continue;
        // A bare name ends in its last segment.
        const close = data.call.end;
        if (tree.tokens.items[close].tag != .bracket_close) continue;
        assert(tree.tokens.items[close - 1].tag == .bracket_open);
        const segments = tree.nodeData(data.call.name).extra_range;
        if (segments.end - segments.start == 1) {
            if (tree.tokens.items[close + 1].tag == .keyword_orelse) continue;
            if (variables.contains(tree.tokenSlice(tree.nodeMainToken(data.call.name)))) continue;
        }
        // A comment between the brackets is kept, and so are they.
        if (std.mem.indexOf(u8, source[tree.tokens.items[close - 1].loc.end..tree.tokens.items[close].loc.start], "//") != null) continue;
        empty_read[close - 1] = true;
        empty_read[close] = true;
    }
    // Marks the `else` of every defaulted call argument (`c else 0.0`), of
    // a read, a field or a reducer after its braces, and the `where` of a
    // quantifier; other `where` tokens are inside reducers. Also marks every `and` and `or` that stays on its line.
    const argument_else = try gpa.alloc(bool, tree.tokens.items.len);
    defer gpa.free(argument_else);
    @memset(argument_else, false);
    // Marks the `(` and `)` of every parenthesized group laid out over
    // several lines: one that holds a block or a comment. Its lines after
    // the first are indented, so the group reads as one operand:
    //     (p(x) or
    //         exists y {
    //             q(x, y)
    //         }) and
    //     r(x)
    // Any other group stays on its line, connectives included.
    const broken_group = try gpa.alloc(bool, tree.tokens.items.len);
    defer gpa.free(broken_group);
    @memset(broken_group, false);
    for (tree.nodes.items(.tag), tree.nodes.items(.data), tree.nodes.items(.main_token)) |node_tag, data, main_token| {
        // A quantifier's braces are a group too: those are a block.
        if (node_tag == .grouped and tree.tokens.items[main_token].tag == .paren_open) {
            const tokens = tree.tokens.items;
            var depth: usize = 0;
            var broken = false;
            var connective = false;
            var close: usize = main_token;
            while (true) : (close += 1) {
                switch (tokens[close].tag) {
                    .paren_open, .bracket_open => depth += 1,
                    .brace_open => {
                        depth += 1;
                        broken = broken or !reducer_brace[close];
                    },
                    .paren_close, .bracket_close, .brace_close => depth -= 1,
                    .keyword_and, .keyword_or => connective = connective or depth == 1,
                    else => {},
                }
                if (depth == 0) break;
                broken = broken or std.mem.indexOf(u8, source[tokens[close].loc.end..tokens[close + 1].loc.start], "//") != null;
            }
            if (broken and connective) {
                broken_group[main_token] = true;
                broken_group[close] = true;
            } else if (!broken) {
                depth = 0;
                for (main_token..close) |token| switch (tokens[token].tag) {
                    .paren_open, .bracket_open, .brace_open => depth += 1,
                    .paren_close, .bracket_close, .brace_close => depth -= 1,
                    .keyword_and, .keyword_or => if (depth == 1) {
                        argument_else[token] = true;
                    },
                    else => {},
                };
            }
        }
        if (node_tag == .reducer) {
            // `min { ... } else 0.0`: the default after the braces.
            if (data.reducer.default != 0 and tree.firstToken(data.reducer.default) > data.reducer.end) argument_else[data.reducer.end + 1] = true;
        }
        if (node_tag == .defaulted or node_tag == .field_default) argument_else[main_token] = true;
        // Its filter stays on the line of the quantifier, connectives included.
        if ((node_tag == .forall or node_tag == .exists) and data.forall.filter != 0) {
            if (node_tag == .forall and tree.tokenTag(main_token) != .keyword_forall) continue;
            const first = tree.firstToken(data.forall.filter);
            argument_else[first - 1] = true;
            for (first..tree.lastToken(data.forall.filter) + 1) |token| switch (tree.tokens.items[token].tag) {
                .keyword_and, .keyword_or => argument_else[token] = true,
                else => {},
            };
        }
    }
    // Every ``use`` with a tree and no comment inside, written canonically
    // (`useTree`): its text and its `;`.
    const Use = struct { token: usize, text: []const u8, semicolon: usize };
    var uses: std.ArrayList(Use) = .empty;
    defer {
        for (uses.items) |entry| gpa.free(entry.text);
        uses.deinit(gpa);
    }
    for (tree.nodes.items(.tag), tree.nodes.items(.data), tree.nodes.items(.main_token)) |node_tag, data, main_token| {
        if (node_tag != .use_decl) continue;
        const semicolon = data.use_decl.end;
        if (std.mem.indexOf(u8, source[tree.tokens.items[main_token].loc.end..tree.tokens.items[semicolon].loc.start], "//") != null) continue;
        var text: std.ArrayList(u8) = .empty;
        errdefer text.deinit(gpa);
        try useTree(gpa, &tree, data.use_decl.tree, &text);
        try uses.append(gpa, .{ .token = main_token, .text = try text.toOwnedSlice(gpa), .semicolon = semicolon });
    }
    if (uses.items.len > 1) for (uses.items[1..], uses.items[0 .. uses.items.len - 1]) |entry, before| assert(before.token < entry.token);
    var next_use: usize = 0;
    const lists = try multilineLists(gpa, &tree);
    defer lists.deinit(gpa);
    const multiline = lists.multiline;
    // Only commas separating projection fields, not commas inside terms.
    for (tree.nodes.items(.tag), tree.nodes.items(.data)) |tag, d| {
        if (tag != .output_decl) continue;
        const fields = tree.listItems(d.definition.variables).?;
        for (fields) |field| {
            if (tree.nodeData(field) != .node) continue;
            const after = tree.lastToken(tree.nodeData(field).node) + 1;
            if (tree.tokenTag(after) == .comma) multiline[after] = true;
        }
    }
    const short_checks = try shortEntityChecks(gpa, &tree, empty_read);
    defer gpa.free(short_checks);
    var i: usize = 0;
    while (i < tree.tokens.items.len) {
        const token = tree.tokens.items[i];
        const start: State = .{ .token = i, .output = p.output.items.len, .indent = p.indent, .blocks = blocks.items.len, .bracket_depth = bracket_depth, .paren_depth = paren_depth, .end = end, .using = using, .external_name = external_name, .previous = previous };
        // These keywords start declarations, as `define` does.
        const check_keyword = switch (token.tag) {
            .keyword_expect, .keyword_entity, .keyword_insert, .keyword_remove, .keyword_update => true,
            else => false,
        };
        const declaration = check_keyword or bracket_depth == 0 and switch (token.tag) {
            .keyword_define, .keyword_function, .keyword_choose, .keyword_require, .keyword_minimize, .keyword_maximize, .keyword_output, .keyword_module, .keyword_use, .keyword_let => true,
            else => false,
        };
        if (empty_read[i]) {
            try p.trivia(source[end..token.loc.start], false);
            end = token.loc.end;
            i += 1;
            continue;
        }
        try p.trivia(source[end..token.loc.start], declaration);
        end = token.loc.end;
        const tag = token.tag;
        const text = source[token.loc.start..token.loc.end];
        switch (tag) {
            .eof => break,
            .keyword_define, .keyword_function, .keyword_choose, .keyword_require, .keyword_minimize, .keyword_maximize, .keyword_output, .keyword_module, .keyword_use, .keyword_let => {
                // `uses` are in token order, as the tokens are visited.
                while (next_use < uses.items.len and uses.items[next_use].token < i) next_use += 1;
                const canonical: ?Use = if (tag == .keyword_use and bracket_depth == 0 and next_use < uses.items.len and uses.items[next_use].token == i) uses.items[next_use] else null;
                if (canonical) |entry| {
                    try p.newline();
                    try p.write("use ");
                    try p.write(entry.text);
                    previous = .identifier;
                    end = tree.tokens.items[entry.semicolon - 1].loc.end;
                    i = entry.semicolon;
                    continue;
                }
                if (bracket_depth > 0) {
                    try p.write(text);
                } else {
                    try p.newline();
                    try p.write(text);
                    try p.space();
                    using = tag == .keyword_use;
                }
            },
            .brace_open => if (reducer_brace[i]) {
                try p.space();
                try p.write(text);
                paren_depth += 1;
                const broken = break_at == i;
                if (broken) break_at = null;
                try reducers.append(gpa, .{ .parens = paren_depth, .blocks = blocks.items.len, .indent = p.indent, .broken = broken, .start = start });
                if (broken) {
                    p.indent += 1;
                    try p.newline();
                } else try p.space();
            } else {
                const list = using and previous == .double_colon;
                const empty = i + 1 < tree.tokens.items.len and tree.tokens.items[i + 1].tag == .brace_close and std.mem.indexOf(u8, source[token.loc.end..tree.tokens.items[i + 1].loc.start], "//") == null;
                if (!list) try p.space();
                try p.write("{");
                // Entity fields: on one line, or one per line
                // (`multilineLists`), as in Zig.
                const fields = entity_header;
                entity_header = false;
                // An expectation of one condition in an entity: on one line, if
                // it fits.
                const short = short_checks[i] != 0 and lineWidth(p.output.items) + 2 + short_checks[i] + 2 <= max_reducer_width;
                const spaced = (fields and !multiline[i]) or short;
                try blocks.append(gpa, .{ .list = list or spaced, .empty = empty, .spaced = spaced });
                if (spaced) {
                    try p.space();
                } else if (!list and !empty) {
                    p.indent += 1;
                    try p.newline();
                }
            },
            .brace_close => if (reducer_brace[i]) {
                const reducer = reducers.items[reducers.items.len - 1];
                assert(reducer.parens == paren_depth);
                if (reducer.broken) {
                    p.indent = reducer.indent;
                    try p.newline();
                } else try p.space();
                try p.write(text);
                paren_depth -= 1;
            } else {
                const block = blocks.pop().?;
                if (!block.list and !block.empty) {
                    p.indent -= 1;
                    try p.newline();
                }
                p.trim();
                if (block.spaced) try p.space();
                try p.write("}");
            },
            .bracket_open => {
                p.trim();
                try p.write(text);
                bracket_depth += 1;
            },
            .bracket_close => {
                p.trim();
                try p.write(text);
                bracket_depth -= 1;
            },
            .range => {
                p.trim();
                try p.write(text);
            },
            // An integer keeps its space before `.`: `1.e` is no token.
            .double_colon, .period => {
                if (tag == .period and previous == .integer) try p.space() else p.trim();
                try p.write(text);
            },
            .colon => {
                p.trim();
                try p.write(text);
                try p.space();
            },
            .comma => {
                p.trim();
                try p.write(text);
                if (multiline[i]) try p.newline() else try p.space();
            },
            .semicolon => {
                p.trim();
                try p.write(text);
                try p.newline();
                using = false;
            },
            .paren_open => {
                if (previous != .identifier and previous != .bracket_close and previous != .bracket_open and previous != .paren_open and previous != .paren_close and !external_name) try p.space();
                try p.write(text);
                paren_depth += 1;
                if (broken_group[i]) p.indent += 1;
                if (multiline[i]) {
                    p.indent += 1;
                    try p.newline();
                }
            },
            .paren_close => {
                if (multiline[i] or broken_group[i]) p.indent -= 1;
                p.trim();
                try p.write(text);
                paren_depth -|= 1;
            },
            .keyword_for, .keyword_where, .keyword_else, .keyword_orelse => if (argument_else[i] or reducers.items.len == 0 or previous == .brace_close and tag == .keyword_else) {
                try p.space();
                try p.write(text);
                try p.space();
            } else {
                // Other than a default's `else` and a quantifier's `where`,
                // these keywords occur in reducers only.
                const reducer = reducers.items[reducers.items.len - 1];
                if (reducer.broken) {
                    p.indent = reducer.indent + 1;
                    try p.newline();
                } else try p.space();
                try p.write(text);
                if (reducer.broken and tag == .keyword_where) {
                    p.indent += 1;
                    try p.newline();
                } else try p.space();
            },
            .minus => if (unaryContext(previous)) {
                // A sign stays attached to its operand: `(-1, 2)`, `x = -1`.
                if (previous != .paren_open and previous != .bracket_open) try p.space();
                try p.write(text);
            } else {
                try p.space();
                try p.write(text);
                try p.space();
            },
            .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .plus, .star, .slash, .percent => {
                try p.space();
                try p.write(text);
                try p.space();
            },
            .arrow => {
                if (previous != .paren_open) try p.space();
                try p.write(text);
                try p.space();
            },
            .keyword_and, .keyword_or => {
                // Directly in a reducer (not in a block of its predicate) the
                // connective stays on the line, unless the reducer is broken
                // and the connective is not in parentheses.
                const in_reducer = reducers.items.len > 0 and reducers.items[reducers.items.len - 1].blocks == blocks.items.len;
                const stays = argument_else[i] or (in_reducer and (!reducers.items[reducers.items.len - 1].broken or reducers.items[reducers.items.len - 1].parens != paren_depth));
                // In brackets (a reducer's filter in a read's keys) it stays
                // on the line too.
                if (stays or bracket_depth > 0) {
                    try p.space();
                    try p.write(text);
                    try p.space();
                } else {
                    try p.space();
                    try p.write(text);
                    try p.newline();
                }
            },
            else => if (check_keyword) {
                try p.newline();
                try p.write(text);
                try p.space();
                entity_header = tag == .keyword_entity;
            } else {
                if (p.output.items.len > 0) {
                    const last = p.output.items[p.output.items.len - 1];
                    if (std.ascii.isAlphanumeric(last) or std.mem.indexOfScalar(u8, "_\"})]", last) != null) try p.space();
                }
                try p.write(text);
            },
        }
        external_name = tag == .string and previous == .at;
        previous = tag;
        if (tag == .semicolon) entity_header = false;
        // The last item of a list laid out one item per line ends in a
        // comma, as if the source had it: a comment after the item stays on
        // its line, after the comma.
        if (lists.comma_after[i]) {
            p.trim();
            try p.write(",");
            try p.newline();
            previous = .comma;
        }
        // Reducers still on one line are the innermost ones and share the
        // current line, so they overflow together: break the outermost.
        var flat = reducers.items.len;
        while (flat > 0 and !reducers.items[flat - 1].broken) flat -= 1;
        if (flat < reducers.items.len) {
            const rewind = reducers.items[flat].start;
            const line = if (std.mem.lastIndexOfScalar(u8, p.output.items, '\n')) |newline| newline + 1 else 0;
            if (line > rewind.output or p.output.items.len - line > max_reducer_width) {
                p.output.items.len = rewind.output;
                p.indent = rewind.indent;
                blocks.items.len = rewind.blocks;
                reducers.items.len = flat;
                bracket_depth = rewind.bracket_depth;
                paren_depth = rewind.paren_depth;
                end = rewind.end;
                using = rewind.using;
                external_name = rewind.external_name;
                previous = rewind.previous;
                break_at = rewind.token;
                i = rewind.token;
                continue;
            }
        }
        if (tag == .brace_close and reducer_brace[i]) _ = reducers.pop();
        i += 1;
    }
    try p.newline();
    return p.output.toOwnedSlice(gpa);
}

/// The `use` tree `index` as `mica fmt` writes it: the trees in a group
/// sorted by their text, and a group of one tree written without braces
/// (`std::{sum}` is `std::sum`). Appends to `out`.
fn useTree(gpa: Allocator, tree: *const Ast, index: Ast.Node.Index, out: *std.ArrayList(u8)) Allocator.Error!void {
    const data = tree.nodeData(index).use_tree;
    const path = data.path;
    if (tree.nodeTag(path) == .identifier) {
        try out.appendSlice(gpa, tree.tokenSlice(tree.nodeMainToken(path)));
    } else for (tree.span(tree.nodeData(path).extra_range), 0..) |segment, i| {
        if (i != 0) try out.appendSlice(gpa, "::");
        try out.appendSlice(gpa, tree.tokenSlice(tree.nodeMainToken(segment)));
    }
    const items = tree.span(data.items);
    if (items.len == 0) {
        if (data.alias != 0) {
            try out.appendSlice(gpa, " as ");
            try out.appendSlice(gpa, tree.tokenSlice(tree.nodeMainToken(data.alias)));
        }
        return;
    }
    try out.appendSlice(gpa, "::");
    if (items.len == 1) return useTree(gpa, tree, items[0], out);
    const texts = try gpa.alloc([]u8, items.len);
    defer gpa.free(texts);
    var written: usize = 0;
    defer for (texts[0..written]) |text| gpa.free(text);
    for (items, texts) |item, *text| {
        var one: std.ArrayList(u8) = .empty;
        errdefer one.deinit(gpa);
        try useTree(gpa, tree, item, &one);
        text.* = try one.toOwnedSlice(gpa);
        written += 1;
    }
    std.mem.sort([]u8, texts, {}, struct {
        fn less(_: void, a: []u8, b: []u8) bool {
            return std.mem.order(u8, a, b) == .lt;
        }
    }.less);
    try out.append(gpa, '{');
    for (texts, 0..) |text, i| {
        if (i != 0) try out.appendSlice(gpa, ", ");
        try out.appendSlice(gpa, text);
    }
    try out.append(gpa, '}');
}

/// The `{` of the aggregate whose name starts at token `main`.
fn aggregateBrace(tree: *const Ast, main: Ast.TokenIndex) usize {
    var i: usize = main + 1;
    while (tree.tokens.items[i].tag == .double_colon) i += 2;
    assert(tree.tokens.items[i].tag == .brace_open);
    return i;
}

/// A minus after these tokens negates its operand rather than subtracting.
fn unaryContext(previous: Tokenizer.Token.Tag) bool {
    return switch (previous) {
        .eof, .paren_open, .bracket_open, .brace_open, .comma, .semicolon, .colon, .range, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .plus, .minus, .star, .slash, .percent, .keyword_and, .keyword_or, .keyword_not => true,
        else => false,
    };
}

pub const Options = struct {
    pub const help =
        \\NAME
        \\    mica fmt - format Mica source
        \\
        \\SYNOPSIS
        \\    mica fmt [--check] [--add-types] [<file>...]
        \\    mica fmt [--check] [--add-types] --stdin
        \\
        \\DESCRIPTION
        \\    Format source files in place, or read source from standard input.
        \\    Without files, format the project's model (mica.zon) and every
        \\    file it uses.
        \\
        \\OPTIONS
        \\    --check
        \\        Check formatting without rewriting files.
        \\
        \\    --stdin
        \\        Read standard input and write formatted source to standard output.
        \\
        \\    --add-types
        \\        Instead of formatting, add the inferred type to every head
        \\        parameter without one, e.g. `define p(x)` becomes `define p(x: i64)`.
        \\        Each file is analyzed on its own; parameters whose type comes
        \\        from an external table or an imported file are left as they are.
        \\
        \\    --
        \\        Treat remaining arguments as file names.
        \\
    ;
    check: bool = false,
    stdin: bool = false,
    @"add-types": bool = false,
    @"--": void = {},
    paths: []const []const u8 = &.{},
};

/// Formats `options.paths`, relative to `dir`, in place, or standard input.
/// Returns the exit status: 1 when a file does not parse (or, with
/// `options.check`, is not formatted), 2 for invalid options.
pub fn run(gpa: Allocator, io: std.Io, dir: std.Io.Dir, options: Options, out: *std.Io.Writer, err: *std.Io.Writer) !u8 {
    const check = options.check;
    const stdin = options.stdin;
    if ((stdin and options.paths.len != 0) or (!stdin and options.paths.len == 0)) {
        try err.writeAll(if (stdin) "--stdin formats standard input; give no files with it.\nRun 'mica fmt --help' for usage.\n" else "Give files to format, or --stdin.\nRun 'mica fmt --help' for usage.\n");
        return 2;
    }
    if (stdin) {
        var buffer: [4096]u8 = undefined;
        var reader = std.Io.File.stdin().reader(io, &buffer);
        const source = try reader.interface.allocRemainingAlignedSentinel(gpa, .unlimited, .of(u8), 0);
        defer gpa.free(source);
        const result = rewrite(gpa, options, source, "<stdin>", err) catch |e| {
            if (e == error.InvalidSource) return 1;
            return e;
        };
        defer gpa.free(result);
        if (check) return @intFromBool(!std.mem.eql(u8, source, result));
        try out.writeAll(result);
        return 0;
    }
    var status: u8 = 0;
    for (options.paths) |path| {
        formatFile(gpa, io, dir, options, path, out, err) catch |e| {
            if (e == error.OutOfMemory) return e;
            if (e != error.InvalidSource and e != error.Unformatted) try err.print("{s}: {s}\n", .{ path, @errorName(e) });
            status = 1;
        };
    }
    return status;
}

fn rewrite(gpa: Allocator, options: Options, source: [:0]const u8, path: []const u8, diagnostics: *std.Io.Writer) ![]u8 {
    return if (options.@"add-types") addTypes(gpa, source, path, diagnostics) else format(gpa, source, path, diagnostics);
}

/// `source` with `: <type>` after every head parameter that has no type, as
/// analysis infers it.
/// Nothing else changes. Caller owns the result.
pub fn addTypes(gpa: Allocator, source: [:0]const u8, path: []const u8, diagnostics: *std.Io.Writer) ![]u8 {
    var tree = try Ast.parseWithOptions(gpa, source, .{ .require_parameter_types = false });
    defer tree.deinit(gpa);
    if (tree.errors.items.len != 0) {
        for (tree.errors.items) |err| {
            const location = tree.tokenLocation(err.token);
            try diagnostics.print("{s}:{d}:{d}: ", .{ path, location.line + 1, location.column + 1 });
            try tree.renderError(err, diagnostics);
            try diagnostics.writeByte('\n');
        }
        return error.InvalidSource;
    }
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .require_types = false });
    defer air.deinit();
    if (air.diagnostics.len != 0) {
        for (air.diagnostics) |d| try diagnostics.print("{s}:{d}:{d}: {s}\n", .{ path, d.location.line + 1, d.location.column + 1, d.message });
        return error.InvalidSource;
    }
    const Insertion = struct { offset: usize, ty: []const u8 };
    // Domain binders carry their types through membership. The generated
    // expectations share these source locations with the head.
    var domains: std.AutoHashMapUnmanaged(usize, void) = .empty;
    defer domains.deinit(gpa);
    for (tree.nodes.items(.tag), tree.nodes.items(.data), tree.nodes.items(.main_token)) |tag, data, token| {
        if (tag == .identifier and data == .binding)
            try domains.put(gpa, tree.tokens.items[token].loc.start, {});
    }
    var insertions: std.ArrayList(Insertion) = .empty;
    defer insertions.deinit(gpa);
    for (air.definitions) |definition| {
        const relation = air.relations[definition.relation];
        // Instance and comparison-side relations reuse the `forall`
        // binders of a check. None of these are typed head parameters.
        if (relation.metadata.role == .instances or relation.metadata.role == .side or relation.kind == .requirement) continue;
        const columns = relation.columns;
        for (definition.parameters, columns[0..definition.parameters.len]) |ref, ty| {
            const inst = air.instructions[ref];
            // `_` in a `remove` head takes no type.
            if (inst.data != .arg or ty == .unknown or std.mem.eql(u8, inst.data.arg, "_")) continue;
            const location = inst.location;
            if (domains.contains(location.start)) continue;
            // Headless rows name their columns k0, k1, ... at the `define` token.
            if (!std.mem.eql(u8, source[location.start..location.end], inst.data.arg)) continue;
            var next = location.end;
            while (next < source.len and std.ascii.isWhitespace(source[next])) next += 1;
            if (next < source.len and source[next] == ':') continue;
            try insertions.append(gpa, .{ .offset = location.end, .ty = @tagName(ty) });
        }
    }
    std.mem.sort(Insertion, insertions.items, {}, struct {
        fn lessThan(_: void, a: Insertion, b: Insertion) bool {
            return a.offset < b.offset;
        }
    }.lessThan);
    var out: std.ArrayList(u8) = .empty;
    errdefer out.deinit(gpa);
    var start: usize = 0;
    for (insertions.items) |insertion| {
        try out.appendSlice(gpa, source[start..insertion.offset]);
        try out.print(gpa, ": {s}", .{insertion.ty});
        start = insertion.offset;
    }
    try out.appendSlice(gpa, source[start..]);
    return out.toOwnedSlice(gpa);
}

/// Columns of the current (last) line of `output`.
fn lineWidth(output: []const u8) usize {
    const start = if (std.mem.lastIndexOfScalar(u8, output, '\n')) |newline| newline + 1 else 0;
    return output.len - start;
}

/// Per token: for the `{` of a check directly in an entity whose body is
/// one condition (no braces, `and`, `or` or comment), the width of the body
/// on one line; 0 for every other token. The brackets of `dropped` (empty
/// reads, written without them) do not count, so the width is the same
/// for the formatted text. Owned by the caller.
fn shortEntityChecks(gpa: Allocator, tree: *const Ast, dropped: []const bool) Allocator.Error![]usize {
    const tokens = tree.tokens.items;
    const widths = try gpa.alloc(usize, tokens.len);
    @memset(widths, 0);
    var open: std.ArrayList(usize) = .empty;
    defer open.deinit(gpa);
    for (tokens, 0..) |token, i| switch (token.tag) {
        .paren_open, .brace_open, .bracket_open => try open.append(gpa, i),
        .paren_close, .brace_close, .bracket_close => _ = open.pop(),
        .keyword_expect => {
            const start = open.getLastOrNull() orelse continue;
            if (!entityBrace(tokens, start)) continue;
            var brace = i + 1;
            while (brace < tokens.len and tokens[brace].tag != .brace_open) brace += 1;
            var width: usize = 0;
            var close = brace + 1;
            const short = while (close < tokens.len) : (close += 1) {
                switch (tokens[close].tag) {
                    .brace_close => break true,
                    .brace_open, .keyword_and, .keyword_or, .eof => break false,
                    else => {},
                }
                if (std.mem.indexOf(u8, tree.source[tokens[close - 1].loc.end..tokens[close].loc.start], "//") != null) break false;
                if (dropped[close]) continue;
                if (width != 0) width += 1;
                width += tokens[close].loc.end - tokens[close].loc.start;
            } else false;
            if (short and width != 0 and std.mem.indexOf(u8, tree.source[tokens[close - 1].loc.end..tokens[close].loc.start], "//") == null) widths[brace] = width;
        },
        else => {},
    };
    return widths;
}

/// How the lists that `mica fmt` lays out one item per line are written, as
/// in Zig. Both slices have one entry per token and are owned by the caller
/// (`deinit`).
const Lists = struct {
    /// Whether the token is the `(` or the entity's `{` of such a list, its
    /// closing token or a comma directly inside: a line break follows the
    /// opening token and each of these commas.
    multiline: []bool,
    /// Whether the token ends the last item of such a list and the source
    /// has no comma after it: the formatter writes one, so that every item
    /// of the list ends in a comma.
    comma_after: []bool,

    fn deinit(lists: Lists, gpa: Allocator) void {
        gpa.free(lists.multiline);
        gpa.free(lists.comma_after);
    }
};

/// A list in parentheses or an entity's braces lays out one item per line
/// when a comma precedes its closing token, and an entity with expectations
/// always does. So does a list of declared names that holds a comment, as a
/// comment ends its line: an entity's fields or the head of a declaration
/// (`headParen`).
fn multilineLists(gpa: Allocator, tree: *const Ast) Allocator.Error!Lists {
    const tokens = tree.tokens.items;
    const multiline = try gpa.alloc(bool, tokens.len);
    errdefer gpa.free(multiline);
    @memset(multiline, false);
    const comma_after = try gpa.alloc(bool, tokens.len);
    errdefer gpa.free(comma_after);
    @memset(comma_after, false);
    var open: std.ArrayList(usize) = .empty;
    defer open.deinit(gpa);
    for (tokens, 0..) |token, i| {
        // A comment before this token is directly inside the innermost open
        // bracket, also when this token closes it.
        if (i > 0 and std.mem.indexOf(u8, tree.source[tokens[i - 1].loc.end..token.loc.start], "//") != null) {
            if (open.getLastOrNull()) |start| {
                if (entityBrace(tokens, start) or (tokens[start].tag == .paren_open and headParen(tokens, start))) multiline[start] = true;
            }
        }
        switch (token.tag) {
            .paren_open, .brace_open => try open.append(gpa, i),
            .paren_close, .brace_close => {
                const start = open.pop() orelse continue;
                const list = token.tag == .paren_close or entityBrace(tokens, start);
                if (list and tokens[i - 1].tag == .comma) multiline[start] = true;
                multiline[i] = multiline[start];
                // An empty list has no item to end in a comma.
                if (multiline[start] and i - 1 != start) comma_after[i - 1] = lacksComma(tokens[i - 1].tag);
            },
            // A check directly in an entity's braces.
            .keyword_expect => if (open.getLastOrNull()) |start| {
                if (entityBrace(tokens, start)) {
                    multiline[start] = true;
                    // The fields before an entity's expectations end in a comma.
                    if (i - 1 != start) comma_after[i - 1] = lacksComma(tokens[i - 1].tag);
                }
            },
            else => {},
        }
    }
    // Commas directly inside a multiline list break their line.
    open.clearRetainingCapacity();
    for (tokens, 0..) |token, i| switch (token.tag) {
        .paren_open, .brace_open, .bracket_open => try open.append(gpa, i),
        .paren_close, .brace_close, .bracket_close => _ = open.pop(),
        .comma => if (open.getLastOrNull()) |start| {
            multiline[i] = multiline[start];
        },
        else => {},
    };
    return .{ .multiline = multiline, .comma_after = comma_after };
}

/// Whether the token before an entity's `expect` or before the closing token
/// of a multiline list ends an item without its comma: it is neither a comma
/// nor the `}` of the entity's previous expectation.
fn lacksComma(tag: Tokenizer.Token.Tag) bool {
    return tag != .comma and tag != .brace_close;
}

/// The keyword of the declaration whose name, `route` or `plan::route`, ends
/// before token `open`; null when no name ends there.
fn nameKeyword(tokens: []const Tokenizer.Token, open: usize) ?Tokenizer.Token.Tag {
    if (open < 2 or tokens[open - 1].tag != .identifier) return null;
    var name = open - 1;
    while (name >= 2 and tokens[name - 1].tag == .double_colon and tokens[name - 2].tag == .identifier) name -= 2;
    return if (name == 0) null else tokens[name - 1].tag;
}

/// Whether the `{` or `(` at token `open` is the `{` of an entity.
fn entityBrace(tokens: []const Tokenizer.Token, open: usize) bool {
    if (tokens[open].tag != .brace_open) return false;
    var start = open;
    if (start > 0 and tokens[start - 1].tag == .paren_close) {
        while (start > 0 and tokens[start].tag != .paren_open) start -= 1;
    }
    return nameKeyword(tokens, start) == .keyword_entity;
}

/// Whether the `(` at token `open` starts the head of a declaration: the
/// parameters after its name (`define route(`, `output plan::cost(`) or the
/// decisions of a `choose` after `->`.
fn headParen(tokens: []const Tokenizer.Token, open: usize) bool {
    assert(tokens[open].tag == .paren_open);
    if (open > 0 and tokens[open - 1].tag == .arrow) return true;
    return switch (nameKeyword(tokens, open) orelse return false) {
        .keyword_define, .keyword_function, .keyword_choose, .keyword_output, .keyword_insert, .keyword_remove, .keyword_update => true,
        else => false,
    };
}

fn formatFile(gpa: Allocator, io: std.Io, dir: std.Io.Dir, options: Options, path: []const u8, out: *std.Io.Writer, err: *std.Io.Writer) !void {
    const check = options.check;
    const source = try dir.readFileAllocOptions(io, path, gpa, .unlimited, .of(u8), 0);
    defer gpa.free(source);
    const result = try rewrite(gpa, options, source, path, err);
    defer gpa.free(result);
    if (std.mem.eql(u8, source, result)) return;
    if (check) {
        try out.print("{s}\n", .{path});
        return error.Unformatted;
    }
    const file = try dir.openFile(io, path, .{});
    defer file.close(io);
    const stat = try file.stat(io);
    var atomic = try dir.createFileAtomic(io, path, .{ .permissions = stat.permissions, .replace = true });
    defer atomic.deinit(io);
    try atomic.file.writePositionalAll(io, result, 0);
    try atomic.replace(io);
    try out.print("{s}\n", .{path});
}

test "formatter preserves comments and literals and is idempotent" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const formatted = try format(gpa, "use std::{sum}; // hello\nmodule app{define p(x: i64){ x = 1 or x = 2 } define out(s: i64){s = sum { x for x where x in 1..3 }}} // end\n", "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\use std::sum; // hello
        \\module app {
        \\    define p(x: i64) {
        \\        x = 1 or
        \\        x = 2
        \\    }
        \\    define out(s: i64) {
        \\        s = sum { x for x where x in 1..3 }
        \\    }
        \\} // end
        \\
    ).diff(formatted);
    const source = try gpa.dupeSentinel(u8, formatted, 0);
    defer gpa.free(source);
    const again = try format(gpa, source, "test", &err.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(formatted, again);
}

test "uses are written canonically: groups sorted, one path without braces" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const formatted = try format(gpa,
        \\use std::{sum,count , math::{sqrt as root}};
        \\use std::{max};
        \\module plan { use source::{b, A, a, c::{y, x}}; }
        \\
    , "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\use std::{count, math::sqrt as root, sum};
        \\use std::max;
        \\module plan {
        \\    use source::{A, a, b, c::{x, y}};
        \\}
        \\
    ).diff(formatted);
    const source = try gpa.dupeSentinel(u8, formatted, 0);
    defer gpa.free(source);
    const again = try format(gpa, source, "test", &err.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(formatted, again);
}

test "reducers that do not fit on a line break at their clauses" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const formatted = try format(gpa, "use std::{sum, count, max}; define cost(p: i64, total: f64) { total = sum { fixed * a + opening * o for m, fixed, opening, a, o where modeCosts(m, p, fixed, opening) and modeActive(m, p, a) and (modeOpened(m, p, o) or modeClosed(m, p, o)) } orelse 0 and p > 1 }\n" ++
        "define short(n: i64) { n = count { for x where q(x) and x > 1 } + max { x for x where q(x) } orelse 0 }\n" ++
        "define nested(n: i64) { n = 2 * sum { x * max { y for y where r(x, y) } for x where exists z { r(x, z) and z > 0 } } + 1 }\n" ++
        "define comment(n: i64) { n = sum { x for x where q(x) // every x\n } }\n", "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\use std::{count, max, sum};
        \\define cost(p: i64, total: f64) {
        \\    total = sum {
        \\        fixed * a + opening * o
        \\        for m, fixed, opening, a, o
        \\        where
        \\            modeCosts(m, p, fixed, opening) and
        \\            modeActive(m, p, a) and
        \\            (modeOpened(m, p, o) or modeClosed(m, p, o))
        \\    } orelse 0 and
        \\    p > 1
        \\}
        \\define short(n: i64) {
        \\    n = count { for x where q(x) and x > 1 } + max { x for x where q(x) } orelse 0
        \\}
        \\define nested(n: i64) {
        \\    n = 2 * sum {
        \\        x * max { y for y where r(x, y) }
        \\        for x
        \\        where
        \\            exists z {
        \\                r(x, z) and
        \\                z > 0
        \\            }
        \\    } + 1
        \\}
        \\define comment(n: i64) {
        \\    n = sum {
        \\        x
        \\        for x
        \\        where
        \\            q(x) // every x
        \\    }
        \\}
        \\
    ).diff(formatted);
    const source = try gpa.dupeSentinel(u8, formatted, 0);
    defer gpa.free(source);
    const again = try format(gpa, source, "test", &err.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(formatted, again);
}

test "binders: a domain and a filter stay with their variables" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const formatted = try format(gpa, "use std::{sum, min}; define f(t: f64) { t = sum { r[k]   for k } and t = sum { r[k] for k in d where k > 1 and k < 5 } and t = sum { p[a, b] for (a,b) in p } and t = min { r[k] for k } orelse 0.0 }\n" ++
        "expect c { exists (a, b) in p where a > 1 and b > 1 { p[a, b] > 2.5 and a > 0 } }\n" ++
        "expect d { forall k in d where k < 3 and k > 0 { r[k] > 1.0 } }\n" ++
        "define long(total: f64) { total = sum { assigned[nurse, day, shift] * weight[nurse, day, shift] * penalty[nurse, shift] * scale[] for nurse, day, shift } and total = sum { assigned[nurse, day, shift] * weight[nurse, day, shift] * penalty[nurse, shift] for day in horizon where day > 1 and day < 4 } orelse 0.0 }\n", "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\use std::{min, sum};
        \\define f(t: f64) {
        \\    t = sum { r[k] for k } and
        \\    t = sum { r[k] for k in d where k > 1 and k < 5 } and
        \\    t = sum { p[a, b] for (a, b) in p } and
        \\    t = min { r[k] for k } orelse 0.0
        \\}
        \\expect c {
        \\    exists (a, b) in p where a > 1 and b > 1 {
        \\        p[a, b] > 2.5 and
        \\        a > 0
        \\    }
        \\}
        \\expect d {
        \\    forall k in d where k < 3 and k > 0 {
        \\        r[k] > 1.0
        \\    }
        \\}
        \\define long(total: f64) {
        \\    total = sum {
        \\        assigned[nurse, day, shift] * weight[nurse, day, shift] * penalty[nurse, shift] * scale
        \\        for nurse, day, shift
        \\    } and
        \\    total = sum {
        \\        assigned[nurse, day, shift] * weight[nurse, day, shift] * penalty[nurse, shift]
        \\        for day in horizon
        \\        where
        \\            day > 1 and
        \\            day < 4
        \\    } orelse 0.0
        \\}
        \\
    ).diff(formatted);
}

test "a call argument's orelse is spaced like an operator, inside and outside reducers" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const formatted = try format(gpa, "use std::{sum}; define f(k: i64, c: f64) { s(k) and a(k,c   orelse   0.0) and c = sum { x for x where b(k, x orelse 1.0) } orelse 2.0 }\n", "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\use std::sum;
        \\define f(k: i64, c: f64) {
        \\    s(k) and
        \\    a(k, c orelse 0.0) and
        \\    c = sum { x for x where b(k, x orelse 1.0) } orelse 2.0
        \\}
        \\
    ).diff(formatted);
}

test "terms before `in` and a reducer's orelse after its braces" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const source = "use std::{sum, min}; define f(k: i64, t: f64) { 1 in d and k+1 in d and (k,1) in u and (k) in d and not k in r and not cost[k]>fee[] and t = min { r[j] for j }   orelse   0.0 }\n" ++
        "define long(node: i64, total: f64) { total = sum { assigned[node, day, shift] * weight[node, day, shift] * penalty[node, shift] for day, shift } orelse 0.0 }\n";
    const formatted = try format(gpa, source, "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\use std::{min, sum};
        \\define f(k: i64, t: f64) {
        \\    1 in d and
        \\    k + 1 in d and
        \\    (k, 1) in u and
        \\    (k) in d and
        \\    not (k in r) and
        \\    not (cost[k] > fee) and
        \\    t = min { r[j] for j } orelse 0.0
        \\}
        \\define long(node: i64, total: f64) {
        \\    total = sum {
        \\        assigned[node, day, shift] * weight[node, day, shift] * penalty[node, shift]
        \\        for day, shift
        \\    } orelse 0.0
        \\}
        \\
    ).diff(formatted);
    const reformat = try gpa.dupeSentinel(u8, formatted, 0);
    defer gpa.free(reformat);
    const again = try format(gpa, reformat, "test", &err.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(formatted, again);
}

test "a read without keys drops its brackets only where a bare name reads the same" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const source = "define total { 5 } define fee { 1 } define p(total: i64, x: i64) { total in 0..10 and total[] = total and x = fee[] and x = plan::cap[] and x = fee[] orelse 0 and x = r[sum { v for v where q(v) and v > 0 }] }\n";
    const formatted = try format(gpa, source, "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\define total {
        \\    5
        \\}
        \\define fee {
        \\    1
        \\}
        \\define p(total: i64, x: i64) {
        \\    total in 0..10 and
        \\    total[] = total and
        \\    x = fee and
        \\    x = plan::cap and
        \\    x = fee[] orelse 0 and
        \\    x = r[sum { v for v where q(v) and v > 0 }]
        \\}
        \\
    ).diff(formatted);
}

test "an integer keeps its space before a field, and an entity check's width ignores dropped brackets" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const source = "define p(x: f64) { x = 1 .f + 1.5 .g } entity E(id: i64) { a: f64 expect c { aaaaaaaaaa[ ] + bbbbbbbbbb[ ] + cccccccccc[ ] + dddddddddd[ ] + eeeeeeeeee[ ] + ffffffff[ ] > a } }\n";
    const formatted = try format(gpa, source, "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\define p(x: f64) {
        \\    x = 1 .f + 1.5.g
        \\}
        \\entity E(id: i64) {
        \\    a: f64,
        \\    expect c { aaaaaaaaaa + bbbbbbbbbb + cccccccccc + dddddddddd + eeeeeeeeee + ffffffff > a }
        \\}
        \\
    ).diff(formatted);
    const reformat = try gpa.dupeSentinel(u8, formatted, 0);
    defer gpa.free(reformat);
    const again = try format(gpa, reformat, "test", &err.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(formatted, again);
}

test "a parenthesized group stays on its line, or is indented around a block" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const formatted = try format(gpa,
        \\define f(k: i64) {
        \\    s(k) and (k = 1 or
        \\    (k = 2 and t(k))) and (t(k) or exists j { u(k, j) and j > 0 }) and
        \\    (exists j { u(k, j) }) and (k > 3 or // high
        \\    k < 0)
        \\}
        \\
    , "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\define f(k: i64) {
        \\    s(k) and
        \\    (k = 1 or (k = 2 and t(k))) and
        \\    (t(k) or
        \\        exists j {
        \\            u(k, j) and
        \\            j > 0
        \\        }) and
        \\    (exists j {
        \\        u(k, j)
        \\    }) and
        \\    (k > 3 or // high
        \\        k < 0)
        \\}
        \\
    ).diff(formatted);
    const source = try gpa.dupeSentinel(u8, formatted, 0);
    defer gpa.free(source);
    const again = try format(gpa, source, "test", &err.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(formatted, again);
}

test "formatter handles decisions requirements objectives and external columns" {
    const gpa = std.testing.allocator;
    var diagnostics: std.Io.Writer.Allocating = .init(gpa);
    defer diagnostics.deinit();
    const formatted = try format(gpa, "// model\nmodule app{define worker(w:string){@\"duckdb://sql.workers\"(_,w)} " ++
        "choose staffing(w:string) -> (hours:integer,active:binary){worker(w)} choose finish -> (value: continuous); " ++
        "require nonnegative {exists x{finish(x) and x>=0.0}} " ++
        "require staffed { forall w where worker(w) { exists h,a{staffing(w,h,a) and h>=a}} } " ++
        "require worked{forall w in worker{exists h{staffing(w,h,_) and h>=1.0}}} " ++
        "minimize time { finish[] } maximize capacity { 1 }}", "model", &diagnostics.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\// model
        \\module app {
        \\    define worker(w: string) {
        \\        @"duckdb://sql.workers"(_, w)
        \\    }
        \\    choose staffing(w: string) -> (hours: integer, active: binary) {
        \\        worker(w)
        \\    }
        \\    choose finish -> (value: continuous);
        \\    require nonnegative {
        \\        exists x {
        \\            finish(x) and
        \\            x >= 0.0
        \\        }
        \\    }
        \\    require staffed {
        \\        forall w where worker(w) {
        \\            exists h, a {
        \\                staffing(w, h, a) and
        \\                h >= a
        \\            }
        \\        }
        \\    }
        \\    require worked {
        \\        forall w in worker {
        \\            exists h {
        \\                staffing(w, h, _) and
        \\                h >= 1.0
        \\            }
        \\        }
        \\    }
        \\    minimize time {
        \\        finish
        \\    }
        \\    maximize capacity {
        \\        1
        \\    }
        \\}
        \\
    ).diff(formatted);
    const source = try gpa.dupeSentinel(u8, formatted, 0);
    defer gpa.free(source);
    const again = try format(gpa, source, "model", &diagnostics.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(formatted, again);
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
}

test "arithmetic formatting preserves semantics and is idempotent" {
    const gpa = std.testing.allocator;
    const source = "define out(x: i64,y: i64,z: i64){x in -2..3 and y=-(x+1)*2/3 and z=x--1}";
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const formatted = try format(gpa, source, "test", &err.writer);
    defer gpa.free(formatted);
    const text = try gpa.dupeSentinel(u8, formatted, 0);
    defer gpa.free(text);
    const again = try format(gpa, text, "test", &err.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(formatted, again);
    var before_tree = try Ast.parse(gpa, source);
    defer before_tree.deinit(gpa);
    var before = try Air.analyze(gpa, &before_tree);
    defer before.deinit();
    try std.testing.expectEqual(@as(usize, 0), before.diagnostics.len);
    const expected = try before.renderAlloc(gpa);
    defer gpa.free(expected);
    var after_tree = try Ast.parse(gpa, text);
    defer after_tree.deinit(gpa);
    var after = try Air.analyze(gpa, &after_tree);
    defer after.deinit();
    try std.testing.expectEqual(@as(usize, 0), after.diagnostics.len);
    const actual = try after.renderAlloc(gpa);
    defer gpa.free(actual);
    // Formatting changes source locations, but must preserve every IR operation.
    var expected_lines = std.mem.splitScalar(u8, expected, '\n');
    var actual_lines = std.mem.splitScalar(u8, actual, '\n');
    while (expected_lines.next()) |line| {
        const actual_line = actual_lines.next() orelse return error.TestUnexpectedResult;
        const end = std.mem.indexOf(u8, line, " // ") orelse line.len;
        const actual_end = std.mem.indexOf(u8, actual_line, " // ") orelse actual_line.len;
        try std.testing.expectEqualStrings(line[0..end], actual_line[0..actual_end]);
    }
    try std.testing.expect(actual_lines.next() == null);
}

test "headless literal rows format one row per line" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const formatted = try format(gpa, "define prices{(1,5.0);(2,-7.5);} define week{0..7} define p(x: i64){x=-1}", "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\define prices {
        \\    (1, 5.0);
        \\    (2, -7.5);
        \\}
        \\define week {
        \\    0..7
        \\}
        \\define p(x: i64) {
        \\    x = -1
        \\}
        \\
    ).diff(formatted);
}

test "a single literal row after a head needs no semicolon" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const formatted = try format(gpa, "define one(x: i64){1} define neg(x: i64){-1} define pair(a: i64,b: i64){(1,2)} define grouped(x: i64){(1)} define trailing(a: i64,b: i64){(1,2,);(3,4)}", "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\define one(x: i64) {
        \\    1
        \\}
        \\define neg(x: i64) {
        \\    -1
        \\}
        \\define pair(a: i64, b: i64) {
        \\    (1, 2)
        \\}
        \\define grouped(x: i64) {
        \\    (1)
        \\}
        \\define trailing(a: i64, b: i64) {
        \\    (
        \\        1,
        \\        2,
        \\    );
        \\    (3, 4)
        \\}
        \\
    ).diff(formatted);
}

test "a trailing comma lays a list out one item per line, as in Zig" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const source = "use std::{sum}; entity Plant(id:string){capacity: f64} entity Store(id:string){demand: f64,} define route(p: Plant,s: Store,)->(cost: f64,){(\"a\",\"b\",1.0)} define r(p: Plant){route(p,_,c,) and c > sum { v for v where q(v,) }} update route(p,s,c){p=\"a\" and c=2.0}";
    const formatted = try format(gpa, source, "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\use std::sum;
        \\entity Plant(id: string) { capacity: f64 }
        \\entity Store(id: string) {
        \\    demand: f64,
        \\}
        \\define route(
        \\    p: Plant,
        \\    s: Store,
        \\) -> (
        \\    cost: f64,
        \\) {
        \\    ("a", "b", 1.0)
        \\}
        \\define r(p: Plant) {
        \\    route(
        \\        p,
        \\        _,
        \\        c,
        \\    ) and
        \\    c > sum {
        \\        v
        \\        for v
        \\        where
        \\            q(
        \\                v,
        \\            )
        \\    }
        \\}
        \\update route(p, s, c) {
        \\    p = "a" and
        \\    c = 2.0
        \\}
        \\
    ).diff(formatted);
    const formatted_z = try gpa.dupeSentinel(u8, formatted, 0);
    defer gpa.free(formatted_z);
    const again = try format(gpa, formatted_z, "test", &err.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(formatted, again);
}

test "blank lines separate declarations without detaching comments" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const result = try format(gpa, "define a(x: i64){ x = 1 }\n\n\n// Next definition.\ndefine b(x: i64){x=2}\ndefine c(x: i64){x=3}\n\nmodule app {\n define p(x: i64){ x = 1 }\r\n \r\n\r\n define q(x: i64){ x = 2 }\n}\n", "test", &err.writer);
    defer gpa.free(result);
    try snaptest.snap(@src(),
        \\define a(x: i64) {
        \\    x = 1
        \\}
        \\
        \\// Next definition.
        \\define b(x: i64) {
        \\    x = 2
        \\}
        \\define c(x: i64) {
        \\    x = 3
        \\}
        \\
        \\module app {
        \\    define p(x: i64) {
        \\        x = 1
        \\    }
        \\
        \\    define q(x: i64) {
        \\        x = 2
        \\    }
        \\}
        \\
    ).diff(result);
    const source = try gpa.dupeSentinel(u8, result, 0);
    defer gpa.free(source);
    const again = try format(gpa, source, "test", &err.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(result, again);
}

test "formatter preserves string contents and rejects invalid source" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const source = "define p(s: string){s=\"quotes: \\\" // literal\" or s=\"exists x: (x = 1)\" or q(\"text :and //\",1_000,1.25,true)} // tail\n";
    const result = try format(gpa, source, "test", &err.writer);
    defer gpa.free(result);
    try std.testing.expect(std.mem.indexOf(u8, result, "\"text :and //\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, result, "\"quotes: \\\" // literal\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, result, "\"exists x: (x = 1)\"") != null);
    try std.testing.expect(std.mem.indexOf(u8, result, "1_000, 1.25, true") != null);
    try std.testing.expect(std.mem.endsWith(u8, result, "} // tail\n"));
    const again_source = try gpa.dupeSentinel(u8, result, 0);
    defer gpa.free(again_source);
    const again = try format(gpa, again_source, "test", &err.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(result, again);
    try std.testing.expectError(error.InvalidSource, format(gpa, "define p(x: i64) {", "test", &err.writer));
    try std.testing.expectError(error.InvalidSource, format(gpa, "define p(x: i64) { x = 1__000 }", "test", &err.writer));
}

test "add-types inserts inferred head types and changes nothing else" {
    const gpa = std.testing.allocator;
    var diagnostics: std.Io.Writer.Allocating = .init(gpa);
    defer diagnostics.deinit();
    const typed = try addTypes(gpa,
        \\// untyped heads, as written before types were required
        \\use std::{sum};
        \\define p(x,  y: u64) { x = 1 and y = 2 }
        \\expect positive { forall k in 1..3 { k > 0 } }
        \\choose pick(k) -> (v: binary) { p(k, _) }
        \\define spend(k, s) { exists v { pick(k, v) and s = 2.0 * v } }
        \\require cap { forall k where pick(k, _) { exists s { spend(k, s) and s <= 1 } } }
        \\minimize cost { sum { v for k, v where pick(k, v) } }
        \\define rows { (1, "a") }
        \\define rate((i, j) in rows, d in 1..3) -> i64 { i + d }
        \\define ext(id) { @"duckdb://t"(id, _) and id > 0 }
    , "model", &diagnostics.writer);
    defer gpa.free(typed);
    try snaptest.snap(@src(),
        \\// untyped heads, as written before types were required
        \\use std::{sum};
        \\define p(x: i64,  y: u64) { x = 1 and y = 2 }
        \\expect positive { forall k in 1..3 { k > 0 } }
        \\choose pick(k: i64) -> (v: binary) { p(k, _) }
        \\define spend(k: i64, s: f64) { exists v { pick(k, v) and s = 2.0 * v } }
        \\require cap { forall k where pick(k, _) { exists s { spend(k, s) and s <= 1 } } }
        \\minimize cost { sum { v for k, v where pick(k, v) } }
        \\define rows { (1, "a") }
        \\define rate((i, j) in rows, d in 1..3) -> i64 { i + d }
        \\define ext(id: i64) { @"duckdb://t"(id, _) and id > 0 }
    ).diff(typed);
    try std.testing.expectEqualStrings("", diagnostics.written());
    try std.testing.expectError(error.InvalidSource, addTypes(gpa, "define p(x) { missing(x) }", "model", &diagnostics.writer));
    try std.testing.expectEqualStrings("model:1:15: unknown relation 'missing'\n", diagnostics.written());
}

test "an entity with expectations lists its fields one per line, and an expectation of one condition stays on its line" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const formatted = try format(gpa,
        \\entity Machine(id: string) { cpu: f64, memory: f64
        \\expect positiveCpu {cpu>0.0}
        \\    expect sane { memory >= cpu and cpu < 1000.0 } }
        \\entity Op(machine: Machine, step: i64);
        \\
    , "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\entity Machine(id: string) {
        \\    cpu: f64,
        \\    memory: f64,
        \\    expect positiveCpu { cpu > 0.0 }
        \\    expect sane {
        \\        memory >= cpu and
        \\        cpu < 1000.0
        \\    }
        \\}
        \\entity Op(machine: Machine, step: i64);
        \\
    ).diff(formatted);
}

/// The comments of `source` in order, one per line. They are read from
/// between its tokens, so a `//` in a string is not one. Fails when `source`
/// does not parse. Owned by the caller.
fn commentsOf(gpa: Allocator, source: [:0]const u8) ![]u8 {
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    var comments: std.ArrayList(u8) = .empty;
    errdefer comments.deinit(gpa);
    var end: usize = 0;
    for (tree.tokens.items) |token| {
        var lines = std.mem.tokenizeAny(u8, source[end..token.loc.start], "\r\n");
        while (lines.next()) |line| {
            const start = std.mem.indexOf(u8, line, "//") orelse continue;
            try comments.appendSlice(gpa, std.mem.trimEnd(u8, line[start..], " \t"));
            try comments.append(gpa, '\n');
        }
        end = token.loc.end;
    }
    return comments.toOwnedSlice(gpa);
}

/// `formatted`, the result of formatting `source`, parses, holds the
/// comments of `source` (each once, in order) and formats to itself.
fn expectStable(gpa: Allocator, source: [:0]const u8, formatted: []const u8) !void {
    const formatted_z = try gpa.dupeSentinel(u8, formatted, 0);
    defer gpa.free(formatted_z);
    const before = try commentsOf(gpa, source);
    defer gpa.free(before);
    const after = try commentsOf(gpa, formatted_z);
    defer gpa.free(after);
    try std.testing.expectEqualStrings(before, after);
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const again = try format(gpa, formatted_z, "test", &err.writer);
    defer gpa.free(again);
    try std.testing.expectEqualStrings(formatted, again);
}

test "a comment in an entity's fields lays them out one per line" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const source =
        \\entity Nurse(name: string) {
        \\    // the grade
        \\    grade: string,
        \\    // the contract
        \\    contract: string
        \\}
        \\entity Shift(day: i64, slot: string) { // of the horizon
        \\  hours: f64 // paid
        \\}
        \\entity Ward(id: i64) { // one per floor
        \\  // its beds
        \\  beds: i64
        \\  // none after this
        \\}
        \\module plan { entity Room(id: i64); // unique
        \\}
        \\entity plan::Desk(room: Room, // where it stands
        \\  number: i64);
        \\entity Bed(ward: Ward, number: i64); // no comment inside
        \\
    ;
    const formatted = try format(gpa, source, "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\entity Nurse(name: string) {
        \\    // the grade
        \\    grade: string,
        \\    // the contract
        \\    contract: string,
        \\}
        \\entity Shift(day: i64, slot: string) { // of the horizon
        \\    hours: f64, // paid
        \\}
        \\entity Ward(id: i64) { // one per floor
        \\    // its beds
        \\    beds: i64,
        \\    // none after this
        \\}
        \\module plan {
        \\    entity Room(id: i64); // unique
        \\}
        \\entity plan::Desk(room: Room, // where it stands
        \\number: i64);
        \\entity Bed(ward: Ward, number: i64); // no comment inside
        \\
    ).diff(formatted);
    try expectStable(gpa, source, formatted);
}

test "comments between an entity's fields and its expectations keep their lines" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const source =
        \\entity Machine(id: string) { // its name
        \\  cpu: f64
        \\  // every machine has a processor
        \\  expect positiveCpu { cpu > 0.0 } // strictly
        \\  // and a bound
        \\  expect sane { cpu < 1000.0 and // cores
        \\    id != "" }
        \\  // nothing else
        \\}
        \\entity Disk(id: string) { size: f64 // in GB
        \\  expect positiveSize { size > 0.0 } }
        \\
    ;
    const formatted = try format(gpa, source, "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\entity Machine(id: string) { // its name
        \\    cpu: f64,
        \\    // every machine has a processor
        \\    expect positiveCpu { cpu > 0.0 } // strictly
        \\    // and a bound
        \\    expect sane {
        \\        cpu < 1000.0 and // cores
        \\        id != ""
        \\    }
        \\    // nothing else
        \\}
        \\entity Disk(id: string) {
        \\    size: f64, // in GB
        \\    expect positiveSize { size > 0.0 }
        \\}
        \\
    ).diff(formatted);
    try expectStable(gpa, source, formatted);
}

test "a comment in a head lays its parameters out one per line" {
    const gpa = std.testing.allocator;
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const source =
        \\define route(
        \\    from: string, // a plant
        \\    // a store
        \\    to: string,
        \\) -> (cost: f64) { ("a", "b", 1.0) }
        \\choose ship(
        \\    // one per route
        \\    from: string, to: string
        \\) -> (amount: continuous, // tons
        \\  used: binary) { route(from, to, _) }
        \\output plan::shipped { for from, to, amount where ship(from, to, amount, _) {
        \\  from, to, // the route
        \\  amount // tons
        \\} }
        \\define open( // no parameters
        \\) { route(_, _, _) }
        \\update route(from, to, // the key
        \\  _) { from = "a" and to = "b" }
        \\
    ;
    const formatted = try format(gpa, source, "test", &err.writer);
    defer gpa.free(formatted);
    try snaptest.snap(@src(),
        \\define route(
        \\    from: string, // a plant
        \\    // a store
        \\    to: string,
        \\) -> (cost: f64) {
        \\    ("a", "b", 1.0)
        \\}
        \\choose ship(
        \\    // one per route
        \\    from: string,
        \\    to: string,
        \\) -> (
        \\    amount: continuous, // tons
        \\    used: binary,
        \\) {
        \\    route(from, to, _)
        \\}
        \\output plan::shipped {
        \\    for from, to, amount where ship(from, to, amount, _) {
        \\        from,
        \\        to, // the route
        \\        amount // tons
        \\    }
        \\}
        \\define open( // no parameters
        \\) {
        \\    route(_, _, _)
        \\}
        \\update route(
        \\    from,
        \\    to, // the key
        \\    _,
        \\) {
        \\    from = "a" and
        \\    to = "b"
        \\}
        \\
    ).diff(formatted);
    try expectStable(gpa, source, formatted);
}
