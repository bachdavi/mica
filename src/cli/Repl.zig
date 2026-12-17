//! Terminal editor for saved-run questions. The catalog and history live for
//! the session; individual edits and repaints use the general allocator.
const Repl = @This();
const std = @import("std");
const builtin = @import("builtin");
const Env = @import("Env.zig");
const Ast = @import("../language/Ast.zig");
const Tokenizer = @import("../language/Tokenizer.zig");
const saved_names = @import("../diagnostics/saved_names.zig");
const queries = @import("../query.zig");
const QueryScope = @import("QueryScope.zig");
const Text = []const u8;
const Allocator = std.mem.Allocator;

env: *const Env,
mode: Mode,
names: []const Text,
history: std.ArrayList(History) = .empty,
path: ?Text = null,

pub const supported = switch (builtin.os.tag) {
    .macos, .linux => true,
    else => false,
};

const Mode = enum { explain, query };

pub fn enabled(env: *const Env) bool {
    return supported and env.input == null and !env.plain_terminal and
        (std.Io.File.stdin().isTty(env.io) catch false) and
        (std.Io.File.stderr().supportsAnsiEscapeCodes(env.io) catch false);
}

pub fn init(env: *const Env, tree: *const Ast) !Repl {
    return initEditor(env, .explain, tree, &.{});
}

fn initEditor(env: *const Env, mode: Mode, tree: *const Ast, relations: []const queries.Listed) !Repl {
    const a = env.arena;
    var names: std.StringArrayHashMapUnmanaged(void) = .empty;
    for ([_]Text{ ":help", ":quit", "std::sum", "std::count", "std::min", "std::max", "std::avg" }) |item| try names.put(a, item, {});
    if (mode == .query) {
        for ([_]Text{ ":list", ":describe", ":overview", ":show", ":reset", "output", "define", "where", "for", "let", "use" }) |item| try names.put(a, item, {});
        for (relations) |rel| try names.put(a, rel.entry.name, {});
    } else try names.put(a, "infeasibility", {});
    if (tree.errors.items.len == 0) {
        for (try saved_names.find(a, tree, "", .all)) |decl| {
            if (mode == .query and tree.tokenTag(tree.nodeMainToken(decl.id)) != .keyword_function) continue;
            const local = tree.getNodeSource(tree.nodeData(decl.id).definition.name);
            try names.put(a, try std.mem.concat(a, u8, &.{ if (mode == .query) "model::" else "", decl.prefix, local }), {});
        }
    }
    var self: Repl = .{ .env = env, .names = names.keys(), .mode = mode };
    if (env.home) |home| if (std.fs.path.isAbsolute(home)) {
        self.path = try std.fs.path.join(a, &.{ home, ".mica", if (mode == .query) "query.history" else "explain.history" });
        loadHistory(env, self.path.?, &self.history) catch |e| {
            if (e == error.OutOfMemory) return e;
            self.path = null;
        };
    };
    try env.err.writeAll("Tab completes names · Ctrl-R searches history · :help shows keys\n");
    return self;
}

pub fn next(self: *Repl, scratch: Allocator) !?Text {
    if (!supported) unreachable;
    const env = self.env;
    const line = try readEntry(env.gpa, env.io, env.err, self.names, self.history.items, env.color, self.mode) orelse return null;
    defer env.gpa.free(line);
    const text = std.mem.trim(u8, line, " \t\r\n");
    if (std.mem.eql(u8, text, ":quit") or std.mem.eql(u8, text, "quit")) return null;
    if (std.mem.eql(u8, text, ":help")) {
        if (self.mode == .query) {
            try env.err.writeAll(
                \\Enter a table, expression or program. Use model:: for saved data.
                \\Try 2 + 2 or for i in 1..3 { i, square: i * i } without an output wrapper.
                \\Definitions persist. Enter a name to evaluate it; output programs run once.
                \\:list [prefix]   :describe NAME   :overview   :show   :reset
                \\
            );
        } else try env.err.writeAll("Enter a declaration, keyed instance, expression or infeasibility.\n");
        try env.err.writeAll(
            \\Tab completes qualified names. Up/Down recall questions.
            \\Ctrl-R/S search backward/forward; Enter edits the match, Ctrl-G cancels.
            \\Ctrl-A/E move to line start/end. Ctrl-U/K erase to start/end.
            \\Open brackets continue a question. Alt-Enter inserts a newline.
            \\Ctrl-C cancels input. Ctrl-D or :quit exits.
            \\
        );
        return "";
    }
    if (text.len == 0) return "";
    if (self.history.getLastOrNull()) |last| {
        if (std.mem.eql(u8, last.text, text)) return last.text;
    }
    const entry = try env.arena.dupe(u8, text);
    try self.history.append(env.arena, .{ .text = entry });
    if (self.path) |path| saveHistory(scratch, env.io, path, entry) catch {
        self.path = null;
        try env.err.writeAll("History is available for this session only.\n");
    };
    return entry;
}

pub fn runQuery(context: *const anyopaque, explorer: queries.Explorer) !void {
    const env: *const Env = @ptrCast(@alignCast(context));
    var editor = try initEditor(env, .query, explorer.session.model_tree, explorer.relations);
    const base = editor.names;
    var scope: QueryScope = .{};
    while (true) {
        var arena = std.heap.ArenaAllocator.init(env.gpa);
        defer arena.deinit();
        const a = arena.allocator();
        var completions: std.ArrayList(Text) = .empty;
        try completions.ensureTotalCapacity(a, base.len + scope.items.items.len);
        completions.appendSliceAssumeCapacity(base);
        for (scope.items.items) |decl| {
            if (decl.name.len != 0) completions.appendAssumeCapacity(decl.name);
        }
        editor.names = completions.items;
        const text = try editor.next(a) orelse break;
        if (text.len == 0) continue;
        if (text[0] != ':') {
            try scope.submit(env.arena, a, explorer, text);
            try env.out.flush();
            continue;
        }
        if (std.mem.eql(u8, text, ":show")) {
            try scope.show(env.out, null);
            try env.out.flush();
            continue;
        }
        if (std.mem.eql(u8, text, ":reset")) {
            scope.items.clearRetainingCapacity();
            try env.err.writeAll("Cleared session definitions.\n");
            continue;
        }
        var words = std.mem.tokenizeAny(u8, text, " \t\r\n");
        const first = words.next().?;
        var names: std.ArrayList(Text) = .empty;
        const mode: queries.Mode = cmd: {
            while (words.next()) |name| try names.append(a, name);
            if (std.mem.eql(u8, first, ":list")) {
                var local = false;
                for (scope.items.items) |decl| {
                    if (decl.name.len == 0 or !queries.matches(decl.name, names.items)) continue;
                    try env.out.print("session: {s}\n", .{decl.name});
                    local = true;
                }
                if (local) {
                    try env.out.flush();
                    for (explorer.relations) |rel| {
                        if (queries.matches(rel.entry.name, names.items)) break;
                    } else continue;
                }
                break :cmd .{ .list = names.items };
            }
            if (std.mem.eql(u8, first, ":describe") and names.items.len == 1) {
                if (scope.find(names.items[0]) != null) {
                    try scope.show(env.out, names.items[0]);
                    try env.out.flush();
                    continue;
                }
                break :cmd .{ .describe = names.items[0] };
            }
            if (std.mem.eql(u8, first, ":overview") and names.items.len == 0) break :cmd .overview;
            try env.err.writeAll("Use :list [prefix], :describe NAME, :overview, :show, :reset, :help or :quit.\n");
            continue;
        };
        _ = try explorer.submit(a, mode, text);
        try env.out.flush();
    }
}

fn word(c: u8) bool {
    return std.ascii.isAlphanumeric(c) or c == '_' or c == ':';
}

const Tag = Tokenizer.Token.Tag;

// Like the editor syntax, use the surrounding tokens rather than a list of
// builtins: an imported aggregate may have any name. This also works on
// truncated source excerpts.
fn identifierStyle(before: Tag, after: Tag, binder: bool) Text {
    const blue = "\x1b[34m";
    const green = "\x1b[32m";
    if (after == .double_colon) return green;
    switch (before) {
        .keyword_module, .keyword_use, .arrow, .keyword_as => return green,
        .keyword_define, .keyword_function, .keyword_choose, .keyword_require, .keyword_expect, .keyword_minimize, .keyword_maximize, .keyword_output, .keyword_entity, .keyword_insert, .keyword_remove, .keyword_update, .double_colon => return blue,
        else => {},
    }
    if (after == .bracket_open or after == .paren_open or (after == .brace_open and !binder)) return blue;
    if (before == .period or after == .colon) return "\x1b[33m";
    return "\x1b[0m";
}

pub fn highlight(a: Allocator, out: *std.Io.Writer, text: Text) !void {
    const source = try a.dupeSentinel(u8, text, 0);
    defer a.free(source);
    var lexer = Tokenizer.init(source);
    var previous: usize = 0;
    var before: Tag = .eof;
    var token = lexer.next();
    var binder = false;
    while (true) {
        // Whitespace and comments are skipped by the lexer.
        if (previous < token.loc.start) {
            try out.writeAll("\x1b[90m");
            try out.writeAll(text[previous..token.loc.start]);
        }
        if (token.tag == .eof) break;
        const after = lexer.next();
        // In `for i in items { ... }` the brace starts the body, not an
        // aggregate.
        switch (token.tag) {
            .keyword_for, .keyword_forall, .keyword_exists, .keyword_if => binder = true,
            .brace_open, .brace_close => binder = false,
            else => {},
        }
        const style = switch (token.tag) {
            .identifier => identifierStyle(before, after.tag, binder),
            .string => "\x1b[32m",
            .integer, .float, .keyword_true, .keyword_false => "\x1b[33m",
            .invalid => "\x1b[31m",
            else => if (std.mem.startsWith(u8, @tagName(token.tag), "keyword_")) "\x1b[35m" else "\x1b[0m",
        };
        try out.writeAll(style);
        try out.writeAll(text[token.loc.start..token.loc.end]);
        previous = token.loc.end;
        before = token.tag;
        token = after;
    }
    try out.writeAll("\x1b[0m");
}

fn incomplete(a: Allocator, text: []const u8, mode: Mode) !bool {
    const trimmed = std.mem.trim(u8, text, " \t\r\n");
    if (trimmed.len == 0 or trimmed[0] == ':') return false;
    const source = try a.dupeSentinel(u8, text, 0);
    defer a.free(source);
    var lexer = Tokenizer.init(source);
    if (mode == .query and lexer.next().tag == .keyword_for) {
        // Parse with the normal output grammar. If it needs a token at or
        // beyond the synthetic closing brace, the user's input is unfinished.
        const prefix = "output r { ";
        const program = try std.mem.concatWithSentinel(a, u8, &.{ prefix, text, "\n}" }, 0);
        defer a.free(program);
        var projection = try Ast.parse(a, program);
        defer projection.deinit(a);
        return projection.errors.items.len != 0 and projection.tokenStart(projection.errors.items[0].token) >= prefix.len + text.len;
    }
    var tree = if (mode == .query) try Ast.parse(a, source) else try Ast.parseExpression(a, source);
    defer tree.deinit(a);
    if (tree.errors.items.len == 0) return false;
    if (tree.tokenTag(tree.errors.items[0].token) == .eof) return true;
    if (mode == .explain) return false;
    var expr = try Ast.parseExpression(a, source);
    defer expr.deinit(a);
    return expr.errors.items.len != 0 and expr.tokenTag(expr.errors.items[0].token) == .eof;
}

fn byte(io: std.Io) !?u8 {
    var b: [1]u8 = undefined;
    return if (try std.Io.File.stdin().readStreaming(io, &.{&b}) == 0) null else b[0];
}

const History = struct { text: Text };

// JSON strings, one per line, preserve complete multiline submissions.
fn loadHistory(env: *const Env, path: Text, history: *std.ArrayList(History)) !void {
    const io = env.io;
    const a = env.gpa;
    const file = std.Io.Dir.cwd().openFile(io, path, .{}) catch |e| switch (e) {
        error.FileNotFound => return,
        else => return e,
    };
    defer file.close(io);
    const size = try file.length(io);
    const data = try a.alloc(u8, @intCast(@min(size, 1024 * 1024)));
    defer a.free(data);
    const n = try file.readPositionalAll(io, data, size - data.len);
    var lines = std.mem.splitScalar(u8, data[0..n], '\n');
    if (size > data.len) _ = lines.next();
    while (lines.next()) |line| {
        if (line.len == 0) continue;
        const parsed = std.json.parseFromSlice([]const u8, a, line, .{}) catch |e| switch (e) {
            error.OutOfMemory => return e,
            else => continue, // Ignore damaged or partially written records.
        };
        defer parsed.deinit();
        for (parsed.value) |c| {
            if (c < 32 and c != '\n' or c == 127) break;
        } else {
            try history.append(env.arena, .{ .text = try env.arena.dupe(u8, parsed.value) });
        }
    }
}

fn saveHistory(a: Allocator, io: std.Io, path: []const u8, text: []const u8) !void {
    try std.Io.Dir.cwd().createDirPath(io, std.fs.path.dirname(path).?);
    const file = try std.Io.Dir.cwd().createFile(io, path, .{ .truncate = false, .lock = .exclusive, .permissions = @fromBackingInt(0o600) });
    defer file.close(io);
    const encoded = try std.json.Stringify.valueAlloc(a, text, .{});
    defer a.free(encoded);
    const record = try std.mem.concat(a, u8, &.{ encoded, "\n" });
    defer a.free(record);
    try file.writePositionalAll(io, record, try file.length(io));
}

fn searchHistory(history: []const History, query: []const u8, from: usize, backward: bool) ?usize {
    var i = from;
    while (if (backward) i > 0 else i < history.len) {
        if (backward) i -= 1;
        if (std.mem.indexOf(u8, history[i].text, query) != null) return i;
        if (!backward) i += 1;
    }
    return null;
}

fn lineStart(text: []const u8, cursor: usize) usize {
    return if (std.mem.lastIndexOfScalar(u8, text[0..cursor], '\n')) |i| i + 1 else 0;
}

fn lineEnd(text: []const u8, cursor: usize) usize {
    return if (std.mem.indexOfScalarPos(u8, text, cursor, '\n')) |i| i else text.len;
}

fn previousChar(text: []const u8, cursor: usize) usize {
    var i = cursor -| 1;
    while (i > 0 and text[i] & 0xc0 == 0x80) i -= 1;
    return i;
}

fn nextChar(text: []const u8, cursor: usize) usize {
    var i = @min(cursor + 1, text.len);
    while (i < text.len and text[i] & 0xc0 == 0x80) i += 1;
    return i;
}

fn wordEnd(text: []const u8, cursor: usize) usize {
    var end = cursor;
    while (end < text.len and std.ascii.isWhitespace(text[end])) end = nextChar(text, end);
    if (end < text.len) {
        const identifier = word(text[end]) or text[end] >= 128;
        end = nextChar(text, end);
        if (identifier) while (end < text.len and (word(text[end]) or text[end] >= 128)) {
            end = nextChar(text, end);
        };
    }
    return end;
}

fn wordStart(text: []const u8, cursor: usize) usize {
    var start = cursor;
    while (start > 0 and std.ascii.isWhitespace(text[previousChar(text, start)])) start = previousChar(text, start);
    if (start > 0) {
        start = previousChar(text, start);
        if (word(text[start]) or text[start] >= 128) while (start > 0 and (word(text[previousChar(text, start)]) or text[previousChar(text, start)] >= 128)) {
            start = previousChar(text, start);
        };
    }
    return start;
}

fn insertNewline(a: Allocator, text: *std.ArrayList(u8), cursor: *usize, indent: bool) !void {
    const start = lineStart(text.items, cursor.*);
    var spaces: usize = 0;
    if (indent) {
        while (start + spaces < cursor.* and text.items[start + spaces] == ' ') spaces += 1;
        const before = std.mem.trimEnd(u8, text.items[start..cursor.*], " \t");
        if (before.len > 0 and std.mem.indexOfScalar(u8, "{([", before[before.len - 1]) != null) spaces += 4;
    }
    try text.insert(a, cursor.*, '\n');
    cursor.* += 1;
    for (0..spaces) |_| {
        try text.insert(a, cursor.*, ' ');
        cursor.* += 1;
    }
}

const Display = struct {
    mode: Mode,
    cursor_row: usize = 0,

    fn clear(display: *Display, out: *std.Io.Writer) !void {
        try out.writeByte('\r');
        if (display.cursor_row > 0) try out.print("\x1b[{d}A", .{display.cursor_row});
        try out.writeAll("\x1b[J");
        display.cursor_row = 0;
    }

    fn draw(display: *Display, a: Allocator, io: std.Io, terminal: *std.Io.Writer, text: Text, cursor: usize, color: bool) !void {
        // stderr is unbuffered. Send the cursor moves and text together.
        var frame: std.Io.Writer.Allocating = .init(a);
        defer frame.deinit();
        const out = &frame.writer;
        const prompt: Text = if (display.mode == .query) "query> " else "explain> ";
        try display.clear(out);
        var size: std.posix.winsize = .{ .row = 0, .col = 0, .xpixel = 0, .ypixel = 0 };
        _ = io.operate(.{ .device_io_control = .{ .file = std.Io.File.stderr(), .code = std.posix.T.IOCGWINSZ, .arg = &size } }) catch {};
        const width = @max(@as(usize, if (size.col > 0) size.col else 80), 12) - prompt.len - 1;
        var start: usize = 0;
        var rows: std.ArrayList(struct { start: usize, end: usize }) = .empty;
        defer rows.deinit(a);
        var cursor_row: usize = 0;
        var cursor_col: usize = 0;
        while (true) {
            var end = start;
            var columns: usize = 0;
            while (end < text.len and text[end] != '\n' and columns < width) : (columns += 1) end = nextChar(text, end);
            if (cursor >= start and cursor <= end) {
                cursor_row = rows.items.len;
                cursor_col = prompt.len;
                for (text[start..cursor]) |c| if (c & 0xc0 != 0x80) {
                    cursor_col += 1;
                };
            }
            try rows.append(a, .{ .start = start, .end = end });
            if (end == text.len) break;
            start = end + @as(usize, @intFromBool(text[end] == '\n'));
        }
        const height = @max(@as(usize, if (size.row > 0) size.row else 24), 3) - 2;
        const first = (cursor_row + 1) -| height;
        const last = @min(first + height, rows.items.len);
        for (rows.items[first..last], first..) |span, row| {
            if (row > first) try out.writeAll("\r\n");
            if (row == 0 and color) try out.writeAll("\x1b[1;32m");
            if (row == 0) try out.writeAll(prompt) else try out.splatByteAll(' ', prompt.len);
            if (row == 0 and color) try out.writeAll("\x1b[0m");
            const line = text[span.start..span.end];
            if (color and display.mode == .query) try highlight(a, out, line) else try out.writeAll(line);
        }
        try out.writeByte('\r');
        if (last - 1 > cursor_row) try out.print("\x1b[{d}A", .{last - 1 - cursor_row});
        if (cursor_col > 0) try out.print("\x1b[{d}C", .{cursor_col});
        display.cursor_row = cursor_row - first;
        try terminal.writeAll(frame.written());
        try terminal.flush();
    }
};

fn readEntry(a: Allocator, io: std.Io, out: *std.Io.Writer, names: []const Text, history: []const History, color: bool, mode: Mode) !?[]u8 {
    var line: std.ArrayList(u8) = .empty;
    defer line.deinit(a);
    var cursor: usize = 0;
    var history_index = history.len;
    var draft: std.ArrayList(u8) = .empty;
    defer draft.deinit(a);
    var draft_cursor: usize = 0;
    var searching = false;
    var backward = true;
    var failed = false;
    var query: std.ArrayList(u8) = .empty;
    defer query.deinit(a);
    var search_draft: std.ArrayList(u8) = .empty;
    defer search_draft.deinit(a);
    var search_cursor: usize = 0;
    var search_index: usize = 0;
    var display: Display = .{ .mode = mode };
    const original = try std.posix.tcgetattr(std.Io.File.stdin().handle);
    var raw = original;
    raw.lflag.ICANON = false;
    raw.lflag.ECHO = false;
    raw.lflag.ISIG = false;
    raw.iflag.IXON = false;
    raw.iflag.ICRNL = false;
    raw.cc[@backingInt(std.posix.V.MIN)] = 1;
    raw.cc[@backingInt(std.posix.V.TIME)] = 0;
    try std.posix.tcsetattr(std.Io.File.stdin().handle, .NOW, raw);
    defer {
        out.writeAll("\x1b[?2004l") catch {};
        out.flush() catch {};
        std.posix.tcsetattr(std.Io.File.stdin().handle, .NOW, original) catch {};
    }
    try out.writeAll("\x1b[?2004h");
    while (true) {
        if (searching) {
            const preview = try std.fmt.allocPrint(a, "({s}{s}-search): {s}\n{s}", .{ if (failed) "failed " else "", if (backward) "reverse" else "forward", query.items, line.items });
            defer a.free(preview);
            try display.draw(a, io, out, preview, std.mem.indexOfScalar(u8, preview, '\n').?, false);
        } else try display.draw(a, io, out, line.items, cursor, color);
        const c = (try byte(io)) orelse return null;
        if (searching or c == 18 or c == 19) {
            if (!searching) {
                searching = true;
                query.clearRetainingCapacity();
                search_draft.clearRetainingCapacity();
                try search_draft.appendSlice(a, line.items);
                search_cursor = cursor;
                search_index = history_index;
                if (history_index == history.len) {
                    draft.clearRetainingCapacity();
                    try draft.appendSlice(a, line.items);
                    draft_cursor = cursor;
                }
            }
            if (c == 7 or c == 3) {
                line.clearRetainingCapacity();
                try line.appendSlice(a, search_draft.items);
                cursor = search_cursor;
                history_index = search_index;
                searching = false;
                continue;
            }
            var from = history_index;
            if (c == 18 or c == 19) {
                backward = c == 18;
                if (!backward) from = if (history_index < history.len) history_index + 1 else 0;
            } else if (c == 127 or c == 8 or c >= 32) {
                if (c == 127 or c == 8) {
                    query.items.len = previousChar(query.items, query.items.len);
                } else try query.append(a, c);
                from = if (backward) history.len else 0;
            } else {
                searching = false;
                // Enter accepts the match for editing, without executing it.
                if (c == '\r' or c == '\n') continue;
            }
            if (searching) {
                if (searchHistory(history, query.items, from, backward)) |i| {
                    history_index = i;
                    line.clearRetainingCapacity();
                    try line.appendSlice(a, history[i].text);
                    cursor = line.items.len;
                    failed = false;
                } else {
                    failed = true;
                    try out.writeByte(7);
                }
                continue;
            }
        }
        switch (c) {
            '\r', '\n' => {
                if (try incomplete(a, line.items, mode)) {
                    try insertNewline(a, &line, &cursor, true);
                    continue;
                }
                try display.draw(a, io, out, line.items, line.items.len, color);
                try out.writeAll("\r\n");
                return try line.toOwnedSlice(a);
            },
            3 => {
                try display.draw(a, io, out, line.items, line.items.len, color);
                try out.writeAll("^C\r\n");
                return &.{};
            },
            4 => {
                try display.draw(a, io, out, line.items, line.items.len, color);
                try out.writeAll("\r\n");
                return null;
            },
            1 => cursor = lineStart(line.items, cursor),
            5 => cursor = lineEnd(line.items, cursor),
            2 => cursor = previousChar(line.items, cursor),
            6 => cursor = nextChar(line.items, cursor),
            12 => {
                try out.writeAll("\x1b[2J\x1b[H");
                display.cursor_row = 0;
            },
            11 => {
                try line.replaceRange(a, cursor, lineEnd(line.items, cursor) - cursor, "");
            },
            21 => {
                const start = lineStart(line.items, cursor);
                try line.replaceRange(a, start, cursor - start, "");
                cursor = start;
            },
            23 => {
                const start = wordStart(line.items, cursor);
                try line.replaceRange(a, start, cursor - start, "");
                cursor = start;
            },
            127, 8 => if (cursor > 0) {
                const start = previousChar(line.items, cursor);
                try line.replaceRange(a, start, cursor - start, "");
                cursor = start;
            },
            27, 16, 14 => {
                const prefix = if (c == 27) (try byte(io)) orelse return null else '[';
                if (prefix == 'b') {
                    cursor = wordStart(line.items, cursor);
                    continue;
                }
                if (prefix == 'f') {
                    cursor = wordEnd(line.items, cursor);
                    continue;
                }
                if (prefix == 127 or prefix == 8) {
                    const start = wordStart(line.items, cursor);
                    try line.replaceRange(a, start, cursor - start, "");
                    cursor = start;
                    continue;
                }
                if (prefix == '\r' or prefix == '\n') {
                    try insertNewline(a, &line, &cursor, true);
                    continue;
                }
                if (prefix != '[' and prefix != 'O') continue;
                var sequence: [32]u8 = undefined;
                var length: usize = 0;
                if (c != 27) {
                    sequence[0] = if (c == 16) 'A' else 'B';
                    length = 1;
                }
                while (c == 27 and length < sequence.len) {
                    const part = (try byte(io)) orelse return null;
                    sequence[length] = part;
                    length += 1;
                    if (part >= 0x40 and part <= 0x7e) break;
                }
                if (std.mem.eql(u8, sequence[0..length], "200~")) {
                    // Bracketed paste is inserted verbatim and never submitted.
                    var pasted: std.ArrayList(u8) = .empty;
                    defer pasted.deinit(a);
                    while (try byte(io)) |part| {
                        try pasted.append(a, part);
                        if (std.mem.endsWith(u8, pasted.items, "\x1b[201~")) {
                            pasted.items.len -= 6;
                            break;
                        }
                    }
                    var n: usize = 0;
                    var after_cr = false;
                    for (pasted.items) |part| {
                        const crlf = after_cr and part == '\n';
                        after_cr = part == '\r';
                        if (crlf) continue;
                        pasted.items[n] = switch (part) {
                            '\r', '\n' => '\n',
                            '\t' => ' ',
                            else => if (part < 32 or part == 127) continue else part,
                        };
                        n += 1;
                    }
                    try line.insertSlice(a, cursor, pasted.items[0..n]);
                    cursor += n;
                    continue;
                }
                if (std.mem.eql(u8, sequence[0..length], "3~")) {
                    if (cursor < line.items.len) try line.replaceRange(a, cursor, nextChar(line.items, cursor) - cursor, "");
                    continue;
                }
                if (std.mem.eql(u8, sequence[0..length], "3;2~")) {
                    try line.replaceRange(a, cursor, wordEnd(line.items, cursor) - cursor, "");
                    continue;
                }
                if (std.mem.eql(u8, sequence[0..length], "1~") or std.mem.eql(u8, sequence[0..length], "7~")) {
                    cursor = lineStart(line.items, cursor);
                    continue;
                }
                if (std.mem.eql(u8, sequence[0..length], "4~") or std.mem.eql(u8, sequence[0..length], "8~")) {
                    cursor = lineEnd(line.items, cursor);
                    continue;
                }
                switch (sequence[length - 1]) {
                    'D' => cursor = if (std.mem.indexOf(u8, sequence[0..length], ";5") != null) wordStart(line.items, cursor) else previousChar(line.items, cursor),
                    'C' => cursor = if (std.mem.indexOf(u8, sequence[0..length], ";5") != null) wordEnd(line.items, cursor) else nextChar(line.items, cursor),
                    'H' => cursor = lineStart(line.items, cursor),
                    'F' => cursor = lineEnd(line.items, cursor),
                    'A', 'B' => |key| {
                        const start = lineStart(line.items, cursor);
                        const end = lineEnd(line.items, cursor);
                        if (key == 'A' and start > 0) {
                            cursor = @min(lineStart(line.items, start - 1) + cursor - start, start - 1);
                            continue;
                        }
                        if (key == 'B' and end < line.items.len) {
                            cursor = @min(end + 1 + cursor - start, lineEnd(line.items, end + 1));
                            continue;
                        }
                        if (history_index == history.len) {
                            draft.clearRetainingCapacity();
                            try draft.appendSlice(a, line.items);
                            draft_cursor = cursor;
                        }
                        if (key == 'A') history_index -|= 1 else history_index = @min(history_index + 1, history.len);
                        line.clearRetainingCapacity();
                        try line.appendSlice(a, if (history_index < history.len) history[history_index].text else draft.items);
                        cursor = if (history_index < history.len) line.items.len else draft_cursor;
                    },
                    else => {},
                }
            },
            '\t' => {
                var start = cursor;
                while (start > 0 and word(line.items[start - 1])) start -= 1;
                const prefix = line.items[start..cursor];
                var matches: [16]Text = undefined;
                var count: usize = 0;
                var common: Text = "";
                for (names) |name| {
                    const local = if (std.mem.lastIndexOf(u8, name, "::")) |i| name[i + 2 ..] else name;
                    if (!std.mem.startsWith(u8, name, prefix) and !std.mem.startsWith(u8, local, prefix)) continue;
                    if (count < matches.len) matches[count] = name;
                    common = if (count == 0) name else common[0 .. std.mem.indexOfDiff(u8, common, name) orelse common.len];
                    count += 1;
                }
                if (count == 0) {
                    try out.writeByte(7);
                    continue;
                }
                if (count == 1 or (common.len > prefix.len and std.mem.startsWith(u8, common, prefix))) {
                    try line.replaceRange(a, start, prefix.len, common);
                    cursor = start + common.len;
                }
                if (count > 1) {
                    try display.clear(out);
                    for (matches[0..@min(count, matches.len)]) |name| try out.print("{s}  ", .{name});
                    if (count > matches.len) try out.print("… {d} more", .{count - matches.len});
                    try out.writeAll("\r\n");
                }
            },
            else => if (c >= 32) {
                const start = lineStart(line.items, cursor);
                if (std.mem.indexOfScalar(u8, "})]", c) != null and cursor - start >= 4 and std.mem.trim(u8, line.items[start..cursor], " ").len == 0) {
                    try line.replaceRange(a, cursor - 4, 4, "");
                    cursor -= 4;
                }
                try line.insert(a, cursor, c);
                cursor += 1;
            },
        }
    }
}
