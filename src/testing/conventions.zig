//! Checks the mechanical rules of AGENTS.md (and the test registration that
//! `zig build test` relies on) over every Zig file under src/ and test/:
//!
//! - imports are top-level: `@import` only as `[pub] const name = @import("...")[.field]*;`;
//! - a file with top-level fields (a struct file) is named after its struct,
//!   uppercase (`Ast.zig`), any other lowercase (`stdx.zig`);
//! - a file that calls `assert` defines `const assert = std.debug.assert;`,
//!   and none calls `std.debug.assert(` directly;
//! - a file with tests is imported and referenced (`_ = name;`) by its suite root:
//!   `src/unit_tests.zig` for src/, `test/test_runner.zig` for test/;
//! - a backticked `*.zig` in a comment names an existing file.
//!
//! Reads the files relative to the working directory, the build root, like snaptest.

const std = @import("std");
const assert = std.debug.assert;

const roots = [_]Root{
    .{ .directory = "src", .suite_root = "unit_tests.zig" },
    .{ .directory = "test", .suite_root = "test_runner.zig" },
};

const Root = struct { directory: []const u8, suite_root: []const u8 };

/// A Zig file under one of `roots`. All memory belongs to the test's arena.
const File = struct {
    /// Relative to the build root, e.g. `src/language/Ast.zig`.
    path: []const u8,
    /// Relative to its root's directory, as its suite root imports it.
    relative: []const u8,
    root: *const Root,
    text: []const u8,
};

test "source files follow the conventions of AGENTS.md" {
    var arena_state: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const io = std.testing.io;

    var files: std.ArrayList(File) = .empty;
    for (&roots) |*root| {
        var dir = try std.Io.Dir.cwd().openDir(io, root.directory, .{ .iterate = true });
        defer dir.close(io);
        var walker = try dir.walk(arena);
        defer walker.deinit();
        while (try walker.next(io)) |entry| {
            if (entry.kind != .file or !std.mem.endsWith(u8, entry.basename, ".zig")) continue;
            const relative = try arena.dupe(u8, entry.path);
            try files.append(arena, .{
                .path = try std.fmt.allocPrint(arena, "{s}/{s}", .{ root.directory, relative }),
                .relative = relative,
                .root = root,
                .text = try dir.readFileAlloc(io, relative, arena, .limited(16 * 1024 * 1024)),
            });
        }
    }
    assert(files.items.len > 0);

    var report: std.Io.Writer.Allocating = .init(arena);
    const out = &report.writer;
    for (files.items) |file| {
        try checkImports(arena, out, file);
        try checkFileName(arena, out, file);
        try checkAssert(arena, out, file);
        try checkRegistered(arena, out, file, files.items);
        try checkCommentPaths(out, file, files.items);
    }
    if (report.written().len != 0) {
        std.debug.print("Convention violations (see AGENTS.md):\n{s}", .{report.written()});
        return error.ConventionViolation;
    }
}

fn checkImports(arena: std.mem.Allocator, out: *std.Io.Writer, file: File) !void {
    var lines = try Lines.init(arena, file.text);
    while (lines.next()) |line| {
        if (std.mem.indexOf(u8, line.stripped, "@import(") == null) continue;
        if (!isTopLevelImport(line.code)) try out.print("{s}:{d}: import is not a top-level `const name = @import(...)`\n", .{ file.path, line.number });
    }
}

/// `[pub] const name = @import("...")[.field]*;` at column 0.
fn isTopLevelImport(line: []const u8) bool {
    var rest = line;
    if (std.mem.startsWith(u8, rest, "pub ")) rest = rest["pub ".len..];
    if (!std.mem.startsWith(u8, rest, "const ")) return false;
    rest = rest["const ".len..];
    const name_end = identifierEnd(rest);
    if (name_end == 0) return false;
    rest = rest[name_end..];
    if (!std.mem.startsWith(u8, rest, " = @import(\"")) return false;
    rest = rest[" = @import(\"".len..];
    const close = std.mem.indexOf(u8, rest, "\")") orelse return false;
    rest = rest[close + "\")".len ..];
    while (rest.len > 0 and rest[0] == '.') {
        const end = identifierEnd(rest[1..]);
        if (end == 0) return false;
        rest = rest[1 + end ..];
    }
    return std.mem.eql(u8, rest, ";");
}

fn checkFileName(arena: std.mem.Allocator, out: *std.Io.Writer, file: File) !void {
    const basename = std.fs.path.basename(file.path);
    const upper = std.ascii.isUpper(basename[0]);
    var lines = try Lines.init(arena, file.text);
    const field_line: ?usize = while (lines.next()) |line| {
        if (isTopLevelField(line.code)) break line.number;
    } else null;
    if (field_line) |number| {
        if (!upper) try out.print("{s}:{d}: a file with top-level fields is a struct: name it after the struct, uppercase\n", .{ file.path, number });
    } else if (upper) {
        try out.print("{s}: an uppercase file name needs top-level fields (a struct file); otherwise use lower_case.zig\n", .{file.path});
    }
}

/// `name: Type,` or `name: Type = default,` at column 0.
fn isTopLevelField(line: []const u8) bool {
    if (line.len == 0 or !(std.ascii.isLower(line[0]) or line[0] == '_')) return false;
    const end = identifierEnd(line);
    return std.mem.startsWith(u8, line[end..], ": ") and std.mem.endsWith(u8, line, ",");
}

fn checkAssert(arena: std.mem.Allocator, out: *std.Io.Writer, file: File) !void {
    var calls_assert = false;
    var defines_assert = false;
    var lines = try Lines.init(arena, file.text);
    while (lines.next()) |line| {
        if (std.mem.eql(u8, line.code, "const assert = std.debug.assert;")) defines_assert = true;
        if (std.mem.indexOf(u8, line.stripped, "std.debug.assert(") != null) {
            try out.print("{s}:{d}: call `assert` (`const assert = std.debug.assert;`), not `std.debug.assert`\n", .{ file.path, line.number });
        }
        var index: usize = 0;
        while (std.mem.indexOfPos(u8, line.stripped, index, "assert(")) |at| : (index = at + 1) {
            if (at == 0 or !(isIdentifierChar(line.stripped[at - 1]) or line.stripped[at - 1] == '.')) calls_assert = true;
        }
    }
    if (calls_assert and !defines_assert) try out.print("{s}: calls `assert` without `const assert = std.debug.assert;`\n", .{file.path});
}

fn checkRegistered(arena: std.mem.Allocator, out: *std.Io.Writer, file: File, files: []const File) !void {
    if (std.mem.eql(u8, file.relative, file.root.suite_root)) return;
    if (!try hasTests(arena, file.text)) return;
    const suite_root = for (files) |other| {
        if (other.root == file.root and std.mem.eql(u8, other.relative, file.root.suite_root)) break other;
    } else unreachable;
    var lines = try Lines.init(arena, suite_root.text);
    while (lines.next()) |line| {
        if (!isTopLevelImport(line.code)) continue;
        const quoted_start = std.mem.indexOf(u8, line.code, "@import(\"").? + "@import(\"".len;
        const quoted_end = std.mem.indexOfPos(u8, line.code, quoted_start, "\"").?;
        if (!std.mem.eql(u8, line.code[quoted_start..quoted_end], file.relative)) continue;
        const name_start = std.mem.indexOf(u8, line.code, "const ").? + "const ".len;
        const name = line.code[name_start..][0..identifierEnd(line.code[name_start..])];
        if (references(suite_root.text, name)) return;
        try out.print("{s}: has tests, imported by {s}/{s} but not referenced: add `_ = {s};` to its comptime block\n", .{ file.path, file.root.directory, file.root.suite_root, name });
        return;
    }
    try out.print("{s}: has tests but {s}/{s} does not import it, so they run only if another file happens to import it\n", .{ file.path, file.root.directory, file.root.suite_root });
}

/// Whether `text` holds `_ = name;` or `_ = name,` (a switch prong).
fn references(text: []const u8, name: []const u8) bool {
    var index: usize = 0;
    while (std.mem.indexOfPos(u8, text, index, "_ = ")) |at| : (index = at + 1) {
        const rest = text[at + "_ = ".len ..];
        if (rest.len > name.len and std.mem.startsWith(u8, rest, name) and (rest[name.len] == ';' or rest[name.len] == ',')) return true;
    }
    return false;
}

fn hasTests(arena: std.mem.Allocator, text: []const u8) !bool {
    var lines = try Lines.init(arena, text);
    while (lines.next()) |line| {
        if (std.mem.startsWith(u8, line.code, "test \"") or std.mem.startsWith(u8, line.code, "test {")) return true;
    }
    return false;
}

fn checkCommentPaths(out: *std.Io.Writer, file: File, files: []const File) !void {
    var lines = std.mem.splitScalar(u8, file.text, '\n');
    var number: usize = 0;
    while (lines.next()) |line| {
        number += 1;
        const comment_start = std.mem.indexOf(u8, line, "//") orelse continue;
        var rest = line[comment_start..];
        while (std.mem.indexOfScalar(u8, rest, '`')) |open| {
            const close = std.mem.indexOfScalarPos(u8, rest, open + 1, '`') orelse break;
            const quoted = rest[open + 1 .. close];
            rest = rest[close + 1 ..];
            if (!std.mem.endsWith(u8, quoted, ".zig") or !isPath(quoted)) continue;
            if (!namesFile(files, quoted)) try out.print("{s}:{d}: comment names `{s}`, which does not exist\n", .{ file.path, number, quoted });
        }
    }
}

fn isPath(text: []const u8) bool {
    for (text) |char| if (!(isIdentifierChar(char) or char == '/' or char == '.' or char == '-')) return false;
    return true;
}

/// Whether some file's path is `quoted` or ends with `/` followed by it.
fn namesFile(files: []const File, quoted: []const u8) bool {
    for (files) |file| {
        if (std.mem.eql(u8, file.path, quoted)) return true;
        if (file.path.len > quoted.len and std.mem.endsWith(u8, file.path, quoted) and file.path[file.path.len - quoted.len - 1] == '/') return true;
    }
    return std.mem.eql(u8, quoted, "build.zig");
}

/// Lines of Zig source. `code` drops whole-line comments and multiline
/// string lines, so that rules about code do not fire on prose; `stripped` is
/// `code` with string and character literals blanked and a trailing comment
/// cut. Line numbers count from 1. `stripped` lives in a buffer of the
/// text's length, allocated upfront, and stays valid until the arena is freed.
const Lines = struct {
    text: []const u8,
    buffer: []u8,
    start: usize = 0,
    number: usize = 0,

    const Line = struct { code: []const u8, stripped: []const u8, number: usize };

    fn init(arena: std.mem.Allocator, text: []const u8) !Lines {
        return .{ .text = text, .buffer = try arena.alloc(u8, text.len) };
    }

    fn next(lines: *Lines) ?Line {
        if (lines.start > lines.text.len) return null;
        const end = std.mem.indexOfScalarPos(u8, lines.text, lines.start, '\n') orelse lines.text.len;
        const raw = lines.text[lines.start..end];
        const out = lines.buffer[lines.start..end];
        lines.start = end + 1;
        lines.number += 1;
        const trimmed = std.mem.trimStart(u8, raw, " ");
        if (std.mem.startsWith(u8, trimmed, "//") or std.mem.startsWith(u8, trimmed, "\\\\")) {
            return .{ .code = "", .stripped = "", .number = lines.number };
        }
        const code = std.mem.trimEnd(u8, raw, " \r");
        var length: usize = 0;
        var quote: ?u8 = null;
        var index: usize = 0;
        while (index < code.len) : (index += 1) {
            const char = code[index];
            if (quote) |q| {
                if (char == '\\') {
                    index += 1;
                } else if (char == q) {
                    quote = null;
                    out[length] = char;
                    length += 1;
                }
                continue;
            }
            if (char == '/' and index + 1 < code.len and code[index + 1] == '/') break;
            if (char == '"' or char == '\'') quote = char;
            out[length] = char;
            length += 1;
        }
        return .{ .code = code, .stripped = out[0..length], .number = lines.number };
    }
};

fn identifierEnd(text: []const u8) usize {
    var end: usize = 0;
    while (end < text.len and isIdentifierChar(text[end])) end += 1;
    return end;
}

fn isIdentifierChar(char: u8) bool {
    return std.ascii.isAlphanumeric(char) or char == '_';
}

test "top-level imports and fields" {
    try std.testing.expect(isTopLevelImport("const std = @import(\"std\");"));
    try std.testing.expect(isTopLevelImport("pub const Type = @import(\"../types.zig\").Type;"));
    try std.testing.expect(!isTopLevelImport("    const std = @import(\"std\");"));
    try std.testing.expect(!isTopLevelImport("const x = @import(\"std\").mem.eql(u8, a, b);"));
    try std.testing.expect(isTopLevelField("arena: std.mem.Allocator,"));
    try std.testing.expect(isTopLevelField("update_this: bool = false,"));
    try std.testing.expect(!isTopLevelField("pub fn f(a: u8,"));
    try std.testing.expect(!isTopLevelField("    nested: u8,"));
}
