//! `docs_page <reference.md> <docs.smd>`: the language reference
//! (`src/language/mica.md`) as the site's documentation page, a SuperMD file
//! for Zine. The Markdown stays as it is but for a frontmatter and an anchor
//! per heading (`## [Title]($heading.id("title"))`), which the page's table
//! of contents links to.
const std = @import("std");
const assert = std.debug.assert;

const frontmatter =
    \\---
    \\.title = "Mica language reference",
    \\.date = .date("2026-01-01T00:00:00"),
    \\.layout = "docs.shtml",
    \\---
    \\
;

pub fn main(init: std.process.Init) !void {
    const io = init.io;
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    if (args.len != 3) {
        std.debug.print("usage: docs_page <reference.md> <docs.smd>\n", .{});
        std.process.exit(2);
    }
    const markdown = try std.Io.Dir.cwd().readFileAlloc(io, args[1], a, .unlimited);
    var out: std.Io.Writer.Allocating = .init(a);
    try convert(a, markdown, &out.writer);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = args[2], .data = out.written() });
}

/// Writes `markdown` as SuperMD: the frontmatter, then each line, headings
/// outside code blocks with an id from their text (unique within the page).
fn convert(a: std.mem.Allocator, markdown: []const u8, out: *std.Io.Writer) !void {
    try out.writeAll(frontmatter);
    var ids: std.StringHashMapUnmanaged(void) = .empty;
    var fenced = false;
    var lines = std.mem.splitScalar(u8, markdown, '\n');
    var first = true;
    while (lines.next()) |line| {
        if (!first) try out.writeByte('\n');
        first = false;
        if (std.mem.startsWith(u8, line, "```")) fenced = !fenced;
        const level = std.mem.indexOfNone(u8, line, "#") orelse line.len;
        if (fenced or level == 0 or level > 6 or level == line.len or line[level] != ' ') {
            try out.writeAll(line);
            continue;
        }
        const title = std.mem.trim(u8, line[level + 1 ..], " ");
        assert(std.mem.indexOfAny(u8, title, "[]") == null);
        var id = try slug(a, title);
        var n: usize = 2;
        while (ids.contains(id)) : (n += 1) id = try std.fmt.allocPrint(a, "{s}-{d}", .{ try slug(a, title), n });
        try ids.put(a, id, {});
        try out.print("{s} [{s}]($heading.id(\"{s}\"))", .{ line[0..level], title, id });
    }
}

/// Lowercase letters and digits of `title`, other runs as one `-`.
fn slug(a: std.mem.Allocator, title: []const u8) ![]const u8 {
    var result: std.ArrayList(u8) = .empty;
    for (title) |c| {
        if (std.ascii.isAlphanumeric(c)) {
            try result.append(a, std.ascii.toLower(c));
        } else if (result.items.len != 0 and result.items[result.items.len - 1] != '-') {
            try result.append(a, '-');
        }
    }
    if (result.items.len != 0 and result.items[result.items.len - 1] == '-') result.items.len -= 1;
    assert(result.items.len != 0);
    return result.items;
}
