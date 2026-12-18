//! Generate the playground's introductory models and turn the language
//! reference and cheat sheet into the site's documentation pages, SuperMD files
//! for Zine. The Markdown stays as it is but for a frontmatter and an anchor
//! per heading (`## [Title]($heading.id("title"))`), which the page's table
//! of contents links to.
const std = @import("std");
const assert = std.debug.assert;

const frontmatter =
    \\---
    \\.title = "{s}",
    \\.date = .date("2026-01-01T00:00:00"),
    \\.layout = "docs.shtml",
    \\---
    \\
;

pub fn main(init: std.process.Init) !void {
    const io = init.io;
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    if (args.len != 10) {
        std.debug.print("usage: docs_page <reference.md> <quick.md> <docs.smd> <quick.smd> <first> <functions> <production> <assignment> <controls>\n", .{});
        std.process.exit(2);
    }
    const markdown = try std.Io.Dir.cwd().readFileAlloc(io, args[1], a, .unlimited);
    var out: std.Io.Writer.Allocating = .init(a);
    try convert(a, "Mica language reference", markdown, &out.writer);
    const quick = try std.Io.Dir.cwd().readFileAlloc(io, args[2], a, .unlimited);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = args[3], .data = out.written() });
    var cheatsheet: std.Io.Writer.Allocating = .init(a);
    try convert(a, "Mica quick reference", quick, &cheatsheet.writer);
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = args[4], .data = cheatsheet.written() });
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = args[5], .data = try example(markdown, "### A complete first model") });
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = args[6], .data = try example(markdown, "### Functions and relations") });
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = args[7], .data = try example(quick, "## A complete model") });
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = args[8], .data = try example(markdown, "### Choosing an entity") });
    try std.Io.Dir.cwd().writeFile(io, .{ .sub_path = args[9], .data = try example(markdown, "### Controlling binaries") });
}

/// Borrow the first runnable block in the named section, as tested by test-docs.
fn example(markdown: []const u8, heading: []const u8) ![]const u8 {
    const start = std.mem.find(u8, markdown, heading) orelse return error.MissingHeading;
    const rest = markdown[start + heading.len ..];
    const section = rest[0 .. std.mem.find(u8, rest, "\n#") orelse rest.len];
    const fence = "```mica\n";
    const body = section[(std.mem.find(u8, section, fence) orelse return error.MissingModel) + fence.len ..];
    return body[0 .. (std.mem.find(u8, body, "\n```") orelse return error.UnclosedModel) + 1];
}

/// Writes `markdown` as SuperMD: the frontmatter, then each line, headings
/// outside code blocks with an id from their text (unique within the page).
fn convert(a: std.mem.Allocator, page_title: []const u8, markdown: []const u8, out: *std.Io.Writer) !void {
    try out.print(frontmatter, .{page_title});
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
