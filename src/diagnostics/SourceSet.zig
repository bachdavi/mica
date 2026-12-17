//! Several model files analyzed as one source. A single root file is used
//! as is. With several, each file's text follows a marker line,
//! `// file: <path>`, and a file of a module (`module data;`,
//! `file_modules.zig`) is wrapped in that module:
//!
//!     module data { module inputs { // file: src/data/inputs.mica
//!     <the file's text>
//!     } }
//!
//! So the combined text (saved as the run's `model.mica`) is one program
//! that says where each declaration came from, and offsets map back to a
//! file and line.
//!
//! Lifetime: `text`, `paths`, `regions`, `starts` and `ends` are owned by
//! the allocator passed to `init`; the paths and modules themselves are
//! borrowed from the caller.
const SourceSet = @This();
const std = @import("std");
const SourceDiagnostic = @import("source.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;

text: [:0]const u8,
paths: []const []const u8,
/// Offset of each file's part of `text`: its marker line, ascending.
regions: []const usize,
/// Offset of each file's first byte in `text`, and one past its last.
starts: []const usize,
ends: []const usize,
/// The module of each file (`data::inputs`), empty for a root file;
/// borrowed.
modules: []const []const u8,

pub const File = struct {
    path: []const u8,
    text: []const u8,
    /// Generated syntax enclosing a user expression; excluded from excerpts.
    wrapper: ?struct { before: []const u8, after: []const u8 } = null,
    /// The module the file is (`data::inputs`); empty for a root file.
    module: []const u8 = "",
};

pub fn init(a: Allocator, files: []const File) !SourceSet {
    assert(files.len != 0);
    const paths = try a.alloc([]const u8, files.len);
    errdefer a.free(paths);
    const regions = try a.alloc(usize, files.len);
    errdefer a.free(regions);
    const starts = try a.alloc(usize, files.len);
    errdefer a.free(starts);
    const ends = try a.alloc(usize, files.len);
    errdefer a.free(ends);
    const modules = try a.alloc([]const u8, files.len);
    errdefer a.free(modules);
    for (paths, modules, files) |*path, *module, file| {
        path.* = file.path;
        module.* = file.module;
    }
    if (files.len == 1 and files[0].module.len == 0 and files[0].wrapper == null) {
        regions[0] = 0;
        starts[0] = 0;
        ends[0] = files[0].text.len;
        return .{ .text = try a.dupeSentinel(u8, files[0].text, 0), .paths = paths, .regions = regions, .starts = starts, .ends = ends, .modules = modules };
    }
    var combined: std.Io.Writer.Allocating = .init(a);
    errdefer combined.deinit();
    for (files, regions, starts, ends) |file, *region, *start, *end| {
        region.* = combined.written().len;
        var segments = std.mem.splitSequence(u8, file.module, "::");
        var depth: usize = 0;
        if (file.module.len != 0) while (segments.next()) |segment| {
            try combined.writer.print("module {s} {{ ", .{segment});
            depth += 1;
        };
        try combined.writer.print("// file: {s}\n", .{file.path});
        if (file.wrapper) |wrapper| try combined.writer.writeAll(wrapper.before);
        start.* = combined.written().len;
        try combined.writer.writeAll(file.text);
        end.* = combined.written().len;
        if (file.wrapper) |wrapper| try combined.writer.writeAll(wrapper.after);
        if (!std.mem.endsWith(u8, file.text, "\n")) try combined.writer.writeByte('\n');
        if (depth != 0) {
            for (0..depth) |i| try combined.writer.writeAll(if (i == 0) "}" else " }");
            try combined.writer.writeByte('\n');
        }
    }
    return .{ .text = try combined.toOwnedSliceSentinel(0), .paths = paths, .regions = regions, .starts = starts, .ends = ends, .modules = modules };
}

pub fn deinit(self: *SourceSet, a: Allocator) void {
    a.free(self.text);
    a.free(self.paths);
    a.free(self.regions);
    a.free(self.starts);
    a.free(self.ends);
    a.free(self.modules);
    self.* = undefined;
}

/// The file whose part of `text` contains `offset`: its marker line and
/// module wrapper belong to it.
fn fileAt(self: SourceSet, offset: usize) usize {
    var index: usize = 0;
    while (index + 1 < self.regions.len and self.regions[index + 1] <= offset) index += 1;
    return index;
}

fn fileText(self: SourceSet, index: usize) []const u8 {
    return self.text[self.starts[index]..self.ends[index]];
}

pub const Position = struct { path: []const u8, line: usize, column: usize };

/// One-based file line and column of a combined offset.
pub fn position(self: SourceSet, offset: usize) Position {
    const index = self.fileAt(offset);
    const local = @min(offset -| self.starts[index], self.fileText(index).len);
    var line: usize = 1;
    var column: usize = 1;
    for (self.fileText(index)[0..local]) |ch| {
        if (ch == '\n') {
            line += 1;
            column = 1;
        } else column += 1;
    }
    return .{ .path = self.paths[index], .line = line, .column = column };
}

pub fn render(self: SourceSet, out: *std.Io.Writer, start: usize, end: usize, message: []const u8, color: bool) !void {
    try self.label(out, start, end, message, color, false);
}

pub fn warn(self: SourceSet, out: *std.Io.Writer, start: usize, end: usize, message: []const u8, color: bool) !void {
    const index = self.fileAt(start);
    const text = self.fileText(index);
    const local_start = @min(start -| self.starts[index], text.len);
    const local_end = @min(@max(end, start) -| self.starts[index], text.len);
    try SourceDiagnostic.renderWarning(out, self.paths[index], text, local_start, local_end, message, color);
}

pub fn label(self: SourceSet, out: *std.Io.Writer, start: usize, end: usize, message: []const u8, color: bool, note: bool) !void {
    const index = self.fileAt(start);
    const text = self.fileText(index);
    const local_start = @min(start -| self.starts[index], text.len);
    const local_end = @min(@max(end, start) -| self.starts[index], text.len);
    if (note) return SourceDiagnostic.renderNote(out, self.paths[index], text, local_start, local_end, message, color);
    try SourceDiagnostic.render(out, self.paths[index], text, local_start, local_end, message, color);
}

/// Like `SourceDiagnostic.renderDiagnostic`, with each label in its own file.
pub fn renderDiagnostic(self: SourceSet, out: *std.Io.Writer, diagnostic: anytype, color: bool) !void {
    try self.render(out, diagnostic.location.start, diagnostic.location.end, diagnostic.message, color);
    for (diagnostic.notes) |note| try self.label(out, note.location.start, note.location.end, note.message, color, true);
    if (diagnostic.help) |help| try out.print("help: {s}\n", .{help});
}

test "offsets map back to their own file and line" {
    const a = std.testing.allocator;
    var set = try init(a, &.{ .{ .path = "model.mica", .text = "define a { 1 }\ndefine b { 2 }" }, .{ .path = "what_if.mica", .text = "define c { 3 }\n" } });
    defer set.deinit(a);
    try std.testing.expectEqualStrings("// file: model.mica\ndefine a { 1 }\ndefine b { 2 }\n// file: what_if.mica\ndefine c { 3 }\n", set.text);
    const b = std.mem.indexOf(u8, set.text, "define b").?;
    const c_offset = std.mem.indexOf(u8, set.text, "define c").?;
    try std.testing.expectEqual(Position{ .path = "model.mica", .line = 2, .column = 1 }, set.position(b));
    try std.testing.expectEqual(Position{ .path = "what_if.mica", .line = 1, .column = 1 }, set.position(c_offset));
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    try set.render(&out.writer, c_offset + 8, c_offset + 9, "bad", false);
    try std.testing.expectStringStartsWith(out.written(), "what_if.mica:1:9: error: bad\n");
}

test "a single file is used unchanged" {
    const a = std.testing.allocator;
    var set = try init(a, &.{.{ .path = "model.mica", .text = "define a { 1 }" }});
    defer set.deinit(a);
    try std.testing.expectEqualStrings("define a { 1 }", set.text);
    try std.testing.expectEqual(Position{ .path = "model.mica", .line = 1, .column = 9 }, set.position(8));
}

test "a file of a module is wrapped in it" {
    const a = std.testing.allocator;
    var set = try init(a, &.{
        .{ .path = "src/model.mica", .text = "module data;\n" },
        .{ .path = "src/data/inputs.mica", .text = "define x { 1 }", .module = "data::inputs" },
    });
    defer set.deinit(a);
    try std.testing.expectEqualStrings("// file: src/model.mica\nmodule data;\nmodule data { module inputs { // file: src/data/inputs.mica\ndefine x { 1 }\n} }\n", set.text);
    const x = std.mem.indexOf(u8, set.text, "define x").?;
    try std.testing.expectEqual(Position{ .path = "src/data/inputs.mica", .line = 1, .column = 1 }, set.position(x));
    // The wrapper's closing braces belong to the file they close.
    try std.testing.expectEqual(@as(usize, 1), set.fileAt(set.text.len - 2));
}
