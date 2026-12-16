//! File modules: as Rust's `mod data;`, `module data;` in a Mica file
//! makes the file `data.mica` the module `data` of that file. `load`
//! reads the root files and every file they name this way, transitively, so
//! the commands that analyze a model see all of it as one `SourceSet`.
//!
//! Where the file is: a root file's modules are beside it
//! (`src/model.mica` names `src/data.mica`), and the modules of the file
//! `x.mica` are in the directory `x` (`src/data.mica` names
//! `src/data/inputs.mica`, the module `data::inputs`). Inside an inline
//! module, the file is in its directory too: `module plan { module
//! extra; }` in `src/model.mica` is `src/plan/extra.mica`, `plan::extra`.
//!
//! Each file is part of the model once: it is named by one declaration, and
//! the files form a tree under the roots. References between them may form
//! cycles; names resolve after every file is loaded (`Air`).
//!
//! Declarations are found by scanning tokens, not by parsing: a file with
//! syntax errors still loads, and the parse of the combined source reports
//! them with their real locations.
//!
//! Lifetimes: everything `load` returns, and every string in `Diagnostic`, is
//! allocated in the caller's arena.
const std = @import("std");
const ProjectConfig = @import("../ProjectConfig.zig");
const assert = std.debug.assert;
const Tokenizer = @import("Tokenizer.zig");
const SourceSet = @import("../diagnostics/SourceSet.zig");
const SourceDiagnostic = @import("../diagnostics/source.zig");
const snaptest = @import("../testing/snaptest.zig");
const Allocator = std.mem.Allocator;

/// Why loading failed. `site` is the file whose declaration failed, with the
/// byte range of the declaration's name; it is null when a root file cannot
/// be read.
pub const Diagnostic = struct {
    path: []const u8 = "",
    message: []const u8 = "",
    site: ?struct { path: []const u8, text: []const u8, start: usize, end: usize } = null,

    pub fn render(self: Diagnostic, out: *std.Io.Writer, color: bool) !void {
        const site = self.site orelse return out.print("{s}: {s}\n", .{ self.path, self.message });
        try SourceDiagnostic.render(out, site.path, site.text, site.start, site.end, self.message, color);
    }
};

/// Files in depth-first preorder: each root, then the files it names, before
/// the next root. Paths are normalized (`./a/../b.mica` becomes `b.mica`) and
/// stay relative when the roots are.
pub fn load(arena: Allocator, io: std.Io, dir: std.Io.Dir, roots: []const []const u8, diagnostic: *Diagnostic) ![]SourceSet.File {
    assert(roots.len != 0);
    return loadMapped(arena, io, dir, roots, &.{}, diagnostic);
}

pub fn loadMapped(arena: Allocator, io: std.Io, dir: std.Io.Dir, roots: []const []const u8, modules: []const ProjectConfig.Module, diagnostic: *Diagnostic) ![]SourceSet.File {
    var loader: Loader = .{ .arena = arena, .io = io, .dir = dir, .diagnostic = diagnostic, .modules = modules };
    for (roots) |root| {
        const path = try std.fs.path.resolveAlloc(arena, &.{root});
        // A root given twice (the model and an include) is one root.
        const seen = for (loader.files.items) |file| {
            if (std.mem.eql(u8, file.path, path) and file.module.len == 0) break true;
        } else false;
        if (!seen) try loader.visit(path, "", std.fs.path.dirname(path) orelse ".", null);
    }
    assert(loader.files.items.len >= 1);
    return loader.files.items;
}

const Loader = struct {
    modules: []const ProjectConfig.Module,
    arena: Allocator,
    io: std.Io,
    dir: std.Io.Dir,
    diagnostic: *Diagnostic,
    files: std.ArrayList(SourceSet.File) = .empty,

    const Site = struct { file: usize, start: usize, end: usize };
    /// An inline module open around a token: its name, and the brace
    /// depth inside it.
    const Open = struct { name: []const u8, depth: usize };
    const Error = error{ LoadFailed, OutOfMemory };

    /// Loads the file `path`, the module `module`, whose own file
    /// modules are in `directory`; `site` is the declaration naming it.
    fn visit(self: *Loader, path: []const u8, module: []const u8, directory: []const u8, site: ?Site) Error!void {
        for (self.files.items) |file| if (std.mem.eql(u8, file.path, path)) {
            const s = site orelse {
                self.diagnostic.* = .{ .path = path, .message = try std.fmt.allocPrint(self.arena, "the file of module '{s}' cannot also be a root file of the model", .{file.module}) };
                return error.LoadFailed;
            };
            return self.fail(s, try std.fmt.allocPrint(self.arena, "'{s}' is already the module '{s}'; a file is one module", .{ path, if (file.module.len == 0) "(root)" else file.module }));
        };
        const text = self.dir.readFileAllocOptions(self.io, path, self.arena, .unlimited, .of(u8), 0) catch |e| {
            if (e == error.OutOfMemory) return error.OutOfMemory;
            const s = site orelse {
                self.diagnostic.* = .{ .path = path, .message = @errorName(e) };
                return error.LoadFailed;
            };
            return self.fail(s, try std.fmt.allocPrint(self.arena, "cannot read '{s}', the file of module '{s}': {s}", .{ path, module, @errorName(e) }));
        };
        const index = self.files.items.len;
        try self.files.append(self.arena, .{ .path = path, .text = text, .module = module });
        var open: std.ArrayList(Open) = .empty;
        var tokens = Tokenizer.init(text);
        var depth: usize = 0;
        // A token read ahead while scanning a module's name.
        var pending: ?Tokenizer.Token = null;
        while (true) {
            const token = pending orelse tokens.next();
            pending = null;
            switch (token.tag) {
                .eof => break,
                .brace_open => depth += 1,
                .brace_close => {
                    depth -|= 1;
                    while (open.items.len != 0 and open.items[open.items.len - 1].depth > depth) _ = open.pop();
                },
                .keyword_module => {
                    // The name: identifiers joined by `::`.
                    const first = tokens.next();
                    if (first.tag != .identifier) {
                        pending = first;
                        continue;
                    }
                    var name_end = first.loc.end;
                    var next = tokens.next();
                    while (next.tag == .double_colon) {
                        const segment = tokens.next();
                        if (segment.tag != .identifier) {
                            next = segment;
                            break;
                        }
                        name_end = segment.loc.end;
                        next = tokens.next();
                    }
                    const name = text[first.loc.start..name_end];
                    switch (next.tag) {
                        .brace_open => {
                            depth += 1;
                            try open.append(self.arena, .{ .name = name, .depth = depth });
                        },
                        // A qualified name is a parse error, reported there.
                        .semicolon => if (std.mem.indexOf(u8, name, "::") == null) {
                            const here: Site = .{ .file = index, .start = first.loc.start, .end = first.loc.end };
                            try self.visitNamed(name, module, directory, open.items, here);
                        },
                        else => pending = next,
                    }
                },
                else => {},
            }
        }
    }

    /// Loads the file of `module name;` in the file of module
    /// `module`, inside the inline modules `open`.
    fn visitNamed(self: *Loader, name: []const u8, module: []const u8, directory: []const u8, open: []const Open, site: Site) Error!void {
        var inline_path: std.ArrayList(u8) = .empty;
        var inline_directory: std.ArrayList(u8) = .empty;
        try inline_directory.appendSlice(self.arena, directory);
        for (open) |o| {
            if (inline_path.items.len != 0) try inline_path.appendSlice(self.arena, "::");
            try inline_path.appendSlice(self.arena, o.name);
            var parts = std.mem.splitSequence(u8, o.name, "::");
            while (parts.next()) |part| {
                try inline_directory.append(self.arena, '/');
                try inline_directory.appendSlice(self.arena, part);
            }
        }
        const prefix = if (module.len == 0) inline_path.items else if (inline_path.items.len == 0) module else try std.fmt.allocPrint(self.arena, "{s}::{s}", .{ module, inline_path.items });
        const child = if (prefix.len == 0) name else try std.fmt.allocPrint(self.arena, "{s}::{s}", .{ prefix, name });
        for (self.modules) |mapping| {
            if (!std.mem.eql(u8, child, mapping.name)) continue;
            const path = try std.fs.path.resolveAlloc(self.arena, &.{mapping.path});
            const subdir = try std.fs.path.resolveAlloc(self.arena, &.{ std.fs.path.dirname(path) orelse ".", std.fs.path.stem(path) });
            return self.visit(path, child, subdir, site);
        }
        const file_name = try std.fmt.allocPrint(self.arena, "{s}.mica", .{name});
        const child_path = try std.fs.path.resolveAlloc(self.arena, &.{ inline_directory.items, file_name });
        const child_directory = try std.fs.path.resolveAlloc(self.arena, &.{ inline_directory.items, name });
        try self.visit(child_path, child, child_directory, site);
    }

    fn fail(self: *Loader, site: Site, message: []const u8) error{LoadFailed} {
        const file = self.files.items[site.file];
        self.diagnostic.* = .{ .path = file.path, .message = message, .site = .{ .path = file.path, .text = file.text, .start = site.start, .end = site.end } };
        return error.LoadFailed;
    }
};

test "file modules load as a tree, beside a root and in a file's directory" {
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src/data");
    try tmp.dir.createDirPath(io, "src/plan");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/model.mica", .data = "module data;\nmodule plan { module extra; define a { 1 } }\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/data.mica", .data = "module inputs; // in src/data\ndefine d { 2 }\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/data/inputs.mica", .data = "define x { \"module y;\" }\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/plan/extra.mica", .data = "define e { 3 }\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "src/what_if.mica", .data = "require extra { 1 = 1 }\n" });
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    var diagnostic: Diagnostic = .{};
    const files = try load(arena.allocator(), io, tmp.dir, &.{ "src/model.mica", "src/what_if.mica", "./src/model.mica" }, &diagnostic);
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    for (files) |file| try out.writer.print("{s} is '{s}'\n", .{ file.path, file.module });
    try snaptest.snap(@src(),
        \\src/model.mica is ''
        \\src/data.mica is 'data'
        \\src/data/inputs.mica is 'data::inputs'
        \\src/plan/extra.mica is 'plan::extra'
        \\src/what_if.mica is ''
        \\
    ).diff(out.written());
    try tmp.dir.writeFile(io, .{ .sub_path = "shared.mica", .data = "define e { 4 }\n" });
    const mapped = try loadMapped(arena.allocator(), io, tmp.dir, &.{"src/model.mica"}, &.{.{ .name = "plan::extra", .path = "shared.mica" }}, &diagnostic);
    try std.testing.expectEqualStrings("shared.mica", mapped[3].path);
    try std.testing.expectEqualStrings("plan::extra", mapped[3].module);
}

test "load failures point at the declaration" {
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data = "define a { 1 }\nmodule missing;\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "twice.mica", .data = "module once;\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "once.mica", .data = "define z { 1 }\n" });
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    for ([_][]const []const u8{ &.{"model.mica"}, &.{ "twice.mica", "once.mica" }, &.{"absent.mica"} }) |roots| {
        var diagnostic: Diagnostic = .{};
        try std.testing.expectError(error.LoadFailed, load(arena.allocator(), io, tmp.dir, roots, &diagnostic));
        try diagnostic.render(&out.writer, false);
    }
    try snaptest.snap(@src(),
        \\model.mica:2:8: error: cannot read 'missing.mica', the file of module 'missing': FileNotFound
        \\  |
        \\2 | module missing;
        \\  |        ^~~~~~~
        \\once.mica: the file of module 'once' cannot also be a root file of the model
        \\absent.mica: FileNotFound
        \\
    ).diff(out.written());
}
