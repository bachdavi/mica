//! A model compiled for `mica check` and `mica run`: its root
//! files and the file modules they use, read as one source (`SourceSet`),
//! parsed, analyzed against the external sources, and planned. What fails
//! is reported to the error writer at its source location.
//!
//! Lives in place (`init` fills `self`): the analysis and the plan point
//! into the tree and the sources. Owns everything but `paths` and
//! `output_sources`, which live in the arena passed to `init`; the caller
//! calls `deinit` whatever `init` returned.
const std = @import("std");
const assert = std.debug.assert;
const Compilation = @This();
const Ast = @import("../language/Ast.zig");
const Air = @import("../language/Air.zig");
const file_modules = @import("../language/file_modules.zig");
const Plan = @import("../planning/Plan.zig");
const ProjectConfig = @import("../ProjectConfig.zig");
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const DuckDbInputs = @import("../connector/DuckDbInputs.zig");
const DuckDbLibrary = @import("../connector/DuckDbLibrary.zig");
const Inputs = @import("../connector/Inputs.zig");
const SourceSet = @import("../diagnostics/SourceSet.zig");
const Report = @import("../diagnostics/Report.zig");
const progress = @import("../diagnostics/progress.zig");
const source_map = @import("../diagnostics/source_map.zig");
const saved_names = @import("../diagnostics/saved_names.zig");
const query = @import("../query.zig");
const snaptest = @import("../testing/snaptest.zig");

gpa: std.mem.Allocator,
color: bool,
/// The files read, root files first, as given (relative to `Options.dir`).
paths: []const []const u8 = &.{},
sources: ?SourceSet = null,
tree: ?Ast = null,
/// Owns the DuckDB connection `inputs` borrows.
databases: DuckDbInputs = .{},
/// Resolves and snapshots every external source, DuckDB or CSV.
inputs: Inputs,
air: ?Air = null,
/// Null with `Options.analyze_only`, and when analysis failed.
plan: ?Plan = null,
/// The external sources only outputs and expectations after solving read,
/// which a run snapshots too.
output_sources: []const Air.ExternalSource = &.{},
/// Borrowed by isolated counterfactuals instead of reopening live sources.
snapshot: ?*const DatabaseFile = null,

pub fn alternative(self: *Compilation, gpa: std.mem.Allocator, a: std.mem.Allocator, io: std.Io, db: *const DatabaseFile, condition: []const u8, err: *std.Io.Writer) !bool {
    self.* = .{ .gpa = gpa, .color = false, .inputs = .{ .io = io, .dir = .cwd() }, .snapshot = db, .paths = &.{ "saved.mica", "explain" } };
    const name = try query.freshName(a, db.model, "micaAlternative");
    self.sources = try SourceSet.init(gpa, &.{
        .{ .path = self.paths[0], .text = db.model },
        .{ .path = self.paths[1], .text = condition, .wrapper = .{
            .before = try std.fmt.allocPrint(a, "require {s} {{ ", .{name}),
            .after = "\n}",
        } },
    });
    self.tree = try Ast.parse(gpa, self.sources.?.text);
    if (self.tree.?.errors.items.len != 0) return error.InvalidCondition;
    self.air = try Air.analyzeWithOptions(gpa, &self.tree.?, .{ .catalog = try query.snapshotCatalog(a, db), .optimize = true });
    if (self.air.?.diagnostics.len != 0) {
        for (self.air.?.diagnostics) |diag| {
            const contextual = try saved_names.contextualize(a, &self.tree.?, diag, .explain);
            try self.sources.?.renderDiagnostic(err, contextual, false);
        }
        return false;
    }
    var diagnostic: Plan.Diagnostic = .{};
    self.plan = Plan.initWithDiagnostic(gpa, &self.air.?, &diagnostic) catch |e| {
        if (e == error.OutOfMemory) return e;
        try Report.planFailure(err, &self.sources.?, e, &diagnostic, false);
        return false;
    };
    return true;
}

pub const Options = struct {
    /// The directory the paths below are relative to: the project's.
    dir: std.Io.Dir,
    /// The model's root files: `model`, then `include`.
    roots: []const []const u8,
    modules: []const ProjectConfig.Module = &.{},
    duckdb: []const ProjectConfig.Database = &.{},
    csv: []const ProjectConfig.CsvFile = &.{},
    color: bool = false,
    /// Stop after analysis (`mica check --dump air`).
    analyze_only: bool = false,
};

/// Fills `self`; false after reporting a failure to `err`. `arena` holds
/// `paths` and `output_sources` and must outlive `self`.
pub fn init(self: *Compilation, gpa: std.mem.Allocator, arena: std.mem.Allocator, io: std.Io, options: Options, err: *std.Io.Writer) !bool {
    assert(options.roots.len != 0);
    self.* = .{ .gpa = gpa, .color = options.color, .inputs = .{ .io = io, .dir = options.dir, .csv_files = options.csv } };
    const color = options.color;
    var load_diagnostic: file_modules.Diagnostic = .{};
    const files = file_modules.loadMapped(arena, io, options.dir, options.roots, options.modules, &load_diagnostic) catch |e| {
        if (e != error.LoadFailed) return e;
        try load_diagnostic.render(err, color);
        return false;
    };
    const paths = try arena.alloc([]const u8, files.len);
    for (paths, files) |*path, file| path.* = file.path;
    self.paths = paths;
    self.sources = try SourceSet.init(gpa, files);
    const sources = &self.sources.?;
    self.tree = try Ast.parse(gpa, sources.text);
    const tree = &self.tree.?;
    if (tree.errors.items.len != 0) {
        var message: std.Io.Writer.Allocating = .init(gpa);
        defer message.deinit();
        for (tree.errors.items) |diagnostic| {
            const loc = tree.tokens.items[diagnostic.token].loc;
            message.clearRetainingCapacity();
            try tree.renderError(diagnostic, &message.writer);
            try sources.render(err, loc.start, loc.end, message.written(), color);
        }
        return false;
    }
    if (options.duckdb.len != 0 and !try self.openDatabases(arena, io, options, err)) return false;
    const catalog = self.inputs.catalog();
    // `check` and `run` compile alike, with every optimization; the saved
    // run then holds only what requirements and objectives observe.
    self.air = try Air.analyzeWithOptions(gpa, tree, .{
        .catalog = catalog,
        .optimize = true,
        .files = .{ .paths = sources.paths, .starts = sources.regions, .modules = sources.modules },
    });
    const air = &self.air.?;
    if (air.diagnostics.len != 0) {
        for (air.diagnostics) |diagnostic| try sources.renderDiagnostic(err, diagnostic, color);
        return false;
    }
    if (options.analyze_only) return true;
    var diagnostic: Plan.Diagnostic = .{};
    self.plan = Plan.initWithDiagnostic(gpa, air, &diagnostic) catch |e| {
        if (e == error.OutOfMemory) return e;
        try Report.planFailure(err, sources, e, &diagnostic, color);
        return false;
    };
    try self.reporter(err).recursiveChanges(air);
    // Outputs and the expectations that hold after solving read decisions at
    // their solved values, so they are checked against a run without rows;
    // a run also snapshots the sources they read.
    if (air.output_count != 0 or air.after_solve.len != 0) {
        self.output_sources = (try query.checkOutputs(gpa, arena, .{
            .model = sources.text,
            .model_path = paths[0],
            .model_diagnostics = self.modelDiagnostics(),
            .color = color,
        }, catalog, err)) orelse return false;
    }
    return true;
}

/// Attaches the input databases read-only; false after reporting why one
/// could not be.
fn openDatabases(self: *Compilation, arena: std.mem.Allocator, io: std.Io, options: Options, err: *std.Io.Writer) !bool {
    const opening = progress.start("Opening input databases", 0);
    defer opening.end();
    // DuckDB resolves paths against the process's working directory, not
    // the project's.
    const databases = try arena.alloc(ProjectConfig.Database, options.duckdb.len);
    for (databases, options.duckdb) |*absolute, database| absolute.* = .{
        .name = database.name,
        // A missing file is reported when DuckDB attaches it.
        .path = options.dir.realPathFileAlloc(io, database.path, arena) catch database.path,
    };
    var diagnostic: DuckDbInputs.Diagnostic = .{};
    self.databases = DuckDbInputs.open(arena, databases, &diagnostic) catch |e| {
        if (e == error.DuckDbUnavailable) {
            try err.print("{s}: input databases need the DuckDB shared library ({s}); install DuckDB or set DUCKDB_HOME to its install prefix\n", .{ ProjectConfig.filename, DuckDbLibrary.filename });
            return false;
        }
        if (e != error.AttachFailed) return e;
        const path = for (options.duckdb) |database| {
            if (std.mem.eql(u8, database.name, diagnostic.name)) break database.path;
        } else diagnostic.path;
        try err.print("{s}: database '{s}' ({s}) could not be opened read-only: {s}\n", .{ ProjectConfig.filename, diagnostic.name, path, diagnostic.message });
        return false;
    };
    self.inputs.connection = self.databases.connection;
    return true;
}

pub fn deinit(self: *Compilation) void {
    if (self.plan) |*plan| plan.deinit();
    if (self.air) |*air| air.deinit();
    self.databases.close();
    if (self.tree) |*tree| tree.deinit(self.gpa);
    if (self.sources) |*sources| sources.deinit(self.gpa);
    self.* = undefined;
}

/// The compiled model, for the run's saved source map and outputs.
pub fn source(self: *const Compilation) source_map.Source {
    return .{ .path = self.paths[0], .tree = &self.tree.?, .air = &self.air.?, .files = &self.sources.? };
}

/// Reports at the declarations of this model, to `err`.
pub fn reporter(self: *const Compilation, err: *std.Io.Writer) Report {
    return .{ .err = err, .sources = &self.sources.?, .plan = &self.plan.?, .color = self.color };
}

/// Renders what a query of this model's outputs finds at its source.
pub fn modelDiagnostics(self: *const Compilation) query.ModelDiagnostics {
    return .{ .context = &self.sources.?, .render = renderModelDiagnostic };
}

fn renderModelDiagnostic(context: *const anyopaque, err: *std.Io.Writer, start: usize, end: usize, message: []const u8, kind: query.ModelDiagnostics.Kind, color: bool) anyerror!void {
    const sources: *const SourceSet = @ptrCast(@alignCast(context));
    switch (kind) {
        .warning => try sources.warn(err, start, end, message, color),
        .err, .note => try sources.label(err, start, end, message, color, kind == .note),
    }
}

/// Compiles the files `files` (path, then text) in a temporary directory;
/// what it reports, and whether it compiled.
fn compileForTest(files: []const [2][]const u8) ![]u8 {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    for (files) |file| {
        if (std.fs.path.dirname(file[0])) |directory| try tmp.dir.createDirPath(io, directory);
        try tmp.dir.writeFile(io, .{ .sub_path = file[0], .data = file[1] });
    }
    var arena: std.heap.ArenaAllocator = .init(gpa);
    defer arena.deinit();
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    var compilation: Compilation = undefined;
    defer compilation.deinit();
    const ok = try compilation.init(gpa, arena.allocator(), io, .{ .dir = tmp.dir, .roots = &.{files[0][0]} }, &err.writer);
    if (ok) try err.writer.print("compiled {d} file{s}: {d} relations\n", .{ compilation.paths.len, if (compilation.paths.len == 1) "" else "s", compilation.plan.?.relations.len });
    return err.toOwnedSlice();
}

test "a model compiles with the file modules it uses, or reports where it fails" {
    const gpa = std.testing.allocator;
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    const cases = [_][]const [2][]const u8{
        &.{
            .{ "src/model.mica", "module data;\nuse data::cost;\nchoose x -> (v: continuous) { v >= 0.0 }\nminimize total { cost * x }\n" },
            .{ "src/data.mica", "define cost -> (c: f64) { c = 2.0 }\n" },
        },
        &.{.{ "model.mica", "define p(x: i64) { x = \n" }},
        &.{.{ "model.mica", "define p(x: i64) { x in q }\n" }},
        &.{.{ "model.mica", "use missing::thing;\n" }},
    };
    for (cases) |files| {
        const reported = try compileForTest(files);
        defer gpa.free(reported);
        try out.writer.print("{s}---\n", .{reported});
    }
    try snaptest.snap(@src(),
        \\compiled 2 files: 3 relations
        \\---
        \\model.mica:2:1: error: expected identifier or literal, found end of file
        \\  |
        \\2 | 
        \\  | ^
        \\---
        \\model.mica:1:25: error: unknown relation 'q'
        \\  |
        \\1 | define p(x: i64) { x in q }
        \\  |                         ^
        \\---
        \\model.mica:1:5: error: `use` names 'missing::thing', which does not exist
        \\  |
        \\1 | use missing::thing;
        \\  |     ^~~~~~~
        \\---
        \\
    ).diff(out.written());
}
