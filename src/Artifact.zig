//! CLI run artifacts and snapshot metadata in a project directory, which every
//! function that finds or makes a run takes as `dir`. Strings are owned by
//! the caller's run-lifetime allocator. A run made by `memory` keeps its
//! metadata without a directory and writes nothing.
const std = @import("std");
const builtin = @import("builtin");
const assert = std.debug.assert;
const Artifact = @This();
const DatabaseFile = @import("storage/DatabaseFile.zig");
const Solver = @import("solver/Solver.zig");
const SolverModel = @import("solver/Model.zig");
const ProjectConfig = @import("ProjectConfig.zig");
const snaptest = @import("testing/snaptest.zig");

id: []const u8,
/// The absolute path of the project directory; empty for a run kept in
/// memory. Files of the run are written by absolute path, since solver
/// backends resolve paths against the process's working directory.
root: []const u8,
/// `.mica/runs/<id>`, relative to `root`, as runs are shown; null for a run
/// kept in memory (`memory`).
directory: ?[]const u8,
database: ?DatabaseFile = null,
skipped_stages: usize = 0,
source: []const u8 = "",
allocator: std.mem.Allocator,
io: std.Io,
metadata: Metadata,
/// `lock_file` in the run directory, locked exclusively from before the
/// metadata is first saved until output export finishes. The operating
/// system releases the lock when the process ends in any way, so a run
/// whose status is still `running` but whose lock is free was stopped
/// (`collect`). Null for a run kept in memory, or where locks fail.
lock: ?std.Io.File = null,

const Metadata = struct {
    snapshot: ?DatabaseFile.Summary = null,
    format_version: u32 = 1,
    run_id: []const u8,
    /// `name` and selected profile from `mica.zon`, when present.
    project: ?[]const u8 = null,
    profile: ?[]const u8 = null,
    created_unix_ms: i64,
    completed_unix_ms: ?i64 = null,
    /// Model files in the order they were combined, imported files included
    /// (absolute paths).
    source_paths: []const []const u8,
    /// Input databases by name, with absolute paths.
    input_databases: []const ProjectConfig.Database,
    /// Input CSV files by name, with absolute paths.
    input_csv: []const ProjectConfig.CsvFile,
    solver: []const u8 = "unknown",
    solver_version: []const u8,
    // Full effective settings are saved by the backend before ingestion/solving.
    solver_options_file: ?[]const u8 = null,
    solver_options: ?[]const u8 = null,
    warm_start_from: ?u64 = null,
    objective: ?[]const u8,
    status: []const u8 = "running",
    stage: []const u8 = "analysis",
    failure: ?[]const u8 = null,
    solver_status: ?i64 = null,
    objective_value: ?f64 = null,
    elapsed_ms: ?i64 = null,
    /// What grounding reported: (plan operator, rows without a result)
    /// pairs, which outputs do not report again, and the requirement
    /// instances what-if changes dropped.
    undefined_rows: []const [2]u64 = &.{},
    drops: []const SolverModel.Drop = &.{},
    /// Indices into `Air.selections` of the `remove` and `update`
    /// declarations that matched no row, which a run warns about.
    idle_changes: []const u32 = &.{},
};

fn now(io: std.Io) i64 {
    return @intCast(std.Io.Timestamp.now(io, .real).toMilliseconds());
}

/// Run settings recorded in `metadata.json`; strings are borrowed.
pub const Settings = struct {
    databases: []const ProjectConfig.Database = &.{},
    csv: []const ProjectConfig.CsvFile = &.{},
    objective: ?[]const u8 = null,
    project: ?[]const u8 = null,
    profile: ?[]const u8 = null,
};

/// The absolute path of `path` in `dir`, allocated in `a`. WASI has no real
/// paths; there the working directory is `/` (`main.zig`), which has no parent
/// to find a project in, so `dir` is always it.
fn absolutePath(a: std.mem.Allocator, io: std.Io, dir: std.Io.Dir, path: []const u8) ![]const u8 {
    if (builtin.os.tag != .wasi) return dir.realPathFileAlloc(io, path, a);
    assert(dir.handle == std.Io.Dir.cwd().handle);
    return std.fs.path.resolveAlloc(a, &.{ "/", path });
}

/// External sources (`ProjectConfig.Database` or `CsvFile`, relative to
/// `dir`) with absolute paths, in `a`; names are borrowed.
fn absoluteSources(a: std.mem.Allocator, io: std.Io, dir: std.Io.Dir, sources: anytype) ![]@TypeOf(sources[0]) {
    const Source = @TypeOf(sources[0]);
    const result = try a.alloc(Source, sources.len);
    for (result, sources) |*absolute, source| {
        absolute.* = source;
        // A missing file is reported when it is read.
        absolute.path = absolutePath(a, io, dir, source.path) catch source.path;
    }
    return result;
}

/// A new run in `dir`'s `.mica/runs`. `source_paths` are relative to `dir`;
/// `source` is the combined model text borrowed until snapshot publication.
pub fn create(gpa: std.mem.Allocator, a: std.mem.Allocator, io: std.Io, dir: std.Io.Dir, source_paths: []const []const u8, source: []const u8, settings: Settings) !Artifact {
    try dir.createDirPath(io, runs_directory);
    const root = try absolutePath(a, io, dir, ".");
    const timestamp = now(io);
    var db = try DatabaseFile.begin(gpa, io, try std.fs.path.join(a, &.{ root, DatabaseFile.path }));
    errdefer db.deinit();
    const id = try std.fmt.allocPrint(a, "{d}", .{db.id});
    const directory = try std.fmt.allocPrint(a, runs_directory ++ "/{s}", .{id});
    try dir.createDir(io, directory, .default_dir);
    var artifact: Artifact = .{
        .id = id,
        .root = root,
        .directory = directory,
        .database = db,
        .source = source,
        .allocator = a,
        .io = io,
        .metadata = .{
            .run_id = id,
            .project = settings.project,
            .profile = settings.profile,
            .created_unix_ms = timestamp,
            .source_paths = blk: {
                const paths = try a.alloc([]const u8, source_paths.len);
                for (paths, source_paths) |*absolute, path| absolute.* = try absolutePath(a, io, dir, path);
                break :blk paths;
            },
            .input_databases = try absoluteSources(a, io, dir, settings.databases),
            .input_csv = try absoluteSources(a, io, dir, settings.csv),
            .solver_version = "",
            .objective = settings.objective,
        },
    };
    // Locked before the metadata says `running`, so a listing never sees
    // a running run without its lock.
    artifact.lock = dir.createFile(io, try std.fmt.allocPrint(a, "{s}/" ++ lock_file, .{directory}), .{ .lock = .exclusive, .lock_nonblocking = true }) catch null;
    errdefer if (artifact.lock) |file| file.close(io);
    try artifact.save();
    return artifact;
}

/// A run that is never saved: its metadata lives in memory, for what the
/// command reports, and no file is written.
pub fn memory(a: std.mem.Allocator, io: std.Io, settings: Settings) Artifact {
    assert(settings.databases.len == 0 and settings.csv.len == 0);
    return .{
        .id = "",
        .root = "",
        .directory = null,
        .allocator = a,
        .io = io,
        .metadata = .{
            .run_id = "",
            .project = settings.project,
            .profile = settings.profile,
            .created_unix_ms = now(io),
            .source_paths = &.{},
            .input_databases = &.{},
            .input_csv = &.{},
            .solver_version = "",
            .objective = settings.objective,
        },
    };
}

/// The absolute path of a file in the run directory; only for a saved run.
pub fn filePath(self: *const Artifact, name: []const u8) ![]const u8 {
    return std.fs.path.join(self.allocator, &.{ self.root, self.directory.?, name });
}

/// The absolute path of the run directory; only for a saved run.
fn absoluteDirectory(self: *const Artifact) ![]const u8 {
    return std.fs.path.join(self.allocator, &.{ self.root, self.directory.? });
}

pub fn deinit(self: *Artifact) void {
    self.release();
    if (self.database) |*db| db.deinit();
}

pub fn write(self: *const Artifact, name: []const u8, contents: []const u8) !void {
    if (self.directory == null) return;
    try std.Io.Dir.cwd().writeFile(self.io, .{ .sub_path = try self.filePath(name), .data = contents });
}

pub fn save(self: *const Artifact) !void {
    if (self.directory == null) return;
    var json = std.Io.Writer.Allocating.init(self.allocator);
    defer json.deinit();
    try std.json.Stringify.value(self.metadata, .{ .whitespace = .indent_2 }, &json.writer);
    try self.write("metadata.json", json.written());
}

pub fn solverOptions(self: *Artifact, solver: Solver, warnings: *Solver.Warnings) !void {
    const info = solver.info();
    self.metadata.solver = info.name;
    self.metadata.solver_version = info.version;
    const destination = if (self.directory != null) try self.absoluteDirectory() else null;
    solver.configureOutput(.{ .directory = destination, .warnings = warnings }) catch |e| if (e != error.UnsupportedOperation) return e;
    const directory = destination orelse return;
    const path = try std.fmt.allocPrintSentinel(self.allocator, "{s}/solver.options", .{directory}, 0);
    solver.writeOptions(path) catch |e| {
        if (e != error.UnsupportedOperation) return e;
        return self.save();
    };
    self.metadata.solver_options_file = "solver.options";
    self.metadata.solver_options = try std.Io.Dir.cwd().readFileAlloc(self.io, path, self.allocator, .unlimited);
    try self.save();
}

/// Saves the solver's model as `<stem>.mps` or `<stem>.lp`, after loading.
pub fn solverModel(self: *Artifact, solver: Solver, format: ProjectConfig.SolverFiles.ModelFormat) !void {
    if (self.directory == null) return;
    const path = try std.fmt.allocPrintSentinel(self.allocator, "{s}/{s}.{s}", .{ try self.absoluteDirectory(), solver.info().file_stem, @tagName(format) }, 0);
    solver.writeModel(path) catch |e| if (e != error.UnsupportedOperation) return e;
}

/// Saves the solver's native solution file as `<stem>.sol`, after a run that
/// found a solution.
pub fn solverSolution(self: *Artifact, solver: Solver) !void {
    if (self.directory == null) return;
    const path = try std.fmt.allocPrintSentinel(self.allocator, "{s}/{s}.sol", .{ try self.absoluteDirectory(), solver.info().file_stem }, 0);
    solver.writeSolution(path) catch |e| if (e != error.UnsupportedOperation) return e;
}

pub fn finish(self: *Artifact, status: []const u8) !void {
    self.metadata.status = status;
    self.metadata.completed_unix_ms = now(self.io);
    self.metadata.elapsed_ms = self.metadata.completed_unix_ms.? - self.metadata.created_unix_ms;
    if (self.database) |*db| {
        if (self.metadata.solver_status != null and self.metadata.failure == null) {
            self.metadata.snapshot = db.summary();
            self.metadata.snapshot.?.skipped_stages = self.skipped_stages;
            var json = std.Io.Writer.Allocating.init(self.allocator);
            try std.json.Stringify.value(self.metadata, .{}, &json.writer);
            try db.commit(self.source, json.written());
        }
    }
    try self.save();
}

pub fn release(self: *Artifact) void {
    if (self.lock) |file| {
        file.close(self.io);
        self.lock = null;
        std.Io.Dir.cwd().deleteFile(self.io, self.filePath(lock_file) catch return) catch {};
    }
}

pub fn failure(self: *Artifact, message: []const u8) !void {
    self.metadata.failure = try self.allocator.dupe(u8, message);
    try self.finish("failed");
}

/// Whether a `--run` value names a results database rather than a run ID.
pub fn isPath(value: []const u8) bool {
    return std.mem.indexOfAny(u8, value, "/\\") != null or std.mem.endsWith(u8, value, ".db");
}

const runs_directory = ".mica/runs";
/// Held by the process of a run until it finishes (`Artifact.lock`).
const lock_file = "running.lock";

/// Whether the run in `directory` (of `runs`), whose metadata says
/// `running`, has no process left: its lock is free, or it has none (a run
/// from before locks, or a process that could not create one). A lock that
/// cannot be tested counts as held.
fn stopped(io: std.Io, runs: std.Io.Dir, directory: []const u8) bool {
    var buffer: [256]u8 = undefined;
    const path = std.fmt.bufPrint(&buffer, "{s}/" ++ lock_file, .{directory}) catch return false;
    const file = runs.openFile(io, path, .{ .lock = .exclusive, .lock_nonblocking = true }) catch |err| return switch (err) {
        error.FileNotFound => true,
        else => false,
    };
    file.close(io);
    return true;
}

/// Fields of `metadata.json` that `runs` shows; others are ignored so older
/// runs still list.
const Summary = struct {
    snapshot: ?DatabaseFile.Summary = null,
    run_id: []const u8 = "",
    project: ?[]const u8 = null,
    profile: ?[]const u8 = null,
    created_unix_ms: i64 = 0,
    source_paths: []const []const u8 = &.{},
    input_databases: []const ProjectConfig.Database = &.{},
    input_csv: []const ProjectConfig.CsvFile = &.{},
    solver: ?[]const u8 = null,
    solver_version: ?[]const u8 = null,
    solver_options: ?[]const u8 = null,
    objective: ?[]const u8 = null,
    status: []const u8 = "unknown",
    stage: []const u8 = "",
    failure: ?[]const u8 = null,
    objective_value: ?f64 = null,
    elapsed_ms: ?i64 = null,
};

/// A saved run; `name` is its directory under `.mica/runs`.
const Listed = struct { name: []const u8, id: u64, summary: Summary, text: []const u8, published: bool = false };

/// Every run under `dir`, oldest first. Directories without readable metadata
/// are skipped. Strings live in `a` (an arena).
fn collect(a: std.mem.Allocator, io: std.Io, dir: std.Io.Dir) ![]Listed {
    var listed: std.ArrayList(Listed) = .empty;
    var published: std.AutoHashMapUnmanaged(u64, void) = .empty;
    for (try DatabaseFile.history(a, io, dir)) |text| {
        const summary = try std.json.parseFromSliceLeaky(Summary, a, text, .{ .ignore_unknown_fields = true });
        const id = try std.fmt.parseInt(u64, summary.run_id, 10);
        try published.put(a, id, {});
        try listed.append(a, .{ .name = summary.run_id, .id = id, .summary = summary, .text = text, .published = true });
    }
    var runs = dir.openDir(io, runs_directory, .{ .iterate = true }) catch |err| switch (err) {
        error.FileNotFound => return listed.items,
        else => return err,
    };
    defer runs.close(io);
    var iterator = runs.iterate();
    while (try iterator.next(io)) |entry| {
        if (entry.kind != .directory) continue;
        const id = std.fmt.parseInt(u64, entry.name, 10) catch continue;
        if (published.contains(id)) continue;
        const path = try std.fmt.allocPrint(a, "{s}/metadata.json", .{entry.name});
        const text = runs.readFileAlloc(io, path, a, .unlimited) catch continue;
        var summary = std.json.parseFromSliceLeaky(Summary, a, text, .{ .ignore_unknown_fields = true }) catch continue;
        if (std.mem.eql(u8, summary.status, "running") and stopped(io, runs, entry.name)) summary.status = "stopped";
        const name = try a.dupe(u8, entry.name);
        if (summary.run_id.len == 0) summary.run_id = name;
        try listed.append(a, .{ .name = name, .id = id, .text = text, .summary = summary });
    }
    std.mem.sort(Listed, listed.items, {}, struct {
        fn lessThan(_: void, x: Listed, y: Listed) bool {
            return x.id < y.id;
        }
    }.lessThan);
    return listed.items;
}

/// Runs to list; null fields match every run.
pub const Filter = struct {
    status: ?[]const u8 = null,
    profile: ?[]const u8 = null,

    fn matches(self: Filter, summary: Summary) bool {
        if (self.status) |status| if (!std.mem.eql(u8, status, summary.status)) return false;
        if (self.profile) |profile| if (!std.mem.eql(u8, profile, summary.profile orelse "")) return false;
        return true;
    }
};

/// Prints project runs matching `filter`, oldest first:
/// ID, start time (UTC), profile,
/// status, objective, elapsed time, and model files. Strings live in `a` (an
/// arena).
pub fn list(a: std.mem.Allocator, io: std.Io, dir: std.Io.Dir, out: *std.Io.Writer, jsonl: bool, filter: Filter) !void {
    var matching: std.ArrayList(Listed) = .empty;
    for (try collect(a, io, dir)) |run| if (filter.matches(run.summary)) try matching.append(a, run);
    if (jsonl) {
        for (matching.items) |run| {
            try std.json.Stringify.value(.{ .run_id = run.summary.run_id, .project = run.summary.project, .profile = run.summary.profile, .created_unix_ms = run.summary.created_unix_ms, .status = run.summary.status, .stage = run.summary.stage, .objective = run.summary.objective, .objective_value = run.summary.objective_value, .elapsed_ms = run.summary.elapsed_ms, .models = run.summary.source_paths }, .{}, out);
            try out.writeByte('\n');
        }
        return;
    }
    if (matching.items.len == 0) return out.writeAll(if (filter.status != null or filter.profile != null) "No matching runs.\n" else "No saved runs.\n");
    const root = absolutePath(a, io, dir, ".") catch "";
    const header = [_][]const u8{ "run", "started (UTC)", "profile", "status", "objective", "time", "model" };
    const rows = try a.alloc([header.len][]const u8, matching.items.len);
    var widths: [header.len]usize = undefined;
    for (&widths, header) |*width, title| width.* = title.len;
    for (rows, matching.items) |*row, run| {
        const summary = run.summary;
        row[0] = summary.run_id;
        row[1] = try startTime(a, summary.created_unix_ms);
        row[2] = summary.profile orelse "-";
        row[3] = if (endedEarly(summary)) try std.fmt.allocPrint(a, "{s} ({s})", .{ summary.status, summary.stage }) else summary.status;
        row[4] = if (summary.objective_value) |value|
            (if (summary.objective) |name| try std.fmt.allocPrint(a, "{s} = {d}", .{ name, value }) else try std.fmt.allocPrint(a, "{d}", .{value}))
        else if (summary.objective) |name| name else "-";
        row[5] = if (summary.elapsed_ms) |ms| try duration(a, ms) else "-";
        var models: std.Io.Writer.Allocating = .init(a);
        for (summary.source_paths, 0..) |path, i| try models.writer.print("{s}{s}", .{ if (i == 0) "" else " + ", projectRelative(root, path) });
        row[6] = models.written();
        for (&widths, row) |*width, cell| width.* = @max(width.*, cell.len);
    }
    try writeRow(out, &header, &widths);
    for (rows) |*row| try writeRow(out, row, &widths);
}

/// Whether the run failed or was stopped, at `summary.stage`.
fn endedEarly(summary: Summary) bool {
    return std.mem.eql(u8, summary.status, "failed") or std.mem.eql(u8, summary.status, "stopped");
}

/// Paths inside the project directory, relative to it.
fn projectRelative(root: []const u8, path: []const u8) []const u8 {
    const inside = root.len > 0 and std.mem.startsWith(u8, path, root) and path.len > root.len and path[root.len] == '/';
    return if (inside) path[root.len + 1 ..] else path;
}

pub fn relations(a: std.mem.Allocator, db: *const DatabaseFile, out: *std.Io.Writer, jsonl: bool) !void {
    const header = [_][]const u8{ "relation", "version", "rows", "bytes", "storage" };
    var widths: [header.len]usize = undefined;
    for (&widths, header) |*width, title| width.* = title.len;
    const rows = try a.alloc([header.len][]const u8, if (jsonl) 0 else db.entries.len);
    for (db.entries, 0..) |entry, i| {
        const reused = entry.version != db.id;
        if (jsonl) {
            try std.json.Stringify.value(.{ .run_id = db.id, .relation = entry.name, .version = entry.version, .rows = entry.rows, .bytes = entry.length, .reused = reused }, .{}, out);
            try out.writeByte('\n');
            continue;
        }
        rows[i] = .{
            entry.name,
            try std.fmt.allocPrint(a, "{d}", .{entry.version}),
            try std.fmt.allocPrint(a, "{d}", .{entry.rows}),
            try std.fmt.allocPrint(a, "{d}", .{entry.length}),
            if (reused) "reused" else "new",
        };
        for (&widths, rows[i]) |*width, cell| width.* = @max(width.*, cell.len);
    }
    if (jsonl) return;
    try writeRow(out, &header, &widths);
    for (rows) |*row| try writeRow(out, row, &widths);
    try writeSummary(out, db.summary());
}

fn writeSummary(out: *std.Io.Writer, s: DatabaseFile.Summary) !void {
    try out.print("relations  {d}/{d} reused; {d} bytes total, {d} reused, {d} new\n", .{ s.reused, s.relations, s.logical_bytes, s.reused_bytes, s.written_bytes });
}

pub fn storage(out: *std.Io.Writer, s: DatabaseFile.Usage, jsonl: bool) !void {
    if (jsonl) {
        try std.json.Stringify.value(s, .{}, out);
        return out.writeByte('\n');
    }
    try out.print(
        \\{s} ({d} snapshots)
        \\File size             {d} bytes
        \\Logical relation data {d} bytes
        \\Unique relation data  {d} bytes
        \\  of which shared     {d} bytes
        \\Live metadata         {d} bytes
        \\Unreferenced          {d} bytes (includes in-progress writes)
        \\
    , .{ DatabaseFile.path, s.snapshots, s.file_bytes, s.logical_bytes, s.unique_bytes, s.shared_bytes, s.metadata_bytes, s.unreferenced_bytes });
}

/// Prints one run's settings, outcome, and files; `id` may be `latest`.
/// With `jsonl`, prints its metadata as one JSON line.
pub fn show(a: std.mem.Allocator, io: std.Io, dir: std.Io.Dir, out: *std.Io.Writer, id: []const u8, jsonl: bool) !void {
    const runs = try collect(a, io, dir);
    const run = if (std.mem.eql(u8, id, "latest"))
        (if (runs.len == 0) return error.NoSavedRuns else runs[runs.len - 1])
    else for (runs) |run| {
        if (std.mem.eql(u8, run.name, id)) break run;
    } else return error.UnknownRun;
    const directory = try std.fmt.allocPrint(a, runs_directory ++ "/{s}", .{run.name});
    if (jsonl) {
        const text = run.text;
        const parsed = try std.json.parseFromSliceLeaky(std.json.Value, a, text, .{});
        try std.json.Stringify.value(parsed, .{}, out);
        return out.writeByte('\n');
    }
    const summary = run.summary;
    const root = absolutePath(a, io, dir, ".") catch "";
    const label = "{s: <11}";
    try out.print(label ++ "{s}\n", .{ "run", summary.run_id });
    if (summary.project != null or summary.profile != null) {
        try out.print(label ++ "{s}", .{ "project", summary.project orelse "-" });
        if (summary.profile) |profile| try out.print(" (profile: {s})", .{profile});
        try out.writeByte('\n');
    }
    try out.print(label ++ "{s}", .{ "status", summary.status });
    if (endedEarly(summary)) try out.print(" at {s}", .{summary.stage});
    try out.writeByte('\n');
    if (summary.failure) |message| try out.print(label ++ "{s}\n", .{ "failure", message });
    if (summary.snapshot) |s| {
        try writeSummary(out, s);
        try out.print(label ++ "{d} evaluation stages skipped\n", .{ "reuse", s.skipped_stages });
    }
    try out.print(label ++ "{s} UTC", .{ "started", try startTime(a, summary.created_unix_ms) });
    if (summary.elapsed_ms) |ms| try out.print(" ({s})", .{try duration(a, ms)});
    try out.writeByte('\n');
    try out.print(label ++ "{s}", .{ "objective", summary.objective orelse "feasibility" });
    if (summary.objective_value) |value| try out.print(" = {d}", .{value});
    try out.writeByte('\n');
    if (summary.solver) |solver| try out.print(label ++ "{s} {s}\n", .{ "solver", solver, summary.solver_version orelse "" });
    var first = true;
    if (summary.solver_options) |text| {
        var lines = std.mem.splitScalar(u8, text, '\n');
        while (lines.next()) |raw| {
            const line = std.mem.trim(u8, raw, " \t\r");
            if (line.len == 0 or line[0] == '#' or isOutputSetting(line)) continue;
            try out.print(label ++ "{s}\n", .{ if (first) "options" else "", line });
            first = false;
        }
    }
    if (first and summary.solver != null) try out.print(label ++ "defaults\n", .{"options"});
    for (summary.source_paths, 0..) |path, i| try out.print(label ++ "{s}\n", .{ if (i == 0) "models" else "", projectRelative(root, path) });
    for (summary.input_databases, 0..) |database, i| try out.print(label ++ "{s}  {s}\n", .{ if (i == 0) "databases" else "", database.name, projectRelative(root, database.path) });
    for (summary.input_csv, 0..) |file, i| try out.print(label ++ "{s}  {s}\n", .{ if (i == 0) "csv" else "", file.name, projectRelative(root, file.path) });
    try out.print(label ++ "{s}\n", .{ "directory", directory });
    var files = dir.openDir(io, directory, .{ .iterate = true }) catch |e| switch (e) {
        error.FileNotFound => return,
        else => return e,
    };
    defer files.close(io);
    var names: std.ArrayList([]const u8) = .empty;
    var iterator = files.iterate();
    while (try iterator.next(io)) |entry| if (entry.kind == .file) try names.append(a, try a.dupe(u8, entry.name));
    std.mem.sort([]const u8, names.items, {}, struct {
        fn lessThan(_: void, x: []const u8, y: []const u8) bool {
            return std.mem.lessThan(u8, x, y);
        }
    }.lessThan);
    try out.print(label ++ "{s}", .{ "files", "" });
    for (names.items, 0..) |name, i| try out.print("{s}{s}", .{ if (i == 0) "" else " ", name });
    try out.writeByte('\n');
}

/// Settings mica itself sets so the solver writes its log into the run.
fn isOutputSetting(line: []const u8) bool {
    for ([_][]const u8{ "log_file", "log_to_console", "output_flag", "LogFile", "LogToConsole", "OutputFlag" }) |name| {
        if (std.mem.startsWith(u8, line, name) and line.len > name.len and (line[name.len] == ' ' or line[name.len] == '=')) return true;
    }
    return false;
}

/// Pads cells to `widths`, without trailing spaces after the last nonempty cell.
fn writeRow(out: *std.Io.Writer, cells: []const []const u8, widths: []const usize) !void {
    var end = cells.len;
    while (end > 0 and cells[end - 1].len == 0) end -= 1;
    for (cells[0..end], widths[0..end], 0..) |cell, width, i| {
        try out.writeAll(cell);
        if (i + 1 < end) try out.splatByteAll(' ', width - cell.len + 2);
    }
    try out.writeByte('\n');
}

fn startTime(a: std.mem.Allocator, unix_ms: i64) ![]const u8 {
    const epoch: std.time.epoch.EpochSeconds = .{ .secs = @intCast(@divFloor(@max(unix_ms, 0), 1000)) };
    const year_day = epoch.getEpochDay().calculateYearDay();
    const month_day = year_day.calculateMonthDay();
    const day_seconds = epoch.getDaySeconds();
    return std.fmt.allocPrint(a, "{d}-{d:0>2}-{d:0>2} {d:0>2}:{d:0>2}:{d:0>2}", .{ year_day.year, month_day.month.numeric(), month_day.day_index + 1, day_seconds.getHoursIntoDay(), day_seconds.getMinutesIntoHour(), day_seconds.getSecondsIntoMinute() });
}

fn duration(a: std.mem.Allocator, ms: i64) ![]const u8 {
    if (ms < 1000) return std.fmt.allocPrint(a, "{d} ms", .{ms});
    if (ms < 60_000) return std.fmt.allocPrint(a, "{d:.1} s", .{@as(f64, @floatFromInt(ms)) / 1000});
    return std.fmt.allocPrint(a, "{d}m {d:0>2}s", .{ @divFloor(ms, 60_000), @divFloor(@mod(ms, 60_000), 1000) });
}

/// Which runs `clean` deletes. With neither field set, every run.
pub const Cleanup = struct {
    artifacts: bool = false,
    /// Delete failed and stopped runs.
    failed: bool = false,
    /// Keep only the newest this many runs (after deleting failed runs).
    keep: ?u32 = null,
};

/// Ignore active runs for both deletion and the retention count.
pub fn clean(a: std.mem.Allocator, io: std.Io, dir: std.Io.Dir, cleanup: Cleanup) !usize {
    const runs = try collect(a, io, dir);
    const actions = try a.alloc(enum { active, keep, delete }, runs.len);
    var remaining: usize = 0;
    for (runs, actions) |run, *action| {
        const directory = try std.fmt.allocPrint(a, runs_directory ++ "/{s}", .{run.name});
        const active = std.mem.eql(u8, run.summary.status, "running") or !stopped(io, dir, directory);
        if (active) {
            action.* = .active;
            continue;
        }
        const delete = if (cleanup.failed) endedEarly(run.summary) else cleanup.keep == null;
        action.* = if (delete) .delete else .keep;
        remaining += @intFromBool(!delete);
    }
    if (cleanup.keep) |keep| {
        // Oldest first: drop the oldest survivors until `keep` remain.
        for (actions) |*action| {
            if (remaining <= keep) break;
            if (action.* != .keep) continue;
            action.* = .delete;
            remaining -= 1;
        }
        assert(remaining <= keep);
    }
    var deleted: usize = 0;
    var ids: std.ArrayList(u64) = .empty;
    try ids.ensureTotalCapacity(a, runs.len);
    for (runs, actions) |run, action| if (action == .delete) {
        const directory = try std.fmt.allocPrint(a, runs_directory ++ "/{s}", .{run.name});
        if (cleanup.artifacts) dir.access(io, directory, .{}) catch |e| switch (e) {
            error.FileNotFound => continue,
            else => return e,
        };
        try dir.deleteTree(io, directory);
        if (run.published and !cleanup.artifacts) ids.appendAssumeCapacity(run.id);
        deleted += 1;
    };
    try DatabaseFile.remove(a, io, dir, ids.items);
    return deleted;
}

/// Writes a run directory with `metadata` (JSON).
fn writeRun(io: std.Io, dir: std.Io.Dir, name: []const u8, metadata: []const u8) !void {
    var buffer: [128]u8 = undefined;
    const directory = try std.fmt.bufPrint(&buffer, runs_directory ++ "/{s}", .{name});
    try dir.createDirPath(io, directory);
    const sub = try dir.openDir(io, directory, .{});
    defer sub.close(io);
    try sub.writeFile(io, .{ .sub_path = "metadata.json", .data = metadata });
    try sub.writeFile(io, .{ .sub_path = "highs.log", .data = "" });
}

test "runs list, filter, show, and clean" {
    const io = std.testing.io;
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try writeRun(io, tmp.dir, "1000",
        \\{"run_id":"1000","created_unix_ms":1000,"status":"optimal","objective":"plan::cost","objective_value":12.5,"elapsed_ms":40,
        \\ "solver":"HiGHS","solver_version":"1.15.1","solver_options":"log_file = x\ntime_limit = 60\n",
        \\ "source_paths":["/elsewhere/model.mica"],"input_databases":[{"name":"inputs","path":"/data/in.duckdb"}],
        \\ "input_csv":[{"name":"demand","path":"/data/demand.csv"}]}
    );
    try writeRun(io, tmp.dir, "2000", "{\"created_unix_ms\":2000,\"profile\":\"quick\",\"status\":\"failed\",\"stage\":\"grounding\",\"failure\":\"bad data\"}");
    try writeRun(io, tmp.dir, "2001", "{\"created_unix_ms\":2000,\"profile\":\"quick\",\"status\":\"infeasible\"}");
    try writeRun(io, tmp.dir, "3000", "{\"created_unix_ms\":3000,\"status\":\"optimal\"}");
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try list(a, io, tmp.dir, &out.writer, false, .{});
    try list(a, io, tmp.dir, &out.writer, false, .{ .profile = "quick" });
    try list(a, io, tmp.dir, &out.writer, false, .{ .status = "unbounded" });
    try show(a, io, tmp.dir, &out.writer, "1000", false);
    try show(a, io, tmp.dir, &out.writer, "latest", false);
    try std.testing.expectError(error.UnknownRun, show(a, io, tmp.dir, &out.writer, "9-9", false));
    try out.writer.print("deleted failed: {d}\n", .{try clean(a, io, tmp.dir, .{ .failed = true })});
    try out.writer.print("deleted beyond 1: {d}\n", .{try clean(a, io, tmp.dir, .{ .keep = 1 })});
    try list(a, io, tmp.dir, &out.writer, false, .{});
    try out.writer.print("deleted all: {d}\n", .{try clean(a, io, tmp.dir, .{})});
    try list(a, io, tmp.dir, &out.writer, false, .{});
    try snaptest.snap(@src(),
        \\run   started (UTC)        profile  status              objective          time   model
        \\1000  1970-01-01 00:00:01  -        optimal             plan::cost = 12.5  40 ms  /elsewhere/model.mica
        \\2000  1970-01-01 00:00:02  quick    failed (grounding)  -                  -
        \\2001  1970-01-01 00:00:02  quick    infeasible          -                  -
        \\3000  1970-01-01 00:00:03  -        optimal             -                  -
        \\run   started (UTC)        profile  status              objective  time  model
        \\2000  1970-01-01 00:00:02  quick    failed (grounding)  -          -
        \\2001  1970-01-01 00:00:02  quick    infeasible          -          -
        \\No matching runs.
        \\run        1000
        \\status     optimal
        \\started    1970-01-01 00:00:01 UTC (40 ms)
        \\objective  plan::cost = 12.5
        \\solver     HiGHS 1.15.1
        \\options    time_limit = 60
        \\models     /elsewhere/model.mica
        \\databases  inputs  /data/in.duckdb
        \\csv        demand  /data/demand.csv
        \\directory  .mica/runs/1000
        \\files      highs.log metadata.json
        \\run        3000
        \\status     optimal
        \\started    1970-01-01 00:00:03 UTC
        \\objective  feasibility
        \\directory  .mica/runs/3000
        \\files      highs.log metadata.json
        \\deleted failed: 1
        \\deleted beyond 1: 2
        \\run   started (UTC)        profile  status   objective  time  model
        \\3000  1970-01-01 00:00:03  -        optimal  -          -
        \\deleted all: 1
        \\No saved runs.
        \\
    ).diff(out.written());
}

test "a running run whose process ended lists as stopped" {
    const io = std.testing.io;
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const running = "{\"status\":\"running\",\"stage\":\"solve\"}";
    // 1000 holds its lock, 2000 left its lock free, 3000 has none.
    for ([_][]const u8{ "1000", "2000", "3000" }) |name| try writeRun(io, tmp.dir, name, running);
    const held = try tmp.dir.createFile(io, runs_directory ++ "/1000/" ++ lock_file, .{ .lock = .exclusive });
    defer held.close(io);
    const free = try tmp.dir.createFile(io, runs_directory ++ "/2000/" ++ lock_file, .{});
    free.close(io);
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try list(a, io, tmp.dir, &out.writer, false, .{});
    try out.writer.print("deleted failed: {d}\n", .{try clean(a, io, tmp.dir, .{ .failed = true })});
    try snaptest.snap(@src(),
        \\run   started (UTC)        profile  status           objective  time  model
        \\1000  1970-01-01 00:00:00  -        running          -          -
        \\2000  1970-01-01 00:00:00  -        stopped (solve)  -          -
        \\3000  1970-01-01 00:00:00  -        stopped (solve)  -          -
        \\deleted failed: 2
        \\
    ).diff(out.written());
}

test "a run is made in its project directory, and found by ID and as the latest" {
    const io = std.testing.io;
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/model.mica", .data = "define p(x: i64) { x = 1 }\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "demand.csv", .data = "k\n1\n" });
    var run = try create(std.testing.allocator, a, io, tmp.dir, &.{"src/model.mica"}, "define p(x: i64) { x = 1 }\n", .{
        .csv = &.{.{ .name = "demand", .path = "demand.csv" }},
        .project = "demo",
    });
    defer run.deinit();
    const filename = try tmp.dir.realPathFileAlloc(io, DatabaseFile.path, a);
    try std.testing.expectError(error.NoSavedRuns, DatabaseFile.open(a, io, filename));
    run.metadata.solver_status = 7;
    try run.finish("optimal");
    try tmp.dir.deleteTree(io, runs_directory);
    var db = try DatabaseFile.open(a, io, filename);
    defer db.deinit();
    try std.testing.expectEqualStrings(run.source, db.model);
    const runs = try collect(a, io, tmp.dir);
    try std.testing.expectEqual(1, runs.len);
    try std.testing.expectEqualStrings("optimal", runs[0].summary.status);
}
