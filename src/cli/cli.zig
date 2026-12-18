//! The `mica` command line: parses the arguments (`commands.zig`) and runs
//! the command in an `Env`. `main.zig` is a thin wrapper that makes the
//! `Env` for the process and exits with the status `run` returns.
const std = @import("std");
const build_info = @import("config");
const assert = std.debug.assert;
pub const Env = @import("Env.zig");
pub const Output = @import("Output.zig");
pub const commands = @import("commands.zig");
const build = @import("build.zig");
const Flags = @import("../Flags.zig");
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const Artifact = @import("../Artifact.zig");
const ProjectConfig = @import("../ProjectConfig.zig");
const file_modules = @import("../language/file_modules.zig");
const format = @import("../language/format.zig");
const progress = @import("../diagnostics/progress.zig");
const query = @import("../query.zig");
pub const explain = @import("explain.zig");
const Repl = @import("Repl.zig");
const QueryScope = @import("QueryScope.zig");
const snaptest = @import("../testing/snaptest.zig");

/// The documentation shipped in the binary, for `mica skill` and
/// `mica docs`.
pub const docs = struct {
    pub const skill = @embedFile("mica_skill");
    pub const explain_skill = @embedFile("explain_skill");
    pub const full = @embedFile("mica_docs");
    pub const cheatsheet = @embedFile("mica_cheatsheet");
};

/// Runs the command `args` (without the program name) names. Returns the
/// exit status: 0 on success, 1 when the command failed, 2 for invalid
/// arguments or settings.
pub fn run(env: *const Env, args: []const []const u8) !u8 {
    const previous = progress.notices;
    progress.notices = .{ .io = env.io, .err = env.err };
    defer progress.notices = previous;
    const a = env.arena;
    const out = env.out;
    const err = env.err;
    var flags: Flags = .{ .arena = a, .args = args, .diagnostics = err };
    const command = flags.parse(commands.Command) catch |e| switch (e) {
        error.Help => {
            try out.writeAll(flags.help);
            return 0;
        },
        error.InvalidArguments => {
            // A bare `mica` gets the command list; anything else a pointer
            // to the help of the command it names.
            if (args.len == 0) try err.writeAll(flags.help) else {
                const named = try std.mem.join(a, " ", args[0..flags.command_len]);
                try err.print("Run 'mica {s}{s}--help' for usage.\n", .{ named, if (named.len == 0) "" else " " });
            }
            return 2;
        },
        else => return e,
    };
    switch (command) {
        .version => {
            try out.print("mica {s} ({s})\n", .{ build_info.version, build_info.commit });
            return 0;
        },
        .init => {
            const folder = std.fs.path.basename(env.cwd_path);
            const name = if (folder.len == 0) "model" else folder;
            ProjectConfig.initialize(a, env.io, env.cwd, name, out) catch |e| {
                try err.print("Could not initialize project: {s}\n", .{@errorName(e)});
                return 1;
            };
            try out.writeAll("\nNext: mica run\n");
            return 0;
        },
        .skill => |options| {
            const content: []const u8 = switch (options.name) {
                .mica => docs.skill,
                .explain => docs.explain_skill,
            };
            if (!options.install) {
                if (options.local or options.agent != null) {
                    try err.writeAll("--local and --agent require --install.\n");
                    return 2;
                }
                try out.writeAll(content);
                return 0;
            }
            const root = if (options.local) env.cwd_path else env.home orelse {
                try err.writeAll("HOME is not set; use --local to install here.\n");
                return 2;
            };
            const agent = options.agent orelse .claude;
            const folder: []const u8 = switch (agent) {
                .claude => ".claude",
                .codex => ".agents",
                .opencode => if (options.local) ".opencode" else ".config/opencode",
            };
            const name = @tagName(options.name);
            const path = try std.fs.path.join(a, &.{ root, folder, "skills", name, "SKILL.md" });
            try installFile(env, path, content);
            if (agent == .opencode) {
                const command_path = try std.fs.path.join(a, &.{ root, folder, "commands", try std.fmt.allocPrint(a, "{s}.md", .{name}) });
                try installFile(env, command_path, try std.fmt.allocPrint(a, "Load the {s} skill and follow it for this Mica request:\n\n$ARGUMENTS\n", .{name}));
            }
            try out.print("Invoke with {s}{s} in {t}.\n", .{ if (agent == .codex) "$" else "/", name, agent });
            return 0;
        },
        .docs => |options| {
            try out.writeAll(if (options.full) docs.full else docs.cheatsheet);
            return 0;
        },
        .clean => |options| {
            var project = try Project.open(env);
            defer project.close(env.io);
            const deleted = try Artifact.clean(a, env.io, project.dir, .{ .artifacts = options.artifacts, .failed = options.failed, .keep = options.keep });
            try out.print("Deleted {s}{d} run{s}.\n", .{ if (options.artifacts) "artifacts for " else "", deleted, if (deleted == 1) "" else "s" });
            if (!options.artifacts and deleted != 0) {
                const compacted = DatabaseFile.compact(env.gpa, env.io, project.dir) catch |e| {
                    if (e == error.FileNotFound) return 0;
                    try err.print("Could not compact database: {s}\n", .{@errorName(e)});
                    return 1;
                };
                if (!compacted) try err.writeAll("Compaction deferred: another writer is active.\n");
            }
            return 0;
        },
        .config => |options| {
            var project = try Project.open(env);
            defer project.close(env.io);
            const config = (try project.loadConfig(env, options.profile)) orelse return 2;
            try out.print("{s: <16}{s}\n", .{ "config", project.location.config orelse "none (defaults; mica init creates mica.zon)" });
            if (options.profile) |profile| try out.print("{s: <16}{s}\n", .{ "profile", profile });
            try config.render(env.io, project.dir, out);
            return 0;
        },
        .runs => |options| {
            var project = try Project.open(env);
            defer project.close(env.io);
            if (options.storage or options.relations) {
                if (options.status != null or options.profile != null or
                    (options.storage and (options.relations or options.id != null)))
                {
                    try err.writeAll("Use runs --storage or runs --relations [id|latest] without list filters.\n");
                    return 2;
                }
                if (options.storage) {
                    try Artifact.storage(out, try DatabaseFile.usage(env.gpa, env.io, project.dir), options.jsonl);
                    return 0;
                }
                const id = options.id orelse "latest";
                var db = resolveRun(env, &project, id) catch |e| switch (e) {
                    error.UnknownRun, error.NoSavedRuns, error.InvalidRunId => {
                        try err.print("{s}: no published snapshot; mica runs lists runs.\n", .{id});
                        return 1;
                    },
                    else => return e,
                };
                defer db.deinit();
                try Artifact.relations(a, &db, out, options.jsonl);
                return 0;
            }
            if (options.id) |id| {
                if (options.status != null or options.profile != null) {
                    try err.writeAll("--status and --profile filter the list; they do not apply to one run.\n");
                    return 2;
                }
                Artifact.show(a, env.io, project.dir, out, id, options.jsonl) catch |e| switch (e) {
                    error.UnknownRun, error.NoSavedRuns => {
                        try err.print("{s}: no such run; mica runs lists them.\n", .{id});
                        return 1;
                    },
                    else => return e,
                };
                return 0;
            }
            try Artifact.list(a, env.io, project.dir, out, options.jsonl, .{ .status = options.status, .profile = options.profile });
            return 0;
        },
        inline .explain, .query => |options, tag| {
            if (options.invalid()) |message| {
                try err.print("{s}\nRun 'mica {t} --help' for usage.\n", .{ message, tag });
                return 2;
            }
            var project = try Project.open(env);
            defer project.close(env.io);
            var db = resolveRun(env, &project, options.run orelse "latest") catch |e| {
                if (e == error.NoSavedRuns) {
                    try err.writeAll("No saved results found in .mica/mica.db. Run a model first or pass a results database path.\n");
                } else try err.print("{s}: {t}\n", .{ options.run orelse "latest run", e });
                return 1;
            };
            defer db.deinit();
            var earlier = if (options.baseline) |id| resolveRun(env, &project, id) catch |e| {
                try err.print("{s}: {t}\n", .{ id, e });
                return 1;
            } else null;
            defer if (earlier) |*file| file.deinit();
            const baseline = if (earlier) |*file| file else null;
            if (tag == .query) return queryCommand(env, &project, options, &db, baseline);
            return explain.command(env, options, &db, baseline) catch |e| {
                if (e == error.OutOfMemory or e == error.WriteFailed) return e;
                try err.print("Cannot explain target: {t}\n", .{e});
                return 1;
            };
        },
        .check => |options| {
            var project = try Project.open(env);
            defer project.close(env.io);
            const config = (try project.loadConfig(env, options.profile)) orelse return 2;
            return build.run(env, project.dir, .check, .{ .config = config, .profile = options.profile, .dump = options.dump });
        },
        .run => |options| {
            const output_format: query.Format = if (options.jsonl) .jsonl else .table;
            if (options.file) |file| {
                if (options.profile != null) {
                    try err.writeAll("--profile needs a project. Omit the file to run the project.\n");
                    return 2;
                }
                return build.run(env, env.cwd, .run, .{
                    .config = .{ .model = file, .objective = options.objective },
                    .in_memory = true,
                    .format = output_format,
                });
            }
            var project = try Project.open(env);
            defer project.close(env.io);
            var config = (try project.loadConfig(env, options.profile)) orelse return 2;
            if (options.objective) |name| config.objective = name;
            return build.run(env, project.dir, .run, .{ .config = config, .profile = options.profile, .format = output_format });
        },
        .fmt => |options| {
            if (options.stdin or options.paths.len != 0) return format.run(env.gpa, env.io, env.cwd, options, out, err);
            // Without files, format the project's model and its file modules.
            var project = try Project.open(env);
            defer project.close(env.io);
            const config = (try project.loadConfig(env, null)) orelse return 2;
            const roots = try a.alloc([]const u8, 1 + config.include.len);
            roots[0] = config.model;
            @memcpy(roots[1..], config.include);
            var diagnostic: file_modules.Diagnostic = .{};
            const files = file_modules.loadMapped(a, env.io, project.dir, roots, config.modules, &diagnostic) catch |e| {
                if (e != error.LoadFailed) return e;
                try diagnostic.render(err, false);
                return 1;
            };
            var project_options = options;
            const paths = try a.alloc([]const u8, files.len);
            for (paths, files) |*path, file| path.* = file.path;
            project_options.paths = paths;
            return format.run(env.gpa, env.io, project.dir, project_options, out, err);
        },
    }
}

/// The project the command runs in: the nearest directory upward from
/// `Env.cwd` with a `mica.zon` (see `ProjectConfig.locate`), or `Env.cwd`
/// itself. Paths in the project's settings and runs are relative to `dir`.
const Project = struct {
    location: ProjectConfig.Location,
    /// The project directory; closed by `close`.
    dir: std.Io.Dir,

    fn open(env: *const Env) !Project {
        const location = try ProjectConfig.locate(env.arena, env.io, env.cwd_path);
        const dir = if (location.subdirectory.len == 0) env.cwd else try env.cwd.openDir(env.io, location.root, .{});
        return .{ .location = location, .dir = dir };
    }

    fn close(self: *Project, io: std.Io) void {
        // `Env.cwd` belongs to the caller.
        if (self.location.subdirectory.len != 0) self.dir.close(io);
        self.* = undefined;
    }

    /// The project settings with `profile` applied; null after reporting an
    /// invalid configuration (exit status 2).
    fn loadConfig(self: *const Project, env: *const Env, profile: ?[]const u8) !?ProjectConfig {
        const config = ProjectConfig.load(env.gpa, env.arena, env.io, self.dir, env.err) catch |e| {
            if (e == error.InvalidConfig) return null;
            return e;
        };
        const name = profile orelse return config;
        return config.select(env.arena, name, env.err) catch |e| {
            if (e == error.InvalidConfig) return null;
            return e;
        };
    }

    /// `path` relative to the project directory when it is inside it, as
    /// the project's files are shown.
    fn shown(self: *const Project, path: []const u8) []const u8 {
        const root = self.location.root;
        const inside = std.mem.startsWith(u8, path, root) and path.len > root.len and std.fs.path.isSep(path[root.len]);
        return if (inside) path[root.len + 1 ..] else path;
    }
};

fn installFile(env: *const Env, path: []const u8, contents: []const u8) !void {
    try env.cwd.createDirPath(env.io, std.fs.path.dirname(path).?);
    var file = try env.cwd.createFileAtomic(env.io, path, .{ .replace = true });
    defer file.deinit(env.io);
    try file.file.writeStreamingAll(env.io, contents);
    try file.replace(env.io);
    try env.out.print("Installed {s}\n", .{path});
}

fn queryCommand(env: *const Env, project: *const Project, options: commands.Command.Query, results: *DatabaseFile, baseline: ?*DatabaseFile) !u8 {
    const a = env.arena;
    const io = env.io;
    const err = env.err;
    const inline_text = options.expr orelse if (options.names.len == 1) options.names[0] else null;
    const mode: query.Mode = if (options.list)
        .{ .list = options.names }
    else if (options.describe)
        .{ .describe = options.names[0] }
    else if (options.file != null)
        .query
    else if (inline_text) |text| switch (QueryScope.classify(try a.dupeSentinel(u8, text, 0))) {
        .name => .{ .show = &.{text} },
        .projection => .projection,
        .value => .value,
        else => .query,
    } else if (options.names.len != 0)
        .{ .show = options.names }
    else
        .overview;
    const directory = try std.fmt.allocPrint(a, "{s}/.mica/runs/{d}", .{ project.location.root, results.id });
    const model_path = try std.fmt.allocPrint(a, "{s}:run {d}", .{ DatabaseFile.path, results.id });
    const query_path = options.file orelse if (options.expr != null) "--expr" else "query";
    const text: []const u8 = blk: {
        if (inline_text) |expr| break :blk expr;
        const file = options.file orelse break :blk "";
        break :blk env.cwd.readFileAlloc(io, file, a, .unlimited) catch |e| {
            try err.print("{s}: {s}\n", .{ query_path, @errorName(e) });
            return 1;
        };
    };
    // An invalid mica.zon must not stop evaluating saved runs; it only
    // leaves live progress off.
    var ignored: std.Io.Writer.Discarding = .init(&.{});
    const config = ProjectConfig.load(env.gpa, a, io, project.dir, &ignored.writer) catch |e| switch (e) {
        error.InvalidConfig => ProjectConfig{},
        else => return e,
    };
    const interactive = mode == .overview and Repl.enabled(env) and (std.Io.File.stdout().isTty(io) catch false);
    const live = env.startProgress(config.progress and !interactive);
    defer Env.stopProgress(live);
    var spans: progress.Spans = .init(env.gpa, io);
    defer spans.deinit();
    progress.spans = &spans;
    defer progress.spans = null;
    const spans_path = try std.fs.path.join(a, &.{ directory, "query_spans.jsonl" });
    if (!Artifact.isPath(options.run orelse "") and exists(io, directory)) spans.attach(.cwd(), spans_path) catch |e| try err.print("{s}: {s}; continuing without progress spans.\n", .{ project.shown(spans_path), @errorName(e) });
    const ok = try query.runSnapshot(env.gpa, io, results, baseline, .{
        .model = results.model,
        .model_path = project.shown(model_path),
        .query = text,
        .query_path = if (interactive) "query" else query_path,
        .interactive = if (interactive) .{ .context = env, .run = Repl.runQuery } else null,
        .format = if (options.jsonl) .jsonl else if (options.csv) .csv else .table,
        .color = env.color,
        .mode = mode,
    }, env.out, err);
    return if (ok) 0 else 1;
}

fn exists(io: std.Io, directory: []const u8) bool {
    std.Io.Dir.cwd().access(io, directory, .{}) catch return false;
    return true;
}

fn resolveRun(env: *const Env, project: *const Project, value: []const u8) !DatabaseFile {
    if (Artifact.isPath(value)) return DatabaseFile.open(env.gpa, env.io, try env.userPath(value));
    const id = if (std.mem.eql(u8, value, "latest")) null else std.fmt.parseInt(u64, value, 10) catch return error.InvalidRunId;
    const filename = try std.fs.path.join(env.arena, &.{ project.location.root, DatabaseFile.path });
    return DatabaseFile.openRun(env.gpa, env.io, filename, id) catch |e| switch (e) {
        error.FileNotFound => return error.NoSavedRuns,
        else => return e,
    };
}

/// Runs `mica <args>` in `dir`, as a test; writes standard output, then
/// standard error, then the exit status to `log`.
fn runForTest(dir: std.Io.Dir, args: []const []const u8, log: *std.Io.Writer) !void {
    const gpa = std.testing.allocator;
    var arena: std.heap.ArenaAllocator = .init(gpa);
    defer arena.deinit();
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    const env: Env = .{
        .gpa = gpa,
        .arena = arena.allocator(),
        .io = std.testing.io,
        .cwd = dir,
        .cwd_path = try dir.realPathFileAlloc(std.testing.io, ".", arena.allocator()),
        .out = &out.writer,
        .err = &err.writer,
        .live_progress = false,
    };
    const status = try run(&env, args);
    try log.writeAll("$ mica");
    for (args) |arg| try log.print(" {s}", .{arg});
    try log.print("\n{s}", .{out.written()});
    if (err.written().len != 0) try log.print("--- stderr\n{s}", .{err.written()});
    try log.print("--- status {d}\n", .{status});
}

test "invalid arguments point to the help of the command they name" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    try runForTest(tmp.dir, &.{"solve"}, &log.writer);
    try runForTest(tmp.dir, &.{ "run", "--bogus" }, &log.writer);
    try runForTest(tmp.dir, &.{ "run", "--profile", "quick", "model.mica" }, &log.writer);
    try runForTest(tmp.dir, &.{ "query", "--list", "--describe", "x" }, &log.writer);
    try runForTest(tmp.dir, &.{ "explain", "--resolve" }, &log.writer);
    try runForTest(tmp.dir, &.{ "explain", "--limit", "101" }, &log.writer);
    try runForTest(tmp.dir, &.{ "runs", "1-0", "--status", "optimal" }, &log.writer);
    try runForTest(tmp.dir, &.{ "fmt", "--stdin", "model.mica" }, &log.writer);
    try snaptest.snap(@src(),
        \\$ mica solve
        \\--- stderr
        \\Unknown command: solve
        \\Run 'mica --help' for usage.
        \\--- status 2
        \\$ mica run --bogus
        \\--- stderr
        \\Unknown option: --bogus
        \\Run 'mica run --help' for usage.
        \\--- status 2
        \\$ mica run --profile quick model.mica
        \\--- stderr
        \\--profile needs a project. Omit the file to run the project.
        \\--- status 2
        \\$ mica query --list --describe x
        \\--- stderr
        \\Choose one of --list, --describe, --expr or --file.
        \\Run 'mica query --help' for usage.
        \\--- status 2
        \\$ mica explain --resolve
        \\--- stderr
        \\--resolve requires a condition on the command line.
        \\Run 'mica explain --help' for usage.
        \\--- status 2
        \\$ mica explain --limit 101
        \\--- stderr
        \\--limit must be between 1 and 100.
        \\Run 'mica explain --help' for usage.
        \\--- status 2
        \\$ mica runs 1-0 --status optimal
        \\--- stderr
        \\--status and --profile filter the list; they do not apply to one run.
        \\--- status 2
        \\$ mica fmt --stdin model.mica
        \\--- stderr
        \\--stdin formats standard input; give no files with it.
        \\Run 'mica fmt --help' for usage.
        \\--- status 2
        \\
    ).diff(log.written());
}

test "a project is initialized, checked, run, listed, queried and cleaned" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const io = std.testing.io;
    try tmp.dir.createDirPath(io, "work");
    var work = try tmp.dir.openDir(io, "work", .{});
    defer work.close(io);
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    try runForTest(work, &.{"init"}, &log.writer);
    try runForTest(work, &.{"check"}, &log.writer);
    try runForTest(work, &.{"run"}, &log.writer);
    // From a subdirectory, the project is found upward.
    try work.createDirPath(io, "notes");
    var notes = try work.openDir(io, "notes", .{});
    defer notes.close(io);
    try runForTest(notes, &.{"run"}, &log.writer);
    try runForTest(notes, &.{ "query", "plan::make" }, &log.writer);
    try runForTest(notes, &.{ "query", "--run", "99" }, &log.writer);
    try runForTest(notes, &.{ "clean", "--keep", "1" }, &log.writer);
    try runForTest(notes, &.{"clean"}, &log.writer);
    try runForTest(notes, &.{ "query", "plan::make" }, &log.writer);
    try snaptest.snap(@src(),
        \\$ mica init
        \\Created src/model.mica
        \\Created mica.zon
        \\
        \\Next: mica run
        \\--- status 0
        \\$ mica check
        \\Model: src/model.mica
        \\Declarations: 1 decision, 1 requirement, 2 expectations, 1 objective, 1 definition, 1 output
        \\Objective: plan::profit (maximize)
        \\Ready: mica run
        \\--- status 0
        \\$ mica run
        \\plan::production:
        \\p      | units
        \\-------+------
        \\gizmo  | 0
        \\widget | 20
        \\(2 rows)
        \\--- stderr
        \\Project: work
        \\Run: <snap:ignore>
        \\Compilation time: <snap:ignore>
        \\Model: 2 variables (0 binary, 2 integer, 0 continuous), 1 constraint, 2 nonzeros
        \\Results: .mica/mica.db
        \\Status: optimal (HiGHS 7)
        \\Solution: optimal
        \\Objective: plan::profit (maximize)
        \\Objective value: 60
        \\Best bound: 60
        \\MIP gap: 0%
        \\Grounding time: <snap:ignore>
        \\Solve time: <snap:ignore>
        \\Post-solve query time: <snap:ignore>
        \\--- status 0
        \\$ mica run
        \\plan::production:
        \\p      | units
        \\-------+------
        \\gizmo  | 0
        \\widget | 20
        \\(2 rows)
        \\--- stderr
        \\Project: work
        \\Run: <snap:ignore>
        \\Compilation time: <snap:ignore>
        \\Model: 2 variables (0 binary, 2 integer, 0 continuous), 1 constraint, 2 nonzeros
        \\Results: .mica/mica.db
        \\Status: optimal (HiGHS 7)
        \\Solution: optimal
        \\Objective: plan::profit (maximize)
        \\Objective value: 60
        \\Best bound: 60
        \\MIP gap: 0%
        \\Grounding time: <snap:ignore>
        \\Solve time: <snap:ignore>
        \\Post-solve query time: <snap:ignore>
        \\--- status 0
        \\$ mica query plan::make
        \\model::plan::make:
        \\p      | units
        \\-------+------
        \\gizmo  | 0
        \\widget | 20
        \\(2 rows)
        \\--- status 0
        \\$ mica query --run 99
        \\--- stderr
        \\99: UnknownRun
        \\--- status 1
        \\$ mica clean --keep 1
        \\Deleted 1 run.
        \\--- status 0
        \\$ mica clean
        \\Deleted 1 run.
        \\--- status 0
        \\$ mica query plan::make
        \\--- stderr
        \\No saved results found in .mica/mica.db. Run a model first or pass a results database path.
        \\--- status 1
        \\
    ).diff(log.written());
}

test "recursive scenario changes agree with fresh solves and reuse older versions" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var project = std.testing.tmpDir(.{});
    defer project.cleanup();
    var log = std.Io.Writer.Allocating.init(gpa);
    defer log.deinit();
    const model =
        \\define edge(a: i64, b: i64) { @"csv://edges"(a, b) }
        \\define reach(a: i64, b: i64) { (a, b) in edge or exists m { (a, m) in reach and (m, b) in edge } }
        \\define eligible(i: i64) { (1, i) in reach }
        \\choose take(i in eligible) -> binary;
        \\maximize total { std::sum { take[i] for i in take } }
        \\
    ;
    const inputs = [_][]const u8{ "a,b\n1,2\n2,3\n", "a,b\n1,2\n3,4\n", "a,b\n1,2\n2,3\n3,4\n" };
    var random = std.Random.DefaultPrng.init(42);
    for (0..6) |i| {
        const data = inputs[
            switch (i) {
                0, 2 => @as(usize, 0),
                1 => 1,
                else => random.random().uintLessThan(usize, inputs.len),
            }
        ];
        const source = if (i >= 3 and random.random().boolean()) model ++ "define edge(a: i64, b: i64) { (2, 5) }\n" else model;
        var fresh = std.testing.tmpDir(.{});
        defer fresh.cleanup();
        var expected = std.Io.Writer.Allocating.init(gpa);
        defer expected.deinit();
        for ([_]std.Io.Dir{ fresh.dir, project.dir }, [_]*std.Io.Writer.Allocating{ &expected, &log }) |dir, output| {
            try dir.writeFile(io, .{ .sub_path = "mica.zon", .data =
                \\.{ .model = "model.mica", .external = .{ .csv = .{ .{ .name = "edges", .path = "edges.csv" } } } }
            });
            try dir.writeFile(io, .{ .sub_path = "model.mica", .data = source });
            try dir.writeFile(io, .{ .sub_path = "edges.csv", .data = data });
            output.clearRetainingCapacity();
            try runForTest(dir, &.{"run"}, &output.writer);
            if (!std.mem.endsWith(u8, output.written(), "--- status 0\n")) return std.testing.expectEqualStrings("", output.written());
            output.clearRetainingCapacity();
            try runForTest(dir, &.{ "query", "--csv", "take" }, &output.writer);
            try std.testing.expect(std.mem.endsWith(u8, output.written(), "--- status 0\n"));
        }
        try std.testing.expectEqualStrings(expected.written(), log.written());
    }
    log.clearRetainingCapacity();
    try runForTest(project.dir, &.{ "runs", "--relations", "--jsonl", "3" }, &log.writer);
    try std.testing.expect(std.mem.indexOf(u8, log.written(), "\"relation\":\"derived/reach\",\"version\":1,\"rows\":3") != null);
    try runForTest(project.dir, &.{ "runs", "--storage", "--jsonl" }, &log.writer);
    try std.testing.expect(std.mem.indexOf(u8, log.written(), "\"snapshots\":6") != null);
}

test "explain navigates a snapshot, including isolated alternatives" {
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data =
        \\.{ .model = "model.mica", .external = .{ .csv = .{ .{ .name = "items", .path = "items.csv" } } } }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data =
        \\define item(i: i64) { @"csv://items"(i) }
        \\define eligible(i: i64) { i in item and i > 1 }
        \\choose take(i in eligible) -> binary;
        \\define score -> f64 { std::sum { take[i] * (i as f64) for i in eligible } }
        \\define through(j in item) -> f64 { std::sum { take[i] for i in eligible where i <= j } }
        \\define micaAlternative -> i64 { 2 }
        \\require cap { std::sum { take[i] for i in eligible } <= 1 }
        \\maximize total { score + 5 }
    });
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    for ([_][]const u8{ "i\n1\n2\n", "i\n1\n2\n3\n" }) |data| {
        try tmp.dir.writeFile(io, .{ .sub_path = "items.csv", .data = data });
        log.clearRetainingCapacity();
        try runForTest(tmp.dir, &.{"run"}, &log.writer);
        if (!std.mem.endsWith(u8, log.written(), "--- status 0\n")) return std.testing.expectEqualStrings("", log.written());
    }
    try tmp.dir.deleteFile(io, "items.csv");
    try tmp.dir.deleteFile(io, "model.mica");
    const cases = [_]struct { []const []const u8, []const u8 }{
        .{ &.{"take[3]"}, "binding cap" },
        .{ &.{"take[1]"}, "i in eligible  false" },
        .{ &.{"1.0 / take[2]"}, "undefined 1.0 / take[2]" },
        .{ &.{"1 in eligible"}, "i > 1  false" },
        .{ &.{ "cap", "--limit", "1" }, "term take[3] = 1" },
        .{ &.{"score"}, "grounded score = 3" },
        .{ &.{ "score", "--view", "source" }, "binding contribution = 3" },
        .{ &.{ "through[2]", "--view", "source" }, "rows aggregate bindings (1)" },
        .{ &.{ "total", "--view", "grouped" }, "contribution take = 3 (2)" },
        .{ &.{ "total", "--baseline", "1", "--jsonl" }, "\"delta\":1" },
        .{ &.{ "take[2] = 1", "--resolve" }, "objective change vs saved assignment = -1" },
        .{ &.{ "take[2] + take[3] >= 2", "--resolve" }, "alternative infeasible  regrounded" },
        .{ &.{ "take[99] = 1", "--resolve", "--jsonl" }, "\"label\":\"micaAlternative0_\"" },
        .{ &.{"total"}, "maximize total = 8" },
    };
    for (cases) |case| {
        log.clearRetainingCapacity();
        var args: [6][]const u8 = undefined;
        args[0] = "explain";
        @memcpy(args[1..][0..case[0].len], case[0]);
        try runForTest(tmp.dir, args[0 .. case[0].len + 1], &log.writer);
        if (!std.mem.endsWith(u8, log.written(), "--- status 0\n") or std.mem.indexOf(u8, log.written(), case[1]) == null)
            return std.testing.expectEqualStrings(case[1], log.written());
    }
}

test "inline queries preview large tables and export complete results" {
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data = ".{ .model = \"model.mica\" }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data = "choose x -> binary; maximize best { x }" });
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    try runForTest(tmp.dir, &.{"run"}, &log.writer);
    log.clearRetainingCapacity();
    const projection = "for i in 1..26 { i }";
    try runForTest(tmp.dir, &.{ "query", projection }, &log.writer);
    try runForTest(tmp.dir, &.{ "query", "--expr", "model::x > 0.0" }, &log.writer);
    try runForTest(tmp.dir, &.{ "query", "--expr", "for i in 1..4 { v: missing }" }, &log.writer);
    try runForTest(tmp.dir, &.{ "query", "for i in 1..2 { a:i,b:i,c:i,d:i,e:i,f:i,g:i,h:i,j:i,k:i,l:i }" }, &log.writer);
    try snaptest.snap(@src(),
        \\$ mica query for i in 1..26 { i }
        \\i
        \\---
        \\1
        \\2
        \\3
        \\4
        \\5
        \\...
        \\21
        \\22
        \\23
        \\24
        \\25
        \\(25 rows)
        \\--- status 0
        \\$ mica query --expr model::x > 0.0
        \\value
        \\-----
        \\true
        \\(1 row)
        \\--- status 0
        \\$ mica query --expr for i in 1..4 { v: missing }
        \\--- stderr
        \\--expr:1:20: error: variable 'missing' is not declared; use a head parameter or quantifier
        \\  |
        \\1 | for i in 1..4 { v: missing }
        \\  |                    ^~~~~~~
        \\--- status 1
        \\$ mica query for i in 1..2 { a:i,b:i,c:i,d:i,e:i,f:i,g:i,h:i,j:i,k:i,l:i }
        \\a | b | c | d | ... | h | j | k | l
        \\--+---+---+---+-----+---+---+---+--
        \\1 | 1 | 1 | 1 | ... | 1 | 1 | 1 | 1
        \\(1 row × 11 columns)
        \\--- status 0
        \\
    ).diff(log.written());
    for ([_][]const u8{ "--csv", "--jsonl" }) |flag| {
        log.clearRetainingCapacity();
        try runForTest(tmp.dir, &.{ "query", flag, "--expr", projection }, &log.writer);
        var lines = std.mem.tokenizeScalar(u8, log.written(), '\n');
        _ = lines.next();
        const csv = std.mem.eql(u8, flag, "--csv");
        if (csv) try std.testing.expectEqualStrings("i", lines.next().?);
        for (1..26) |i| {
            var buf: [64]u8 = undefined;
            const expected = if (csv) try std.fmt.bufPrint(&buf, "{d}", .{i}) else try std.fmt.bufPrint(&buf, "{{\"relation\":\"result\",\"i\":{d}}}", .{i});
            try std.testing.expectEqualStrings(expected, lines.next() orelse return error.MissingRow);
        }
        try std.testing.expectEqualStrings("--- status 0", lines.next().?);
    }
}

test "saved-run diagnostics distinguish module names, requirements and invalid keys" {
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data = ".{ .model = \"model.mica\" }" });
    try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data =
        \\module source { define price -> i64 { 1 } }
        \\module plan {
        \\    define price -> i64 { 2 }
        \\    define product { "city"; "road" }
        \\    choose make(p in product) -> binary;
        \\    require hours { make["city"] + make["road"] <= 1 }
        \\}
    });
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    try runForTest(tmp.dir, &.{"run"}, &log.writer);
    try tmp.dir.deleteFile(io, "model.mica");
    log.clearRetainingCapacity();
    try runForTest(tmp.dir, &.{ "explain", "hours" }, &log.writer);
    try runForTest(tmp.dir, &.{ "query", "plan::hours" }, &log.writer);
    try runForTest(tmp.dir, &.{ "query", "--describe", "price" }, &log.writer);
    try runForTest(tmp.dir, &.{ "query", "--expr", "output r { x: make[\"city\"] }" }, &log.writer);
    try runForTest(tmp.dir, &.{ "explain", "plan::make[1]" }, &log.writer);
    try runForTest(tmp.dir, &.{ "explain", "plan::make[" }, &log.writer);
    try runForTest(tmp.dir, &.{ "explain", "1 + hours >= 2", "--resolve" }, &log.writer);
    try snaptest.snap(@src(),
        \\$ mica explain hours
        \\--- stderr
        \\explain:1:1: error: 'hours' is not in scope here
        \\  |
        \\1 | hours
        \\  | ^~~~~
        \\help: requirement `plan::hours`: use `mica explain plan::hours` or `mica query solution::plan::hours::status`
        \\--- status 1
        \\$ mica query plan::hours
        \\--- stderr
        \\`plan::hours` is not a queryable table.
        \\help: requirement `plan::hours`: use `mica explain plan::hours` or `mica query solution::plan::hours::status`
        \\--- status 1
        \\$ mica query --describe price
        \\--- stderr
        \\`price` is not a queryable table.
        \\help: relation `source::price`: use `mica query source::price`
        \\  relation `plan::price`: use `mica query plan::price`
        \\--- status 1
        \\$ mica query --expr output r { x: make["city"] }
        \\--- stderr
        \\--expr:1:15: error: 'make' is not in scope here
        \\  |
        \\1 | output r { x: make["city"] }
        \\  |               ^~~~
        \\help: decision `plan::make`: use `model::plan::make` in the query
        \\--- status 1
        \\$ mica explain plan::make[1]
        \\--- stderr
        \\explain:1:12: error: key 1 of 'plan::make' expects string, got 1
        \\  |
        \\1 | plan::make[1]
        \\  |            ^
        \\--- status 1
        \\$ mica explain plan::make[
        \\--- stderr
        \\explain:1:12: error: expected identifier or literal, found end of file
        \\  |
        \\1 | plan::make[
        \\  |            ^
        \\--- status 1
        \\$ mica explain 1 + hours >= 2 --resolve
        \\--- stderr
        \\explain:1:5: error: 'hours' is not in scope here
        \\  |
        \\1 | 1 + hours >= 2
        \\  |     ^~~~~
        \\help: requirement `plan::hours`: use `mica explain plan::hours` or `mica query solution::plan::hours::status`
        \\--- status 1
        \\
    ).diff(log.written());
}

test "explain distinguishes missing assignments from false predicates and keeps all defining rules" {
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data =
        \\.{ .model = "model.mica" }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data =
        \\define micaProbe0 -> i64 { 1 }
        \\define micaAlternative -> i64 { 2 }
        \\define item(i: i64) { 1; 2; 3 }
        \\define eligible(i: i64) { i in item and i = 1 }
        \\define eligible(i: i64) { i in item and i = 2 }
        \\entity Product(id: string) { cost: f64, hours: f64 }
        \\define Product { ("A", 3, 4) }
        \\choose take(i in eligible) -> binary;
        \\require impossible { take[1] >= 2 }
        \\maximize total { std::sum { take[i] for i in eligible } }
    });
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    try runForTest(tmp.dir, &.{"run"}, &log.writer);
    const cases = [_]struct { []const u8, []const u8, u8 }{
        .{ "infeasibility", "conflict impossible", 0 },
        .{ "take[1] > 0", "unavailable take[1] > 0  no saved assignment", 0 },
        .{ "std::sum { take[i] for i in eligible }", "no saved assignment", 0 },
        .{ "2 in eligible", "rule i in item and i = 2  true", 0 },
        .{ "3 in eligible", "rule i in item and i = 2  false", 0 },
        .{ "Product[\"A\"]", "value hours = 4", 0 },
        .{ "take[1,2]", "'take' expects 1 key, got 2", 1 },
        .{ "1 + 2 // note", "= 3", 0 },
    };
    for (cases) |case| {
        log.clearRetainingCapacity();
        try runForTest(tmp.dir, &.{ "explain", case[0] }, &log.writer);
        if (std.mem.indexOf(u8, log.written(), case[1]) == null or !std.mem.endsWith(u8, log.written(), if (case[2] == 0) "--- status 0\n" else "--- status 1\n"))
            return std.testing.expectEqualStrings(case[1], log.written());
    }
    // Exercise the full path through the injected output and evaluator.
    for ([_]struct { []const u8, usize, []const u8, []const u8, []const u8 }{
        .{ "not ", 3000, "true", "", "true  true\n" },
        .{ "not ", 3001, "true", "", "true  false\n" },
        .{ "(", 8000, "7", ")", " = 7\n" },
        .{ "1+", 5000, "1", "", " = 5001\n" },
        .{ "1+(", 3500, "1", ")", " = 3501\n" },
    }) |case| {
        const prefix, const count, const leaf, const suffix, const expected = case;
        var question: std.Io.Writer.Allocating = .init(std.testing.allocator);
        defer question.deinit();
        try question.writer.splatBytesAll(prefix, count);
        try question.writer.writeAll(leaf);
        if (suffix.len != 0) try question.writer.splatBytesAll(suffix, count);
        log.clearRetainingCapacity();
        try runForTest(tmp.dir, &.{ "explain", question.written(), "--depth", "0" }, &log.writer);
        try std.testing.expect(std.mem.indexOf(u8, log.written(), expected) != null);
    }
}

test "matrix families follow dependencies and rebase rows across edits" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data = ".{ .model = \"model.mica\" }" });
    const source =
        \\choose x -> (v: continuous) { v >= 0.0 and v <= 10.0 }
        \\choose y -> (v: continuous) { v >= 0.0 and v <= 10.0 }
        \\require cap { x <= 3.0 }
        \\require other { y <= 4.0 }
        \\maximize total { x + y }
    ;
    var log = std.Io.Writer.Allocating.init(gpa);
    defer log.deinit();
    const changed = try std.mem.replaceOwned(u8, gpa, source, "x <= 3.0", "x <= 2.0 and x >= 1.0");
    defer gpa.free(changed);
    const shifted = try std.mem.concat(gpa, u8, &.{ "choose z -> binary;\n", changed, "\nrequire fixed { z = 0.0 }" });
    defer gpa.free(shifted);
    for ([_][]const u8{ source, "// comment\n" ++ source, changed, shifted }, 1..) |text, run_id| {
        try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data = text });
        log.clearRetainingCapacity();
        try runForTest(tmp.dir, &.{"run"}, &log.writer);
        if (!std.mem.endsWith(u8, log.written(), "--- status 0\n")) return std.testing.expectEqualStrings("", log.written());
        const path = try tmp.dir.realPathFileAlloc(io, DatabaseFile.path, gpa);
        defer gpa.free(path);
        var db = try DatabaseFile.open(gpa, io, path);
        defer db.deinit();
        try std.testing.expectEqual(if (run_id <= 2) @as(u64, 1) else run_id, db.find("matrix/rows/cap").?.version);
        for ([_][]const u8{ "matrix/rows/other", "matrix/terms/other", "matrix/terms/total" }) |name|
            try std.testing.expectEqual(if (run_id < 4) @as(u64, 1) else run_id, db.find(name).?.version);
        try std.testing.expectEqual(run_id, db.find("solution").?.version);
        var objective = try db.load(gpa, db.find("objective_value").?);
        defer objective.deinit(gpa);
        try std.testing.expectEqual(@as(f64, if (run_id <= 2) 7 else 6), objective.value(0, 0).f64);
    }
}

test "a shared symbolic input stays live on a partial hit and a revert cuts the whole graph" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data = ".{ .model = \"model.mica\" }" });
    const source =
        \\define items { 1; 2; 3 }
        \\choose x(i in items) -> binary;
        \\define used -> f64 { std::sum { x[i] for i in x } }
        \\require cap { used <= 2.0 }
        \\maximize total { used }
    ;
    const edited = try std.mem.replaceOwned(u8, gpa, source, "2.0", "1.0");
    defer gpa.free(edited);
    var log = std.Io.Writer.Allocating.init(gpa);
    defer log.deinit();
    var partial: usize = 0;
    for ([_][]const u8{ source, edited, source }, 1..) |text, id| {
        try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data = text });
        log.clearRetainingCapacity();
        try runForTest(tmp.dir, &.{"run"}, &log.writer);
        if (!std.mem.endsWith(u8, log.written(), "--- status 0\n")) return std.testing.expectEqualStrings("", log.written());
        const path = try tmp.dir.realPathFileAlloc(io, DatabaseFile.path, gpa);
        defer gpa.free(path);
        var db = try DatabaseFile.open(gpa, io, path);
        defer db.deinit();
        const meta = try std.json.parseFromSlice(struct { snapshot: struct { skipped_stages: usize } }, gpa, db.metadata, .{ .ignore_unknown_fields = true });
        defer meta.deinit();
        const skipped = meta.value.snapshot.skipped_stages;
        if (id == 2) {
            try std.testing.expect(skipped > 0);
            partial = skipped;
        }
        if (id == 3) try std.testing.expect(skipped > partial);
        try std.testing.expectEqual(1, db.find("matrix/terms/total").?.version);
        try std.testing.expectEqual(@as(u64, if (id == 2) 2 else 1), db.find("row_upper").?.version);
        try std.testing.expectEqual(id, db.find("solution").?.version);
        var objective = try db.load(gpa, db.find("objective_value").?);
        defer objective.deinit(gpa);
        try std.testing.expectEqual(@as(f64, if (id == 2) 1 else 2), objective.value(0, 0).f64);
    }
}

test "matrix cache invalidates a data-dependent family before lowering disjunctions" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data =
        \\.{ .model = "model.mica", .external = .{ .csv = .{ .{ .name = "limits", .path = "limits.csv" } } } }
    });
    try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data =
        \\define limit(i: i64) -> (v: f64) { @"csv://limits"(i, v) }
        \\choose x -> (v: continuous) { v >= 0.0 and v <= 10.0 }
        \\require cap { x <= limit[1] }
        \\require split { x <= 2.0 or x >= 8.0 }
        \\maximize total { 2.0 * x + 1.0 }
    });
    var log = std.Io.Writer.Allocating.init(gpa);
    defer log.deinit();
    for ([_][]const u8{ "i,v\n1,9.0\n", "i,v\n1,6.0\n" }, 1..) |data, id| {
        try tmp.dir.writeFile(io, .{ .sub_path = "limits.csv", .data = data });
        log.clearRetainingCapacity();
        try runForTest(tmp.dir, &.{"run"}, &log.writer);
        if (!std.mem.endsWith(u8, log.written(), "--- status 0\n")) return std.testing.expectEqualStrings("", log.written());
        const path = try tmp.dir.realPathFileAlloc(io, DatabaseFile.path, gpa);
        defer gpa.free(path);
        var db = try DatabaseFile.open(gpa, io, path);
        defer db.deinit();
        try std.testing.expectEqual(id, db.find("matrix/rows/cap").?.version);
        try std.testing.expectEqual(1, db.find("matrix/terms/total").?.version);
        var objective = try db.load(gpa, db.find("objective_value").?);
        defer objective.deinit(gpa);
        try std.testing.expectEqual(@as(f64, if (id == 1) 19 else 5), objective.value(0, 0).f64);
    }
}

test "warm starts follow ordered keys, profiles and fresh objectives" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data =
        \\.{ .model = "model.mica", .profiles = .{.{ .name = "cold", .warm_start = false }} }
    });
    const source =
        \\define item { 1; 2 }
        \\choose take(i in item) -> binary;
        \\maximize total { std::sum { take[i] for i in take } }
    ;
    const minimize = try std.mem.replaceOwned(u8, gpa, source, "maximize", "minimize");
    defer gpa.free(minimize);
    const rekeyed = try std.mem.replaceOwned(u8, gpa, source, "1; 2", "2; 3");
    defer gpa.free(rekeyed);
    for ([_][]const u8{ source, minimize, rekeyed, rekeyed, source }, [_]?u64{ null, 1, null, null, 2 }, 1..) |text, from, id| {
        try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data = text });
        var log = std.Io.Writer.Allocating.init(gpa);
        defer log.deinit();
        try runForTest(tmp.dir, if (id == 4) &.{ "run", "--profile", "cold" } else &.{"run"}, &log.writer);
        if (!std.mem.endsWith(u8, log.written(), "--- status 0\n")) return std.testing.expectEqualStrings("", log.written());
        const path = try tmp.dir.realPathFileAlloc(io, DatabaseFile.path, gpa);
        defer gpa.free(path);
        var db = try DatabaseFile.open(gpa, io, path);
        defer db.deinit();
        const meta = try std.json.parseFromSlice(struct { warm_start_from: ?u64 = null }, gpa, db.metadata, .{ .ignore_unknown_fields = true });
        defer meta.deinit();
        try std.testing.expectEqual(from, meta.value.warm_start_from);
        try std.testing.expectEqual(id, db.find("solution").?.version);
        var objective = try db.load(gpa, db.find("objective_value").?);
        defer objective.deinit(gpa);
        try std.testing.expectEqual(@as(f64, if (id == 2) 0 else 2), objective.value(0, 0).f64);
    }
}

test "repeat runs share solver input, but solve again and invalidate on data or model changes" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data =
        \\.{ .model = "model.mica", .external = .{ .csv = .{ .{ .name = "items", .path = "items.csv" } } } }
    });
    const model =
        \\define item(i: i64) { @"csv://items"(i) }
        \\choose take(i in item) -> binary;
        \\maximize total { std::sum { take[i] for i in take } }
        \\use solution;
        \\output result { value: solution::objective }
    ;
    var log = std.Io.Writer.Allocating.init(gpa);
    defer log.deinit();
    for ([_]u64{ 1, 1, 3, 4 }, 1..) |version, run_id| {
        try tmp.dir.writeFile(io, .{ .sub_path = "items.csv", .data = if (run_id < 3) "i\n1\n" else "i\n1\n2\n" });
        try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data = if (run_id < 4) model else model ++ "\nrequire cap { take[1] = 0.0 }" });
        log.clearRetainingCapacity();
        try runForTest(tmp.dir, &.{"run"}, &log.writer);
        if (!std.mem.endsWith(u8, log.written(), "--- status 0\n")) return std.testing.expectEqualStrings("", log.written());
        const filename = try tmp.dir.realPathFileAlloc(io, DatabaseFile.path, gpa);
        defer gpa.free(filename);
        var db = try DatabaseFile.open(gpa, io, filename);
        defer db.deinit();
        try std.testing.expectEqual(version, db.find("variable").?.version);
        try std.testing.expectEqual(version, db.find("objective_coefficient").?.version);
        try std.testing.expectEqual(run_id, db.find("solution").?.version);
        var objective = try db.load(gpa, db.find("objective_value").?);
        defer objective.deinit(gpa);
        try std.testing.expectEqual(@as(f64, if (run_id == 3) 2 else 1), objective.value(0, 0).f64);
    }
}

test "project snapshots reuse data, invalidate dependent definitions, and survive artifact cleanup" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data =
        \\.{ .model = "model.mica", .external = .{ .csv = .{ .{ .name = "items", .path = "items.csv" } } } }
    });
    const source =
        \\define item(i: i64) { @"csv://items"(i) }
        \\define eligible(i: i64) { i in item and i > 1 }
        \\choose take(i in eligible) -> binary;
        \\maximize total { std::sum { take[i] for i in take } }
        \\
    ;
    var log = std.Io.Writer.Allocating.init(gpa);
    defer log.deinit();
    for ([_][]const u8{ "i\n1\n2\n", "i\n1\n2\n", "i\n1\n3\n4\n" }, 0..) |data, i| {
        try tmp.dir.writeFile(io, .{ .sub_path = "items.csv", .data = data });
        try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data = if (i == 0) source else "// comment\n" ++ source });
        try runForTest(tmp.dir, &.{"run"}, &log.writer);
        if (!std.mem.endsWith(u8, log.written(), "--- status 0\n")) return std.testing.expectEqualStrings("", log.written());
    }
    const filename = try tmp.dir.realPathFileAlloc(io, DatabaseFile.path, gpa);
    defer gpa.free(filename);
    var second = try DatabaseFile.openRun(gpa, io, filename, 2);
    defer second.deinit();
    var third = try DatabaseFile.open(gpa, io, filename);
    defer third.deinit();
    // The second solve has the same assignment, but owns fresh result blocks.
    var first = try DatabaseFile.openRun(gpa, io, filename, 1);
    defer first.deinit();
    const solution = second.find("solution").?;
    try std.testing.expectEqual(2, solution.version);
    try std.testing.expect(solution.fingerprint == null);
    try std.testing.expect(solution.blocks[0].offset != first.find("solution").?.blocks[0].offset);
    for ([_][]const u8{ "@\"csv://items\"(i64)", "derived/eligible" }) |name| {
        const shared = second.find(name) orelse return error.MissingRelation;
        try std.testing.expectEqual(1, shared.version);
        try std.testing.expectEqual(3, third.find(name).?.version);
    }
    try tmp.dir.deleteFile(io, "items.csv");
    try tmp.dir.deleteFile(io, "model.mica");
    log.clearRetainingCapacity();
    try runForTest(tmp.dir, &.{ "clean", "--artifacts" }, &log.writer);
    try runForTest(tmp.dir, &.{ "query", "--run", "1", "--csv", "eligible" }, &log.writer);
    try runForTest(tmp.dir, &.{ "query", "--csv", "eligible" }, &log.writer);
    try snaptest.snap(@src(),
        \\$ mica clean --artifacts
        \\Deleted artifacts for 3 runs.
        \\--- status 0
        \\$ mica query --run 1 --csv eligible
        \\i
        \\2
        \\--- status 0
        \\$ mica query --csv eligible
        \\i
        \\3
        \\4
        \\--- status 0
        \\
    ).diff(log.written());
}

test "aggregate coverage checks data keys before solving, including decision binders" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const source =
        \\define item { 1; 2 }
        \\define price(i: i64) -> f64 { (1, 3.0) }
        \\choose make(i in item) -> binary;
        \\
    ;
    inline for (.{
        "maximize profit { std::sum { price[i] * make[i] for i in make } }",
        "maximize profit { std::sum { price[i] * x for i, x where (i, x) in make } }",
        "define total -> f64 { std::sum { price[i] for i where i = 1 or i = 2 } }",
    }) |declaration| {
        try tmp.dir.writeFile(std.testing.io, .{ .sub_path = "model.mica", .data = source ++ declaration });
        var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
        defer log.deinit();
        try runForTest(tmp.dir, &.{ "run", "model.mica" }, &log.writer);
        try std.testing.expect(std.mem.indexOf(u8, log.written(), "has no row for 1 key the aggregate's `in` or `where` ranges, e.g. 2") != null);
        try std.testing.expect(std.mem.endsWith(u8, log.written(), "--- status 1\n"));
    }
}

test "boolean conditions distinguish explicit false from absence" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(std.testing.io, .{ .sub_path = "model.mica", .data =
        \\entity Product(id: i64) { listed: bool }
        \\define Product { (1, true); (2, true); (3, true); (4, false) }
        \\define active(i: i64) -> bool { (1, true); (2, false) }
        \\define show -> bool { true }
        \\output result {
        \\    for p in Product where show and p.listed {
        \\        id: p.id,
        \\        yes: if active[p.id] { true } else { false },
        \\        off: if active[p.id] = false { true } else { false },
        \\        excluded: if not active[p.id] { true } else { false }
        \\    }
        \\}
    });
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    try runForTest(tmp.dir, &.{ "run", "model.mica" }, &log.writer);
    try snaptest.snap(@src(),
        \\$ mica run model.mica
        \\result:
        \\id | yes   | off   | excluded
        \\---+-------+-------+---------
        \\1  | true  | false | false
        \\2  | false | true  | true
        \\3  | false | false | true
        \\(3 rows)
        \\--- stderr
        \\Compilation time: <snap:ignore>
        \\Model: 0 variables (0 binary, 0 integer, 0 continuous), 0 constraints, 0 nonzeros
        \\Status: optimal (HiGHS 7)
        \\Solution: optimal
        \\Objective: feasibility
        \\Best bound: 0
        \\Grounding time: <snap:ignore>
        \\Solve time: <snap:ignore>
        \\Post-solve query time: <snap:ignore>
        \\--- status 0
        \\
    ).diff(log.written());
}

test "a file runs on its own, in memory" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const io = std.testing.io;
    try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data =
        \\choose x -> (v: continuous) { v >= 1.0 and v <= 4.0 }
        \\minimize low { x }
        \\maximize high { x }
        \\
    });
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    try runForTest(tmp.dir, &.{ "run", "model.mica" }, &log.writer);
    try runForTest(tmp.dir, &.{ "run", "--objective", "high", "model.mica" }, &log.writer);
    try runForTest(tmp.dir, &.{"runs"}, &log.writer);
    try snaptest.snap(@src(),
        \\$ mica run model.mica
        \\--- stderr
        \\Multiple objectives; select one with --objective.
        \\Available objectives:
        \\  low (minimize)
        \\  high (maximize)
        \\--- status 2
        \\$ mica run --objective high model.mica
        \\--- stderr
        \\Compilation time: <snap:ignore>
        \\Model: 1 variable (0 binary, 0 integer, 1 continuous), 0 constraints, 0 nonzeros
        \\Status: optimal (HiGHS 7)
        \\Solution: optimal
        \\Objective: high (maximize)
        \\Objective value: 4
        \\Best bound: 4
        \\Grounding time: <snap:ignore>
        \\Solve time: <snap:ignore>
        \\--- status 0
        \\$ mica runs
        \\No saved runs.
        \\--- status 0
        \\
    ).diff(log.written());
}

test "a file's outputs print as JSON lines" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const io = std.testing.io;
    try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data =
        \\define label { (1, "a | b"); (2, "c, \"d\"") }
        \\choose x -> (v: continuous) { v >= 1.0 and v <= 4.0 }
        \\maximize high { x }
        \\output named { for k, text where (k, text) in label { k, text, value: x } }
        \\output none { for k where (k, _) in label and k > 2 { k } }
        \\
    });
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    try runForTest(tmp.dir, &.{ "run", "--jsonl", "model.mica" }, &log.writer);
    try snaptest.snap(@src(),
        \\$ mica run --jsonl model.mica
        \\{"relation":"named","k":1,"text":"a | b","value":4}
        \\{"relation":"named","k":2,"text":"c, \"d\"","value":4}
        \\--- stderr
        \\Compilation time: <snap:ignore>
        \\Model: 1 variable (0 binary, 0 integer, 1 continuous), 0 constraints, 0 nonzeros
        \\Status: optimal (HiGHS 7)
        \\Solution: optimal
        \\Objective: high (maximize)
        \\Objective value: 4
        \\Best bound: 4
        \\Grounding time: <snap:ignore>
        \\Solve time: <snap:ignore>
        \\Post-solve query time: <snap:ignore>
        \\--- status 0
        \\
    ).diff(log.written());
}

test "fmt formats the project's files, or the files given" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const io = std.testing.io;
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data = ".{ .model = \"src/model.mica\" }\n" });
    try tmp.dir.createDirPath(io, "src");
    try tmp.dir.writeFile(io, .{ .sub_path = "src/model.mica", .data = "define p(x: i64){x=1}\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "other.mica", .data = "define q(x: i64){x=2}\n" });
    var src = try tmp.dir.openDir(io, "src", .{});
    defer src.close(io);
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    try runForTest(src, &.{ "fmt", "--check" }, &log.writer);
    try runForTest(src, &.{"fmt"}, &log.writer);
    try runForTest(tmp.dir, &.{ "fmt", "other.mica" }, &log.writer);
    const formatted = try tmp.dir.readFileAlloc(io, "src/model.mica", std.testing.allocator, .unlimited);
    defer std.testing.allocator.free(formatted);
    try log.writer.print("src/model.mica:\n{s}", .{formatted});
    try snaptest.snap(@src(),
        \\$ mica fmt --check
        \\src/model.mica
        \\--- status 1
        \\$ mica fmt
        \\src/model.mica
        \\--- status 0
        \\$ mica fmt other.mica
        \\other.mica
        \\--- status 0
        \\src/model.mica:
        \\define p(x: i64) {
        \\    x = 1
        \\}
        \\
    ).diff(log.written());
}
