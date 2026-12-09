const std = @import("std");
const assert = std.debug.assert;
const compiler = @import("mica");
const c = compiler.c;
const Artifact = compiler.Artifact;
const Flags = compiler.Flags;
const ProjectConfig = compiler.ProjectConfig;

/// Compiler stages `mica build --dump` prints.
const Dump = enum { air, plan };

const CLIArgs = union(enum) {
    pub const help = usage;
    init: struct {
        pub const help =
            \\NAME
            \\    mica init - initialize an optimization project
            \\
            \\SYNOPSIS
            \\    mica init
            \\
            \\DESCRIPTION
            \\    Create src/model.mica and mica.zon in the current directory. The
            \\    project is named after the directory. Existing files are preserved. Run the starter with mica build run.
            \\
            \\FILES
            \\    src/model.mica    Default model entry point.
            \\    mica.zon         Model, external data, objective, solver, and options.
            \\
        ;
    },
    build: union(enum) {
        pub const help = build_usage;
        pub const default_command = "check";
        check: struct {
            profile: ?[]const u8 = null,
            dump: ?Dump = null,
        },
        run: Run,
    },
    run: struct {
        pub const help = file_run_usage;
        objective: ?[]const u8 = null,
        @"--": void = {},
        file: []const u8,
    },
    clean: struct {
        pub const help =
            \\NAME
            \\    mica clean - delete saved runs
            \\
            \\SYNOPSIS
            \\    mica clean [--failed] [--keep <n>]
            \\
            \\DESCRIPTION
            \\    Without options, delete all runs in the project's .mica/runs.
            \\
            \\OPTIONS
            \\    --failed
            \\        Delete failed runs.
            \\
            \\    --keep <n>
            \\        Keep only the newest n runs (after deleting failed runs with
            \\        --failed). Set keep_runs in mica.zon to do this after
            \\        every run.
            \\
        ;
        failed: bool = false,
        keep: ?u32 = null,
    },
    config: struct {
        pub const help =
            \\NAME
            \\    mica config - show the effective project settings
            \\
            \\SYNOPSIS
            \\    mica config [--profile <name>]
            \\
            \\DESCRIPTION
            \\    Print where mica.zon is and the settings build and build run would
            \\    use, with the profile applied. DuckDB and CSV files that do not
            \\    exist are marked. mica.zon is found in the current directory
            \\    or the nearest parent; paths in it are relative to its directory.
            \\
            \\OPTIONS
            \\    --profile <name>
            \\        Apply a named profile from mica.zon.
            \\
            \\SETTINGS
            \\    mica.zon is a Zig object literal; mica init writes a starter.
            \\
            \\    .name = "production_plan", .description = "..."
            \\        Optional; identify the problem in run summaries and saved run
            \\        metadata.
            \\
            \\    .model = "src/model.mica"
            \\        Entry point of the model.
            \\
            \\    .external = .{ .duckdb = .{ ... }, .csv = .{ ... } }
            \\        Every external source the model reads. References are
            \\        positional: one term or `_` per source column; the column
            \\        types come from the definition that reads them.
            \\
            \\    .external.duckdb = .{ .{ .name = "inputs", .path = "inputs.duckdb" }, ... }
            \\        DuckDB databases, opened read-only. Read tables as
            \\        @"duckdb://inputs.items"(id, _, cost) or
            \\        @"duckdb://inputs.schema.items"(...). With exactly one database,
            \\        @"duckdb://items"(...) reads from it too; with several, every
            \\        reference names its database.
            \\
            \\    .external.csv = .{ .{ .name = "demand", .path = "data/demand.csv" }, ... }
            \\        CSV files with a header row, read as
            \\        @"csv://demand"(store, qty).
            \\
            \\    .objective = "plan::cost"
            \\        Fully qualified objective. Required when the model has several
            \\        objectives; no objective means solve for feasibility.
            \\
            \\    .solver = .highs
            \\        Solver backend: .highs or .gurobi. Gurobi requires an installed,
            \\        licensed copy, found via GUROBI_HOME or its default directory.
            \\
            \\    .solver_options = .{ "time_limit=60" }
            \\        Backend options as name=value, applied in order.
            \\        Examples: time_limit=60 (HiGHS), TimeLimit=60 (Gurobi).
            \\
            \\    .solver_files = .{ .model = .lp, .solution = true }
            \\        Each run saves the solver log. Also save the model as the solver
            \\        received it (.mps or .lp) and the solver's solution file.
            \\
            \\    .keep_runs = 20
            \\        After each run, delete the oldest runs beyond this many.
            \\
            \\    .max_rounds = 50
            \\        The most solves of one run. A model with lazy requirements
            \\        (requirements that read the run's results) is solved again
            \\        while they add constraint rows; a run that still adds rows
            \\        after this many solves fails.
            \\
            \\    .progress = true
            \\        Draw live progress on standard error while build run and query
            \\        work. Off by default. Independently, each run records its
            \\        progress as JSON lines in spans.jsonl in its run directory
            \\        (and each query in query_spans.jsonl there): one begin and
            \\        one end event per step, written as they happen, so
            \\        tail -f shows what a long run is doing.
            \\
            \\    .profiles = .{ .{ .name = "quick", ... }, ... }
            \\        Named overrides of model, external (each of duckdb and csv
            \\        replaces its list), objective, solver, solver_options
            \\        (appended), solver_files, keep_runs, max_rounds, and progress;
            \\        each may have a description.
            \\
        ;
        profile: ?[]const u8 = null,
    },
    query: Query,
    runs: struct {
        pub const help =
            \\NAME
            \\    mica runs - list saved runs or show one
            \\
            \\SYNOPSIS
            \\    mica runs [--status <status>] [--profile <name>] [--jsonl]
            \\    mica runs [--jsonl] <id|latest>
            \\
            \\DESCRIPTION
            \\    List runs in .mica/runs, oldest first: run ID, UTC start
            \\    time, profile, status, objective, elapsed time, and model files.
            \\    The latest run, used by query by default, is last.
            \\
            \\    With a run ID, show that run: settings, solver options that
            \\    differ from the defaults, outcome, model files, databases, CSV
            \\    files, and the files in its directory.
            \\
            \\OPTIONS
            \\    --status <status>
            \\        List only runs with this status, e.g. optimal, infeasible,
            \\        or failed.
            \\
            \\    --profile <name>
            \\        List only runs made with this profile.
            \\
            \\    --jsonl
            \\        Print one JSON object per run (the saved metadata for one).
            \\
            \\SEE ALSO
            \\    mica query --run <id>
            \\    mica query --baseline <id> solution::domainChange
            \\
        ;
        status: ?[]const u8 = null,
        profile: ?[]const u8 = null,
        jsonl: bool = false,
        @"--": void = {},
        id: ?[]const u8 = null,
    },
    docs: struct {
        pub const help =
            \\NAME
            \\    mica docs - print the Mica reference
            \\
            \\SYNOPSIS
            \\    mica docs [--full]
            \\
            \\DESCRIPTION
            \\    Print the quick reference: syntax, bounds, common traps,
            \\    commands, and a debugging recipe.
            \\
            \\OPTIONS
            \\    --full
            \\        Print the complete language, semantics, and
            \\        standard-library reference.
            \\
        ;
        full: bool = false,
    },
    fmt: compiler.format.Options,
    skill: struct {
        pub const help =
            \\NAME
            \\    mica skill - print the bundled agent skill
            \\
            \\SYNOPSIS
            \\    mica skill
            \\
            \\DESCRIPTION
            \\    Print the mica agent skill as Markdown. It is embedded in
            \\    the binary; no checkout is needed.
            \\
        ;
    },

    const Run = struct {
        pub const help = run_usage;
        profile: ?[]const u8 = null,
    };
    const Query = struct {
        pub const help = query_usage;
        run: ?[]const u8 = null,
        baseline: ?[]const u8 = null,
        expr: ?[]const u8 = null,
        file: ?[]const u8 = null,
        list: bool = false,
        describe: bool = false,
        jsonl: bool = false,
        csv: bool = false,
        @"--": void = {},
        names: []const []const u8 = &.{},
    };
};

const usage =
    \\NAME
    \\    mica - solve optimization models written in Mica
    \\
    \\SYNOPSIS
    \\    mica <command> [options]
    \\
    \\DESCRIPTION
    \\    Write a model, build and solve it, and read its outputs. Models can use
    \\    inline data, or DuckDB tables and CSV files listed in mica.zon.
    \\
    \\COMMANDS
    \\    init                Create a project in the current directory.
    \\    build               Check the model without solving it.
    \\    build run           Solve the model and save its results.
    \\    run <file>          Solve one file without a project; save nothing.
    \\    query               Query a saved run in Mica (latest by default).
    \\    runs [<id>]         List saved runs, or show one.
    \\    clean               Delete saved runs.
    \\    config              Show the effective project settings.
    \\
    \\    docs                Read the Mica quick reference; --full for details.
    \\    fmt                 Format Mica source files.
    \\    skill               Print the bundled agent skill.
    \\
    \\OPTIONS
    \\    -h, --help
    \\        Show help. Use mica <command> --help for command options.
    \\
    \\EXAMPLES
    \\    mica init
    \\    mica build
    \\    mica build run --profile quick
    \\    mica query --list
    \\
    \\FILES
    \\    mica.zon
    \\        Project settings; see mica config --help. Commands run in
    \\        the nearest directory with mica.zon, from the current
    \\        directory upward, so they work from any project subdirectory.
    \\
    \\    .mica/runs/<run-id>/
    \\        Saved model, inputs, and results for each run.
    \\
    \\SEE ALSO
    \\    mica build run --help
    \\    mica config --help
    \\    mica query --help
    \\    mica docs
    \\
;

const build_usage =
    \\NAME
    \\    mica build - check a model, or run a build step
    \\
    \\SYNOPSIS
    \\    mica build [--profile <name>] [--dump <air|plan>]
    \\    mica build <step> [options]
    \\
    \\DESCRIPTION
    \\    Without a step, parse, analyze, and plan the model as mica build
    \\    run would, with the same settings, including its file modules and the
    \\    external data it reads (configured DuckDB tables and CSV files).
    \\    Also check the configured objective. Nothing is solved or saved.
    \\
    \\    Grounding problems (operations without a result, requirements
    \\    false before solving) need the data and are reported by build run.
    \\
    \\STEPS
    \\    run     Ground and solve the model and save its results.
    \\
    \\OPTIONS
    \\    --profile <name>
    \\        Apply a named profile from mica.zon.
    \\
    \\    --dump <air|plan>
    \\        Print the analyzed IR (after analysis) or the relational
    \\        plan (after planning) instead of the summary. For
    \\        investigating mica itself.
    \\
    \\EXIT STATUS
    \\    0   The model is ready to run.
    \\    1   The model has errors.
    \\    2   Invalid command-line arguments or configuration.
    \\
    \\SEE ALSO
    \\    mica build run --help
    \\
;

const file_run_usage =
    \\NAME
    \\    mica run - solve one Mica file without a project
    \\
    \\SYNOPSIS
    \\    mica run [--objective <name>] <file>
    \\
    \\DESCRIPTION
    \\    Solve <file> and print its outputs on standard output and its
    \\    summary on standard error, with default
    \\    settings: mica.zon is not read, so the model's data must be inline
    \\    (no external DuckDB or CSV sources). The file's file modules are
    \\    loaded as in a project.
    \\
    \\    Nothing is written: the run stays in memory, without solver logs,
    \\    so it does not appear in mica runs and mica query cannot read it. An
    \\    infeasible model's diagnosis is printed right away instead. Use a
    \\    project (mica init, mica build run) to keep runs.
    \\
    \\OPTIONS
    \\    --objective <name>
    \\        Fully qualified objective to solve; required when the model has
    \\        several.
    \\
    \\EXAMPLES
    \\    mica run knapsack.mica
    \\    mica run --objective plan::cost model.mica
    \\
    \\SEE ALSO
    \\    mica build run --help
    \\
;

const run_usage =
    \\NAME
    \\    mica build run - solve a Mica model
    \\
    \\SYNOPSIS
    \\    mica build run [--profile <name>]
    \\
    \\DESCRIPTION
    \\    Solve the model configured in mica.zon (default: src/model.mica)
    \\    with the settings there. mica.zon is found in the current
    \\    directory or the nearest parent; paths in it are relative to its
    \\    directory.
    \\
    \\    Each file is a module: module data; in the root file adds
    \\    data.mica beside it as the module data (and module inputs; in
    \\    data.mica adds data/inputs.mica). These files are part of the model
    \\    and are saved with the run. A profile's include adds root files,
    \\    such as a what-if.
    \\
    \\    To explore a change, write a what-if file that adds requirements
    \\    in a module of its own and changes relations
    \\    with update source::demand(p, u) { p = "gizmo" and u = 6.0 } (for a
    \\    relation with key columns), remove, and insert, and select it with
    \\    a profile that includes it:
    \\    .{ .name = "what_if", .include = .{"src/what_if.mica"} }.
    \\
    \\    After the last solve, every output declaration is evaluated with
    \\    decisions at their solved values, printed, and saved as CSV.
    \\
    \\    Standard output carries only the outputs' tables; the run summary
    \\    (run ID, status, objective) and diagnostics go to standard error.
    \\    For one output as CSV or JSON lines, use mica query --csv <output>.
    \\
    \\OPTIONS
    \\    --profile <name>
    \\        Apply a named profile from mica.zon on top of the project
    \\        settings.
    \\
    \\    -h, --help
    \\        Show this help.
    \\
    \\CONFIGURATION
    \\    Settings (name, description, external, objective, solver,
    \\    solver_options, solver_files, keep_runs, max_rounds, progress,
    \\    profiles) are described in
    \\    mica config --help.
    \\
    \\EXAMPLES
    \\    mica build run
    \\    mica build run --profile quick
    \\    mica build run --profile what_if
    \\
    \\FILES
    \\    .mica/runs/<run-id>/
    \\        The combined model.mica, metadata.json, inputs.db (the input
    \\        tables the model and its outputs read), results.db, outputs/
    \\        (one CSV per output), solver.options (options
    \\        that differ from the solver's defaults), the solver log, and
    \\        spans.jsonl (progress events, written as the run goes).
    \\        Models with parse or analysis errors are not saved as runs.
    \\        Use mica query to inspect saved results.
    \\
    \\EXIT STATUS
    \\    0   Optimal solution, or a feasible solution at a solver limit.
    \\    1   No feasible solution or another execution error.
    \\    2   Invalid command-line arguments or configuration.
    \\
    \\SEE ALSO
    \\    mica build --help
    \\    mica config --help
    \\    mica query --help
    \\    mica docs
    \\
;

const query_usage =
    \\NAME
    \\    mica query - query a saved run in Mica
    \\
    \\SYNOPSIS
    \\    mica query [options] [<relation>...]
    \\    mica query [options] --list [<prefix>...]
    \\    mica query [options] --describe <relation>
    \\    mica query [options] --expr <mica>
    \\    mica query [options] --file <path>
    \\
    \\DESCRIPTION
    \\    Explore a run without solving again. With nothing to evaluate,
    \\    show status, objective, counts, and next steps. Relation names
    \\    print whole tables and may omit the model:: prefix.
    \\
    \\    The model's own output declarations are evaluated by
    \\    mica build run; use query for questions they do not answer.
    \\
    \\    The model is in scope under model::, with decisions at their saved
    \\    values and objectives as one-value relations. Solve results are
    \\    under solution::.
    \\
    \\WHAT TO EVALUATE
    \\    Choose one mode, or supply relation names.
    \\
    \\    --list [<prefix>...]
    \\        List relations with typed columns, row counts, and meanings.
    \\        Optionally limit the list to name prefixes.
    \\
    \\    --describe <relation>
    \\        Show columns, meaning, row count, definition, and first rows.
    \\
    \\    --expr <mica>
    \\        Evaluate Mica declaring one or more outputs, e.g.
    \\        output shipped(w, s, n) { ... }. Column names come from the
    \\        output's parameters.
    \\
    \\    --file <path>
    \\        Read the Mica to evaluate from a file.
    \\
    \\OPTIONS
    \\    --run <id|path>
    \\        Select a run ID or results database path (default: latest run).
    \\
    \\    --baseline <id|path>
    \\        Populate solution::domainChange with decision, requirement,
    \\        and objective instances added or removed since the baseline.
    \\
    \\    --jsonl
    \\        Print one JSON object per row.
    \\
    \\    --csv
    \\        Print a single table as CSV. Cannot be combined with --jsonl.
    \\        The overview supports text output only.
    \\
    \\    --
    \\        Treat remaining arguments as relation names or list prefixes.
    \\
    \\    -h, --help
    \\        Show this help.
    \\
    \\EXAMPLES
    \\    mica query
    \\    mica query plan::make solution::diagnosis
    \\    mica query --list plan::
    \\    mica query --describe plan::make
    \\    mica query --run <id> --csv plan::make
    \\    mica query --expr 'output taken(k) { model::take(k, _) }'
    \\
    \\NOTES
    \\    Expressions may not declare into model or solution, nor
    \\    decisions or requirements. The wildcard _
    \\    matches any value in a relation argument.
    \\
    \\EXIT STATUS
    \\    0   Success.
    \\    1   Invalid expression or another execution error.
    \\    2   Invalid command-line arguments.
    \\
    \\SEE ALSO
    \\    mica runs --help
    \\    mica docs --full    (Querying a saved run)
    \\
;

pub fn main(init: std.process.Init) !void {
    const status = try run(init);
    if (status != 0) std.process.exit(status);
}

fn run(init: std.process.Init) !u8 {
    var out_buffer: [4096]u8 = undefined;
    // On a terminal, standard output shares the screen with live progress.
    var out: Output = .init(.stdout(), init.io, &out_buffer, std.Io.File.stdout().isTty(init.io) catch false);
    // Without a buffer of its own: diagnostics reach the terminal line by
    // line as they are written, so a warning never ends up behind (or
    // inside) later stdout.
    var err: Output = .init(.stderr(), init.io, &.{}, true);
    errdefer out.interface.flush() catch {};
    defer err.interface.flush() catch {};
    const status = try runCommand(init, &out, &err);
    try out.interface.flush();
    return status;
}

/// Standard output or error.
///
/// Once its reader closes the pipe (`mica build run | head`), what is
/// written is discarded instead of failing the command: a run still
/// completes and is saved as it would be otherwise, and the exit status is
/// the command's own.
///
/// With `lines`, it writes whole lines, each under the standard error lock
/// that live progress (`std.Progress`) draws under: progress is cleared
/// first and redrawn below, never inside a line.
const Output = struct {
    /// Unbuffered; `interface` buffers.
    file: std.Io.File.Writer,
    lines: bool,
    closed: bool = false,
    /// With `lines`: the start of a line not yet ended. A longer line is
    /// written in parts.
    pending: [4096]u8 = undefined,
    pending_len: usize = 0,
    interface: std.Io.Writer,

    fn init(file: std.Io.File, io: std.Io, buffer: []u8, lines: bool) Output {
        return .{
            .file = file.writerStreaming(io, &.{}),
            .lines = lines,
            .interface = .{ .buffer = buffer, .vtable = &.{ .drain = drain, .flush = flush } },
        };
    }

    fn drain(w: *std.Io.Writer, data: []const []const u8, splat: usize) std.Io.Writer.Error!usize {
        assert(data.len != 0);
        const self: *Output = @alignCast(@fieldParentPtr("interface", w));
        const buffered = w.buffered();
        w.end = 0;
        if (!self.closed) self.write(buffered, data, splat) catch try self.close();
        return std.Io.Writer.countSplat(data, splat);
    }

    fn flush(w: *std.Io.Writer) std.Io.Writer.Error!void {
        const self: *Output = @alignCast(@fieldParentPtr("interface", w));
        _ = try drain(w, &.{""}, 1);
        if (self.closed or self.pending_len == 0) return;
        self.writeLocked(&.{self.pending[0..self.pending_len]}) catch try self.close();
        self.pending_len = 0;
    }

    /// After a failed write: a closed pipe discards what follows; any other
    /// error fails.
    fn close(self: *Output) std.Io.Writer.Error!void {
        if ((self.file.err orelse return error.WriteFailed) != error.BrokenPipe) return error.WriteFailed;
        self.closed = true;
        self.pending_len = 0;
    }

    fn write(self: *Output, buffered: []const u8, data: []const []const u8, splat: usize) std.Io.Writer.Error!void {
        const last = data[data.len - 1];
        if (!self.lines) {
            const file = &self.file.interface;
            try file.writeAll(buffered);
            for (data[0 .. data.len - 1]) |bytes| try file.writeAll(bytes);
            return file.splatBytesAll(last, splat);
        }
        try self.emit(buffered);
        for (data[0 .. data.len - 1]) |bytes| try self.emit(bytes);
        for (0..splat) |_| try self.emit(last);
    }

    /// Writes the lines `bytes` ends, after `pending`, and keeps the rest.
    fn emit(self: *Output, bytes: []const u8) std.Io.Writer.Error!void {
        assert(self.lines);
        const end = if (std.mem.lastIndexOfScalar(u8, bytes, '\n')) |index| index + 1 else 0;
        if (end != 0) {
            try self.writeLocked(&.{ self.pending[0..self.pending_len], bytes[0..end] });
            self.pending_len = 0;
        }
        const rest = bytes[end..];
        if (self.pending_len + rest.len > self.pending.len) {
            try self.writeLocked(&.{ self.pending[0..self.pending_len], rest });
            self.pending_len = 0;
            return;
        }
        @memcpy(self.pending[self.pending_len..][0..rest.len], rest);
        self.pending_len += rest.len;
    }

    fn writeLocked(self: *Output, parts: []const []const u8) std.Io.Writer.Error!void {
        const io = self.file.io;
        _ = io.lockStderr(&.{}, null) catch return error.WriteFailed;
        defer io.unlockStderr();
        for (parts) |part| try self.file.interface.writeAll(part);
    }
};

fn runCommand(init: std.process.Init, out: *Output, err: *Output) !u8 {
    const args = try init.minimal.args.toSlice(init.arena.allocator());
    var flags: Flags = .{ .arena = init.arena.allocator(), .args = args[1..], .diagnostics = &err.interface };
    const command = flags.parse(CLIArgs) catch |e| switch (e) {
        error.Help => {
            try out.interface.writeAll(flags.help);
            return 0;
        },
        error.InvalidArguments => {
            // A bare `mica` gets the command list; anything else a pointer
            // to the help of the command it names.
            if (args.len == 1) try err.interface.writeAll(flags.help) else {
                const command = try std.mem.join(init.arena.allocator(), " ", args[1..][0..flags.command_len]);
                try err.interface.print("Run 'mica {s}{s}--help' for usage.\n", .{ command, if (command.len == 0) "" else " " });
            }
            return 2;
        },
        else => return e,
    };
    const a = init.arena.allocator();
    switch (command) {
        .init => {
            const cwd = std.Io.Dir.cwd().realPathFileAlloc(init.io, ".", a) catch |e| {
                try err.interface.print("Could not resolve the current directory: {s}\n", .{@errorName(e)});
                return 1;
            };
            const folder = std.fs.path.basename(cwd);
            const name = if (folder.len == 0) "model" else folder;
            ProjectConfig.initialize(a, init.io, .cwd(), name, &out.interface) catch |e| {
                try err.interface.print("Could not initialize project: {s}\n", .{@errorName(e)});
                return 1;
            };
            try out.interface.writeAll("\nNext: mica build run\n");
            return 0;
        },
        .skill => {
            try out.interface.writeAll(@embedFile("mica_skill"));
            return 0;
        },
        .clean => |options| {
            _ = try enterProject(init);
            const deleted = try Artifact.clean(a, init.io, .cwd(), .{ .failed = options.failed, .keep = options.keep });
            try out.interface.print("Deleted {d} run{s} in .mica/runs.\n", .{ deleted, if (deleted == 1) "" else "s" });
            return 0;
        },
        .config => |options| {
            const location = try enterProject(init);
            const config = (try loadConfig(init, options.profile, err)) orelse return 2;
            try out.interface.print("{s: <16}{s}\n", .{ "config", location.config orelse "none (defaults; mica init creates mica.zon)" });
            if (options.profile) |profile| try out.interface.print("{s: <16}{s}\n", .{ "profile", profile });
            try config.render(init.io, .cwd(), &out.interface);
            return 0;
        },
        .runs => |options| {
            _ = try enterProject(init);
            if (options.id) |id| {
                if (options.status != null or options.profile != null) {
                    try err.interface.writeAll("--status and --profile filter the list; they do not apply to one run.\n");
                    return 2;
                }
                Artifact.show(a, init.io, .cwd(), &out.interface, id, options.jsonl) catch |e| switch (e) {
                    error.UnknownRun, error.NoSavedRuns => {
                        try err.interface.print("{s}: no such run in .mica/runs; mica runs lists them.\n", .{id});
                        return 1;
                    },
                    else => return e,
                };
                return 0;
            }
            try Artifact.list(a, init.io, .cwd(), &out.interface, options.jsonl, .{ .status = options.status, .profile = options.profile });
            return 0;
        },
        .query => |options| {
            const location = try enterProject(init);
            var rebased = options;
            if (options.file) |file| rebased.file = try location.rebase(a, file);
            inline for (.{ "run", "baseline" }) |field| {
                // Run IDs stay as they are; results database paths are rebased.
                if (@field(options, field)) |value| if (Artifact.isPath(value)) {
                    @field(rebased, field) = try location.rebase(a, value);
                };
            }
            return queryCommand(init, rebased, out, err);
        },
        .build => |step| switch (step) {
            .check => |options| {
                _ = try enterProject(init);
                const config = (try loadConfig(init, options.profile, err)) orelse return 2;
                return sourceCommand(init, .check, .{ .config = config, .profile = options.profile, .dump = options.dump }, out, err);
            },
            .run => |options| {
                _ = try enterProject(init);
                const config = (try loadConfig(init, options.profile, err)) orelse return 2;
                return sourceCommand(init, .run, .{ .config = config, .profile = options.profile }, out, err);
            },
        },
        .run => |options| {
            // No project: the file alone, with default settings.
            const config: ProjectConfig = .{ .model = options.file, .objective = options.objective };
            return sourceCommand(init, .run, .{ .config = config, .in_memory = true }, out, err);
        },
        .docs => |options| {
            try out.interface.writeAll(if (options.full) @embedFile("mica_docs") else @embedFile("mica_cheatsheet"));
            return 0;
        },
        .fmt => |options| {
            if (options.stdin or options.paths.len != 0) return compiler.format.run(init.gpa, init.io, options, &out.interface, &err.interface);
            // Without files, format the project's model and its file modules.
            _ = try enterProject(init);
            const config = (try loadConfig(init, null, err)) orelse return 2;
            var diagnostic: compiler.file_modules.Diagnostic = .{};
            const files = compiler.file_modules.load(a, init.io, .cwd(), try modelRoots(a, config), &diagnostic) catch |e| {
                if (e != error.LoadFailed) return e;
                try diagnostic.render(&err.interface, false);
                return 1;
            };
            var project = options;
            const paths = try a.alloc([]const u8, files.len);
            for (paths, files) |*path, file| path.* = file.path;
            project.paths = paths;
            return compiler.format.run(init.gpa, init.io, project, &out.interface, &err.interface);
        },
    }
}

/// The root files of the model: `model`, then `include`. Allocated in `a`.
fn modelRoots(a: std.mem.Allocator, config: ProjectConfig) ![]const []const u8 {
    const roots = try a.alloc([]const u8, 1 + config.include.len);
    roots[0] = config.model;
    @memcpy(roots[1..], config.include);
    return roots;
}

/// Makes the project directory (see `ProjectConfig.locate`) the working
/// directory, so project-relative paths and `.mica/runs` resolve from
/// any subdirectory. User paths must then be rebased with the result.
fn enterProject(init: std.process.Init) !ProjectConfig.Location {
    const a = init.arena.allocator();
    const start = try std.Io.Dir.cwd().realPathFileAlloc(init.io, ".", a);
    const location = try ProjectConfig.locate(a, init.io, start);
    if (location.subdirectory.len != 0) {
        var root = try std.Io.Dir.cwd().openDir(init.io, location.root, .{});
        defer root.close(init.io);
        try std.process.setCurrentDir(init.io, root);
    }
    return location;
}

/// The project settings with `profile` applied; null after reporting an
/// invalid configuration (exit status 2).
fn loadConfig(init: std.process.Init, profile: ?[]const u8, err: *Output) !?ProjectConfig {
    const a = init.arena.allocator();
    const project = ProjectConfig.load(init.gpa, a, init.io, .cwd(), &err.interface) catch |e| {
        if (e == error.InvalidConfig) return null;
        return e;
    };
    const name = profile orelse return project;
    return project.select(a, name, &err.interface) catch |e| {
        if (e == error.InvalidConfig) return null;
        return e;
    };
}

fn queryCommand(init: std.process.Init, options: CLIArgs.Query, out: *Output, err: *Output) !u8 {
    const a = init.arena.allocator();
    const modes = @as(u8, @intFromBool(options.expr != null)) + @intFromBool(options.file != null) + @intFromBool(options.list) + @intFromBool(options.describe);
    const named = options.names.len != 0;
    const valid = modes <= 1 and !(options.jsonl and options.csv) and
        !((options.expr != null or options.file != null) and named) and
        !(options.describe and options.names.len != 1) and
        !((options.list or options.describe or (modes == 0 and !named)) and options.csv) and
        !(options.csv and options.names.len > 1) and
        !(modes == 0 and !named and options.jsonl);
    if (!valid) {
        try err.interface.writeAll("Give relation names, --list [prefixes], --describe <relation>, --expr, or --file (at most one); at most one of --jsonl and --csv. --csv needs a single table, and the overview is text only.\nRun 'mica query --help' for usage.\n");
        return 2;
    }
    const mode: compiler.query.Mode = if (options.list)
        .{ .list = options.names }
    else if (options.describe)
        .{ .describe = options.names[0] }
    else if (options.expr != null or options.file != null)
        .query
    else if (named)
        .{ .show = options.names }
    else
        .overview;
    const results = (if (options.run) |requested| Artifact.resolve(a, init.io, requested) else Artifact.latest(a, init.io)) catch |e| {
        if (e == error.NoSavedRuns) {
            try err.interface.writeAll("No saved results found in .mica/runs. Run a model first or pass a results database path.\n");
        } else try err.interface.print("{s}: {s}\n", .{ options.run orelse "latest run", @errorName(e) });
        return 1;
    };
    const baseline = if (options.baseline) |requested| Artifact.resolve(a, init.io, requested) catch |e| {
        try err.interface.print("{s}: {s}\n", .{ requested, @errorName(e) });
        return 1;
    } else null;
    // A run directory holds the model source and the input database path.
    const directory = std.fs.path.dirname(results) orelse ".";
    const model_path = try std.fs.path.join(a, &.{ directory, "model.mica" });
    const model = std.Io.Dir.cwd().readFileAllocOptions(init.io, model_path, a, .unlimited, .of(u8), 0) catch |e| {
        try err.interface.print("{s}: {s}; query needs the run directory's saved model.\n", .{ model_path, @errorName(e) });
        return 1;
    };
    const query_path = options.file orelse "--expr";
    const query: []const u8 = blk: {
        if (options.expr) |text| break :blk text;
        const file = options.file orelse break :blk "";
        break :blk std.Io.Dir.cwd().readFileAlloc(init.io, file, a, .unlimited) catch |e| {
            try err.interface.print("{s}: {s}\n", .{ query_path, @errorName(e) });
            return 1;
        };
    };
    const color = (std.Io.File.stderr().isTty(init.io) catch false) and !std.process.Environ.containsConstant(init.minimal.environ, "NO_COLOR");
    // An invalid mica.zon must not stop evaluating saved runs; it only
    // leaves live progress off.
    var ignored: std.Io.Writer.Discarding = .init(&.{});
    const project = ProjectConfig.load(init.gpa, a, init.io, .cwd(), &ignored.writer) catch |e| switch (e) {
        error.InvalidConfig => ProjectConfig{},
        else => return e,
    };
    const live = startLiveProgress(init.io, project.progress);
    defer stopLiveProgress(live);
    var spans: compiler.progress.Spans = .init(init.gpa, init.io);
    defer spans.deinit();
    compiler.progress.spans = &spans;
    const spans_path = try std.fs.path.join(a, &.{ directory, "query_spans.jsonl" });
    spans.attach(.cwd(), spans_path) catch |e| try err.interface.print("{s}: {s}; continuing without progress spans.\n", .{ spans_path, @errorName(e) });
    const ok = try compiler.query.run(init.gpa, init.io, .{ .results = results, .baseline = baseline }, .{
        .model = model,
        .model_path = model_path,
        .query = query,
        .query_path = query_path,
        .format = if (options.jsonl) .jsonl else if (options.csv) .csv else .table,
        .color = color,
        .mode = mode,
    }, &out.interface, &err.interface);
    return if (ok) 0 else 1;
}

const SourceCommand = enum { check, run };

/// What a source command reads: `config.model`, its includes and file modules,
/// analyzed against `config.external` and, for `run`, solved with the rest
/// of `config`.
const SourceOptions = struct {
    config: ProjectConfig,
    profile: ?[]const u8 = null,
    dump: ?Dump = null,
    /// Keep the run in memory: nothing is written, not even to `.mica/runs`
    /// (`mica run <file>`).
    in_memory: bool = false,
};

fn sourceCommand(init: std.process.Init, command: SourceCommand, options: SourceOptions, out: *Output, err: *Output) !u8 {
    const a = init.arena.allocator();
    const solving = command == .run;
    const config = options.config;
    const color = (std.Io.File.stderr().isTty(init.io) catch false) and !std.process.Environ.containsConstant(init.minimal.environ, "NO_COLOR");
    const live = startLiveProgress(init.io, config.progress);
    defer stopLiveProgress(live);
    // Spans buffer in memory until the run directory exists (see below);
    // `check` records none.
    var spans: compiler.progress.Spans = .init(init.gpa, init.io);
    defer spans.deinit();
    if (solving and !options.in_memory) compiler.progress.spans = &spans;
    // The model, its includes and their file modules form one source
    // (see SourceSet).
    var load_diagnostic: compiler.file_modules.Diagnostic = .{};
    const files = compiler.file_modules.load(a, init.io, .cwd(), try modelRoots(a, config), &load_diagnostic) catch |e| {
        if (e != error.LoadFailed) return e;
        try load_diagnostic.render(&err.interface, color);
        return 1;
    };
    const paths = try a.alloc([]const u8, files.len);
    for (paths, files) |*path, file| path.* = file.path;
    var sources = try compiler.SourceSet.init(init.gpa, files);
    defer sources.deinit(init.gpa);
    const source = sources.text;
    const path = paths[0];
    var tree = try compiler.Ast.parse(init.gpa, source);
    defer tree.deinit(init.gpa);
    if (tree.errors.items.len != 0) {
        for (tree.errors.items) |diagnostic| {
            const loc = tree.tokens.items[diagnostic.token].loc;
            var message: std.Io.Writer.Allocating = .init(init.gpa);
            defer message.deinit();
            try tree.renderError(diagnostic, &message.writer);
            try sources.render(&err.interface, loc.start, loc.end, message.written(), color);
        }
        return 1;
    }
    // `databases` owns the DuckDB connection; `inputs` borrows it to resolve
    // and snapshot every external source, DuckDB or CSV.
    var databases: compiler.DuckDbInputs = .{};
    defer databases.close();
    if (config.external.duckdb.len != 0) {
        const opening = compiler.progress.start("Opening input databases", 0);
        defer opening.end();
        var diagnostic: compiler.DuckDbInputs.Diagnostic = .{};
        databases = compiler.DuckDbInputs.open(a, config.external.duckdb, &diagnostic) catch |e| {
            if (e == error.DuckDbUnavailable) {
                try err.interface.print("{s}: input databases need the DuckDB shared library ({s}); install DuckDB or set DUCKDB_HOME to its install prefix\n", .{ ProjectConfig.filename, compiler.DuckDbLibrary.filename });
                return 1;
            }
            if (e != error.AttachFailed) return e;
            try err.interface.print("{s}: database '{s}' ({s}) could not be opened read-only: {s}\n", .{ ProjectConfig.filename, diagnostic.name, diagnostic.path, diagnostic.message });
            return 1;
        };
    }
    var inputs: compiler.Inputs = .{ .io = init.io, .connection = databases.connection, .csv_files = config.external.csv };
    const catalog = inputs.catalog();
    // `check` and `run` compile alike, with every optimization; the saved
    // run then holds only what requirements and objectives observe.
    var air = try compiler.Air.analyzeWithOptions(init.gpa, &tree, .{
        .catalog = catalog,
        .optimize = true,
        .files = .{ .paths = sources.paths, .starts = sources.regions, .modules = sources.modules },
    });
    defer air.deinit();
    if (air.diagnostics.len != 0) {
        for (air.diagnostics) |diagnostic| {
            try sources.renderDiagnostic(&err.interface, diagnostic, color);
        }
        return 1;
    }
    if (options.dump == .air) {
        try air.render(&out.interface);
        return 0;
    }
    var diagnostic: compiler.Plan.Diagnostic = .{};
    var plan = compiler.Plan.initWithDiagnostic(init.gpa, &air, &diagnostic) catch |e| {
        if (e == error.OutOfMemory) return e;
        try reportPlanFailure(&err.interface, &sources, e, &diagnostic, color);
        return 1;
    };
    defer plan.deinit();
    try reportRecursiveChanges(&err.interface, &sources, &plan, &air, color);
    // Outputs and the expectations that hold after solving read decisions at
    // their solved values, so they are checked against a run without rows;
    // a run also snapshots the sources they read.
    const model_diagnostics: compiler.query.ModelDiagnostics = .{ .context = &sources, .render = renderModelDiagnostic };
    const output_sources: []const compiler.Air.ExternalSource = if (air.output_count != 0 or air.after_solve.len != 0)
        (try compiler.query.checkOutputs(init.gpa, a, .{ .model = source, .model_path = path, .model_diagnostics = model_diagnostics, .color = color }, catalog, &err.interface)) orelse return 1
    else
        &.{};
    switch (command) {
        .check => {
            if (options.dump == .plan) {
                try plan.render(&out.interface);
                return 0;
            }
            try writeCheckSummary(&plan, &air, paths, &out.interface);
            if (!try reportObjective(&plan, config.objective, objective_hint, &out.interface, &err.interface)) return 2;
            // `run` would stop at grounding for the same reason.
            if (plan.affine.ineligible != null) {
                try reportGroundingFailure(&err.interface, &sources, &plan, error.UnsupportedAffineModel, null, &.{}, color);
                return 1;
            }
            try out.interface.writeAll("Ready: mica build run\n");
            return 0;
        },
        .run => {
            var discard: std.Io.Writer.Discarding = .init(&.{});
            if (!try reportObjective(&plan, config.objective, if (options.in_memory) "select one with --objective" else objective_hint, &discard.writer, &err.interface)) return 2;
        },
    }
    assert(solving);
    // Only models that analyze and plan become runs, so typos leave none behind.
    const settings: Artifact.Settings = .{
        .databases = config.external.duckdb,
        .csv = config.external.csv,
        .objective = config.objective,
        .project = config.name,
        .profile = options.profile,
    };
    var artifact = if (options.in_memory) Artifact.memory(a, init.io, settings) else try Artifact.create(a, init.io, paths, source, settings);
    defer if (std.mem.eql(u8, artifact.metadata.status, "running")) artifact.failure("Run did not complete; see command diagnostics.") catch {};
    if (!options.in_memory) {
        const spans_path = try artifact.filePath("spans.jsonl");
        spans.attach(.cwd(), spans_path) catch |e| try err.interface.print("{s}: {s}; continuing without progress spans.\n", .{ spans_path, @errorName(e) });
    }
    // The run's summary goes to standard error; standard output carries only
    // its outputs, so they can be piped.
    const summary = &err.interface;
    if (config.name) |name| {
        try summary.print("Project: {s}", .{name});
        if (options.profile) |profile| try summary.print(" (profile: {s})", .{profile});
        try summary.writeByte('\n');
    } else if (options.profile) |profile| try summary.print("Profile: {s}\n", .{profile});
    if (!options.in_memory) try summary.print("Run: {s}\n", .{artifact.id});
    const status = try solve(init.gpa, init.io, &inputs, &plan, &config, &artifact, output_sources, .{ .path = path, .tree = &tree, .air = &air, .files = &sources }, color, &out.interface, &err.interface);
    if (config.keep_runs) |keep| {
        const deleted = try Artifact.clean(a, init.io, .cwd(), .{ .keep = keep });
        if (deleted != 0) try summary.print("Deleted {d} old run{s} (keep_runs = {d}).\n", .{ deleted, if (deleted == 1) "" else "s", keep });
    }
    return status;
}

/// How a project selects among several objectives.
const objective_hint = "set .objective in mica.zon (or in a profile)";

/// What `check` reports for a model that analyzes and plans: its files and
/// declaration counts.
/// The root of live progress on standard error when `enabled` (`.progress` in
/// mica.zon), installed as the parent of every `progress` scope; `.none`
/// otherwise. Call `end` when the command finishes.
fn startLiveProgress(io: std.Io, enabled: bool) std.Progress.Node {
    if (!enabled) return .none;
    const root = std.Progress.start(io, .{ .root_name = "mica" });
    compiler.progress.current = root;
    return root;
}

fn stopLiveProgress(root: std.Progress.Node) void {
    compiler.progress.current = .none;
    root.end();
}

fn writeCheckSummary(plan: *const compiler.Plan, air: *const compiler.Air, paths: []const []const u8, out: *std.Io.Writer) !void {
    const outputs = air.output_count;
    var counts = std.EnumArray(compiler.Air.DeclarationKind, usize).initFill(0);
    // Expectations are requirements flagged `expect`; they are counted on
    // their own, once per declaration (not per conjunct, `{name}${i}`).
    // Those that read `solution::` relations have none.
    var expectations: usize = 0;
    // Requirements that read the run's results (`Plan.Relation.round`).
    var lazy: usize = 0;
    for (plan.relations, air.relations) |relation, analyzed| {
        // The run's results are no declarations of the model.
        if (analyzed.results) continue;
        if (!relation.expect) {
            counts.getPtr(relation.kind).* += 1;
            if (relation.kind == .requirement and relation.round) lazy += 1;
        } else if (std.mem.indexOfScalar(u8, relation.name, '$') == null) expectations += 1;
    }
    for (air.after_solve) |name| {
        const declared = for (plan.relations) |relation| {
            if (relation.expect and std.mem.eql(u8, relation.name, name)) break true;
        } else false;
        if (!declared) expectations += 1;
    }
    const objectives = counts.get(.minimize) + counts.get(.maximize);
    try out.print("Model: {s}", .{paths[0]});
    if (paths.len > 1) try out.print(" + {d} more file{s}", .{ paths.len - 1, if (paths.len == 2) "" else "s" });
    try out.print("\nDeclarations: {d} decision{s}, {d} requirement{s}", .{
        counts.get(.variable),    if (counts.get(.variable) == 1) "" else "s",
        counts.get(.requirement), if (counts.get(.requirement) == 1) "" else "s",
    });
    if (lazy != 0) try out.print(" ({d} lazy)", .{lazy});
    try out.print(", {d} expectation{s}", .{ expectations, if (expectations == 1) "" else "s" });
    if (air.after_solve.len != 0) try out.print(" ({d} after solving)", .{air.after_solve.len});
    try out.print(", {d} objective{s}, {d} definition{s}, {d} output{s}\n", .{
        objectives,            if (objectives == 1) "" else "s",
        counts.get(.relation), if (counts.get(.relation) == 1) "" else "s",
        outputs,               if (outputs == 1) "" else "s",
    });
}

/// Selects the objective `run` would solve from the declarations alone, so a
/// misconfigured objective fails before the data is read. Prints it to `out`;
/// false after reporting an unknown or ambiguous selection to `err`.
fn reportObjective(plan: *const compiler.Plan, requested: ?[]const u8, hint: []const u8, out: *std.Io.Writer, err: *std.Io.Writer) !bool {
    var chosen: ?compiler.Plan.Relation = null;
    var objectives: usize = 0;
    for (plan.relations) |relation| {
        if (relation.kind != .minimize and relation.kind != .maximize) continue;
        objectives += 1;
        if (requested) |name| {
            if (std.mem.eql(u8, name, relation.name)) chosen = relation;
        } else chosen = relation;
    }
    if ((requested != null and chosen == null) or (requested == null and objectives > 1)) {
        if (requested) |name| try err.print("Unknown objective: {s}\n", .{name}) else try err.print("Multiple objectives; {s}.\n", .{hint});
        try err.writeAll("Available objectives:\n");
        for (plan.relations) |relation| if (relation.kind == .minimize or relation.kind == .maximize) {
            try err.print("  {s} ({t})\n", .{ relation.name, relation.kind });
        };
        if (objectives == 0) try err.writeAll("  (none: remove .objective for a feasibility solve)\n");
        return false;
    }
    if (chosen) |relation| try out.print("Objective: {s} ({t})\n", .{ relation.name, relation.kind }) else try out.writeAll("Objective: feasibility\n");
    return true;
}

/// A planning failure with its source excerpt and explanation when known.
fn reportPlanFailure(err: *std.Io.Writer, sources: *const compiler.SourceSet, e: anyerror, diagnostic: *const compiler.Plan.Diagnostic, color: bool) !void {
    if (diagnostic.len == 0) return err.print("{s}: planning failed: {s}\n", .{ sources.paths[0], @errorName(e) });
    try sources.render(err, diagnostic.location.start, diagnostic.location.end, diagnostic.message(), color);
}

/// One error per operation without a result for some rows, at its source
/// location.
fn reportUndefined(gpa: std.mem.Allocator, err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, counts: []const u64, color: bool) !void {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    for (try compiler.undefined_rows.sites(a, plan, counts)) |site| {
        const op = plan.graph.get(site.op);
        const message = try compiler.undefined_rows.message(a, plan, site);
        try sources.render(err, op.location.start, op.location.end, message, color);
    }
}

/// Requirement instances that hold for no assignment, before solving: their
/// data is missing or false (for example, a bound on an empty sum).
/// Decisions whose bounds no value satisfies (a key of the `var` domain whose
/// body is false or undefined there): the model is infeasible before solving.
fn reportFalseBounds(err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, model: *const compiler.SolverModel, color: bool) !void {
    const limit = 5;
    var count: usize = 0;
    for (model.variables) |variable| {
        if (!(variable.lower > variable.upper) or variable.column != 0) continue;
        count += 1;
        if (count > limit) continue;
        var message: std.Io.Writer.Allocating = .init(std.heap.page_allocator);
        defer message.deinit();
        try message.writer.print("decision {s}(", .{variable.name});
        for (variable.keys, 0..) |key, i| {
            if (i != 0) try message.writer.writeAll(", ");
            switch (key) {
                .string => |text| try message.writer.print("\"{s}\"", .{text}),
                inline else => |value| try message.writer.print("{any}", .{value}),
            }
        }
        try message.writer.writeAll(") has no value that satisfies its bounds: its declaration's body does not hold for these keys, so the model is infeasible");
        const rule = for (plan.rules) |rule| {
            if (rule.target == variable.declaration) break rule;
        } else null;
        if (rule) |r| {
            const location = plan.graph.get(r.root).location;
            try sources.warn(err, location.start, location.end, message.written(), color);
        } else try err.print("warning: {s}\n", .{message.written()});
    }
    if (count > limit) try err.print("warning: {d} more decisions have bounds no value satisfies\n", .{count - limit});
}

fn reportFalseInstances(err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, model: *const compiler.SolverModel, color: bool) !void {
    const limit = 5;
    var count: usize = 0;
    var previous: ?u64 = null;
    for (model.matrix.roots, 0..) |root, row| {
        if (!model.matrix.contradicts(row) or previous == root) continue;
        previous = root;
        count += 1;
        if (count > limit) continue;
        const instance = model.roots[root];
        var message: std.Io.Writer.Allocating = .init(std.heap.page_allocator);
        defer message.deinit();
        try message.writer.print("requirement {s}(", .{instance.name});
        for (instance.keys, 0..) |key, i| {
            if (i != 0) try message.writer.writeAll(", ");
            switch (key) {
                .string => |text| try message.writer.print("\"{s}\"", .{text}),
                inline else => |value| try message.writer.print("{any}", .{value}),
            }
        }
        try message.writer.writeAll(") is false before solving, so the model is infeasible: no assignment of the decisions satisfies it (usually its body reads data or a decision that has no row for this instance, or a comparison is constant and false)");
        const rule = for (plan.rules) |rule| {
            if (rule.target == instance.declaration) break rule;
        } else null;
        if (rule) |r| {
            const location = plan.graph.get(r.root).location;
            try sources.warn(err, location.start, location.end, message.written(), color);
        } else try err.print("warning: {s}\n", .{message.written()});
    }
    if (count > limit) try err.print("warning: {d} more requirement instances are false before solving\n", .{count - limit});
}

/// A change (`insert`, `remove`, `update`) to a recursive relation applies
/// after its fixed point: the relation's own rules do not see it, so it does
/// not flow through the recursion. Usually the input should change.
fn reportRecursiveChanges(err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, air: *const compiler.Air, color: bool) !void {
    for (air.changes) |change| {
        const recursive = for (plan.stages) |stage| {
            if (stage.recursive and std.mem.indexOfScalar(compiler.Plan.RelationId, stage.relations, change.base) != null) break true;
        } else false;
        if (!recursive) continue;
        var buffer: [512]u8 = undefined;
        const name = plan.relations[change.target].name;
        const message = std.fmt.bufPrint(&buffer, "'{s}' is recursive, and changes to it apply after its fixed point: its own rules do not see them, so they do not flow through the recursion; to change what it derives, change the relations it is computed from", .{name}) catch continue;
        const rule = for (plan.rules) |rule| {
            if (rule.target == change.target) break rule;
        } else null;
        if (rule) |r| {
            const location = plan.graph.get(r.root).location;
            try sources.warn(err, location.start, location.end, message, color);
        } else try err.print("warning: {s}\n", .{message});
    }
}

/// A requirement whose selecting part holds for no key tuple constrains
/// nothing, which a requirement rarely means to do (a filter that is always
/// false, data missing).
fn reportEmptyRequirements(err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, model: *const compiler.SolverModel, color: bool) !void {
    for (plan.rules, 0..) |rule, i| {
        if (rule.sink != .requirement or plan.relations[rule.target].expect) continue;
        // A lazy requirement selects its instances after each solve.
        if (plan.relations[rule.target].round) continue;
        const repeated = for (plan.rules[0..i]) |earlier| {
            if (earlier.target == rule.target) break true;
        } else false;
        if (repeated) continue;
        const instances = for (model.roots) |root| {
            if (root.declaration == rule.target) break true;
        } else false;
        if (instances) continue;
        var buffer: [512]u8 = undefined;
        const message = std.fmt.bufPrint(&buffer, "requirement {s} has no instances: nothing satisfies the part that selects them, so it constrains nothing", .{plan.relations[rule.target].name}) catch continue;
        const location = plan.graph.get(rule.root).location;
        try sources.warn(err, location.start, location.end, message, color);
    }
}

/// Big-M coefficients beyond this make a disjunction's relaxation weak and
/// numerically fragile (solvers accept integrality within 1e-5, so an
/// indicator that close to on loosens its rows by `M · 1e-5`).
const large_big_m = 1e6;

/// Warns when a disjunctive requirement needed a large big-M coefficient,
/// at that requirement.
fn reportLargeBigM(err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, model: *const compiler.SolverModel, color: bool) !void {
    const largest = model.largest_big_m;
    if (!(largest.value > large_big_m) or largest.root >= model.roots.len) return;
    const declaration = model.roots[largest.root].declaration;
    var buffer: [512]u8 = undefined;
    const message = std.fmt.bufPrint(&buffer, "requirement {s} needs a big-M of {e:.1} to state its alternatives (its decisions' bounds are wide), which weakens the relaxation and is fragile numerically; tighter bounds in the `var` declarations help", .{ model.roots[largest.root].name, largest.value }) catch return;
    for (plan.rules) |rule| {
        if (rule.target != declaration) continue;
        const location = plan.graph.get(rule.root).location;
        return sources.warn(err, location.start, location.end, message, color);
    }
    try err.print("warning: {s}\n", .{message});
}

/// The failing instances of each `expect`, as errors. True when any
/// expectation fails.
fn reportExpectFailures(err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, model: *const compiler.SolverModel, color: bool) !bool {
    for (model.expect_failures) |failure| {
        var message: std.Io.Writer.Allocating = .init(std.heap.page_allocator);
        defer message.deinit();
        const names = plan.relations[failure.declaration].names;
        const entity: ?[]const u8 = if (plan.relations[failure.declaration].entity) |id| plan.relations[id].name else null;
        try failure.write(&message.writer, names, entity);
        const rule = for (plan.rules) |rule| {
            if (rule.target == failure.declaration) break rule;
        } else null;
        if (rule) |r| {
            const location = plan.graph.get(r.root).location;
            try sources.render(err, location.start, location.end, message.written(), color);
        } else try err.print("error: {s}\n", .{message.written()});
        try failure.writeTable(std.heap.page_allocator, err, names);
    }
    return model.expect_failures.len != 0;
}

/// Requirement instances a what-if's `insert`/`remove` took away: the
/// requirement no longer constrains those keys, which a data change rarely
/// means to do.
fn reportDrops(err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, model: *const compiler.SolverModel, color: bool) !void {
    for (model.drops) |drop| {
        var message: std.Io.Writer.Allocating = .init(std.heap.page_allocator);
        defer message.deinit();
        switch (drop.kind) {
            .instances => {
                try message.writer.print("the changes to '{s}' drop {d} instance{s} of requirement '{s}', so it no longer constrains ", .{ drop.changed, drop.count, if (drop.count == 1) "" else "s", drop.requirement });
                for (drop.samples, 0..) |keys, i| {
                    if (i != 0) try message.writer.writeAll(", ");
                    try message.writer.print("{s}(", .{drop.requirement});
                    for (keys, 0..) |key, k| {
                        if (k != 0) try message.writer.writeAll(", ");
                        switch (key) {
                            .string => |text| try message.writer.print("\"{s}\"", .{text}),
                            inline else => |value| try message.writer.print("{any}", .{value}),
                        }
                    }
                    try message.writer.writeAll(")");
                }
                if (drop.count > drop.samples.len) try message.writer.print(" and {d} more", .{drop.count - drop.samples.len});
            },
            .rows => try message.writer.print("the changes to '{s}' remove {d} of its row{s}, which requirement '{s}' reads through derived relations; some of its instances may be gone", .{ drop.changed, drop.count, if (drop.count == 1) "" else "s", drop.requirement }),
        }
        const rule = for (plan.rules) |rule| {
            if (rule.target == drop.declaration) break rule;
        } else null;
        if (rule) |r| {
            const location = plan.graph.get(r.root).location;
            try sources.warn(err, location.start, location.end, message.written(), color);
        } else try err.print("warning: {s}\n", .{message.written()});
    }
}

/// Reports errors about values in entity-typed columns of
/// data relations that are not keys of their entity: such a row joins no row
/// of the entity, which is usually a typo in the data. Entities the plan
/// does not evaluate are not compared. True when there are any.
fn reportMissingKeys(gpa: std.mem.Allocator, err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, state: *const compiler.Database, color: bool) !bool {
    const evaluated = try gpa.alloc(bool, plan.relations.len);
    defer gpa.free(evaluated);
    @memset(evaluated, false);
    for (plan.stages) |stage| for (stage.relations) |id| {
        evaluated[id] = true;
    };
    var any = false;
    for (plan.relations, 0..) |relation, id| {
        if (!evaluated[id]) continue;
        const groups = try gpa.alloc(compiler.Air.KeyGroup, relation.key_of.len + relation.key_groups.len);
        defer gpa.free(groups);
        var count: usize = 0;
        for (relation.key_of, 0..) |maybe_entity, column| if (maybe_entity) |entity| {
            groups[count] = .{ .column = @intCast(column), .entity = entity };
            count += 1;
        };
        for (relation.key_groups) |group| {
            groups[count] = group;
            count += 1;
        }
        for (groups[0..count]) |group| {
            const entity = group.entity;
            const column = group.column;
            if (!evaluated[entity]) continue;
            const keys = plan.relations[entity].key_columns;
            const columns = try gpa.alloc(u32, keys.len);
            defer gpa.free(columns);
            for (columns, 0..) |*target, i| target.* = column + @as(u32, @intCast(i));
            const missing = try compiler.evaluator.missingKeys(gpa, &state.relations[id], columns, &state.relations[entity], keys) orelse continue;
            defer gpa.free(missing.sample);
            any = true;
            var buffer: [512]u8 = undefined;
            var place: [32]u8 = undefined;
            const columns_text = (if (keys.len == 1) std.fmt.bufPrint(&place, "column {d}", .{column + 1}) else std.fmt.bufPrint(&place, "columns {d} to {d}", .{ column + 1, column + keys.len })) catch continue;
            const message = std.fmt.bufPrint(&buffer, "{d} value{s} in {s} of '{s}' {s} not a key of '{s}', e.g. {s}; {s} no row of it", .{
                missing.count,
                if (missing.count == 1) "" else "s",
                columns_text,
                relation.name,
                if (missing.count == 1) "is" else "are",
                plan.relations[entity].name,
                missing.sample,
                if (missing.count == 1) "it joins" else "they join",
            }) catch continue;
            const rule = for (plan.rules) |rule| {
                if (rule.target == id) break rule;
            } else null;
            if (rule) |r| {
                const location = plan.graph.get(r.root).location;
                try sources.render(err, location.start, location.end, message, color);
            } else try err.print("error: {s}\n", .{message});
        }
    }
    return any;
}

/// Reports errors about values cast to an entity with `as`
/// that are not keys of it (`Air.entity_casts`): the cast has no result for
/// them. True when there are any.
fn reportEntityCasts(gpa: std.mem.Allocator, err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, air: *const compiler.Air, state: *const compiler.Database, color: bool) !bool {
    var any = false;
    for (air.entity_casts) |cast| {
        const evaluated = for (plan.stages) |stage| {
            if (std.mem.indexOfScalar(compiler.Plan.RelationId, stage.relations, cast.report) != null) break true;
        } else false;
        if (!evaluated) continue;
        const keys = plan.relations[cast.entity].key_columns;
        const columns = try gpa.alloc(u32, keys.len);
        defer gpa.free(columns);
        for (columns, 0..) |*column, i| column.* = @intCast(i);
        const missing = try compiler.evaluator.missingKeys(gpa, &state.relations[cast.report], columns, &state.relations[cast.entity], keys) orelse continue;
        defer gpa.free(missing.sample);
        any = true;
        var buffer: [512]u8 = undefined;
        const message = std.fmt.bufPrint(&buffer, "{d} value{s} cast to '{s}' {s} not a key of it, e.g. {s}; the cast has no result for {s}", .{
            missing.count,
            if (missing.count == 1) "" else "s",
            plan.relations[cast.entity].name,
            if (missing.count == 1) "is" else "are",
            missing.sample,
            if (missing.count == 1) "it" else "them",
        }) catch continue;
        try sources.render(err, cast.location.start, cast.location.end, message, color);
    }
    return any;
}

/// Reports errors about reads in the value of an aggregate
/// over a stated domain that have no row for some of its keys
/// (`Air.read_checks`): their contributions would be left out of the total.
/// True when there are any.
fn reportReadChecks(gpa: std.mem.Allocator, err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, air: *const compiler.Air, state: *const compiler.Database, color: bool) !bool {
    var any = false;
    for (air.read_checks) |read| {
        const evaluated = for (plan.stages) |stage| {
            if (std.mem.indexOfScalar(compiler.Plan.RelationId, stage.relations, read.report) != null) break true;
        } else false;
        if (!evaluated) continue;
        const columns = try gpa.alloc(u32, plan.relations[read.check].columns.len);
        defer gpa.free(columns);
        for (columns, 0..) |*column, i| column.* = @intCast(i);
        const missing = try compiler.evaluator.missingKeys(gpa, &state.relations[read.report], columns, &state.relations[read.check], columns) orelse continue;
        defer gpa.free(missing.sample);
        any = true;
        const name = plan.relations[read.relation].name;
        var buffer: [768]u8 = undefined;
        const message = std.fmt.bufPrint(&buffer, "'{s}' has no row for {d} key{s} the aggregate's `in` or `where` ranges, e.g. {s}, so {s} would be left out; give the read a default (`{s}[...] else 0.0`), or drop `in` and `where` to range only the rows it has", .{
            name,
            missing.count,
            if (missing.count == 1) "" else "s",
            missing.sample,
            if (missing.count == 1) "its contribution" else "their contributions",
            name,
        }) catch continue;
        try sources.render(err, read.location.start, read.location.end, message, color);
    }
    return any;
}

/// Literals in formulas used as keys of an entity that are not keys of it
/// (`Air.entity_literals`), such as a misspelled id: the equality or call
/// never holds for them. Warnings only: a literal may be a sentinel on
/// purpose. Skipped for an entity without rows.
fn reportEntityLiterals(err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, air: *const compiler.Air, state: *const compiler.Database, color: bool) !void {
    for (air.entity_literals) |literal| {
        const keys = plan.relations[literal.entity].key_columns;
        if (keys.len != 1) continue;
        const evaluated = for (plan.stages) |stage| {
            if (std.mem.indexOfScalar(compiler.Plan.RelationId, stage.relations, literal.entity) != null) break true;
        } else false;
        if (!evaluated) continue;
        const relation = &state.relations[literal.entity];
        if (relation.row_count == 0) continue;
        const found = for (0..relation.row_count) |row| {
            const value = relation.value(row, keys[0]);
            const same = switch (value) {
                .string => |text| literal.value == .string and std.mem.eql(u8, text, literal.value.string),
                else => std.meta.eql(value, literal.value),
            };
            if (same) break true;
        } else false;
        if (found) continue;
        var buffer: [512]u8 = undefined;
        var shown: [256]u8 = undefined;
        const text = switch (literal.value) {
            .string => |v| std.fmt.bufPrint(&shown, "\"{s}\"", .{v}) catch v,
            inline else => |v| std.fmt.bufPrint(&shown, "{any}", .{v}) catch "?",
        };
        const message = std.fmt.bufPrint(&buffer, "{s} is not a key of '{s}' (a misspelled key?): it matches no row of it", .{ text, plan.relations[literal.entity].name }) catch continue;
        try sources.warn(err, literal.location.start, literal.location.end, message, color);
    }
}

/// The `remove` and `update` declarations (indices into `Air.selections`)
/// that match no row of the relation they change. Owned by `a`.
fn idleChanges(a: std.mem.Allocator, plan: *const compiler.Plan, air: *const compiler.Air, state: *const compiler.Database) ![]const u32 {
    var idle: std.ArrayList(u32) = .empty;
    try idle.ensureTotalCapacity(a, air.selections.len);
    for (air.selections, 0..) |selection, index| {
        const evaluated = for (plan.stages) |stage| {
            if (std.mem.indexOfScalar(compiler.Plan.RelationId, stage.relations, selection.relation) != null) break true;
        } else false;
        if (evaluated and state.relations[selection.relation].row_count == 0) idle.appendAssumeCapacity(@intCast(index));
    }
    return idle.items;
}

/// Warns about each `remove` and `update` that matches no row of the
/// relation it changes (a misspelled key, usually): the what-if then runs
/// the unchanged model without saying so. `idle` is `idleChanges`.
fn reportIdleChanges(err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, air: *const compiler.Air, idle: []const u32, color: bool) !void {
    for (idle) |index| {
        if (index >= air.selections.len) continue;
        const selection = air.selections[index];
        var buffer: [512]u8 = undefined;
        const message = std.fmt.bufPrint(&buffer, "this `{t}` changes nothing: it matches no row of '{s}'{s}", .{
            selection.kind,
            plan.relations[selection.target].name,
            if (selection.kind == .update) " (an update replaces rows by key and never adds one; `insert` adds rows)" else "",
        }) catch continue;
        try sources.warn(err, selection.location.start, selection.location.end, message, color);
    }
}

/// A grounding failure with its explanation; for non-affine models, the
/// construct and why.
/// `failed` is the relation a data-dependent error is about, if known; the
/// error is shown at its definition. `duplicates` are the keyed relations
/// of a `DuplicateKey` failure, each shown at its definition.
fn reportGroundingFailure(err: *std.Io.Writer, sources: *const compiler.SourceSet, plan: *const compiler.Plan, e: anyerror, failed: ?compiler.Plan.RelationId, duplicates: []const compiler.evaluator.Duplicate, color: bool) !void {
    const path = sources.paths[0];
    if (e == error.UnsupportedAffineModel) if (plan.affine.ineligible) |ineligible| {
        var buffer: [512]u8 = undefined;
        const message = std.fmt.bufPrint(&buffer, "Cannot ground this affine model: {s}", .{ineligible.reason}) catch ineligible.reason;
        if (ineligible.op) |op| {
            const location = plan.graph.get(op).location;
            return sources.render(err, location.start, location.end, message, color);
        }
        return err.print("{s}: {s}\n", .{ path, message });
    };
    const reason = switch (e) {
        error.UnresolvedType => "a column's type could not be inferred; add typed data or a typed literal",
        error.ObjectiveNotUnique => "an objective must ground to exactly one value; with this data it has none or several rows",
        error.InexactObjectiveValue => "an integer objective value is too large to be represented exactly as f64",
        error.UnboundedDisjunct => "with this data, an alternative of this requirement (a side of `or`, or a negated comparison) constrains decisions without a finite bound, so no big-M can switch it off; bound those decisions in their `var` declarations",
        error.InexactStrictComparison => "with this data, a strict comparison of this requirement (written, or from negating a comparison) has fractional coefficients or bounds the solver cannot tighten exactly; LP/MIP solvers state only <=, >= and =, so compare integer decisions with integral coefficients, or state the other side with a margin",
        error.TooManyAlternatives => "with this data, an instance of this requirement holds under more than 1024 alternatives (combinations of `or`, negations and witnesses of an `exists`), each a binary decision; split the requirement or key the witnesses",
        error.AmbiguousDecisionBounds => "with this data, a decision of this declaration gets its bounds from several rows with different limits (an implicit 'or' of bounds); make the limit unique per key, e.g. by marking the data's `key` columns, or state which applies, e.g. `v <= min { l for l where limit(k, l) } else 0.0`",
        error.UndefinedOperation => "operations without a result (see above) are errors; guard them (e.g. `c != 0.0 and r = l / c`)",
        error.DuplicateKey => "two rows have the same key, but a relation with `key` columns has one row per key",
        error.MissingKey => "values that are not keys of their entity (see above) are errors",
        error.MissingRead => "reads without a row in an aggregate's domain (see above) are errors",
        error.LazyAlternatives => "an instance of this requirement holds under several alternatives (`or`, `implies`, `not`, or several witnesses of an `exists` over decision values), which a requirement that reads the run's results cannot add between solves; state one conjunction of comparisons",
        else => @errorName(e),
    };
    if (e == error.DuplicateKey and duplicates.len != 0) {
        for (duplicates) |duplicate| {
            var buffer: [512]u8 = undefined;
            const name = plan.relations[duplicate.relation].name;
            // A changed relation's own rows are in `<name>$base`
            // (`Air.changes`): its duplicates come from the changes.
            var base_buffer: [512]u8 = undefined;
            const base_name = std.fmt.bufPrint(&base_buffer, "{s}$base", .{name}) catch "";
            const changed = for (plan.relations) |relation| {
                if (std.mem.eql(u8, relation.name, base_name)) break true;
            } else false;
            const advice = if (changed)
                "its `insert` and `update` declarations give that key different rows: an `insert` of a key the relation has, or two updates of one row; keep one"
            else if (duplicate.count == 1)
                "keep one"
            else
                "keep one per key";
            const prefix = plan.relations[duplicate.relation].read_prefix;
            const message = if (prefix == 0)
                // Read by value (`Plan.Relation.read_prefix`): a key of no columns.
                std.fmt.bufPrint(&buffer, "grounding failed: '{s}' has several rows, but it is read as a value (`{s}`), which needs at most one; keep one, or join its rows with a call, e.g. `exists v {{ {s}(v) and ... }}`", .{ name, name, name }) catch reason
            else if (prefix) |width|
                // Read by a prefix of its columns: a key of them.
                if (duplicate.count == 1)
                    std.fmt.bufPrint(&buffer, "grounding failed: '{s}' has several rows with {s} in its {f}, but `{s}[...]` reads its value by them, which needs at most one row; mark its `key` columns, or join its rows with a call, e.g. `{s}(...)`", .{ name, duplicate.key, FirstColumns{ .count = width }, name, name }) catch reason
                else
                    std.fmt.bufPrint(&buffer, "grounding failed: '{s}' has several rows for {d} values of its {f}, e.g. {s}, but `{s}[...]` reads its value by them, which needs at most one row; mark its `key` columns, or join its rows with a call, e.g. `{s}(...)`", .{ name, duplicate.count, FirstColumns{ .count = width }, duplicate.key, name, name }) catch reason
            else if (duplicate.count == 1)
                std.fmt.bufPrint(&buffer, "grounding failed: '{s}' has two rows with key {s}, but a relation with `key` columns has one row per key; {s}", .{ name, duplicate.key, advice }) catch reason
            else
                std.fmt.bufPrint(&buffer, "grounding failed: '{s}' has {d} keys with several rows, e.g. {s}, but a relation with `key` columns has one row per key; {s}", .{ name, duplicate.count, duplicate.key, advice }) catch reason;
            const rule = for (plan.rules) |rule| {
                if (rule.target == duplicate.relation) break rule;
            } else null;
            if (rule) |r| {
                const location = plan.graph.get(r.root).location;
                try sources.render(err, location.start, location.end, message, color);
            } else try err.print("{s}: {s}\n", .{ path, message });
        }
        return;
    }
    const explained = reason;
    if (failed) |id| for (plan.rules) |rule| {
        if (rule.target != id) continue;
        var buffer: [512]u8 = undefined;
        const message = std.fmt.bufPrint(&buffer, "grounding failed: {s}", .{explained}) catch explained;
        const location = plan.graph.get(rule.root).location;
        return sources.render(err, location.start, location.end, message, color);
    };
    try err.print("{s}: grounding failed: {s}\n", .{ path, explained });
}

fn solve(gpa: std.mem.Allocator, io: std.Io, inputs: *const compiler.Inputs, plan: *const compiler.Plan, config: *const ProjectConfig, artifact: *Artifact, output_sources: []const compiler.Air.ExternalSource, source: compiler.source_map.Source, color: bool, out: *std.Io.Writer, err: *std.Io.Writer) !u8 {
    errdefer artifact.failure("Run failed; see command diagnostics.") catch {};
    const requested = config.objective;
    var rounds: Rounds = .{};
    defer rounds.deinit(gpa);
    var model = (try ground(gpa, io, inputs, plan, output_sources, artifact, source, color, err, &rounds)) orelse return 1;
    defer model.deinit();
    // Only lazy requirements need the evaluation again.
    if (!rounds.active()) rounds.deinit(gpa);
    try reportFalseInstances(err, source.files.?, plan, &model, color);
    try reportFalseBounds(err, source.files.?, plan, &model, color);
    try reportDrops(err, source.files.?, plan, &model, color);
    try reportEmptyRequirements(err, source.files.?, plan, &model, color);
    try reportLargeBigM(err, source.files.?, plan, &model, color);
    if (try reportExpectFailures(err, source.files.?, plan, &model, color)) {
        try artifact.failure("An expectation failed.");
        try err.print("{s}: expectations fail (see above)\n", .{source.files.?.paths[0]});
        return 1;
    }
    artifact.metadata.stage = "objective_selection";
    var chosen: ?compiler.SolverModel.RootIndex = null;
    var objectives: usize = 0;
    for (model.roots, 0..) |root, i| {
        if (root.kind == .requirement) continue;
        objectives += 1;
        if (requested) |name| {
            if (std.mem.eql(u8, name, root.name)) {
                if (chosen != null) {
                    try artifact.failure("Objective name is ambiguous.");
                    try err.print("Objective name is ambiguous: {s}\n", .{name});
                    return 2;
                }
                chosen = @fromBackingInt(@intCast(i));
            }
        } else chosen = @fromBackingInt(@intCast(i));
    }
    if ((requested != null and chosen == null) or (requested == null and objectives > 1)) {
        try artifact.failure(if (requested != null) "Unknown objective." else "Multiple objectives; select one with objective in mica.zon.");
        if (requested) |name| try err.print("Unknown objective: {s}\n", .{name}) else try err.writeAll("Multiple objectives; set .objective in mica.zon (or in a profile).\n");
        try err.writeAll("Available objectives:\n");
        for (model.roots) |root| if (root.kind != .requirement) {
            try err.print("  {s} ({s})\n", .{ root.name, @tagName(root.kind) });
        };
        if (objectives == 0) try err.writeAll("  (none: remove .objective for a feasibility solve)\n");
        return 2;
    }
    var backend = compiler.backend.Instance.init(config.solver, gpa, model.variables.len, err) catch |e| switch (e) {
        error.GurobiUnavailable => {
            try artifact.failure("Gurobi is not installed.");
            try err.writeAll("Gurobi: no libgurobi found; set GUROBI_HOME to the installation (the directory containing lib/).\n");
            return 2;
        },
        error.GurobiEnvironment => {
            try artifact.failure("Gurobi environment failed to start.");
            try err.writeAll("Gurobi: the environment did not start; check the license (GRB_LICENSE_FILE).\n");
            return 2;
        },
        else => return e,
    };
    defer backend.deinit();
    var solver = backend.interface();
    artifact.metadata.stage = "solver_options";
    solver.setOptions(config.solver_options) catch |e| {
        if (e == error.OutOfMemory) return e;
        try artifact.failure("Invalid solver options.");
        try err.print("Invalid {s} options; expected supported name=value assignments.\n", .{solver.info().name});
        return 2;
    };
    if (chosen) |index| artifact.metadata.objective = try artifact.allocator.dupe(u8, model.getRoot(index).name);
    try artifact.solverOptions(solver);
    var values = try gpa.alloc(f64, model.variables.len);
    defer gpa.free(values);
    // One solve, or with lazy requirements one per round: each solution
    // selects their instances, and the model is solved again with the
    // constraint rows they add, until a round adds none.
    var solves: u32 = 0;
    const outcome = while (true) {
        solves += 1;
        artifact.metadata.stage = "solving";
        const solving = compiler.progress.start("Solving", 0);
        const solved = compiler.solve.run(gpa, solver, &model, values, chosen) catch |e| {
            solving.end();
            if (e == error.ValueBeyondSolverRange) return loadFailed(artifact, err, e);
            try artifact.failure(@errorName(e));
            try err.print("Solver failed: {s}\n", .{@errorName(e)});
            return 1;
        };
        solving.end();
        // Without a solution nothing is selected: the run ends as solved.
        if (!rounds.active() or !solved.result.has_primal) break solved;
        artifact.metadata.stage = "grounding";
        const added = (try nextRound(gpa, plan, &rounds, &model, values, solved.result, solves, artifact, source, color, err)) orelse return 1;
        if (added == 0) break solved;
        try err.print("Solve {d}: lazy requirements add {d} constraint row{s}\n", .{ solves, added, if (added == 1) "" else "s" });
        if (solves >= config.max_rounds) {
            try artifact.failure("Lazy requirements still add constraint rows at the round limit.");
            try err.print("Lazy requirements still add constraint rows after {d} solve{s} (max_rounds in mica.zon), so the last solution does not satisfy them.\n", .{ solves, if (solves == 1) "" else "s" });
            return 1;
        }
        var failed: ?compiler.Plan.RelationId = null;
        const next = compiler.model_builder.build(gpa, plan, &rounds.state.?, &rounds.grounding.?, .{ .failed = &failed, .lazy = &rounds.lazy.? }) catch |e| {
            if (e == error.OutOfMemory) return e;
            try artifact.failure(@errorName(e));
            try reportGroundingFailure(err, source.files.?, plan, e, failed, &.{}, color);
            return 1;
        };
        model.deinit();
        model = next;
        // Roots are numbered again: the objective is found by its name.
        if (chosen != null) chosen = for (model.roots, 0..) |root, i| {
            if (root.kind != .requirement and std.mem.eql(u8, root.name, artifact.metadata.objective.?)) break @fromBackingInt(@intCast(i));
        } else unreachable;
        if (model.variables.len != values.len) {
            // An added instance brought indicator columns along.
            values = try gpa.realloc(values, model.variables.len);
            backend.deinit();
            backend = try compiler.backend.Instance.init(config.solver, gpa, model.variables.len, err);
            solver = backend.interface();
            try solver.setOptions(config.solver_options);
            try artifact.solverOptions(solver);
        }
    };
    // The solver holds the whole model it solved.
    if (config.solver_files.model) |format| try artifact.solverModel(solver, format);
    const result = outcome.result;
    var metrics: std.ArrayList(compiler.run_results.Results.Metric) = .empty;
    defer metrics.deinit(gpa);
    if (result.has_primal) {
        try metrics.append(gpa, .{ .name = "verification_violations", .value = @floatFromInt(outcome.verification.violations) });
        if (outcome.verification.dual_violations) |count| try metrics.append(gpa, .{ .name = "verification_dual_violations", .value = @floatFromInt(count) });
    }
    if (rounds.active()) try metrics.append(gpa, .{ .name = "rounds", .value = @floatFromInt(solves) });
    if (config.solver_files.solution and result.has_primal) try artifact.solverSolution(solver);
    // An infeasible run saves its diagnosis, so queries never recompute it.
    var conflict: ?compiler.Conflict = null;
    defer if (conflict) |*found| found.deinit(gpa);
    if (result.status == compiler.Solver.Status.infeasible) {
        artifact.metadata.stage = "diagnosis";
        const diagnosing = compiler.progress.start("Diagnosing infeasibility", 0);
        defer diagnosing.end();
        conflict = compiler.Conflict.analyze(gpa, &model, solver.vtable.diagnostics) catch |e| {
            try artifact.failure(@errorName(e));
            try err.print("Infeasibility diagnosis failed: {s}\n", .{@errorName(e)});
            return 1;
        };
    }
    // Lives until the outputs and the diagnosis below are written.
    var run_arena = std.heap.ArenaAllocator.init(gpa);
    defer run_arena.deinit();
    const solved: compiler.run_results.Run = .{
        .model = &model,
        .selected = chosen,
        .result = result,
        .values = values,
        .diagnosis = if (conflict) |*found| compiler.run_results.diagnosis(found) else null,
        .sources = try compiler.source_map.entries(run_arena.allocator(), source),
        .metrics = metrics.items,
    };
    if (artifact.results) |results_path| {
        artifact.metadata.stage = "saving";
        const saving = compiler.progress.start("Saving results", 0);
        defer saving.end();
        compiler.run_results.save(gpa, io, results_path, solved) catch |e| {
            try artifact.failure(@errorName(e));
            try err.print("Could not save results to {s}: {s}\n", .{ results_path, @errorName(e) });
            return 1;
        };
        try err.print("Results: {s}\n", .{results_path});
    }
    const label = compiler.Solver.statusName(result.status);
    artifact.metadata.solver_status = result.status;
    artifact.metadata.objective_value = result.objective;
    artifact.metadata.stage = "complete";
    try artifact.finish(label);
    try err.print("Status: {s} ({s} {d})\n", .{ label, result.backend.name, result.status });
    if (rounds.active()) try err.print("Solves: {d}\n", .{solves});
    try err.writeAll(solutionLine(result.status, result.has_primal));
    if (chosen) |index| {
        const root = model.getRoot(index);
        try err.print("Objective: {s} ({s})\n", .{ root.name, @tagName(root.kind) });
        if (result.status == compiler.Solver.Status.unbounded) {
            try err.writeAll("Objective value: unbounded\n");
        } else if (result.objective) |value| try err.print("Objective value: {d}\n", .{value}) else try out.writeAll("Objective value: none (no feasible solution)\n");
    } else try err.writeAll("Objective: feasibility\n");
    if (conflict) |found| {
        const instances = countTrue(found.affected);
        switch (found.method) {
            .constant_contradiction, .bound_propagation, .lp_certificate => try err.print("Conflict: {d} requirement instance{s} ({s}).\n", .{ instances, if (instances == 1) "" else "s", found.method.label() }),
            .integrality => try err.writeAll("Conflict: the LP relaxation is feasible; integrality makes the model infeasible.\n"),
            .none => try err.print("Conflict: none found; {s}.\n", .{found.note orelse "no step proved infeasibility"}),
        }
        // A run kept in memory cannot be evaluated later: it explains itself.
        if (artifact.results != null) try err.writeAll("Explain it with: mica query solution::diagnosis\n");
    }
    if (result.best_bound) |bound| try err.print("Best bound: {d}\n", .{bound});
    if (result.mip_gap) |gap| try err.print("MIP gap: {d}%\n", .{gap * 100});
    if (artifact.results == null) if (conflict) |found| {
        try err.writeByte('\n');
        try compiler.diagnosis.write(run_arena.allocator(), solved.sources, err, &model, .{
            .certificate = if (found.method == .lp_certificate) found.certificate else null,
            .integrality = found.method == .integrality,
            .note = found.note,
        });
    };
    var status: u8 = if (result.succeeded()) 0 else 1;
    // Outputs and expectations are evaluated after the last solve, whatever
    // its outcome: a run without a solution has no decision values, but
    // `solution::` relations.
    if (source.air.output_count != 0 or source.air.after_solve.len != 0) {
        // Separates the summary from the outputs on a terminal, not in
        // standard output.
        try err.writeByte('\n');
        if (!try evaluateOutputs(gpa, io, artifact, solved, plan, source, color, out, err) and status == 0) status = 1;
    }
    return status;
}

/// Prints the model's outputs over the run just solved, and reports its
/// expectations that fail after solving: from its saved files, also written
/// as CSV to `outputs/`, or from `solved` for a run kept in memory. False
/// after an output or an expectation failed.
fn evaluateOutputs(gpa: std.mem.Allocator, io: std.Io, artifact: *const Artifact, solved: compiler.run_results.Run, plan: *const compiler.Plan, source: compiler.source_map.Source, color: bool, out: *std.Io.Writer, err: *std.Io.Writer) !bool {
    const sources = source.files.?;
    // Grounding reported these operations without a result already.
    const reported = try gpa.alloc(usize, artifact.metadata.undefined_rows.len);
    defer gpa.free(reported);
    for (reported, artifact.metadata.undefined_rows) |*offset, pair| offset.* = plan.graph.get(@intCast(pair[0])).location.start;
    const request: compiler.query.Request = .{
        .model = sources.text,
        .model_path = source.path,
        .model_diagnostics = .{ .context = sources, .render = renderModelDiagnostic },
        .mode = .outputs,
        .output_dir = if (artifact.directory != null) try artifact.filePath("outputs") else null,
        .color = color,
        .reported = reported,
    };
    if (artifact.results) |results_path| return compiler.query.run(gpa, io, .{ .results = results_path }, request, out, err);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const results = try compiler.run_results.fromRun(arena.allocator(), solved);
    return compiler.query.evaluate(gpa, io, .{ .results = &results, .inputs = null }, request, out, err);
}

/// The `Solution:` line of a run summary.
fn solutionLine(status: i32, has_primal: bool) []const u8 {
    const unbounded = "Solution: none: the objective is unbounded, it improves without limit. A decision it rewards usually lacks a bound (decisions are free by default)";
    if (status == compiler.Solver.Status.unbounded)
        return if (has_primal) unbounded ++ "; the saved values are one feasible assignment, not an optimum.\n" else unbounded ++ ".\n";
    if (!has_primal) return "Solution: no feasible solution found.\n";
    return if (status == compiler.Solver.Status.optimal) "Solution: optimal\n" else "Solution: feasible (not proven optimal)\n";
}

fn renderModelDiagnostic(context: *const anyopaque, err: *std.Io.Writer, start: usize, end: usize, message: []const u8, kind: compiler.query.ModelDiagnostics.Kind, color: bool) anyerror!void {
    const sources: *const compiler.SourceSet = @ptrCast(@alignCast(context));
    switch (kind) {
        .warning => try sources.warn(err, start, end, message, color),
        .err, .note => try sources.label(err, start, end, message, color, kind == .note),
    }
}

/// What grounding leaves for the later solves of a run with lazy
/// requirements (`Plan.Relation.round`): the evaluated relations with the
/// input snapshot they read, the grounding their rows refer to, the results
/// relations each solve fills, and the lazy requirements' instances so far.
/// `ground` fills it; for any other model it is released before solving.
const Rounds = struct {
    snapshot: ?compiler.DatabaseFile = null,
    state: ?compiler.Database = null,
    grounding: ?compiler.Grounding = null,
    results: ?compiler.RoundResults = null,
    lazy: ?compiler.model_builder.Lazy = null,

    /// Whether the model has a lazy requirement, and the evaluation is kept.
    fn active(self: *const Rounds) bool {
        return if (self.lazy) |lazy| lazy.pools.len != 0 else false;
    }

    fn deinit(self: *Rounds, gpa: std.mem.Allocator) void {
        if (self.lazy) |*lazy| lazy.deinit(gpa);
        if (self.results) |*results| results.deinit(gpa);
        if (self.grounding) |*grounding| grounding.deinit();
        if (self.state) |*state| state.deinit(gpa);
        if (self.snapshot) |*file| file.deinit();
        self.* = .{};
    }
};

/// After a solve of a model with lazy requirements: evaluates what reads the
/// run's results over `values`, the solution of `model`, and adds the
/// instances the lazy requirements select to `rounds.lazy`. Returns how many
/// constraint rows they add that the model does not have (0: the fixed
/// point); null after reporting a failure, which is recorded in the artifact.
fn nextRound(gpa: std.mem.Allocator, plan: *const compiler.Plan, rounds: *Rounds, model: *const compiler.SolverModel, values: []const f64, result: compiler.Solver.Result, solves: u32, artifact: *Artifact, source: compiler.source_map.Source, color: bool, err: *std.Io.Writer) !?usize {
    assert(rounds.active() and result.has_primal);
    const state = &rounds.state.?;
    const grounding = &rounds.grounding.?;
    try rounds.results.?.fill(gpa, plan, .{
        .model = model,
        .values = values,
        .objective = result.objective,
        .status = compiler.Solver.statusName(result.status),
        .round = solves,
    });
    const undefined_rows = try gpa.alloc(u64, plan.graph.operators.len);
    defer gpa.free(undefined_rows);
    @memset(undefined_rows, 0);
    var failed: ?compiler.Plan.RelationId = null;
    var duplicates: std.ArrayList(compiler.evaluator.Duplicate) = .empty;
    defer {
        for (duplicates.items) |duplicate| gpa.free(duplicate.key);
        duplicates.deinit(gpa);
    }
    const added = blk: {
        compiler.evaluator.executeRound(gpa, plan, state, .{ .grounding = grounding, .undefined_rows = undefined_rows, .failed = &failed, .duplicates = &duplicates }) catch |e| break :blk e;
        try reportUndefined(gpa, err, source.files.?, plan, undefined_rows, color);
        if (compiler.undefined_rows.total(undefined_rows) != 0) {
            failed = null;
            break :blk error.UndefinedOperation;
        }
        // What grounding checks of the data holds for what the results
        // define, too.
        const missing_keys = try reportMissingKeys(gpa, err, source.files.?, plan, state, color);
        const missing_casts = try reportEntityCasts(gpa, err, source.files.?, plan, source.air, state, color);
        const missing_reads = try reportReadChecks(gpa, err, source.files.?, plan, source.air, state, color);
        if (missing_keys or missing_casts) break :blk error.MissingKey;
        if (missing_reads) break :blk error.MissingRead;
        break :blk compiler.model_builder.absorb(gpa, plan, state, grounding, .{ .failed = &failed }, &rounds.lazy.?);
    };
    return added catch |e| {
        if (e == error.OutOfMemory) return e;
        try artifact.failure(@errorName(e));
        try reportGroundingFailure(err, source.files.?, plan, e, failed, duplicates.items, color);
        return null;
    };
}

/// Snapshot the external sources the plan reads (and those only outputs
/// read) into `inputs.db` (connectors are used only for that), then ground.
/// Null after reporting a failure, which is recorded in the artifact.
fn ground(gpa: std.mem.Allocator, io: std.Io, inputs: *const compiler.Inputs, plan: *const compiler.Plan, output_sources: []const compiler.Air.ExternalSource, artifact: *Artifact, source: compiler.source_map.Source, color: bool, err: *std.Io.Writer, rounds: *Rounds) !?compiler.SolverModel {
    if (plan.affine.ineligible) |ineligible| {
        try artifact.failure(ineligible.reason);
        try reportGroundingFailure(err, source.files.?, plan, error.UnsupportedAffineModel, null, &.{}, color);
        return null;
    }
    artifact.metadata.stage = "snapshot";
    const plan_sources = try compiler.external.sources(gpa, plan);
    const sources = try compiler.external.appendSources(gpa, plan_sources, output_sources);
    defer compiler.external.freeSources(gpa, sources);
    // A run kept in memory has no external sources (`Artifact.memory`), so
    // there is nothing to snapshot.
    assert(rounds.state == null);
    if (artifact.directory != null) {
        const inputs_path = try artifact.filePath("inputs.db");
        var diagnostic: compiler.external.Diagnostic = .{};
        inputs.snapshot(gpa, sources, inputs_path, &diagnostic) catch |e| {
            if (e == error.OutOfMemory) return e;
            try artifact.failure(@errorName(e));
            if (diagnostic.message.len != 0) {
                try err.print("Input snapshot failed: {f}\n", .{diagnostic});
            } else try err.print("Input snapshot failed: {s}\n", .{@errorName(e)});
            return null;
        };
        rounds.snapshot = try compiler.DatabaseFile.open(gpa, io, inputs_path);
    } else assert(sources.len == 0);
    artifact.metadata.stage = "grounding";
    rounds.state = compiler.Database.init(gpa, plan) catch |e| {
        if (e == error.OutOfMemory) return e;
        try artifact.failure(@errorName(e));
        try err.print("Grounding failed: {s}\n", .{@errorName(e)});
        return null;
    };
    const state = &rounds.state.?;
    if (rounds.snapshot) |*file| try state.attach(gpa, plan, file, null);
    rounds.grounding = try compiler.Grounding.init(gpa);
    const grounding = &rounds.grounding.?;
    // No solve yet: the results a model reads have no rows.
    rounds.results = try compiler.RoundResults.init(gpa, plan, state);
    rounds.lazy = try compiler.model_builder.Lazy.init(gpa, plan);
    const lazy = &rounds.lazy.?;
    const undefined_rows = try gpa.alloc(u64, plan.graph.operators.len);
    defer gpa.free(undefined_rows);
    @memset(undefined_rows, 0);
    var failed: ?compiler.Plan.RelationId = null;
    var duplicates: std.ArrayList(compiler.evaluator.Duplicate) = .empty;
    defer {
        for (duplicates.items) |duplicate| gpa.free(duplicate.key);
        duplicates.deinit(gpa);
    }
    const evaluated = blk: {
        const progress = compiler.progress.start("Grounding", 0);
        defer progress.end();
        compiler.evaluator.execute(gpa, plan, state, .{ .grounding = grounding, .undefined_rows = undefined_rows, .failed = &failed, .duplicates = &duplicates }) catch |e| break :blk e;
        try reportUndefined(gpa, err, source.files.?, plan, undefined_rows, color);
        try recordUndefined(artifact, undefined_rows);
        if (compiler.undefined_rows.total(undefined_rows) != 0) {
            // An operation without a result fails the comparison that reads
            // it, so an expectation can fail at the same row: report those too.
            if (compiler.model_builder.build(gpa, plan, state, grounding, .{ .failed = &failed })) |built| {
                var partial = built;
                defer partial.deinit();
                _ = try reportExpectFailures(err, source.files.?, plan, &partial, color);
            } else |e| if (e == error.OutOfMemory) return e;
            failed = null;
            break :blk error.UndefinedOperation;
        }
        const missing_keys = try reportMissingKeys(gpa, err, source.files.?, plan, state, color);
        const missing_casts = try reportEntityCasts(gpa, err, source.files.?, plan, source.air, state, color);
        const missing_reads = try reportReadChecks(gpa, err, source.files.?, plan, source.air, state, color);
        if (missing_keys or missing_casts) break :blk error.MissingKey;
        if (missing_reads) break :blk error.MissingRead;
        try reportEntityLiterals(err, source.files.?, plan, source.air, state, color);
        artifact.metadata.idle_changes = try idleChanges(artifact.allocator, plan, source.air, state);
        try reportIdleChanges(err, source.files.?, plan, source.air, artifact.metadata.idle_changes, color);
        // The instances lazy requirements select without a solution.
        _ = compiler.model_builder.absorb(gpa, plan, state, grounding, .{ .failed = &failed }, lazy) catch |e| break :blk e;
        break :blk compiler.model_builder.build(gpa, plan, state, grounding, .{ .failed = &failed, .lazy = lazy });
    };
    const model = evaluated catch |e| {
        if (e == error.OutOfMemory) return e;
        try artifact.failure(@errorName(e));
        try reportGroundingFailure(err, source.files.?, plan, e, failed, duplicates.items, color);
        return null;
    };
    artifact.metadata.drops = try dupeDrops(artifact.allocator, model.drops);
    return model;
}

/// Sparse (operator, rows) pairs of `counts`, for `Metadata.undefined_rows`.
fn recordUndefined(artifact: *Artifact, counts: []const u64) !void {
    var pairs: std.ArrayList([2]u64) = .empty;
    for (counts, 0..) |count, op| if (count != 0) try pairs.append(artifact.allocator, .{ op, count });
    artifact.metadata.undefined_rows = pairs.items;
}

/// A deep copy of `drops` in `a`.
fn dupeDrops(a: std.mem.Allocator, drops: []const compiler.SolverModel.Drop) ![]const compiler.SolverModel.Drop {
    const copy = try a.alloc(compiler.SolverModel.Drop, drops.len);
    for (copy, drops) |*to, from| {
        const samples = try a.alloc([]const compiler.Value, from.samples.len);
        for (samples, from.samples) |*sample, keys| {
            const values = try a.alloc(compiler.Value, keys.len);
            for (values, keys) |*value, key| value.* = switch (key) {
                .string => |text| .{ .string = try a.dupe(u8, text) },
                else => key,
            };
            sample.* = values;
        }
        to.* = .{ .declaration = from.declaration, .requirement = try a.dupe(u8, from.requirement), .changed = try a.dupe(u8, from.changed), .kind = from.kind, .count = from.count, .samples = samples };
    }
    return copy;
}

fn loadFailed(artifact: *Artifact, err: *std.Io.Writer, e: anyerror) !u8 {
    try artifact.failure(@errorName(e));
    if (e == error.ValueBeyondSolverRange) {
        try err.print("Solver lowering failed: a bound or coefficient of magnitude 1e20 or more cannot be passed to HiGHS, which reads such values as infinite\n", .{});
    } else try err.print("Solver lowering failed: {s}\n", .{@errorName(e)});
    return 1;
}

fn countTrue(flags: []const bool) usize {
    var count: usize = 0;
    for (flags) |flag| count += @intFromBool(flag);
    return count;
}

/// "first column" or "first 3 columns", for a message about a prefix read.
const FirstColumns = struct {
    count: u32,

    pub fn format(self: FirstColumns, w: *std.Io.Writer) std.Io.Writer.Error!void {
        if (self.count == 1) return w.writeAll("first column");
        try w.print("first {d} columns", .{self.count});
    }
};
