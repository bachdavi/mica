//! The command line: one variant per command, with its options and help
//! text, as `Flags` parses it (see `Flags.zig`).
const std = @import("std");
const format = @import("../language/format.zig");
const Flags = @import("../Flags.zig");
const snaptest = @import("../testing/snaptest.zig");

/// Compiler stages `mica build --dump` prints.
pub const Dump = enum { air, plan };

pub const Command = union(enum) {
    pub const help = usage;
    version: struct {
        pub const help = "mica version - print the Mica version and Git commit\n";
    },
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
        jsonl: bool = false,
        @"--": void = {},
        file: []const u8,
    },
    clean: struct {
        pub const help =
            \\NAME
            \\    mica clean - delete saved runs
            \\
            \\SYNOPSIS
            \\    mica clean [--artifacts] [--failed] [--keep <n>]
            \\
            \\DESCRIPTION
            \\    Remove completed runs and their artifacts, then compact
            \\    .mica/mica.db. Running executions are skipped.
            \\
            \\OPTIONS
            \\    --artifacts
            \\        Delete run directories only. Published snapshots stay queryable.
            \\
            \\    --failed
            \\        Delete failed runs.
            \\
            \\    --keep <n>
            \\        Keep only the newest n runs (after deleting failed runs with
            \\        --failed). Set keep_runs in mica.zon to do this after
            \\        every run.
            \\
        ;
        artifacts: bool = false,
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
            \\        Compact the database after pruning if no other writer is active.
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
    explain: Explain,
    runs: struct {
        pub const help =
            \\NAME
            \\    mica runs - list saved runs or show one
            \\
            \\SYNOPSIS
            \\    mica runs [--status <status>] [--profile <name>] [--jsonl]
            \\    mica runs [--jsonl] <id|latest>
            \\    mica runs --relations [--jsonl] [id|latest]
            \\    mica runs --storage [--jsonl]
            \\
            \\DESCRIPTION
            \\    List project runs, oldest first: run ID, UTC start
            \\    time, profile, status, objective, elapsed time, and model files.
            \\    The latest attempt is last. Query uses the highest published ID.
            \\    A run interrupted by a crash or killed process is stopped;
            \\    one still in progress is running.
            \\
            \\    With a run ID, show that run: settings, solver options that
            \\    differ from the defaults, outcome, model files, databases, CSV
            \\    files, and the files in its directory.
            \\
            \\OPTIONS
            \\    --status <status>
            \\        List only runs with this status, e.g. optimal, infeasible,
            \\        failed, running, or stopped.
            \\
            \\    --profile <name>
            \\        List only runs made with this profile.
            \\
            \\    --relations
            \\        Show persisted relations, their original run IDs, rows,
            \\        bytes and reuse. Defaults to the latest published run.
            \\
            \\    --storage
            \\        Count shared and unreferenced bytes across all snapshots.
            \\
            \\    --jsonl
            \\        Print one JSON object per run, relation or storage report.
            \\
            \\SEE ALSO
            \\    mica query --run <id>
            \\    mica query --baseline <id> solution::domainChange
            \\
        ;
        status: ?[]const u8 = null,
        relations: bool = false,
        storage: bool = false,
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
    fmt: format.Options,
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

    pub const Run = struct {
        pub const help = run_usage;
        profile: ?[]const u8 = null,
    };
    pub const Explain = struct {
        pub const help =
            \\NAME
            \\    mica explain - inspect a saved model, solution or alternative
            \\
            \\SYNOPSIS
            \\    mica explain [options] [target]
            \\    mica explain --resolve <condition>
            \\
            \\    Give a declaration, a literal-key instance, a Mica expression or
            \\    infeasibility. Quote expressions to protect them from the shell.
            \\    Without a target, enter one per line until quit or EOF.
            \\
            \\OPTIONS
            \\    --run <id|path>       Select a saved run (default: latest).
            \\    --baseline <id|path>  Compare with another run.
            \\    --view grouped        Total solver terms by decision name.
            \\    --view source         Evaluate source calculations instead of terms.
            \\    --limit <n>           Items per collection (default 10, maximum 100).
            \\    --depth <n>           Expansion depth (default 2, range 0..16).
            \\    --jsonl               One JSON object per successful question.
            \\    --resolve             Solve one condition using the saved backend's
            \\                          defaults and saved inputs. No baseline.
            \\
            \\EXAMPLES
            \\    mica explain plan::profit --view grouped
            \\    mica explain 'plan::capacity["A"]'
            \\    mica explain 'plan::make["A", 1] >= 10' --resolve
            \\
        ;
        run: ?[]const u8 = null,
        baseline: ?[]const u8 = null,
        limit: u16 = 10,
        depth: u8 = 2,
        view: ?enum { grouped, source } = null,
        jsonl: bool = false,
        resolve: bool = false,
        @"--": void = {},
        target: ?[]const u8 = null,

        pub const max_nodes = 100;

        pub fn invalid(o: Explain) ?[]const u8 {
            if (o.limit == 0 or o.limit > max_nodes) return "--limit must be between 1 and 100.";
            if (o.depth > 16) return "--depth must be between 0 and 16.";
            if (o.resolve and o.target == null) return "--resolve requires a condition on the command line.";
            if (o.resolve and o.baseline != null) return "Choose either --resolve or --baseline.";
            return null;
        }
    };
    pub const Query = struct {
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

        pub fn invalid(o: Query) ?[]const u8 {
            const code = o.expr != null or o.file != null;
            if ((o.expr != null and o.file != null) or (o.list and o.describe) or (code and (o.list or o.describe)))
                return "Choose one of --list, --describe, --expr or --file.";
            if (code and o.names.len != 0) return "Give relation names or a query, not both.";
            if (o.describe and o.names.len != 1) return "--describe needs one relation name.";
            if (o.jsonl and o.csv) return "Choose either --jsonl or --csv.";
            if (o.csv and !code and (o.list or o.describe or o.names.len != 1)) return "--csv needs a single table.";
            if (o.jsonl and !code and !o.list and o.names.len == 0) return "The run overview is text only. Try --list --jsonl.";
            return null;
        }
    };
};

const usage =
    \\NAME
    \\    mica - solve optimization models written in Mica
    \\
    \\SYNOPSIS
    \\    mica <command> [options]
    \\
    \\PROJECT
    \\    init                Create a project in the current directory.
    \\    build               Check the model without solving it.
    \\    build run           Solve the model and save its results.
    \\    run <file>          Solve one file without a project; save nothing.
    \\    fmt                 Format Mica source files.
    \\    config              Show the effective project settings.
    \\
    \\SAVED RESULTS (latest by default)
    \\    query [relation]    Inspect a run or print a table.
    \\    explain [target]    Explain a decision, constraint or expression.
    \\    runs [<id>]         List saved runs, or show one.
    \\    clean               Delete saved runs.
    \\
    \\REFERENCE
    \\    docs                Read the Mica quick reference; --full for details.
    \\    skill               Print the bundled agent skill.
    \\    version             Print the Mica version and Git commit.
    \\
    \\Run 'mica <command> --help' for options and examples.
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
    \\    mica run [--objective <name>] [--jsonl] <file>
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
    \\    --jsonl
    \\        Print the outputs as JSON lines: one object per row, its
    \\        output's name under "relation", as mica query --jsonl does.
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
    \\    (run ID, model size, status, objective, phase timings) and
    \\    diagnostics go to standard error.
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
    \\    .mica/mica.db
    \\        Project snapshots: model, metadata, inputs, results and diagnosis.
    \\    .mica/runs/<run-id>/
    \\        metadata.json, outputs/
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
    \\
    \\DESCRIPTION
    \\    Explore a run without solving again. With nothing to evaluate,
    \\    show status, objective, counts, and next steps. Relation names
    \\    print whole tables and may omit the model:: prefix.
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
    \\        output shipped { for ... { w, s, n } }. Column names come from the
    \\        output's projection.
    \\
    \\    --file <path>
    \\        Read the Mica to evaluate from a file.
    \\
    \\OPTIONS
    \\    --run <id|path>
    \\        Select a run ID or project database path (default: highest
    \\        published ID).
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
    \\    mica query --expr 'output taken { for k in model::take { k } }'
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

/// Parses `args` as `mica` does; the command, or the error and what was
/// reported, on one line.
fn parseForTest(args: []const []const u8, log: *std.Io.Writer) !void {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    var diagnostics: std.Io.Writer.Allocating = .init(arena.allocator());
    var flags: Flags = .{ .arena = arena.allocator(), .args = args, .diagnostics = &diagnostics.writer };
    if (flags.parse(Command)) |command| switch (command) {
        .build => |step| switch (step) {
            .check => |options| try log.print("build check: profile {?s}, dump {?t}\n", .{ options.profile, options.dump }),
            .run => |options| try log.print("build run: profile {?s}\n", .{options.profile}),
        },
        .run => |options| try log.print("run {s}: objective {?s}, jsonl {}\n", .{ options.file, options.objective, options.jsonl }),
        .query => |options| {
            try log.print("query: run {?s}, expr {?s}, csv {}, names", .{ options.run, options.expr, options.csv });
            for (options.names) |name| try log.print(" {s}", .{name});
            try log.writeByte('\n');
        },
        .clean => |options| try log.print("clean: failed {}, keep {?d}\n", .{ options.failed, options.keep }),
        .fmt => |options| try log.print("fmt: check {}, {d} paths\n", .{ options.check, options.paths.len }),
        else => |other| try log.print("{t}\n", .{other}),
    } else |e| {
        // The help's name line, e.g. `mica query - query a saved run`.
        var lines = std.mem.splitScalar(u8, flags.help, '\n');
        _ = lines.next();
        const help = std.mem.trim(u8, lines.next() orelse "", " ");
        try log.print("{t} (help: {s}, command words: {d}): {s}", .{ e, help, flags.command_len, diagnostics.written() });
        if (e == error.Help) try log.writeByte('\n');
    }
}

test "commands parse their options and arguments, with build check by default" {
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    const cases = [_][]const []const u8{
        &.{"build"},
        &.{ "build", "--dump", "plan" },
        &.{ "build", "run", "--profile", "quick" },
        &.{ "run", "--objective", "cost", "model.mica" },
        &.{ "query", "--run", "1-0", "plan", "ship" },
        &.{ "query", "--csv", "--", "--odd" },
        &.{ "clean", "--failed", "--keep", "3" },
        &.{ "fmt", "--check", "a.mica", "b.mica" },
        &.{"init"},
        &.{ "query", "--help" },
        &.{ "clean", "--keep", "many" },
        &.{"solve"},
        &.{ "build", "--dump", "core" },
    };
    for (cases) |args| try parseForTest(args, &log.writer);
    try snaptest.snap(@src(),
        \\build check: profile null, dump null
        \\build check: profile null, dump plan
        \\build run: profile quick
        \\run model.mica: objective cost, jsonl false
        \\query: run 1-0, expr null, csv false, names plan ship
        \\query: run null, expr null, csv true, names --odd
        \\clean: failed true, keep 3
        \\fmt: check true, 2 paths
        \\init
        \\Help (help: mica query - query a saved run in Mica, command words: 1): 
        \\InvalidArguments (help: mica clean - delete saved runs, command words: 1): Invalid value: many
        \\InvalidArguments (help: mica - solve optimization models written in Mica, command words: 0): Unknown command: solve
        \\InvalidArguments (help: mica build - check a model, or run a build step, command words: 1): Invalid value: core
        \\
    ).diff(log.written());
}
