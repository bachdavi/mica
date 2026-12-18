//! The command line: one variant per command, with its options and help
//! text, as `Flags` parses it (see `Flags.zig`).
const std = @import("std");
const format = @import("../language/format.zig");
const Flags = @import("../Flags.zig");
const snaptest = @import("../testing/snaptest.zig");

/// Compiler stages `mica check --dump` prints.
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
            \\    project is named after the directory. Existing files are preserved. Run the starter with mica run.
            \\
            \\FILES
            \\    src/model.mica    Default model entry point.
            \\    mica.zon         Model, external data, objective, solver, and options.
            \\
        ;
    },
    check: struct {
        pub const help = check_usage;
        profile: ?[]const u8 = null,
        dump: ?Dump = null,
    },
    run: struct {
        pub const help = run_usage;
        profile: ?[]const u8 = null,
        objective: ?[]const u8 = null,
        jsonl: bool = false,
        @"--": void = {},
        file: ?[]const u8 = null,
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
            \\    Print where mica.zon is and the settings check and run would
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
            \\        Select one of several objectives by its fully qualified name.
            \\        Override with mica run --objective. No objective means feasibility.
            \\
            \\    .solver = .highs
            \\        Solver backend: .highs or .gurobi. Gurobi requires an installed,
            \\        licensed copy, found via GUROBI_HOME or its default directory.
            \\
            \\    .warm_start = true
            \\        Offer the last compatible saved assignment as a hint. The
            \\        solver runs again and writes a new solution every time.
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
            \\        Draw live progress on standard error while run and query
            \\        work. Off by default. Independently, each run records its
            \\        progress as JSON lines in spans.jsonl in its run directory
            \\        (and each query in query_spans.jsonl there): one begin and
            \\        one end event per step, written as they happen, so
            \\        tail -f shows what a long run is doing.
            \\
            \\    .profiles = .{ .{ .name = "quick", ... }, ... }
            \\        Named overrides of model, external (each of duckdb and csv
            \\        replaces its list), objective, solver, warm_start, solver_options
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
            \\    mica skill - print or install a bundled agent skill
            \\
            \\SYNOPSIS
            \\    mica skill [mica|explain]
            \\    mica skill [mica|explain] --install [--local] [--agent claude|codex|opencode]
            \\
            \\DESCRIPTION
            \\    Print the general Mica skill (default) or the /explain skill
            \\    for investigating saved runs. Both are embedded in the binary.
            \\    --install writes or updates the skill under your home directory.
            \\    --local installs under the current directory instead.
            \\    Claude Code (default): .claude/skills. Codex: .agents/skills.
            \\    OpenCode: .config/opencode (.opencode locally), including a slash command.
            \\    Example: mica skill explain --install --agent opencode
            \\
        ;
        install: bool = false,
        local: bool = false,
        agent: ?enum { claude, codex, opencode } = null,
        @"--": void = {},
        name: enum { mica, explain } = .mica,
    },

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
            \\    Binary decisions show which requirements they control. Requirement
            \\    instances show the switches and the original comparisons.
            \\    Without a target, Tab completes names and :help lists editor keys.
            \\    For pipes and --jsonl, enter one target per line until quit or EOF.
            \\
            \\OPTIONS
            \\    --run <id|path>       Select a saved run (default: latest).
            \\    --baseline <id|path>  Compare with another run.
            \\    --view grouped        Total solver terms by decision name.
            \\    --view source         Evaluate source calculations instead of terms.
            \\    --limit <n>           Items per collection (default 10, maximum 100).
            \\    --depth <n>           Expansion depth (default 2, range 0..16).
            \\    --jsonl               One JSON reply per target, including errors
            \\                          in a session. Blank lines are ignored.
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
    \\    check               Check the model without solving it.
    \\    run                 Solve the project and save its results.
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
    \\    skill               Print or install a bundled agent skill.
    \\    version             Print the Mica version and Git commit.
    \\
    \\Run 'mica <command> --help' for options and examples.
    \\
;

const check_usage =
    \\NAME
    \\    mica check - check a project without solving it
    \\
    \\SYNOPSIS
    \\    mica check [--profile <name>] [--dump <air|plan>]
    \\
    \\DESCRIPTION
    \\    Check the model, file modules, external schemas, outputs and objective
    \\    using the same settings as mica run. Nothing is solved or saved.
    \\    Data-dependent errors are reported when mica run grounds the model.
    \\
    \\OPTIONS
    \\    --profile <name>    Apply a named profile from mica.zon.
    \\    --dump <air|plan>   Print the analyzed model or relational plan instead
    \\                        of the check summary.
    \\
;

const run_usage =
    \\NAME
    \\    mica run - solve a project or a standalone Mica file
    \\
    \\SYNOPSIS
    \\    mica run [--profile <name>] [--objective <name>] [--jsonl]
    \\    mica run [--objective <name>] [--jsonl] <file>
    \\
    \\DESCRIPTION
    \\    Without a file, solve the project and save a snapshot for mica query
    \\    and mica explain. Settings come from the nearest mica.zon in this
    \\    directory or its parents. The default model is src/model.mica.
    \\
    \\    With a file, ignore mica.zon and solve in memory. File modules work,
    \\    but data must be inline. No run or log is saved. An infeasible
    \\    model's diagnosis is printed immediately.
    \\
    \\    Outputs go to standard output. The summary and diagnostics go to
    \\    standard error.
    \\
    \\OPTIONS
    \\    --profile <name>    Apply a named project profile (no file argument).
    \\    --objective <name>  Select a fully qualified objective for this run,
    \\                        overriding the project or profile selection.
    \\    --jsonl             Print one JSON object per output row.
    \\
    \\EXAMPLES
    \\    mica run
    \\    mica run --profile quick
    \\    mica run --objective plan::cost model.mica
    \\
    \\PROJECT FILES
    \\    .mica/mica.db           Saved model, inputs, results and diagnosis.
    \\    .mica/runs/<run-id>/    Metadata, CSV outputs, solver logs and spans.
    \\
    \\EXIT STATUS
    \\    0   Optimal solution, or a feasible solution at a solver limit.
    \\    1   No feasible solution or another execution error.
    \\    2   Invalid command-line arguments or configuration.
    \\
;

const query_usage =
    \\NAME
    \\    mica query - query a saved run in Mica
    \\
    \\SYNOPSIS
    \\    mica query [options] [<relation>...]
    \\    mica query [options] '<expression or for projection>'
    \\
    \\DESCRIPTION
    \\    Explore a run without solving again. With nothing to evaluate,
    \\    show status, objective, counts, and next steps. On a terminal
    \\    this opens query> for tables, expressions or multiline programs.
    \\    Enter submits complete definitions. Type a name to evaluate it.
    \\    At query> enter a formula or for ... { ... } directly, without output.
    \\    :show lists session definitions; :reset clears them. Ctrl-D exits.
    \\    Table names may omit the model:: prefix.
    \\    Text tables over 20 rows show the first and last five rows.
    \\    Wide tables and long cells are shortened. Export all data with
    \\    --csv or --jsonl.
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
    \\        Evaluate a formula, a for projection, or a program with outputs.
    \\        A single quoted query also works without --expr.
    \\
    \\    --file <path>
    \\        Read a Mica program with one or more output declarations.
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
    \\    mica query solution::violations solution::verificationFailures
    \\    mica query solution::solverWarnings
    \\    mica query --csv solution::indicators
    \\    mica query --list plan::
    \\    mica query --describe plan::make
    \\    mica query --run <id> --csv plan::make
    \\    mica query 'for k in model::take { k }'
    \\    mica query --expr '2 + 2'
    \\    mica query --file report.mica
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
        .check => |options| try log.print("check: profile {?s}, dump {?t}\n", .{ options.profile, options.dump }),
        .run => |options| try log.print("run: file {?s}, profile {?s}, objective {?s}, jsonl {}\n", .{ options.file, options.profile, options.objective, options.jsonl }),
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

test "commands parse their options and arguments" {
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    const cases = [_][]const []const u8{
        &.{"check"},
        &.{ "check", "--dump", "plan" },
        &.{ "run", "--profile", "quick" },
        &.{ "run", "--objective", "cost", "model.mica" },
        &.{ "query", "--run", "1-0", "plan", "ship" },
        &.{ "query", "--csv", "--", "--odd" },
        &.{ "clean", "--failed", "--keep", "3" },
        &.{ "fmt", "--check", "a.mica", "b.mica" },
        &.{"init"},
        &.{ "query", "--help" },
        &.{ "clean", "--keep", "many" },
        &.{"solve"},
        &.{ "check", "--dump", "core" },
    };
    for (cases) |args| try parseForTest(args, &log.writer);
    try snaptest.snap(@src(),
        \\check: profile null, dump null
        \\check: profile null, dump plan
        \\run: file null, profile quick, objective null, jsonl false
        \\run: file model.mica, profile null, objective cost, jsonl false
        \\query: run 1-0, expr null, csv false, names plan ship
        \\query: run null, expr null, csv true, names --odd
        \\clean: failed true, keep 3
        \\fmt: check true, 2 paths
        \\init
        \\Help (help: mica query - query a saved run in Mica, command words: 1): 
        \\InvalidArguments (help: mica clean - delete saved runs, command words: 1): Invalid value: many
        \\InvalidArguments (help: mica - solve optimization models written in Mica, command words: 0): Unknown command: solve
        \\InvalidArguments (help: mica check - check a project without solving it, command words: 1): Invalid value: core
        \\
    ).diff(log.written());
}
