//! `mica build check`, `mica build run` and `mica run <file>`: compile the
//! model (`pipeline/Compilation.zig`), then either summarize it or run it
//! (`pipeline/execute.zig`) as a saved run or one kept in memory.
const std = @import("std");
const assert = std.debug.assert;
const Env = @import("Env.zig");
const commands = @import("commands.zig");
const Artifact = @import("../Artifact.zig");
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const ProjectConfig = @import("../ProjectConfig.zig");
const Air = @import("../language/Air.zig");
const Plan = @import("../planning/Plan.zig");
const Compilation = @import("../pipeline/Compilation.zig");
const execute = @import("../pipeline/execute.zig");
const query = @import("../query.zig");
const progress = @import("../diagnostics/progress.zig");

pub const Command = enum { check, run };

/// What a build command reads: `config.model`, its includes and file
/// modules, analyzed against `config.external` and, for `run`, solved with
/// the rest of `config`.
pub const Options = struct {
    config: ProjectConfig,
    profile: ?[]const u8 = null,
    dump: ?commands.Dump = null,
    /// Keep the run in memory: nothing is written, not even to `.mica/runs`
    /// (`mica run <file>`).
    in_memory: bool = false,
    /// How the outputs are printed.
    format: query.Format = .table,
};

/// How a project selects among several objectives.
const objective_hint = "set .objective in mica.zon (or in a profile)";

/// Runs `command` on the model in `dir` (the project directory, or where
/// `mica run` was started). Returns the exit status.
pub fn run(env: *const Env, dir: std.Io.Dir, command: Command, options: Options) !u8 {
    const gpa = env.gpa;
    const a = env.arena;
    const io = env.io;
    const out = env.out;
    const err = env.err;
    const solving = command == .run;
    const config = options.config;
    const live = env.startProgress(config.progress);
    defer Env.stopProgress(live);
    // Spans buffer in memory until the run directory exists (see below);
    // `check` records none.
    var spans: progress.Spans = .init(gpa, io);
    defer spans.deinit();
    if (solving and !options.in_memory) progress.spans = &spans;
    defer progress.spans = null;
    const roots = try a.alloc([]const u8, 1 + config.include.len);
    roots[0] = config.model;
    @memcpy(roots[1..], config.include);
    var compilation: Compilation = undefined;
    defer compilation.deinit();
    const started: std.Io.Timestamp = .now(io, .awake);
    const compiled = try compilation.init(gpa, a, io, .{
        .dir = dir,
        .roots = roots,
        .modules = config.modules,
        .duckdb = config.external.duckdb,
        .csv = config.external.csv,
        .color = env.color,
        .analyze_only = options.dump == .air,
    }, err);
    if (!compiled) return 1;
    const compilation_seconds = execute.secondsSince(io, started);
    if (options.dump == .air) {
        try compilation.air.?.render(out);
        return 0;
    }
    const plan = &compilation.plan.?;
    switch (command) {
        .check => {
            if (options.dump == .plan) {
                try plan.render(out);
                return 0;
            }
            try writeCheckSummary(plan, &compilation.air.?, compilation.paths, out);
            if (!try checkObjective(plan, config.objective, objective_hint, out, err)) return 2;
            // `run` would stop at grounding for the same reason.
            if (plan.affine.ineligible != null) {
                try compilation.reporter(err).groundingFailure(error.UnsupportedAffineModel, null, &.{});
                return 1;
            }
            try out.writeAll("Ready: mica build run\n");
            return 0;
        },
        .run => {
            var discard: std.Io.Writer.Discarding = .init(&.{});
            if (!try checkObjective(plan, config.objective, if (options.in_memory) "select one with --objective" else objective_hint, &discard.writer, err)) return 2;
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
    var artifact = if (options.in_memory) Artifact.memory(a, io, settings) else try Artifact.create(gpa, a, io, dir, compilation.paths, compilation.sources.?.text, settings);
    defer artifact.deinit();
    defer if (std.mem.eql(u8, artifact.metadata.status, "running")) artifact.failure("Run did not complete; see command diagnostics.") catch {};
    if (!options.in_memory) {
        const spans_path = try artifact.filePath("spans.jsonl");
        spans.attach(.cwd(), spans_path) catch |e| try err.print("{s}: {s}; continuing without progress spans.\n", .{ spans_path, @errorName(e) });
    }
    // The run's summary goes to standard error; standard output carries only
    // its outputs, so they can be piped.
    if (config.name) |name| {
        try err.print("Project: {s}", .{name});
        if (options.profile) |profile| try err.print(" (profile: {s})", .{profile});
        try err.writeByte('\n');
    } else if (options.profile) |profile| try err.print("Profile: {s}\n", .{profile});
    if (!options.in_memory) try err.print("Run: {s}\n", .{artifact.id});
    try err.print("Compilation time: {f}\n", .{execute.Seconds{ .value = compilation_seconds }});
    const status = try execute.run(gpa, io, &compilation, &config, &artifact, options.format, out, err);
    artifact.release();
    if (config.keep_runs) |keep| {
        // Even a failed run may still hold a writer reservation.
        if (artifact.database) |*db| db.deinit();
        artifact.database = null;
        const deleted = try Artifact.clean(a, io, dir, .{ .keep = keep });
        if (deleted != 0) {
            try err.print("Deleted {d} old run{s} (keep_runs = {d}).\n", .{ deleted, if (deleted == 1) "" else "s", keep });
            const compacting = progress.start("Compacting database", 0);
            defer compacting.end();
            const compacted = DatabaseFile.compact(gpa, io, dir) catch |e| {
                try err.print("Could not compact database: {s}\n", .{@errorName(e)});
                return status;
            };
            if (compacted) try err.writeAll("Compacted .mica/mica.db.\n") else try err.writeAll("Compaction deferred: another writer is active.\n");
        }
    }
    return status;
}

/// What `check` reports for a model that analyzes and plans: its files and
/// declaration counts.
fn writeCheckSummary(plan: *const Plan, air: *const Air, paths: []const []const u8, out: *std.Io.Writer) !void {
    const outputs = air.output_count;
    var counts = std.EnumArray(Air.DeclarationKind, usize).initFill(0);
    // Expectations are requirements flagged `expect`; they are counted on
    // their own, once per declaration (not per conjunct, `{name}${i}`).
    // Those that read `solution::` relations have none.
    var expectations: usize = 0;
    // Requirements that read the run's results (`Plan.Relation.round`).
    var lazy: usize = 0;
    for (plan.relations, air.relations) |relation, analyzed| {
        // The run's results are no declarations of the model.
        if (analyzed.metadata.role == .results) continue;
        // Internal projections and integrity reports are not declarations.
        if (relation.kind == .relation and std.mem.indexOfScalar(u8, relation.name, '$') != null) continue;
        if (relation.role != .expectation) {
            counts.getPtr(relation.kind).* += 1;
            if (relation.kind == .requirement and relation.round) lazy += 1;
        } else if (std.mem.indexOfScalar(u8, relation.name, '$') == null) expectations += 1;
    }
    for (air.after_solve) |name| {
        const declared = for (plan.relations) |relation| {
            if (relation.role == .expectation and std.mem.eql(u8, relation.name, name)) break true;
        } else false;
        if (!declared) expectations += 1;
    }
    const objectives = counts.get(.minimize) + counts.get(.maximize);
    try out.print("Model: {s}", .{paths[0]});
    if (paths.len > 1) try out.print(" + {d} more file{s}", .{ paths.len - 1, plural(paths.len - 1) });
    try out.print("\nDeclarations: {d} decision{s}, {d} requirement{s}", .{
        counts.get(.variable),    plural(counts.get(.variable)),
        counts.get(.requirement), plural(counts.get(.requirement)),
    });
    if (lazy != 0) try out.print(" ({d} lazy)", .{lazy});
    try out.print(", {d} expectation{s}", .{ expectations, plural(expectations) });
    if (air.after_solve.len != 0) try out.print(" ({d} after solving)", .{air.after_solve.len});
    try out.print(", {d} objective{s}, {d} definition{s}, {d} output{s}\n", .{
        objectives,            plural(objectives),
        counts.get(.relation), plural(counts.get(.relation)),
        outputs,               plural(outputs),
    });
}

/// Selects the objective `run` would solve from the declarations alone, so a
/// misconfigured objective fails before the data is read. Prints it to `out`;
/// false after reporting an unknown or ambiguous selection to `err`.
fn checkObjective(plan: *const Plan, requested: ?[]const u8, hint: []const u8, out: *std.Io.Writer, err: *std.Io.Writer) !bool {
    var chosen: ?Plan.Relation = null;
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

fn plural(count: usize) []const u8 {
    return if (count == 1) "" else "s";
}
