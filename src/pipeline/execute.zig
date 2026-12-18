//! A run of a compiled model, as `mica run` performs it:
//! snapshot the external sources it reads, ground it, solve it (again after
//! each solve while lazy requirements add rows), diagnose an infeasible
//! model, save the results, and evaluate the outputs over them.
//!
//! The run's summary and every diagnostic go to `err`; `out` carries only
//! the outputs, so they can be piped. What happened is recorded in the
//! `Artifact`, which also says where the run is saved (nowhere for a run
//! kept in memory).
const std = @import("std");
const assert = std.debug.assert;
const Compilation = @import("Compilation.zig");
const Rounds = @import("Rounds.zig");
const Artifact = @import("../Artifact.zig");
const ProjectConfig = @import("../ProjectConfig.zig");
const Air = @import("../language/Air.zig");
const Plan = @import("../planning/Plan.zig");
const SolverModel = @import("../solver/Model.zig");
const Constraints = @import("../solver/Constraints.zig");
const Solver = @import("../solver/Solver.zig");
const backend = @import("../solver/backend.zig");
const solve = @import("../solver/solve.zig");
const Conflict = @import("../solver/Conflict.zig");
const diagnosis = @import("../solver/diagnosis.zig");
const Database = @import("../evaluation/Database.zig");
const Reuse = @import("../evaluation/Reuse.zig");
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const Grounding = @import("../evaluation/Grounding.zig");
const RoundResults = @import("../evaluation/RoundResults.zig");
const evaluator = @import("../evaluation/evaluator.zig");
const model_builder = @import("../evaluation/model.zig");
const undefined_rows = @import("../evaluation/undefined.zig");
const external = @import("../connector/external.zig");
const run_results = @import("../storage/run_results.zig");
const source_map = @import("../diagnostics/source_map.zig");
const progress = @import("../diagnostics/progress.zig");
const Report = @import("../diagnostics/Report.zig");
const types = @import("../types.zig");
const query = @import("../query.zig");
const snaptest = @import("../testing/snaptest.zig");

/// Runs `compilation` (planned) with `config`'s objective, solver and
/// limits. Returns the exit status: 0 when the solve succeeded and every
/// output and expectation held, 1 when the run failed, 2 for a setting the
/// model or the solver cannot use. The artifact records the outcome either
/// way.
/// `output_format` is how the outputs are printed.
pub fn run(gpa: std.mem.Allocator, io: std.Io, compilation: *const Compilation, config: *const ProjectConfig, artifact: *Artifact, output_format: query.Format, out: *std.Io.Writer, err: *std.Io.Writer) !u8 {
    return execute(gpa, io, compilation, config, artifact, output_format, out, err, null);
}

/// The callback sees borrowed data before solver and evaluation storage are
/// released. No saved run, solver files, or model outputs are produced.
pub const Alternative = struct {
    context: *anyopaque,
    accept: *const fn (*anyopaque, run_results.Run) anyerror!void,
};

pub fn counterfactual(gpa: std.mem.Allocator, a: std.mem.Allocator, io: std.Io, db: *const DatabaseFile, config: *const ProjectConfig, condition: []const u8, sink: Alternative, err: *std.Io.Writer) !bool {
    var compilation: Compilation = undefined;
    defer compilation.deinit();
    if (!try compilation.alternative(gpa, a, io, db, condition, err)) return false;
    var artifact = Artifact.memory(a, io, .{ .objective = config.objective });
    defer artifact.deinit();
    var discard: std.Io.Writer.Discarding = .init(&.{});
    return try execute(gpa, io, &compilation, config, &artifact, .table, &discard.writer, err, sink) == 0;
}

fn execute(gpa: std.mem.Allocator, io: std.Io, compilation: *const Compilation, config: *const ProjectConfig, artifact: *Artifact, output_format: query.Format, out: *std.Io.Writer, err: *std.Io.Writer, alternative: ?Alternative) !u8 {
    errdefer if (artifact.database == null or artifact.database.?.writable) artifact.failure("Run failed; see command diagnostics.") catch {};
    const plan = &compilation.plan.?;
    const report = compilation.reporter(err);
    var rounds: Rounds = .{};
    defer rounds.deinit(gpa);
    // Wall time of grounding, summed over the rounds of lazy requirements.
    var grounding_seconds: f64 = 0;
    const policy = backend.indicatorPolicy(config.solver);
    var model = (try ground(gpa, io, compilation, artifact, err, &rounds, &grounding_seconds, policy)) orelse return 1;
    defer model.deinit();
    // Only lazy requirements need the evaluation again.
    if (!rounds.active()) rounds.deinit(gpa);
    try report.falseInstances(&model);
    try report.falseBounds(&model);
    try report.drops(&model);
    try report.emptyRequirements(&model, config.allow_empty_requirements);
    try report.largeBigM(&model);
    if (try report.expectFailures(&model)) {
        try artifact.failure("An expectation failed.");
        try err.print("{s}: expectations fail (see above)\n", .{compilation.paths[0]});
        return 1;
    }
    artifact.metadata.stage = "objective_selection";
    var chosen: ?SolverModel.RootIndex = null;
    if (try selectObjective(&model, config.objective, artifact, err)) |selection| chosen = selection.root else return 2;
    const warnings = try gpa.create(Solver.Warnings);
    defer gpa.destroy(warnings);
    warnings.* = .{};
    var instance = backend.Instance.init(config.solver, gpa, model.variables.len, err) catch |e| switch (e) {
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
    defer instance.deinit();
    var solver = instance.interface();
    artifact.metadata.stage = "solver_options";
    solver.setOptions(config.solver_options) catch |e| {
        if (e == error.OutOfMemory) return e;
        try artifact.failure("Invalid solver options.");
        try err.print("Invalid {s} options; expected supported name=value assignments.\n", .{solver.info().name});
        return 2;
    };
    if (chosen) |index| artifact.metadata.objective = try artifact.allocator.dupe(u8, model.getRoot(index).name);
    try artifact.solverOptions(solver, warnings);
    var values = try gpa.alloc(f64, model.variables.len);
    defer gpa.free(values);
    const layout = if (artifact.database != null and values.len > 0 and !rounds.active()) run_results.startLayout(&model) else null;
    const seed = if (config.warm_start and layout != null)
        run_results.warmStart(gpa, &artifact.database.?, layout.?, values) catch |e| switch (e) {
            error.OutOfMemory => return e,
            else => null,
        }
    else
        null;
    // One solve, or with lazy requirements one per round: each solution
    // selects their instances, and the model is solved again with the
    // constraint rows they add, until a round adds none.
    var solves: u32 = 0;
    // Solver-reported time, summed over the solves of all rounds.
    var solve_seconds: ?f64 = null;
    const outcome = while (true) {
        solves += 1;
        warnings.round = solves;
        artifact.metadata.stage = "solving";
        var binary: usize = 0;
        var integer: usize = 0;
        for (model.variables) |variable| switch (variable.kind) {
            .binary => binary += 1,
            .integer => integer += 1,
            .continuous => {},
        };
        const size = .{
            .variables = model.variables.len,
            .binary = binary,
            .integer = integer,
            .continuous = model.variables.len - binary - integer,
            .constraints = model.matrix.lower.len,
            .nonzeros = model.matrix.values.len,
        };
        try err.print("Model: {d} variable{s} ({d} binary, {d} integer, {d} continuous), {d} constraint{s}, {d} nonzero{s}\n", .{
            size.variables,   plural(size.variables),   size.binary,   size.integer,          size.continuous,
            size.constraints, plural(size.constraints), size.nonzeros, plural(size.nonzeros),
        });
        const solving = progress.startWith("Solving", 0, size);
        const solved = solve.runWithStart(gpa, solver, &model, values, chosen, seed != null and solves == 1) catch |e| {
            solving.end();
            try artifact.failure(@errorName(e));
            if (e == error.ValueBeyondSolverRange) {
                try err.writeAll("Solver lowering failed: a bound or coefficient of magnitude 1e20 or more cannot be passed to HiGHS, which reads such values as infinite\n");
            } else try err.print("Solver failed: {s}\n", .{@errorName(e)});
            return 1;
        };
        solving.endWith(.{ .status = solved.result.status, .solve_seconds = solved.result.solve_seconds });
        if (solved.start_submitted) artifact.metadata.warm_start_from = seed;
        if (solved.result.solve_seconds) |seconds| solve_seconds = (solve_seconds orelse 0) + seconds;
        // Without a solution nothing is selected: the run ends as solved.
        if (!rounds.active() or !solved.result.has_primal) break solved;
        artifact.metadata.stage = "grounding";
        const regrounding: std.Io.Timestamp = .now(io, .awake);
        const added = (try nextRound(gpa, compilation, &rounds, &model, values, solved.result, solves, artifact, err)) orelse return 1;
        grounding_seconds += secondsSince(io, regrounding);
        if (added == 0) break solved;
        try err.print("Solve {d}: lazy requirements add {d} constraint row{s}\n", .{ solves, added, plural(added) });
        if (solves >= config.max_rounds) {
            try artifact.failure("Lazy requirements still add constraint rows at the round limit.");
            try err.print("Lazy requirements still add constraint rows after {d} solve{s} (max_rounds in mica.zon), so the last solution does not satisfy them.\n", .{ solves, plural(solves) });
            return 1;
        }
        var failed: ?Plan.RelationId = null;
        const rebuilding: std.Io.Timestamp = .now(io, .awake);
        const next = model_builder.buildFor(gpa, plan, &rounds.state.?, &rounds.grounding.?, .{ .failed = &failed, .lazy = &rounds.lazy.? }, policy) catch |e| {
            if (e == error.OutOfMemory) return e;
            try artifact.failure(@errorName(e));
            try report.groundingFailure(e, failed, &.{});
            return 1;
        };
        grounding_seconds += secondsSince(io, rebuilding);
        model.deinit();
        model = next;
        // Roots are numbered again: the objective is found by its name.
        if (chosen != null) chosen = for (model.roots, 0..) |root, i| {
            if (root.kind != .requirement and std.mem.eql(u8, root.name, artifact.metadata.objective.?)) break @fromBackingInt(@intCast(i));
        } else unreachable;
        if (model.variables.len != values.len) {
            // An added instance brought indicator columns along.
            values = try gpa.realloc(values, model.variables.len);
            instance.deinit();
            instance = try backend.Instance.init(config.solver, gpa, model.variables.len, err);
            solver = instance.interface();
            try solver.setOptions(config.solver_options);
            warnings.round = solves + 1;
            try artifact.solverOptions(solver, warnings);
        }
    };
    // The solver holds the whole model it solved.
    if (config.solver_files.model) |format| try artifact.solverModel(solver, format);
    const result = outcome.result;
    var metrics: std.ArrayList(run_results.Results.Metric) = .empty;
    defer metrics.deinit(gpa);
    if (result.has_primal) {
        try metrics.append(gpa, .{ .name = "verification_violations", .value = @floatFromInt(outcome.verification.violations) });
        if (outcome.verification.dual_violations) |count| try metrics.append(gpa, .{ .name = "verification_dual_violations", .value = @floatFromInt(count) });
    }
    if (rounds.active()) try metrics.append(gpa, .{ .name = "rounds", .value = @floatFromInt(solves) });
    try metrics.append(gpa, .{ .name = "grounding_seconds", .value = grounding_seconds });
    if (config.solver_files.solution and result.has_primal) try artifact.solverSolution(solver);
    // An infeasible run saves its diagnosis, so queries never recompute it.
    var conflict: ?Conflict = null;
    defer if (conflict) |*found| found.deinit(gpa);
    if (result.status == Solver.Status.infeasible) {
        artifact.metadata.stage = "diagnosis";
        const diagnosing = progress.start("Diagnosing infeasibility", 0);
        defer diagnosing.end();
        conflict = Conflict.analyze(gpa, &model, solver.vtable.diagnostics) catch |e| {
            try artifact.failure(@errorName(e));
            try err.print("Infeasibility diagnosis failed: {s}\n", .{@errorName(e)});
            return 1;
        };
    }
    // Lives until the outputs and the diagnosis below are written.
    var run_arena = std.heap.ArenaAllocator.init(gpa);
    defer run_arena.deinit();
    var warning_count = warnings.dropped;
    for (warnings.items()) |entry| warning_count += entry.occurrences;
    try metrics.append(gpa, .{ .name = "solver_warnings", .value = @floatFromInt(warning_count) });
    if (warnings.dropped != 0) try metrics.append(gpa, .{ .name = "solver_warnings_dropped", .value = @floatFromInt(warnings.dropped) });
    const source = compilation.source();
    const solved: run_results.Run = .{
        .model = &model,
        .start_layout = layout,
        .selected = chosen,
        .result = result,
        .values = values,
        .diagnosis = if (conflict) |*found| run_results.diagnosis(found) else null,
        .sources = try source_map.entries(run_arena.allocator(), source),
        .metrics = metrics.items,
        .warnings = warnings.items(),
    };
    if (alternative) |sink| {
        if (result.has_primal and !outcome.verification.passed()) return error.InvalidAlternative;
        try sink.accept(sink.context, solved);
        return 0;
    }
    if (artifact.database) |*db| {
        artifact.metadata.stage = "saving";
        const saving = progress.start("Saving results", 0);
        defer saving.end();
        run_results.stage(gpa, db, solved) catch |e| {
            try artifact.failure(@errorName(e));
            try err.print("Could not save results to {s}: {s}\n", .{ DatabaseFile.path, @errorName(e) });
            return 1;
        };
    }
    const label = Solver.statusName(result.status);
    artifact.metadata.solver_status = result.status;
    artifact.metadata.objective_value = result.objective;
    artifact.metadata.stage = "complete";
    try artifact.finish(label);
    if (artifact.database != null) try err.writeAll("Results: " ++ DatabaseFile.path ++ "\n");
    try err.print("Status: {s} ({s} {d})\n", .{ label, result.backend.name, result.status });
    if (warning_count != 0) {
        try err.print("Solver warnings: {d} ({d} dropped)\n", .{ warning_count, warnings.dropped });
        try Solver.Warnings.show(warnings.items(), err);
        if (artifact.database != null) try err.writeAll("Inspect with: mica query solution::solverWarnings\n");
    }
    if (rounds.active()) try err.print("Solves: {d}\n", .{solves});
    if (result.has_primal and !outcome.verification.passed()) {
        const check = outcome.verification;
        try err.writeAll("Solution: warning: verification failed.\n");
        if (check.violations != 0) try err.print("  {d} bound, integrality or constraint violation{s}; largest excess {d}.\n", .{ check.violations, plural(check.violations), check.largest_violation });
        if (check.objective_mismatch) try err.writeAll("  The recomputed objective differs from the solver's value.\n");
        if (check.dual_violations) |count| if (count != 0) try err.print("  {d} dual violation{s}.\n", .{ count, plural(count) });
        if (artifact.database != null) try err.writeAll("Inspect with: mica query solution::checks solution::violations solution::verificationFailures\n");
    } else try err.writeAll(solutionLine(result.status, result.has_primal));
    if (chosen) |index| {
        const root = model.getRoot(index);
        try err.print("Objective: {s} ({t})\n", .{ root.name, root.kind });
        if (result.status == Solver.Status.unbounded) {
            try err.writeAll("Objective value: unbounded\n");
        } else if (result.objective) |value| try err.print("Objective value: {d}\n", .{value}) else try out.writeAll("Objective value: none (no feasible solution)\n");
    } else try err.writeAll("Objective: feasibility\n");
    if (conflict) |found| {
        const instances = std.mem.count(bool, found.affected, &.{true});
        switch (found.method) {
            .constant_contradiction, .bound_propagation, .lp_certificate => try err.print("Conflict: {d} requirement instance{s} ({s}).\n", .{ instances, plural(instances), found.method.label() }),
            .integrality => try err.writeAll("Conflict: the LP relaxation is feasible; integrality makes the model infeasible.\n"),
            .none => try err.print("Conflict: none found; {s}.\n", .{found.note orelse "no step proved infeasibility"}),
        }
        // A run kept in memory cannot be evaluated later: it explains itself.
        if (artifact.database != null) try err.writeAll("Explain it with: mica query solution::diagnosis\n");
    }
    if (result.best_bound) |bound| try err.print("Best bound: {d}\n", .{bound});
    if (result.mip_gap) |gap| try err.print("MIP gap: {d}%\n", .{gap * 100});
    try err.print("Grounding time: {f}\n", .{Seconds{ .value = grounding_seconds }});
    if (solve_seconds) |seconds| try err.print("Solve time: {f}\n", .{Seconds{ .value = seconds }});
    if (artifact.database == null) if (conflict) |found| {
        try err.writeByte('\n');
        try diagnosis.write(run_arena.allocator(), solved.sources, err, &model, .{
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
        const querying: std.Io.Timestamp = .now(io, .awake);
        if (!try evaluateOutputs(gpa, io, compilation, artifact, solved, output_format, out, err) and status == 0) status = 1;
        try err.print("Post-solve query time: {f}\n", .{Seconds{ .value = secondsSince(io, querying) }});
    }
    return status;
}

const Selection = struct { root: ?SolverModel.RootIndex };

/// The objective root `requested` names, or the model's only objective
/// (none: a feasibility solve). Null after reporting an unknown, ambiguous
/// or missing selection, which is recorded in the artifact.
fn selectObjective(model: *const SolverModel, requested: ?[]const u8, artifact: *Artifact, err: *std.Io.Writer) !?Selection {
    var chosen: ?SolverModel.RootIndex = null;
    var objectives: usize = 0;
    for (model.roots, 0..) |root, i| {
        if (root.kind == .requirement) continue;
        objectives += 1;
        const name = requested orelse {
            chosen = @fromBackingInt(@intCast(i));
            continue;
        };
        if (!std.mem.eql(u8, name, root.name)) continue;
        if (chosen != null) {
            try artifact.failure("Objective name is ambiguous.");
            try err.print("Objective name is ambiguous: {s}\n", .{name});
            return null;
        }
        chosen = @fromBackingInt(@intCast(i));
    }
    if ((requested != null and chosen == null) or (requested == null and objectives > 1)) {
        try artifact.failure(if (requested != null) "Unknown objective." else "Multiple objectives; select one with objective in mica.zon.");
        if (requested) |name| try err.print("Unknown objective: {s}\n", .{name}) else try err.writeAll("Multiple objectives; set .objective in mica.zon (or in a profile).\n");
        try err.writeAll("Available objectives:\n");
        for (model.roots) |root| if (root.kind != .requirement) {
            try err.print("  {s} ({t})\n", .{ root.name, root.kind });
        };
        if (objectives == 0) try err.writeAll("  (none: remove .objective for a feasibility solve)\n");
        return null;
    }
    return .{ .root = chosen };
}

/// Prints the model's outputs over the run just solved, and reports its
/// expectations that fail after solving. Borrow the just-solved model and
/// values; only external inputs need the snapshot. False
/// after an output or an expectation failed.
fn evaluateOutputs(gpa: std.mem.Allocator, io: std.Io, compilation: *const Compilation, artifact: *const Artifact, solved: run_results.Run, format: query.Format, out: *std.Io.Writer, err: *std.Io.Writer) !bool {
    const plan = &compilation.plan.?;
    // Grounding reported these operations without a result already.
    const reported = try gpa.alloc(usize, artifact.metadata.undefined_rows.len);
    defer gpa.free(reported);
    for (reported, artifact.metadata.undefined_rows) |*offset, pair| offset.* = plan.graph.get(@intCast(pair[0])).location.start;
    const request: query.Request = .{
        .model = compilation.sources.?.text,
        .model_path = compilation.paths[0],
        .model_diagnostics = compilation.modelDiagnostics(),
        .mode = .outputs,
        .format = format,
        .output_dir = if (artifact.directory != null) try artifact.filePath("outputs") else null,
        .color = compilation.color,
        .reported = reported,
    };
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const results = try run_results.fromRun(arena.allocator(), solved);
    return query.evaluate(gpa, io, .{ .results = &results, .inputs = if (artifact.database) |*db| db else null }, request, out, err);
}

/// The `Solution:` line of a run summary.
fn solutionLine(status: i32, has_primal: bool) []const u8 {
    const unbounded = "Solution: none: the objective is unbounded, it improves without limit. A decision it rewards usually lacks a bound (decisions are free by default)";
    if (status == Solver.Status.unbounded)
        return if (has_primal) unbounded ++ "; the saved values are one feasible assignment, not an optimum.\n" else unbounded ++ ".\n";
    if (!has_primal) return "Solution: no feasible solution found.\n";
    return if (status == Solver.Status.optimal) "Solution: optimal\n" else "Solution: feasible (not proven optimal)\n";
}

/// After a solve of a model with lazy requirements: evaluates what reads the
/// run's results over `values`, the solution of `model`, and adds the
/// instances the lazy requirements select to `rounds.lazy`. Returns how many
/// constraint rows they add that the model does not have (0: the fixed
/// point); null after reporting a failure, which is recorded in the artifact.
fn nextRound(gpa: std.mem.Allocator, compilation: *const Compilation, rounds: *Rounds, model: *const SolverModel, values: []const f64, result: Solver.Result, solves: u32, artifact: *Artifact, err: *std.Io.Writer) !?usize {
    assert(rounds.active() and result.has_primal);
    const plan = &compilation.plan.?;
    const air = &compilation.air.?;
    const report = compilation.reporter(err);
    const state = &rounds.state.?;
    const grounding = &rounds.grounding.?;
    try rounds.results.?.fill(gpa, plan, .{
        .model = model,
        .values = values,
        .objective = result.objective,
        .status = Solver.statusName(result.status),
        .round = solves,
    });
    const counts = try gpa.alloc(u64, plan.graph.operators.len);
    defer gpa.free(counts);
    @memset(counts, 0);
    var failed: ?Plan.RelationId = null;
    var duplicates: std.ArrayList(evaluator.Duplicate) = .empty;
    defer {
        for (duplicates.items) |duplicate| gpa.free(duplicate.key);
        duplicates.deinit(gpa);
    }
    const added = blk: {
        evaluator.executeRound(gpa, plan, state, .{ .grounding = grounding, .undefined_rows = counts, .failed = &failed, .duplicates = &duplicates }) catch |e| break :blk e;
        try report.undefinedOperations(gpa, counts);
        if (undefined_rows.total(counts) != 0) {
            failed = null;
            break :blk error.UndefinedOperation;
        }
        // What grounding checks of the data holds for what the results
        // define, too.
        if (try report.integrity(gpa, air, state)) |failure| break :blk if (failure == .key) error.MissingKey else error.MissingRead;
        break :blk model_builder.absorb(gpa, plan, state, grounding, .{ .failed = &failed }, &rounds.lazy.?);
    };
    return added catch |e| {
        if (e == error.OutOfMemory) return e;
        try artifact.failure(@errorName(e));
        try report.groundingFailure(e, failed, duplicates.items);
        return null;
    };
}

/// Snapshot the external sources the plan reads (and those only outputs
/// read) into the private catalog, then ground.
/// Null after reporting a failure, which is recorded in the artifact.
/// Sets `seconds` to the wall time of grounding, without the snapshot.
fn ground(gpa: std.mem.Allocator, io: std.Io, compilation: *const Compilation, artifact: *Artifact, err: *std.Io.Writer, rounds: *Rounds, seconds: *f64, policy: Constraints.Policy) !?SolverModel {
    const plan = &compilation.plan.?;
    const air = &compilation.air.?;
    const report = compilation.reporter(err);
    if (plan.affine.ineligible) |ineligible| {
        try artifact.failure(ineligible.reason);
        try report.groundingFailure(error.UnsupportedAffineModel, null, &.{});
        return null;
    }
    artifact.metadata.stage = "snapshot";
    const plan_sources = try external.sources(gpa, plan);
    const sources = try external.appendSources(gpa, plan_sources, compilation.output_sources);
    defer external.freeSources(gpa, sources);
    // A run kept in memory has no external sources (`Artifact.memory`), so
    // there is nothing to snapshot.
    assert(rounds.state == null);
    if (artifact.database) |*db| {
        var diagnostic: external.Diagnostic = .{};
        compilation.inputs.stage(gpa, sources, db, &diagnostic) catch |e| {
            if (e == error.OutOfMemory) return e;
            try artifact.failure(@errorName(e));
            if (diagnostic.message.len != 0) {
                try err.print("Input snapshot failed: {f}\n", .{diagnostic});
            } else try err.print("Input snapshot failed: {s}\n", .{@errorName(e)});
            return null;
        };
    } else assert(compilation.snapshot != null or sources.len == 0);
    artifact.metadata.stage = "grounding";
    const started: std.Io.Timestamp = .now(io, .awake);
    defer seconds.* = secondsSince(io, started);
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    rounds.state = Database.init(gpa, plan) catch |e| {
        if (e == error.OutOfMemory) return e;
        try artifact.failure(@errorName(e));
        try err.print("Grounding failed: {s}\n", .{@errorName(e)});
        return null;
    };
    const state = &rounds.state.?;
    if (artifact.database) |*file| try state.attach(gpa, plan, file, null);
    if (compilation.snapshot) |file| try state.attach(gpa, plan, file, null);
    const reuse = if (artifact.database) |*db| try Reuse.prepare(scratch.allocator(), gpa, plan, air, state, db, policy) else null;
    defer if (reuse) |cache| cache.deinit(gpa);
    if (reuse) |cache| {
        for (plan.stages) |stage| artifact.skipped_stages += @intFromBool(cache.hits[stage.relations[0]]);
        if (try cache.restore(gpa, plan, state, &artifact.database.?)) |result| return result;
    }
    rounds.grounding = try Grounding.init(gpa);
    const grounding = &rounds.grounding.?;
    // No solve yet: the results a model reads have no rows.
    rounds.results = try RoundResults.init(gpa, plan, state);
    rounds.lazy = try model_builder.Lazy.init(gpa, plan);
    const lazy = &rounds.lazy.?;
    const counts = try gpa.alloc(u64, plan.graph.operators.len);
    defer gpa.free(counts);
    @memset(counts, 0);
    var failed: ?Plan.RelationId = null;
    var duplicates: std.ArrayList(evaluator.Duplicate) = .empty;
    defer {
        for (duplicates.items) |duplicate| gpa.free(duplicate.key);
        duplicates.deinit(gpa);
    }
    const evaluated = blk: {
        const grounding_progress = progress.start("Grounding", 0);
        defer grounding_progress.end();
        evaluator.execute(gpa, plan, state, .{ .restored = if (reuse) |cache| cache.hits else null, .grounding = grounding, .undefined_rows = counts, .failed = &failed, .duplicates = &duplicates }) catch |e| break :blk e;
        try report.undefinedOperations(gpa, counts);
        try recordUndefined(artifact, counts);
        if (undefined_rows.total(counts) != 0) {
            // An operation without a result fails the comparison that reads
            // it, so an expectation can fail at the same row: report those too.
            if (model_builder.buildFor(gpa, plan, state, grounding, .{ .failed = &failed }, policy)) |built| {
                var partial = built;
                defer partial.deinit();
                _ = try report.expectFailures(&partial);
            } else |e| if (e == error.OutOfMemory) return e;
            failed = null;
            break :blk error.UndefinedOperation;
        }
        if (try report.integrity(gpa, air, state)) |failure| break :blk if (failure == .key) error.MissingKey else error.MissingRead;
        try report.entityLiterals(air, state);
        artifact.metadata.idle_changes = try Report.findIdleChanges(artifact.allocator, plan, air, state);
        try report.idleChanges(air, artifact.metadata.idle_changes);
        // The instances lazy requirements select without a solution.
        _ = model_builder.absorb(gpa, plan, state, grounding, .{ .failed = &failed }, lazy) catch |e| break :blk e;
        const options: model_builder.Options = .{ .failed = &failed, .lazy = lazy };
        if (reuse) |cache| break :blk cache.execute(gpa, plan, state, grounding, options, policy);
        break :blk model_builder.buildFor(gpa, plan, state, grounding, options, policy);
    };
    const model = evaluated catch |e| {
        if (e == error.OutOfMemory) return e;
        try artifact.failure(@errorName(e));
        try report.groundingFailure(e, failed, duplicates.items);
        return null;
    };
    artifact.metadata.drops = try dupeDrops(artifact.allocator, model.drops);
    if (reuse) |cache| {
        errdefer {
            var owned = model;
            owned.deinit();
        }
        try cache.stageMisses(gpa, plan, state, grounding, &model, &artifact.database.?);
    }
    return model;
}

/// Sparse (operator, rows) pairs of `counts`, for `Metadata.undefined_rows`.
fn recordUndefined(artifact: *Artifact, counts: []const u64) !void {
    var pairs: std.ArrayList([2]u64) = .empty;
    for (counts, 0..) |count, op| if (count != 0) try pairs.append(artifact.allocator, .{ op, count });
    artifact.metadata.undefined_rows = pairs.items;
}

/// A deep copy of `drops` in `a`.
fn dupeDrops(a: std.mem.Allocator, drops: []const SolverModel.Drop) ![]const SolverModel.Drop {
    const copy = try a.alloc(SolverModel.Drop, drops.len);
    for (copy, drops) |*to, from| {
        const samples = try a.alloc([]const types.Value, from.samples.len);
        for (samples, from.samples) |*sample, keys| {
            const values = try a.alloc(types.Value, keys.len);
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

pub fn secondsSince(io: std.Io, started: std.Io.Timestamp) f64 {
    const ns = @max(0, started.untilNow(io, .awake).toNanoseconds());
    return @as(f64, @floatFromInt(ns)) / std.time.ns_per_s;
}

/// Formats a duration in seconds as milliseconds below one second, as
/// seconds below a minute, and as minutes and seconds above.
pub const Seconds = struct {
    value: f64,

    pub fn format(seconds: Seconds, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        const s = @max(seconds.value, 0);
        if (s < 1) return writer.print("{d:.1} ms", .{s * 1000});
        if (s < 60) return writer.print("{d:.2} s", .{s});
        const whole: u64 = @intFromFloat(s);
        try writer.print("{d}m {d:0>2}s", .{ whole / 60, whole % 60 });
    }
};

fn plural(count: usize) []const u8 {
    return if (count == 1) "" else "s";
}

/// Compiles `model` (a single file) and runs it in memory with `config`, as
/// `mica run` does; what it prints to standard output, then to standard
/// error, and its exit status.
fn runForTest(model: []const u8, config: ProjectConfig) ![]u8 {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data = model });
    var arena: std.heap.ArenaAllocator = .init(gpa);
    defer arena.deinit();
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    var compilation: Compilation = undefined;
    defer compilation.deinit();
    const status: u8 = if (try compilation.init(gpa, arena.allocator(), io, .{ .dir = tmp.dir, .roots = &.{"model.mica"} }, &err.writer)) blk: {
        var artifact = Artifact.memory(arena.allocator(), io, .{ .objective = config.objective });
        break :blk try run(gpa, io, &compilation, &config, &artifact, .table, &out.writer, &err.writer);
    } else 1;
    return std.fmt.allocPrint(gpa, "{s}--- stderr\n{s}--- status {d}\n", .{ out.written(), err.written(), status });
}

fn expectRun(model: []const u8, config: ProjectConfig, snapshot: anytype) !void {
    const got = try runForTest(model, config);
    defer std.testing.allocator.free(got);
    try snapshot.diff(got);
}

fn testOutput(got: []const u8) []const u8 {
    if (!std.mem.endsWith(u8, got, "--- status 0\n")) return got;
    return got[0..std.mem.indexOf(u8, got, "--- stderr").?];
}

test "Gurobi enforces unbounded alternatives and verifies only active native rows" {
    const got = try runForTest(
        \\choose x -> (v: continuous) { v >= 0.0 }
        \\choose y -> binary;
        \\require off { y >= 1 or x <= 0.0 }
        \\require on { y <= 0 or x <= 9.0 }
        \\maximize z { x }
        \\output o { x: x, y: y }
    , .{ .solver = .gurobi });
    defer std.testing.allocator.free(got);
    if (std.mem.indexOf(u8, got, "Gurobi: no libgurobi") != null or std.mem.indexOf(u8, got, "Gurobi: the environment did not start") != null) return error.SkipZigTest;
    try std.testing.expect(std.mem.indexOf(u8, got, "Solution: optimal\n") != null);
    try snaptest.snap(@src(),
        \\o:
        \\x | y
        \\--+--
        \\9 | 1
        \\(1 row)
        \\
    ).diff(testOutput(got));
}

test "integer and aggregate casts bind entity keys" {
    const got = try runForTest(
        \\define raw(a: i64, v: i64) { (2, 3); (1, 7) }
        \\entity Q(n: i64) { v: i64 }
        \\define Q(n, v) { (n as i64, v) in raw }
        \\entity P(n: i64) { v: i64 }
        \\define P(n, v) { exists a { (a, v) in raw and n = std::count { for b where (b, _) in raw and b < a } as i64 as P } }
        \\output o { for p in P, q in Q where p.v = q.v { p, q, v: p.v } }
    , .{});
    defer std.testing.allocator.free(got);
    try snaptest.snap(@src(),
        \\o:
        \\p | q | v
        \\--+---+--
        \\0 | 1 | 7
        \\1 | 2 | 3
        \\(2 rows)
        \\
    ).diff(testOutput(got));
}

test "mixed data and decision definitions contribute affine values" {
    const got = try runForTest(
        \\define first(i: i64) -> f64 { (1, 3.0) }
        \\choose x(i in 1..4) -> (v: continuous) { v >= 0.0 and v <= 5.0 }
        \\define before(i: i64) -> (v: f64) { i = 1 and v = first[i] }
        \\define before(i: i64) -> (v: f64) { i in 2..4 and exists j { j in 1..4 and j + 1 = i and v = x[j] } }
        \\require r { forall i in 1..4 { x[i] <= before[i] } }
        \\maximize z { std::sum { x[i] for i } }
        \\output o { total: std::sum { x[i] for i } }
    , .{});
    defer std.testing.allocator.free(got);
    try snaptest.snap(@src(),
        \\o:
        \\total
        \\-----
        \\9
        \\(1 row)
        \\
    ).diff(testOutput(got));
}

test "forwarded records and optional bounds retain uncapped decisions" {
    const got = try runForTest(
        \\define item { 1; 2 }
        \\define data(k: i64) -> (lo: i64, hi: f64) { (2, 1, 2.0) }
        \\define capped { 1 }
        \\define cap(i in capped) -> (lo: i64, hi: f64) { data[i + 1] }
        \\choose x(i in item) -> (v: continuous) {
        \\    v >= cap[i].lo orelse unbounded and v <= cap[i].hi orelse unbounded
        \\}
        \\require total { x[2] <= 7.0 }
        \\maximize z { std::sum { x[i] for i } }
        \\output o { for i in item { i, x: x[i] } }
    , .{});
    defer std.testing.allocator.free(got);
    try snaptest.snap(@src(),
        \\o:
        \\i | x
        \\--+--
        \\1 | 2
        \\2 | 7
        \\(2 rows)
        \\
    ).diff(testOutput(got));
}

test "solved fields after composite keys and inferred aggregate binders" {
    const got = try runForTest(
        \\entity S(a: string, b: string);
        \\define S { ("x", "y") }
        \\choose st(k: S, t: i64) -> (a: continuous, b: continuous, c: continuous) {
        \\    k in S and t = 1 and a <= 10.0 and b <= 20.0 and c <= 30.0
        \\}
        \\define first -> f64 { std::sum { st[k, 1].a for k } }
        \\maximize z { std::sum { a + b + c for k in S, a, b, c where (k, 1, a, b, c) in st } }
        \\output o { for k in S { via: first, a: st[k, 1].a, b: st[k, 1].b, c: st[k, 1].c } }
    , .{});
    defer std.testing.allocator.free(got);
    try snaptest.snap(@src(),
        \\o:
        \\via | a  | b  | c
        \\----+----+----+---
        \\10  | 10 | 20 | 30
        \\(1 row)
        \\
    ).diff(testOutput(got));
}

test "implicit entity heads check scalar bindings in calls and equalities" {
    const got = try runForTest(
        \\entity B(id: string);
        \\define B { "b1" }
        \\define text(k: string) -> (v: string) { ("x", "b1"); ("y", ""); ("z", "nope") }
        \\define byEq(k: string) -> (b: B) { b.id = text[k].v }
        \\define byCall(k: string) -> (b: B) { (k, b.id) in text }
        \\output o { eq: std::count { for k, b where (k, b) in byEq }, call: std::count { for k, b where (k, b) in byCall } }
    , .{});
    defer std.testing.allocator.free(got);
    try snaptest.snap(@src(),
        \\o:
        \\eq | call
        \\---+-----
        \\1  | 1
        \\(1 row)
        \\
    ).diff(testOutput(got));
}

test "repeated partial applications share a value only inside their own guard" {
    const got = try runForTest(
        \\function positive(x: i64) -> (v: i64) { x > 0 and v = x }
        \\function twice(x: i64) -> i64 { positive(x) + positive(x) }
        \\function guarded(x: i64) -> i64 { if x > 0 { twice(x) } else { twice(-x) orelse 7 } }
        \\output o { a: guarded(3), b: guarded(-2), c: guarded(0) }
    , .{});
    defer std.testing.allocator.free(got);
    try snaptest.snap(@src(),
        \\o:
        \\a | b | c
        \\--+---+--
        \\6 | 4 | 7
        \\(1 row)
        \\
    ).diff(testOutput(got));
}

test "literal function inputs bind aggregate groups, including empty groups" {
    const got = try runForTest(
        \\define sale { (1, 3); (1, 5); (2, 7) }
        \\function revenue(i: i64) -> i64 { std::sum { n for n where (i, n) in sale } }
        \\output o { first: revenue(1), missing: revenue(3) }
    , .{});
    defer std.testing.allocator.free(got);
    try snaptest.snap(@src(),
        \\o:
        \\first | missing
        \\------+--------
        \\8     | 0
        \\(1 row)
        \\
    ).diff(testOutput(got));
}

test "aggregate values read decision variables through nested functions" {
    const got = try runForTest(
        \\use solution;
        \\define item { 1; 2 }
        \\choose take(i in item) -> binary;
        \\function twice(x: f64) -> f64 { 2.0 * x }
        \\maximize total { std::sum { twice(twice(v)) for i, v where (i, v) in take } }
        \\output result { value: solution::objective }
    , .{});
    defer std.testing.allocator.free(got);
    try snaptest.snap(@src(),
        \\result:
        \\value
        \\-----
        \\8
        \\(1 row)
        \\
    ).diff(testOutput(got));
}

test "functions over finite data, nested calls, Boolean guards and affine arguments" {
    const got = try runForTest(
        \\module prices {
        \\    define raw(i: i64) -> i64 { (1, 4); (2, 9) }
        \\    function lookup(i: i64) -> i64 { raw[i] }
        \\    function unused(x: i64) -> i64 { x + 1 }
        \\}
        \\use prices::lookup as price;
        \\function large(i: i64) -> bool { price(i) > 5 }
        \\function twice(v: f64) -> f64 { v * 2.0 }
        \\choose x -> binary;
        \\maximize total { twice(x) }
        \\output o { for i in prices::raw where large(i) and (price(i)) as f64 > 5.0 {
        \\    i, n: std::math::sqrt(price(i)), fallback: price(3) orelse 7, value: twice(x)
        \\} }
    , .{});
    defer std.testing.allocator.free(got);
    try snaptest.snap(@src(),
        \\o:
        \\i | n | fallback | value
        \\--+---+----------+------
        \\2 | 3 | 7        | 2
        \\(1 row)
        \\
    ).diff(testOutput(got));
}

test "Boolean values in outputs, arguments, lookups and local bindings" {
    const got = try runForTest(
        \\define item { 1; 2; 3 }
        \\define flag(i: i64) -> bool { (1, true); (2, false) }
        \\define score(b: bool) -> i64 { (true, 1); (false, 0) }
        \\function flip(b: bool) -> bool { not b }
        \\define ready -> bool { forall i in item { i > 0 } }
        \\choose x -> binary;
        \\maximize total { x }
        \\output o { for i in item {
        \\    let ok: bool = flag[i] = true;
        \\    i, ok, disabled: flag[i] = false, off: not flag[i],
        \\    missing: flip(i in flag), points: score[ok and ready], on: x >= 1.0
        \\} }
    , .{});
    defer std.testing.allocator.free(got);
    try snaptest.snap(@src(),
        \\o:
        \\i | ok    | disabled | off   | missing | points | on
        \\--+-------+----------+-------+---------+--------+-----
        \\1 | true  | false    | false | false   | 1      | true
        \\2 | false | true     | true  | false   | 0      | true
        \\3 | false | false    | true  | true    | 0      | true
        \\(3 rows)
        \\
    ).diff(testOutput(got));
}

test "nested reads and computed local defaults preserve missing keys" {
    const got = try runForTest(
        \\define raw(k: string) -> string { ("x", "2.5") }
        \\function num(s: string) -> (v: f64) { s != "" and v = s as f64 }
        \\define key { "x"; "y" }
        \\define price(k in key) -> f64 { num(raw[k]) orelse 1.0 }
        \\define cost(k in key) -> f64 { let v = num(raw[k]) * 2.0; v orelse 3.0 }
        \\output o { for k in key { k, p: price[k], c: cost[k] } }
    , .{});
    defer std.testing.allocator.free(got);
    try snaptest.snap(@src(),
        \\o:
        \\k | p   | c
        \\--+-----+--
        \\x | 2.5 | 5
        \\y | 1   | 3
        \\(2 rows)
        \\
    ).diff(testOutput(got));
}

test "a run solves, prints its summary and outputs, and reports failed expectations" {
    const model =
        \\use std::sum;
        \\define demand(k: i64) -> (n: f64) { (1, 3.0); (2, 4.0) }
        \\choose ship(k: i64) -> (v: continuous) { k in demand and v >= 0.0 and v <= 10.0 }
        \\require meet { forall k in demand { ship[k] >= demand[k] } }
        \\minimize cost { sum { ship[k] for k } }
        \\output plan { for k in demand { k, v: ship[k] } }
        \\expect small { forall k in demand { ship[k] <= 3.5 } }
        \\
    ;
    try expectRun(model, .{}, snaptest.snap(@src(),
        \\plan:
        \\k | v
        \\--+--
        \\1 | 3
        \\2 | 4
        \\(2 rows)
        \\
        \\--- stderr
        \\Model: 2 variables (0 binary, 0 integer, 2 continuous), 2 constraints, 2 nonzeros
        \\Status: optimal (HiGHS 7)
        \\Solution: optimal
        \\Objective: cost (minimize)
        \\Objective value: 7
        \\Best bound: 7
        \\Grounding time: <snap:ignore>
        \\Solve time: <snap:ignore>
        \\model.mica:7:37: error: expectation small fails for 1 instance
        \\  |
        \\7 | expect small { forall k in demand { ship[k] <= 3.5 } }
        \\  |                                     ^~~~
        \\k | ship[k]
        \\--+--------
        \\2 | 4
        \\Expectations fail after solving (see above).
        \\Post-solve query time: <snap:ignore>
        \\--- status 1
        \\
    ));
    try expectRun(model, .{ .objective = "profit" }, snaptest.snap(@src(),
        \\--- stderr
        \\Unknown objective: profit
        \\Available objectives:
        \\  cost (minimize)
        \\--- status 2
        \\
    ));
}

test "a run reports infeasible requirements and data errors at the source" {
    // The bound and the requirement conflict.
    try expectRun(
        \\define cap(k: i64) -> (n: f64) { (1, 2.0) }
        \\choose x(k: i64) -> (v: continuous) { k in cap and v >= 0.0 and v <= cap[k] }
        \\require over { forall k in cap { x[k] >= 5.0 } }
        \\
    , .{}, snaptest.snap(@src(),
        \\--- stderr
        \\Model: 1 variable (0 binary, 0 integer, 1 continuous), 1 constraint, 1 nonzero
        \\Status: infeasible (HiGHS 8)
        \\Solution: no feasible solution found.
        \\Objective: feasibility
        \\Conflict: 1 requirement instance (bound propagation).
        \\Grounding time: <snap:ignore>
        \\Solve time: <snap:ignore>
        \\
        \\Conflicting requirements and decision bounds:
        \\  Contradiction: over(k=1) [lower]: 5 <= (1 * x(k=1).v)
        \\     the largest achievable activity is 2, but the lower bound is 5 (short by 3)
        \\  Declared decision bounds used:
        \\    x(k=1).v <= 2 (continuous)
        \\
        \\Source for over(k=1):
        \\  model.mica:3
        \\require over { forall k in cap { x[k] >= 5.0 } }
        \\
        \\Each step follows from the listed requirement and decision bounds; these requirements conflict even when integer decisions may take fractional values.
        \\The displayed conflict is not necessarily the only conflict.
        \\
        \\Next steps:
        \\  Check the data behind it: evaluate the `model::` data relations these requirements read.
        \\  Decide what may give: soften requirements in a copy of the model, e.g. `over`; see "Soft requirements" in `mica docs --full`.
        \\--- status 1
        \\
    ));
    // Two rows with one key.
    try expectRun(
        \\define cap(k: i64) -> (n: f64) { (1, 2.0); (1, 3.0) }
        \\choose x(k: i64) -> (v: continuous) { k in cap and v >= 0.0 and v <= cap[k] }
        \\
    , .{}, snaptest.snap(@src(),
        \\--- stderr
        \\model.mica:1:34: error: grounding failed: 'cap' has two rows with key (1), but a keyed relation has one row per key; keep one
        \\  |
        \\1 | define cap(k: i64) -> (n: f64) { (1, 2.0); (1, 3.0) }
        \\  |                                  ^
        \\--- status 1
        \\
    ));
    // An operation without a result.
    try expectRun(
        \\define stock(k: i64) -> (n: i64) { (1, 6); (2, 0) }
        \\define share(k: i64) -> (s: i64) { k in stock and s = 6 % stock[k] }
        \\choose x(k: i64) -> (v: continuous) { k in share and v >= 0.0 }
        \\
    , .{}, snaptest.snap(@src(),
        \\--- stderr
        \\model.mica:2:57: error: '%' has no result for 1 row of 'share' (division by zero)
        \\  |
        \\2 | define share(k: i64) -> (s: i64) { k in stock and s = 6 % stock[k] }
        \\  |                                                         ^
        \\model.mica: grounding failed: operations without a result (see above) are errors; guard them (e.g. `c != 0.0 and r = l / c`)
        \\--- status 1
        \\
    ));
}

test "a lazy requirement is solved again until a solve adds no row" {
    const model =
        \\use solution;
        \\use std::sum;
        \\define need(k: i64) -> (n: f64) { (1, 3.0); (2, 0.0); (3, 1.0) }
        \\choose x(k: i64) -> (v: continuous) { k in need and v >= 0.0 and v <= 9.0 }
        \\minimize total { sum { x[k] for k } }
        \\define short(k: i64) { solution::x::value[k] < need[k] }
        \\require enough { forall k in short { x[k] >= need[k] } }
        \\output level { for k in need { k, v: x[k] } }
        \\
    ;
    try expectRun(model, .{}, snaptest.snap(@src(),
        \\level:
        \\k | v
        \\--+--
        \\1 | 3
        \\2 | 0
        \\3 | 1
        \\(3 rows)
        \\--- stderr
        \\Model: 3 variables (0 binary, 0 integer, 3 continuous), 0 constraints, 0 nonzeros
        \\Solve 1: lazy requirements add 2 constraint rows
        \\Model: 3 variables (0 binary, 0 integer, 3 continuous), 2 constraints, 2 nonzeros
        \\Status: optimal (HiGHS 7)
        \\Solves: 2
        \\Solution: optimal
        \\Objective: total (minimize)
        \\Objective value: 4
        \\Best bound: 4
        \\Grounding time: <snap:ignore>
        \\Solve time: <snap:ignore>
        \\Post-solve query time: <snap:ignore>
        \\--- status 0
        \\
    ));
    // One solve is not enough.
    try expectRun(model, .{ .max_rounds = 1 }, snaptest.snap(@src(),
        \\--- stderr
        \\Model: 3 variables (0 binary, 0 integer, 3 continuous), 0 constraints, 0 nonzeros
        \\Solve 1: lazy requirements add 2 constraint rows
        \\Lazy requirements still add constraint rows after 1 solve (max_rounds in mica.zon), so the last solution does not satisfy them.
        \\--- status 1
        \\
    ));
}

test "solve times print in milliseconds, seconds, or minutes" {
    var buffer: [64]u8 = undefined;
    var writer: std.Io.Writer = .fixed(&buffer);
    for ([_]f64{ 0, 0.01234, 1.5, 59.999, 125.4 }) |seconds| try writer.print("{f}\n", .{Seconds{ .value = seconds }});
    try snaptest.snap(@src(),
        \\0.0 ms
        \\12.3 ms
        \\1.50 s
        \\60.00 s
        \\2m 05s
        \\
    ).diff(writer.buffered());
}
