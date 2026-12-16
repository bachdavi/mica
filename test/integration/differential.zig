//! Differential testing of the native evaluator against the test oracle, the
//! executable Lean semantics (`oracle.zig`), proven to compute the semantics
//! of `semantics/`.
//!
//! `compare` evaluates a Mica program (optionally over DuckDB tables created
//! by `setup`) natively and requires the oracle to agree on every concrete
//! relation: one without decision-valued columns or guards, declared by
//! `define`. The native engine reads external tables only through a snapshot
//! file, as `run` does; the oracle gets their rows as facts. Native
//! evaluation runs once, at the engine's batch size.
//!
//! The oracle must also report exactly the declarations native evaluation
//! finds reaching an undefined operation and exactly the failing expectation
//! instances. Programs with requirements or objectives are checked further:
//! the requirement instances (false ones included, as instances without
//! rows), the solver model (decisions with kinds and bounds, rows per
//! instance, objectives) and a solved
//! solution, against the oracle's model; the solve's optimum against the
//! optimum of the oracle's big-M program, proven to be the program's. The solver model is rendered
//! canonically (variables and roots by name and keys, rows sorted within
//! their root) and appended to the returned text, for snapshots.
//!
//! Every program is compiled twice: unoptimized, checked as above, and
//! optimized (`Air.Options.optimize`), checked only where optimization must preserve
//! meaning. Intermediate relations are internal to an optimized program: the
//! rows of `define` relations are not compared (passes may inline, restrict or
//! drop them). What is compared: the declarations reported as reaching an
//! undefined operation, restricted to the observable closure
//! (`Air.observable`), requirement instances, the solver model restricted to
//! observable declarations, and the solution. Optimization keeps every AIR
//! relation's ID, name and columns (a relation may lose its definitions), so
//! the oracle's report of the unoptimized program applies to both.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const DuckDbLibrary = mica.DuckDbLibrary;
const Ast = mica.Ast;
const file_modules = mica.file_modules;
const SourceSet = mica.SourceSet;
const Air = mica.Air;
const Plan = mica.Plan;
const Relation = mica.Relation;
const DatabaseFile = mica.DatabaseFile;
const NativeDatabase = mica.Database;
const Evaluator = mica.evaluator;
const DuckDbCatalog = mica.DuckDbCatalog;
const duckdb = mica.duckdb_connector;
const Inputs = mica.Inputs;
const external_sources = mica.external;
const Grounding = mica.Grounding;
const native_model = mica.model_builder;
const SolverModel = mica.SolverModel;
const types = mica.types;
const differential_cases = @import("differential_cases.zig");
const oracle_check = @import("oracle.zig");
const core_export = @import("core_export.zig");
const undefined_rows = mica.undefined_rows;
const backend = mica.backend;
const Solver = mica.Solver;
const snaptest = mica.snaptest;
const text_table = mica.text_table;

/// The oracle sums exactly and native evaluation in some order, so floats
/// compare to 12 significant digits rather than bit for bit.
const significant_digits = 12;
const render_options: text_table.Options = .{ .significant_digits = significant_digits };

pub const Options = struct {
    setup: [:0]const u8 = "",
    /// A model correspondence test must exercise the symbolic oracle.
    require_model: bool = false,
    /// As in a saved query, evaluate outputs and deferred checks with
    /// concrete values supplied between the model and the query.
    saved: ?struct { prelude_start: usize, query_start: usize, after_solve: []const []const u8 } = null,
    /// Reordering alternatives renumbers big-M indicators. Compare the
    /// alternatives themselves when rendering metamorphic variants.
    render_alternatives: bool = false,
    /// Kill oracle runs that take longer (the program is skipped).
    oracle_timeout_ms: ?u64 = null,
};

/// Evaluate `source` natively and require the oracle to agree.
/// Returns the native rendering (caller-owned); fails for programs native
/// evaluation rejects, except non-affine models ("unsupported").
pub fn run(source: [:0]const u8, options: Options) ![]u8 {
    return switch (try compare(std.testing.allocator, source, options)) {
        .matched => |text| text,
        .unsupported => std.testing.allocator.dupe(u8, "unsupported\n"),
        .rejected => error.GroundingFailed,
        .skipped => |reason| {
            std.debug.print("program rejected ({s}):\n{s}\n", .{ reason, source });
            return error.ProgramRejected;
        },
    };
}

pub const Outcome = union(enum) {
    /// Agreeing results; the native rendering, owned by the caller.
    matched: []u8,
    /// The planner finds the model non-affine, and native grounding rejects it.
    unsupported,
    /// Native grounding rejects the model for a documented reason (the error
    /// name): several decision-dependent conditions for one tuple, an
    /// alternative over decisions without finite bounds, or an objective
    /// without exactly one exact value.
    rejected: []const u8,
    /// Not a comparable program: rejected by parsing, analysis, or planning,
    /// with a requirement domain grounding does not support, or outside what
    /// the oracle reads (`core_export`).
    skipped: []const u8,
};

/// Differential check of one program. Errors (after printing the program) on
/// any disagreement, and on native evaluation failing for another reason.
pub fn compare(gpa: std.mem.Allocator, source: [:0]const u8, options: Options) !Outcome {
    const duck = try DuckDbLibrary.load();
    var db: DuckDbLibrary.Database = null;
    if (duck.open(null, &db) != .success) return error.QueryFailed;
    defer duck.close(&db);
    var connection: DuckDbLibrary.Connection = null;
    if (duck.connect(db, &connection) != .success) return error.QueryFailed;
    defer duck.disconnect(&connection);
    if (options.setup.len != 0) try exec(connection, options.setup, true);

    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    if (tree.errors.items.len != 0) return .{ .skipped = "syntax" };
    var adapter = DuckDbCatalog.init(connection);
    var air = if (options.saved) |saved| try Air.analyzeWithOptions(gpa, &tree, .{
        .catalog = adapter.catalog(),
        .prelude_start = saved.prelude_start,
        .query_start = saved.query_start,
        .after_solve = saved.after_solve,
    }) else try Air.analyzeWithCatalog(gpa, &tree, adapter.catalog());
    defer air.deinit();
    if (air.diagnostics.len != 0) return .{ .skipped = "analysis" };
    var plan = Plan.init(gpa, &air) catch |err| switch (err) {
        // Analysis promises an evaluation order (`Air.checkSafety`): a program
        // it accepts that the planner cannot order is a bug in one of them.
        error.OutOfMemory, error.UnplannablePredicate => return err,
        else => return .{ .skipped = "planning" },
    };
    defer plan.deinit();

    // The affine gate alone decides what grounding supports; ineligible
    // plans are never evaluated (grounding asserts what the gate checks).
    if (plan.affine.ineligible != null) return .unsupported;

    // The oracle's results live in `oracle_arena` until `compare` returns.
    var oracle_arena = std.heap.ArenaAllocator.init(gpa);
    defer oracle_arena.deinit();
    var loader: OracleLoader = .{ .gpa = gpa, .connection = connection };
    const external: core_export.External = .{ .context = &loader, .load = OracleLoader.load };
    const expected = switch (try oracle_check.checkAir(oracle_arena.allocator(), &air, source, external, options.oracle_timeout_ms)) {
        .matched => |r| r,
        .skipped => |reason| return .{ .skipped = reason },
    };
    if (options.require_model) {
        const a = oracle_arena.allocator();
        const model = try parseModel(a, &plan, expected.model) orelse return report(source, error.MissingOracleModel);
        if (try oracleModelLines(a, &plan, model, null) == null) return report(source, error.UnsupportedOracleRows);
    }
    // Table headings of each relation, in `oracle_arena`.
    const columns = try oracle_arena.allocator().alloc([]const []const u8, air.relations.len);
    for (columns, 0..) |*names, id| names.* = try air.columnNames(oracle_arena.allocator(), @intCast(id));
    const text = switch (try evaluate(gpa, connection, &plan, columns, expected, source, null, options.render_alternatives, &.{})) {
        .matched => |text| text,
        else => |outcome| return outcome,
    };
    errdefer gpa.free(text);
    if (options.saved == null) try checkOptimized(gpa, connection, &tree, &air, columns, expected, source);
    return .{ .matched = text };
}

/// Compile `tree` again, optimized, and check it against
/// the oracle's report of the unoptimized `air` on its observable relations.
/// Called once the unoptimized program matched, so the optimized one must
/// match too.
fn checkOptimized(gpa: std.mem.Allocator, connection: DuckDbLibrary.Connection, tree: *const Ast, air: *const Air, columns: []const []const []const u8, expected: oracle_check.Report, source: [:0]const u8) !void {
    var adapter = DuckDbCatalog.init(connection);
    var optimized = try Air.analyzeWithOptions(gpa, tree, .{ .catalog = adapter.catalog(), .optimize = true });
    defer optimized.deinit();
    if (optimized.diagnostics.len != 0) {
        std.debug.print("optimized analysis: {s}\n", .{optimized.diagnostics[0].message});
        return report(source, error.OptimizedAnalysisFailed);
    }
    // Relations keep their IDs and schemas; passes may only add relations.
    if (optimized.relations.len < air.relations.len) return report(source, error.OptimizedRelationsRenumbered);
    for (air.relations, optimized.relations[0..air.relations.len]) |before, after| {
        if (!std.mem.eql(u8, before.name, after.name) or !std.mem.eql(types.Type, before.columns, after.columns)) {
            std.debug.print("relation {s} became {s}\n", .{ before.name, after.name });
            return report(source, error.OptimizedRelationsRenumbered);
        }
    }
    var plan = Plan.init(gpa, &optimized) catch |err| switch (err) {
        error.OutOfMemory => return err,
        else => return report(source, err),
    };
    defer plan.deinit();
    if (plan.affine.ineligible != null) return report(source, error.OptimizedModelIneligible);
    const visible = try air.observable(gpa);
    defer gpa.free(visible);
    switch (try evaluate(gpa, connection, &plan, columns, expected, source, visible, false, optimized.integrity_checks)) {
        .matched => |text| gpa.free(text),
        else => |outcome| {
            std.debug.print("the unoptimized program matched, the optimized one is {t}\n", .{outcome});
            return report(source, error.OptimizedOutcomeDiffers);
        },
    }
}

/// Whether checks cover relation `id`: all relations when `visible` is null,
/// else the observable ones (relations a pass added are not).
fn observed(visible: ?[]const bool, id: usize) bool {
    const mask = visible orelse return true;
    return id < mask.len and mask[id];
}

/// Evaluate `plan` natively and check it against the oracle's `expected`
/// report, on the relations `visible` selects (all when null). `columns`
/// names the columns of each relation of the unoptimized program, whose IDs
/// the optimized one keeps. `.matched` holds the rendering, owned by the
/// caller; other outcomes are documented rejections.
fn evaluate(gpa: std.mem.Allocator, connection: DuckDbLibrary.Connection, plan: *const Plan, columns: []const []const []const u8, expected: oracle_check.Report, source: [:0]const u8, visible: ?[]const bool, render_alternatives: bool, checks: []const Air.IntegrityCheck) !Outcome {
    const io = std.testing.io;
    var compared: std.ArrayList(Plan.RelationId) = .empty;
    defer compared.deinit(gpa);
    for (plan.relations, 0..) |relation, id| {
        if (relation.kind != .relation or relation.guarded or relation.requires_binding) continue;
        if (std.mem.indexOfScalar(bool, relation.symbolic, true) != null) continue;
        // Relation rows of an optimized program are internal.
        if (visible != null) continue;
        try compared.append(gpa, @intCast(id));
    }
    var has_model = false;
    for (plan.rules) |rule| has_model = has_model or rule.sink != null;

    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var directory: [4096]u8 = undefined;
    const len = try tmp.dir.realPath(io, &directory);
    const path = try std.fmt.allocPrint(gpa, "{s}/inputs.db", .{directory[0..len]});
    defer gpa.free(path);
    const sources = try external_sources.sources(gpa, plan);
    defer external_sources.freeSources(gpa, sources);
    const inputs: Inputs = .{ .io = io, .connection = connection };
    var diagnostic: external_sources.Diagnostic = .{};
    try inputs.snapshot(gpa, sources, path, &diagnostic);
    var snapshot = try DatabaseFile.open(gpa, io, path);
    defer snapshot.deinit();

    var state = try NativeDatabase.init(gpa, plan);
    defer state.deinit(gpa);
    try state.attach(gpa, plan, &snapshot, null);
    var text: std.Io.Writer.Allocating = .init(gpa);
    defer text.deinit();
    const counts = try gpa.alloc(u64, plan.graph.operators.len);
    defer gpa.free(counts);
    @memset(counts, 0);
    var grounding = try Grounding.init(gpa);
    defer grounding.deinit();
    var duplicates: std.ArrayList(Evaluator.Duplicate) = .empty;
    defer {
        for (duplicates.items) |duplicate| gpa.free(duplicate.key);
        duplicates.deinit(gpa);
    }
    Evaluator.execute(gpa, plan, &state, .{ .grounding = &grounding, .undefined_rows = counts, .duplicates = &duplicates }) catch |e| {
        if (e == error.DuplicateKey) try checkDuplicateKeys(duplicates.items, expected, source);
        return failed(source, e);
    };
    try checkDuplicateKeys(&.{}, expected, source);
    for (compared.items, 0..) |id, index| {
        if (index != 0) try text.writer.writeByte('\n');
        try text_table.writeRelation(gpa, &text.writer, plan.relations[id].name, columns[id], &state.relations[id], render_options);
    }
    if (has_model) {
        var recorded_arena = std.heap.ArenaAllocator.init(gpa);
        defer recorded_arena.deinit();
        var disjunctions: std.ArrayList(native_model.Options.Disjunction) = .empty;
        var model = native_model.build(gpa, plan, &state, &grounding, .{ .record = .{ .arena = recorded_arena.allocator(), .list = &disjunctions } }) catch |e| return failed(source, e);
        defer model.deinit();
        const recorded: Recorded = .{ .grounding = &grounding, .disjunctions = disjunctions.items };
        if (visible == null) try renderModel(gpa, &model, &text.writer, if (render_alternatives) recorded else null);
        try checkReport(gpa, plan, counts, &model, recorded, expected, source, visible);
        try checkInstances(gpa, plan, &model, expected, source, visible);
        try checkSolution(gpa, plan, &model, expected, source, visible);
    }
    // Cast failures and missing contributions are observable even when
    // the optimizer can discard other intermediate tables.
    if (visible == null or checks.len != 0) try checkRelations(gpa, plan, &state, columns, expected, source, if (visible == null) null else checks);
    if (!has_model) try checkReport(gpa, plan, counts, null, null, expected, source, visible);
    return .{ .matched = try text.toOwnedSlice() };
}

/// Every concrete relation the oracle evaluated must equal native's.
fn checkRelations(gpa: std.mem.Allocator, plan: *const Plan, state: *const NativeDatabase, columns: []const []const []const u8, expected: oracle_check.Report, source: []const u8, reports_only: ?[]const Air.IntegrityCheck) !void {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var want: std.Io.Writer.Allocating = .init(a);
    var got: std.Io.Writer.Allocating = .init(a);
    for (plan.relations[0..expected.relations.len], expected.relations, 0..) |definition, rows, id| {
        const tuples = rows orelse continue;
        if (reports_only) |checks| {
            for (checks) |check| {
                if (check.report == id) break;
            } else continue;
        }
        if (definition.kind != .relation or definition.guarded or std.mem.indexOfScalar(bool, definition.symbolic, true) != null) continue;
        var relation = try Relation.init(gpa, definition.columns);
        defer relation.deinit(gpa);
        for (tuples) |tuple| try relation.appendRow(gpa, tuple);
        try relation.sortAndDeduplicate(gpa);
        try text_table.writeRelation(gpa, &want.writer, definition.name, columns[id], &relation, render_options);
        try text_table.writeRelation(gpa, &got.writer, definition.name, columns[id], &state.relations[id], render_options);
    }
    std.testing.expectEqualStrings(want.written(), got.written()) catch |e| {
        std.debug.print("the Lean oracle disagrees with native\n", .{});
        return report(source, e);
    };
}

/// The oracle must report exactly the declarations native evaluation finds
/// reaching an undefined operation, and exactly the false instances of
/// requirements without decisions, among the declarations it evaluates; and
/// its solver model must equal native's (`checkModel`).
fn checkReport(gpa: std.mem.Allocator, plan: *const Plan, counts: []const u64, model: ?*const SolverModel, recorded: ?Recorded, expected: oracle_check.Report, source: [:0]const u8, visible: ?[]const bool) !void {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const considered = try a.alloc(bool, plan.relations.len);
    for (considered, 0..) |*consider, id| consider.* = observed(visible, id);
    for (expected.skipped) |id| considered[id] = false;
    const native = try a.alloc(bool, plan.relations.len);
    @memset(native, false);
    for (try undefined_rows.sites(a, plan, counts)) |site| native[site.relation] = considered[site.relation];
    const oracle = try a.alloc(bool, plan.relations.len);
    @memset(oracle, false);
    // As in undefined_rows.ignoreSides, an absent diagnostic operand is
    // not another model error. Still compare the expectation and side rows.
    for (expected.undefined) |id| oracle[id] = observed(visible, id) and plan.relations[id].role != .side;
    for (plan.relations, native, oracle) |relation, n, o| {
        if (n == o) continue;
        std.debug.print("{s} {s} an undefined operation natively but {s} in the Lean semantics\n", .{ relation.name, if (n) "reaches" else "does not reach", if (o) "does" else "does not" });
        return report(source, error.UndefinedReportDiffers);
    }
    const m = model orelse return;
    try checkModel(a, plan, m, recorded, try parseModel(a, plan, expected.model), source, visible);
    // Expectations: as many failing instances per expectation, and every instance native
    // samples among the oracle's.
    for (m.expect_failures) |failure| {
        var oracle_count: u64 = 0;
        for (expected.check_failures) |instance| oracle_count += @intFromBool(instance.relation == failure.declaration);
        if (oracle_count != failure.count) {
            std.debug.print("expectation {s} fails for {d} instances natively but {d} in the Lean semantics\n", .{ failure.expectation, failure.count, oracle_count });
            return report(source, error.CheckFailuresDiffer);
        }
        for (failure.samples) |keys| {
            const rendered = try oracle_check.renderInstance(a, failure.declaration, keys);
            const found = for (expected.check_failures) |instance| {
                if (instance.relation == failure.declaration and std.mem.eql(u8, rendered, try std.fmt.allocPrint(a, "r{d}({s})", .{ instance.relation, instance.keys }))) break true;
            } else false;
            if (!found) {
                std.debug.print("expectation {s} fails natively for {s}, which the Lean semantics does not report\n", .{ failure.expectation, rendered });
                return report(source, error.CheckFailuresDiffer);
            }
        }
    }
    for (expected.check_failures) |instance| {
        const reported = for (m.expect_failures) |failure| {
            if (failure.declaration == instance.relation) break true;
        } else false;
        if (!reported and considered[instance.relation]) {
            std.debug.print("expectation r{d} fails in the Lean semantics for ({s}) but not natively\n", .{ instance.relation, instance.keys });
            return report(source, error.CheckFailuresDiffer);
        }
    }
}

/// The oracle's solver model (`Mica.Sym.model`), parsed. Decisions and terms
/// are labeled as `nativeModelLines` labels native variables.
const OracleModel = struct {
    decisions: []const Decision,
    instances: []const Instance,
    objectives: []const Objective,

    const Decision = struct { declaration: Air.RelationId, label: []const u8, kind: Air.DecisionType, lower: f64, upper: f64 };
    /// `Σ values[i]·labels[i] + constant op 0`.
    const Row = struct { labels: []const []const u8, values: []const f64, constant: f64, op: Op };
    const Op = enum { le, ge, eq, lt, gt, ne };
    /// The instance holds when all rows of one alternative do (none: false).
    const Instance = struct { declaration: Air.RelationId, keys: []const types.Value, alternatives: []const []const Row };
    const Objective = struct { declaration: Air.RelationId, sense: []const u8, value: Row };

    fn evaluate(row: Row, index: std.StringHashMapUnmanaged(usize), values: []const f64) ?struct { activity: f64, magnitude: f64 } {
        var activity = row.constant;
        var magnitude = @abs(row.constant);
        for (row.labels, row.values) |label, coefficient| {
            const x = values[index.get(label) orelse return null];
            activity += coefficient * x;
            magnitude += @abs(coefficient * x);
        }
        return .{ .activity = activity, .magnitude = magnitude };
    }
};

/// Parse the oracle's model; null when it reports a declaration outside the
/// fragment solvers accept, a decision row that is not a bound of its own
/// decision, or an objective without a value. Allocated in `a`.
fn parseModel(a: std.mem.Allocator, plan: *const Plan, model: std.json.Value) !?OracleModel {
    if (model.object.get("unsupported").?.array.items.len != 0) return null;
    var decisions: std.ArrayList(OracleModel.Decision) = .empty;
    for (model.object.get("decisions").?.array.items) |decision| {
        const object = decision.object;
        const label = try oracleLabel(a, plan, decision);
        const kind = std.meta.stringToEnum(Air.DecisionType, object.get("kind").?.string).?;
        const default = kind.defaultBounds();
        var lower = default.lower;
        var upper = default.upper;
        const rows = object.get("rows").?;
        if (rows != .array) return null; // an error, or bounds false at an instance
        for (rows.array.items) |item| {
            const row = (try parseRow(a, plan, item)) orelse return null;
            if (row.labels.len != 1 or !std.mem.eql(u8, row.labels[0], label)) return null;
            // c·x + d op 0, so x op' -d/c.
            const coefficient = row.values[0];
            const bound = -row.constant / coefficient;
            switch (row.op) {
                .eq => {
                    lower = @max(lower, bound);
                    upper = @min(upper, bound);
                },
                .le, .ge => if ((row.op == .le) == (coefficient > 0)) {
                    upper = @min(upper, bound);
                } else {
                    lower = @max(lower, bound);
                },
                .lt, .gt, .ne => return null,
            }
        }
        try decisions.append(a, .{ .declaration = try oracle_check.relationId(object.get("rel").?.string), .label = label, .kind = kind, .lower = lower, .upper = upper });
    }
    var instances: std.ArrayList(OracleModel.Instance) = .empty;
    for (model.object.get("requirements").?.array.items) |instance| {
        const object = instance.object;
        const keys = object.get("keys").?.array.items;
        const key_values = try a.alloc(types.Value, keys.len);
        for (key_values, keys) |*v, k| v.* = try oracle_check.oracleValue(k);
        const listed = switch (object.get("alternatives").?) {
            .array => |list| list.items,
            else => return null, // an error
        };
        const alternatives = try a.alloc([]const OracleModel.Row, listed.len);
        for (alternatives, listed) |*alternative, item| {
            const rows = try a.alloc(OracleModel.Row, item.array.items.len);
            for (rows, item.array.items) |*dest, row| dest.* = (try parseRow(a, plan, row)) orelse return null;
            alternative.* = rows;
        }
        try instances.append(a, .{ .declaration = try oracle_check.relationId(object.get("rel").?.string), .keys = key_values, .alternatives = alternatives });
    }
    var objectives: std.ArrayList(OracleModel.Objective) = .empty;
    for (model.object.get("objectives").?.array.items) |objective| {
        const object = objective.object;
        const value = object.get("value").?;
        if (value.object.get("error") != null) return null;
        const labels, const values, const constant = try oracleTerms(a, plan, value);
        try objectives.append(a, .{
            .declaration = try oracle_check.relationId(object.get("rel").?.string),
            .sense = object.get("sense").?.string,
            .value = .{ .labels = labels, .values = values, .constant = constant, .op = .eq },
        });
    }
    return .{ .decisions = decisions.items, .instances = instances.items, .objectives = objectives.items };
}

/// A row `{"op", "lhs"}` (`lhs op 0`); null for an operator a solver row
/// cannot state.
fn parseRow(a: std.mem.Allocator, plan: *const Plan, row: std.json.Value) !?OracleModel.Row {
    const op = std.meta.stringToEnum(OracleModel.Op, row.object.get("op").?.string) orelse return null;
    const labels, const values, const constant = try oracleTerms(a, plan, row.object.get("lhs").?);
    return .{ .labels = labels, .values = values, .constant = constant, .op = op };
}

/// The model of the symbolic Lean semantics must equal the native solver
/// model, compared canonically: the same decisions (by declaration, keys and
/// column) with kinds and bounds, the same rows per requirement instance
/// (constant-true rows dropped; an instance with a contradiction is `false`),
/// the same objectives. Skipped when the oracle finds a declaration outside
/// the fragment solvers accept (`want` null).
fn checkModel(a: std.mem.Allocator, plan: *const Plan, model: *const SolverModel, recorded: ?Recorded, want_model: ?OracleModel, source: [:0]const u8, visible: ?[]const bool) !void {
    const want = (try oracleModelLines(a, plan, want_model orelse return, visible)) orelse return;
    const got = try nativeModelLines(a, model, recorded, visible);
    const same = want.len == got.len and for (want, got) |x, y| {
        if (!std.mem.eql(u8, x, y)) break false;
    } else true;
    if (same) return;
    std.debug.print("solver model differs from the Lean semantics\nnative:\n", .{});
    for (got) |line| std.debug.print("  {s}\n", .{line});
    std.debug.print("Lean semantics:\n", .{});
    for (want) |line| std.debug.print("  {s}\n", .{line});
    return report(source, error.ModelDiffers);
}

/// A root's rows for comparison: `true` rows dropped, `false` if any row is.
fn rootLine(a: std.mem.Allocator, head: []const u8, rows: []const []const u8) ![]const u8 {
    var kept: std.ArrayList([]const u8) = .empty;
    for (rows) |row| {
        if (std.mem.eql(u8, row, "false")) return std.fmt.allocPrint(a, "{s}: false", .{head});
        if (!std.mem.eql(u8, row, "true")) try kept.append(a, row);
    }
    std.mem.sort([]const u8, kept.items, {}, lessThan);
    return std.fmt.allocPrint(a, "{s}: {s}", .{ head, try std.mem.join(a, "; ", kept.items) });
}

/// A disjunctive root's line: its alternatives, each its rows (`true` rows
/// dropped, sorted), sorted and separated by `|`. Alternatives must be
/// normalized (none `false`, none empty, distinct).
fn disjunctionLine(a: std.mem.Allocator, head: []const u8, alternatives: []const []const []const u8) ![]const u8 {
    const rendered = try a.alloc([]const u8, alternatives.len);
    for (rendered, alternatives) |*line, rows| {
        var kept: std.ArrayList([]const u8) = .empty;
        for (rows) |row| if (!std.mem.eql(u8, row, "true")) try kept.append(a, row);
        std.mem.sort([]const u8, kept.items, {}, lessThan);
        line.* = try std.mem.join(a, "; ", kept.items);
    }
    std.mem.sort([]const u8, rendered, {}, lessThan);
    return std.fmt.allocPrint(a, "{s}: either {s}", .{ head, try std.mem.join(a, " | ", rendered) });
}

/// The engine's disjunctive instances before big-M lowering
/// (`native_model.Options.record`), over the grounding's rows.
pub const Recorded = struct {
    grounding: *const Grounding,
    disjunctions: []const native_model.Options.Disjunction,
};

fn variableLabel(a: std.mem.Allocator, variable: SolverModel.Variable) ![]const u8 {
    return std.fmt.allocPrint(a, "{s}{f}#{d}", .{ variable.name, Keys{ .values = variable.keys }, variable.column });
}

/// Lines of the declarations `visible` selects (all when null). With
/// `recorded`, a disjunctive root is its alternatives (`disjunctionLine`)
/// instead of its lowered rows, and indicators are not listed.
pub fn nativeModelLines(a: std.mem.Allocator, model: *const SolverModel, recorded: ?Recorded, visible: ?[]const bool) ![]const []const u8 {
    const labels = try a.alloc([]const u8, model.variables.len);
    var lines: std.ArrayList([]const u8) = .empty;
    for (model.variables, labels) |variable, *label| {
        label.* = try variableLabel(a, variable);
        if (!observed(visible, variable.declaration) or (recorded != null and variable.origin == .indicator)) continue;
        try lines.append(a, try std.fmt.allocPrint(a, "choose {s} {t} [{s}, {s}]", .{ label.*, variable.kind, try number(a, variable.lower), try number(a, variable.upper) }));
    }
    const m = model.matrix;
    for (model.roots, 0..) |root, id| {
        if (!observed(visible, root.declaration)) continue;
        const disjunction = if (recorded) |r| for (r.disjunctions) |d| {
            if (d.root == id) break d;
        } else null else null;
        if (disjunction) |d| {
            const g = recorded.?.grounding;
            const alternatives = try a.alloc([]const []const u8, d.alternatives.len);
            for (alternatives, d.alternatives) |*rows, alternative| {
                const rendered = try a.alloc([]const u8, alternative.len);
                for (rendered, alternative) |*text, row| {
                    const terms_of = g.rowTerms(row);
                    const columns = terms_of.variables;
                    const values = try a.alloc(f64, terms_of.coefficients.len);
                    for (values, terms_of.coefficients) |*value, coefficient| value.* = g.rounded(coefficient);
                    text.* = try comparisonRow(a, labels, columns, values, g.rounded(g.row_lower.items[row]), g.rounded(g.row_upper.items[row]));
                }
                rows.* = rendered;
            }
            try lines.append(a, try disjunctionLine(a, try std.fmt.allocPrint(a, "{t} {s}{f}", .{ root.kind, root.name, Keys{ .values = root.keys } }), alternatives));
            continue;
        }
        var rows: std.ArrayList([]const u8) = .empty;
        for (m.roots, 0..) |owner, row| if (owner == id) {
            try rows.append(a, try comparisonRow(a, labels, m.columns[m.starts[row]..m.starts[row + 1]], m.values[m.starts[row]..m.starts[row + 1]], m.lower[row], m.upper[row]));
        };
        for (m.objectives) |objective| if (objective.root == id) {
            try rows.append(a, try std.fmt.allocPrint(a, "{s} + {s}", .{ try number(a, objective.offset), try terms(a, labels, m.objective_columns[objective.start..objective.end], m.objective_values[objective.start..objective.end]) }));
        };
        const head = try std.fmt.allocPrint(a, "{t} {s}{f}", .{ root.kind, root.name, Keys{ .values = root.keys } });
        if (recorded != null) {
            try lines.append(a, try rootLine(a, head, rows.items));
        } else {
            // Matrix snapshots retain even the constant rows.
            std.mem.sort([]const u8, rows.items, {}, lessThan);
            try lines.append(a, try std.fmt.allocPrint(a, "{s}: {s}", .{ head, try std.mem.join(a, "; ", rows.items) }));
        }
    }
    std.mem.sort([]const u8, lines.items, {}, lessThan);
    return lines.items;
}

/// An entity choice owns both its candidate bits and its exactly-one
/// requirement. Only their display names coincide; keep the core IDs.
fn modelName(plan: *const Plan, id: Plan.RelationId) []const u8 {
    return plan.relations[plan.relations[id].role.choiceView() orelse id].name;
}

/// Label of a decision the oracle printed, as `nativeModelLines` labels it.
fn oracleLabel(a: std.mem.Allocator, plan: *const Plan, term: std.json.Value) ![]const u8 {
    const object = term.object;
    const keys = object.get("keys").?.array.items;
    const values = try a.alloc(types.Value, keys.len);
    for (values, keys) |*v, k| v.* = try oracle_check.oracleValue(k);
    const id = try oracle_check.relationId(object.get("rel").?.string);
    return std.fmt.allocPrint(a, "{s}{f}#{d}", .{ modelName(plan, id), Keys{ .values = values }, object.get("col").?.integer });
}

/// Labels, coefficients and constant of an oracle affine form.
fn oracleTerms(a: std.mem.Allocator, plan: *const Plan, lin: std.json.Value) !struct { []const []const u8, []const f64, f64 } {
    const items = lin.object.get("terms").?.array.items;
    const labels = try a.alloc([]const u8, items.len);
    const values = try a.alloc(f64, items.len);
    for (items, labels, values) |term, *label, *value| {
        label.* = try oracleLabel(a, plan, term);
        value.* = try oracle_check.oracleNumber(term.object.get("coef").?);
    }
    return .{ labels, values, try oracle_check.oracleNumber(lin.object.get("const").?) };
}

/// Canonical lines of the oracle's model, as `nativeModelLines` renders;
/// null when a strict row has no exact closed form (native rejects it).
fn oracleModelLines(a: std.mem.Allocator, plan: *const Plan, model: OracleModel, visible: ?[]const bool) !?[]const []const u8 {
    var lines: std.ArrayList([]const u8) = .empty;
    var columns: std.ArrayList(u32) = .empty;
    var kinds: std.StringHashMapUnmanaged(Air.DecisionType) = .empty;
    for (model.decisions) |decision| {
        try kinds.put(a, decision.label, decision.kind);
        if (!observed(visible, decision.declaration)) continue;
        try lines.append(a, try std.fmt.allocPrint(a, "choose {s} {t} [{s}, {s}]", .{ decision.label, decision.kind, try number(a, decision.lower), try number(a, decision.upper) }));
    }
    for (model.instances) |instance| {
        if (!observed(visible, instance.declaration)) continue;
        const head = try std.fmt.allocPrint(a, "requirement {s}{f}", .{ modelName(plan, instance.declaration), Keys{ .values = instance.keys } });
        const alternatives = (try closedAlternatives(a, instance.alternatives, kinds)) orelse return null;
        try lines.append(a, switch (alternatives.len) {
            0 => try rootLine(a, head, &.{"false"}),
            1 => try rootLine(a, head, alternatives[0]),
            else => try disjunctionLine(a, head, alternatives),
        });
    }
    for (model.objectives) |objective| {
        if (!observed(visible, objective.declaration)) continue;
        columns.clearRetainingCapacity();
        for (0..objective.value.labels.len) |i| try columns.append(a, @intCast(i));
        const head = try std.fmt.allocPrint(a, "{s} {s}()", .{ objective.sense, plan.relations[objective.declaration].name });
        const row = try std.fmt.allocPrint(a, "{s} + {s}", .{ try number(a, objective.value.constant), try terms(a, objective.value.labels, columns.items, objective.value.values) });
        try lines.append(a, try rootLine(a, head, &.{row}));
    }
    std.mem.sort([]const u8, lines.items, {}, lessThan);
    return lines.items;
}

/// An instance's alternatives as native normalizes them
/// (`native_model` `normalize`): rows rendered as closed rows (strict and
/// `!=` rows over integral terms tightened, `!=` splitting its alternative),
/// constant rows deciding, duplicates and alternatives containing another
/// dropped; one empty alternative when the instance holds. Null when a
/// strict row has no exact closed form.
fn closedAlternatives(a: std.mem.Allocator, alternatives: []const []const OracleModel.Row, kinds: std.StringHashMapUnmanaged(Air.DecisionType)) !?[]const []const []const u8 {
    const inf = std.math.inf(f64);
    var result: std.ArrayList([]const []const u8) = .empty;
    for (alternatives) |alternative| {
        var partial: std.ArrayList(std.ArrayList([]const u8)) = .empty;
        try partial.append(a, .empty);
        for (alternative) |row| {
            const bound = -row.constant;
            if (row.labels.len == 0) {
                const holds = switch (row.op) {
                    .le => 0 <= bound,
                    .ge => 0 >= bound,
                    .eq => 0 == bound,
                    .lt => 0 < bound,
                    .gt => 0 > bound,
                    .ne => 0 != bound,
                };
                if (holds) continue;
                partial.clearRetainingCapacity();
                break;
            }
            const columns = try a.alloc(u32, row.labels.len);
            for (columns, 0..) |*col, i| col.* = @intCast(i);
            const Bounds = struct { f64, f64 };
            const closed: []const Bounds = switch (row.op) {
                .le => &.{.{ -inf, bound }},
                .ge => &.{.{ bound, inf }},
                .eq => &.{.{ bound, bound }},
                .lt, .gt, .ne => blk: {
                    // Integral terms: integer decisions, dyadic coefficients.
                    var scale: f64 = 1;
                    for (row.labels, row.values) |label, value| {
                        if ((kinds.get(label) orelse return null) == .continuous) return null;
                        var bits: u32 = 0;
                        while (@floor(value * scale) != value * scale) : (bits += 1) {
                            if (bits == 52) return null;
                            scale *= 2;
                        }
                    }
                    const scaled = bound * scale;
                    if (!(@abs(scaled) < 1 << 52)) return null;
                    break :blk switch (row.op) {
                        .lt => try a.dupe(Bounds, &.{.{ -inf, (@ceil(scaled) - 1) / scale }}),
                        .gt => try a.dupe(Bounds, &.{.{ (@floor(scaled) + 1) / scale, inf }}),
                        .ne => if (@floor(scaled) != scaled) &.{} else try a.dupe(Bounds, &.{ .{ -inf, (scaled - 1) / scale }, .{ (scaled + 1) / scale, inf } }),
                        else => unreachable,
                    };
                },
            };
            if (closed.len == 0) continue;
            const texts = try a.alloc([]const u8, closed.len);
            for (texts, closed) |*text, b| text.* = try comparisonRow(a, row.labels, columns, row.values, b[0], b[1]);
            if (texts.len == 1) {
                for (partial.items) |*rows| try rows.append(a, texts[0]);
            } else {
                const count = partial.items.len;
                for (0..count) |i| {
                    var copy = try partial.items[i].clone(a);
                    try copy.append(a, texts[1]);
                    try partial.items[i].append(a, texts[0]);
                    try partial.append(a, copy);
                }
            }
        }
        for (partial.items) |*rows| {
            std.mem.sort([]const u8, rows.items, {}, lessThan);
            var unique: std.ArrayList([]const u8) = .empty;
            for (rows.items) |text| if (unique.items.len == 0 or !std.mem.eql(u8, unique.items[unique.items.len - 1], text)) try unique.append(a, text);
            if (unique.items.len == 0) return try a.dupe([]const []const u8, &.{&.{}});
            try result.append(a, unique.items);
        }
    }
    std.mem.sort([]const []const u8, result.items, {}, struct {
        fn less(_: void, x: []const []const u8, y: []const []const u8) bool {
            if (x.len != y.len) return x.len < y.len;
            for (x, y) |p, q| switch (std.mem.order(u8, p, q)) {
                .lt => return true,
                .gt => return false,
                .eq => {},
            };
            return false;
        }
    }.less);
    var kept: std.ArrayList([]const []const u8) = .empty;
    for (result.items) |alternative| {
        const implied = for (kept.items) |other| {
            const contained = for (other) |text| {
                const found = for (alternative) |mine| {
                    if (std.mem.eql(u8, mine, text)) break true;
                } else false;
                if (!found) break false;
            } else true;
            if (contained) break true;
        } else false;
        if (!implied) try kept.append(a, alternative);
    }
    return kept.items;
}

/// Requirement roots must be exactly the instances the oracle finds, for
/// every requirement it reads (`Program.dom`, with `choose` calls binding keys
/// data calls leave unbound).
fn checkInstances(gpa: std.mem.Allocator, plan: *const Plan, model: *const SolverModel, expected: oracle_check.Report, source: []const u8, visible: ?[]const bool) !void {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const unsupported = try a.alloc(bool, plan.relations.len);
    @memset(unsupported, false);
    for (expected.model.object.get("unsupported").?.array.items) |entry| {
        const name = entry.string[0 .. std.mem.indexOfScalar(u8, entry.string, ' ') orelse entry.string.len];
        unsupported[oracle_check.relationId(name) catch continue] = true;
    }
    // A decision relation the oracle does not decide has no rows there, so
    // requirements calling it have no oracle instances to compare.
    const undecided = for (plan.relations, unsupported) |relation, skip| {
        if (skip and relation.kind == .variable) break true;
    } else false;
    if (undecided) for (plan.relations, unsupported) |relation, *skip| {
        if (relation.kind == .requirement) skip.* = true;
    };
    for (unsupported, 0..) |*skip, id| skip.* = skip.* or !observed(visible, id);
    const want = try a.alloc(std.ArrayList([]const types.Value), plan.relations.len);
    for (want) |*list| list.* = .empty;
    for (expected.model.object.get("requirements").?.array.items) |instance| {
        const keys = instance.object.get("keys").?.array.items;
        const values = try a.alloc(types.Value, keys.len);
        for (values, keys) |*v, k| v.* = try oracle_check.oracleValue(k);
        try want[try oracle_check.relationId(instance.object.get("rel").?.string)].append(a, values);
    }
    for (plan.relations, want, unsupported, 0..) |relation, keys, skip, id| {
        if (relation.kind != .requirement or skip) continue;
        var actual: std.ArrayList([]const types.Value) = .empty;
        for (model.roots) |root| if (root.declaration == id) try actual.append(a, root.keys);
        const missing = for (keys.items) |key| {
            if (!containsKeys(actual.items, key)) break key;
        } else null;
        const extra = for (actual.items) |key| {
            if (!containsKeys(keys.items, key)) break key;
        } else null;
        if (missing == null and extra == null) continue;
        if (missing) |key| std.debug.print("requirement {s} lacks instance {any}\n", .{ relation.name, key });
        if (extra) |key| std.debug.print("requirement {s} has unexpected instance {any}\n", .{ relation.name, key });
        return report(source, error.RequirementInstancesDiffer);
    }
}

fn containsKeys(list: []const []const types.Value, key: []const types.Value) bool {
    for (list) |item| if (keysEqual(item, key)) return true;
    return false;
}

/// Solve the model with HiGHS and check the solution against the oracle's
/// model: every decision within its bounds and integral where required, every
/// requirement row satisfied, the objective at the solver's value (all within
/// 1e-6, relative to the magnitudes involved). Skipped when the oracle's
/// model is outside the fragment solvers accept, or holds values HiGHS reads
/// as infinite.
fn checkSolution(gpa: std.mem.Allocator, plan: *const Plan, model: *const SolverModel, expected: oracle_check.Report, source: []const u8, visible: ?[]const bool) !void {
    const objective: ?SolverModel.RootIndex = if (model.matrix.objectives.len == 1) @fromBackingInt(model.matrix.objectives[0].root) else null;
    if (model.matrix.objectives.len > 1) return;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const oracle = (try parseModel(a, plan, expected.model)) orelse return;

    var instance = try backend.Instance.init(.highs, gpa, model.variables.len, null);
    defer instance.deinit();
    const solver = instance.interface();
    try solver.setOptions(&exact_gap);
    solver.load(model, objective) catch |err| switch (err) {
        // A documented solver limit: the model was compared, nothing to solve.
        error.ValueBeyondSolverRange => return,
        else => return err,
    };
    const values = try a.alloc(f64, model.variables.len);
    const result = try solver.run(values);
    const optimized: ?Air.RelationId = if (objective) |root| model.roots[@backingInt(root)].declaration else null;
    try checkOptimum(gpa, plan, result, optimized, oracle, expected.milp, source);
    if (!result.has_primal) return;

    const tolerance = 1e-6;
    var index: std.StringHashMapUnmanaged(usize) = .empty;
    try index.ensureTotalCapacity(a, @intCast(model.variables.len));
    for (model.variables, 0..) |variable, i| index.putAssumeCapacity(try variableLabel(a, variable), i);
    for (oracle.decisions) |decision| {
        if (!observed(visible, decision.declaration)) continue;
        const x = values[index.get(decision.label) orelse return report(source, error.ModelDiffers)];
        const slack = tolerance * @max(1, @abs(x));
        const integral = switch (decision.kind) {
            .continuous => true,
            .integer, .binary => @abs(x - @round(x)) <= slack,
        };
        if (x >= decision.lower - slack and x <= decision.upper + slack and integral) continue;
        std.debug.print("solution {s} = {d} violates its declaration ({t} in [{d}, {d}])\n", .{ decision.label, x, decision.kind, decision.lower, decision.upper });
        return report(source, error.SolutionViolatesBounds);
    }
    for (oracle.instances) |required| {
        if (required.alternatives.len == 0) {
            std.debug.print("solution exists although {s}{f} is false\n", .{ plan.relations[required.declaration].name, Keys{ .values = required.keys } });
            return report(source, error.SolutionViolatesRequirement);
        }
        // Some alternative holds; strict rows within the tolerance too.
        var largest = std.math.inf(f64);
        const holds = for (required.alternatives) |rows| {
            const all = for (rows) |row| {
                const at = OracleModel.evaluate(row, index, values) orelse return report(source, error.ModelDiffers);
                const slack = tolerance * @max(1, at.magnitude);
                const ok = switch (row.op) {
                    .le, .lt => at.activity <= slack,
                    .ge, .gt => at.activity >= -slack,
                    .eq => @abs(at.activity) <= slack,
                    .ne => true,
                };
                if (!ok) {
                    largest = @min(largest, @abs(at.activity));
                    break false;
                }
            } else true;
            if (all) break true;
        } else false;
        if (holds) continue;
        std.debug.print("solution violates {s}{f}: activity off by {d}\n", .{ plan.relations[required.declaration].name, Keys{ .values = required.keys }, largest });
        return report(source, error.SolutionViolatesRequirement);
    }
    const solved = objective orelse return;
    const actual = result.objective orelse return;
    const declaration = model.roots[@backingInt(solved)].declaration;
    for (oracle.objectives) |goal| {
        if (goal.declaration != declaration) continue;
        const at = OracleModel.evaluate(goal.value, index, values) orelse return report(source, error.ModelDiffers);
        if (@abs(at.activity - actual) <= tolerance * @max(1, at.magnitude)) return;
        std.debug.print("objective {s}: solver {d}, Lean semantics {d}\n", .{ plan.relations[declaration].name, actual, at.activity });
        return report(source, error.ObjectiveMismatch);
    }
}

/// HiGHS stops a MIP within a relative gap of 1e-4 by default; solves whose
/// optima are compared run to optimality.
const exact_gap = [_][]const u8{ "mip_rel_gap=0", "mip_abs_gap=0" };

/// Solve the oracle's big-M program (`Mica.Sym.lower`), whose optimal
/// solutions are proven to be the optimal assignments of the program
/// (`Mica.Sym.optimal_correct`), and require native's solve to agree: not
/// one optimal and the other infeasible, and for objective `declaration`
/// the same optimal value (within 1e-6, relative). Skipped when the oracle
/// could not lower its model (`{"error": …}`) or HiGHS cannot read it.
fn checkOptimum(gpa: std.mem.Allocator, plan: *const Plan, native: Solver.Result, declaration: ?Air.RelationId, oracle: OracleModel, milp: std.json.Value, source: []const u8) !void {
    if (milp.object.get("error") != null) return;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    // Columns: decisions, then indicators, by label.
    var index: std.StringHashMapUnmanaged(u64) = .empty;
    var variables: std.ArrayList(SolverModel.Variable) = .empty;
    for (milp.object.get("decisions").?.array.items) |decision| {
        const object = decision.object;
        const label = try oracleLabel(a, plan, decision);
        const slot = try index.getOrPut(a, label);
        if (slot.found_existing) continue;
        slot.value_ptr.* = variables.items.len;
        const kind = std.meta.stringToEnum(Air.DecisionType, object.get("kind").?.string).?;
        const bounds = kind.defaultBounds();
        try variables.append(a, .{ .id = @intCast(variables.items.len), .declaration = try oracle_check.relationId(object.get("rel").?.string), .keys = &.{}, .column = @intCast(object.get("col").?.integer), .name = label, .kind = kind, .lower = bounds.lower, .upper = bounds.upper });
    }
    for (milp.object.get("indicators").?.array.items) |indicator| {
        const label = try indicatorLabel(a, indicator);
        const slot = try index.getOrPut(a, label);
        if (slot.found_existing) continue;
        slot.value_ptr.* = variables.items.len;
        try variables.append(a, .{ .id = @intCast(variables.items.len), .declaration = 0, .keys = &.{}, .column = 0, .name = label, .kind = .binary, .lower = 0, .upper = 1, .origin = .indicator });
    }
    const Entry = struct { column: u32, value: f64 };
    const Terms = struct {
        /// Sorted by column, repeated columns summed, zeros dropped.
        fn canonical(entries: []Entry) []Entry {
            std.mem.sort(Entry, entries, {}, struct {
                fn less(_: void, x: Entry, y: Entry) bool {
                    return x.column < y.column;
                }
            }.less);
            var n: usize = 0;
            for (entries) |entry| {
                if (n > 0 and entries[n - 1].column == entry.column) {
                    entries[n - 1].value += entry.value;
                } else {
                    entries[n] = entry;
                    n += 1;
                }
            }
            var kept: usize = 0;
            for (entries[0..n]) |entry| if (entry.value != 0) {
                entries[kept] = entry;
                kept += 1;
            };
            return entries[0..kept];
        }
    };
    const rows = milp.object.get("rows").?.array.items;
    var lower: std.ArrayList(f64) = try .initCapacity(a, rows.len);
    var upper: std.ArrayList(f64) = try .initCapacity(a, rows.len);
    var starts: std.ArrayList(u32) = try .initCapacity(a, rows.len + 1);
    var row_roots: std.ArrayList(u32) = try .initCapacity(a, rows.len);
    var columns: std.ArrayList(u32) = .empty;
    var values: std.ArrayList(f64) = .empty;
    for (rows) |row| {
        const items = row.object.get("terms").?.array.items;
        const entries = try a.alloc(Entry, items.len);
        for (entries, items) |*entry, term| {
            const label = if (term.object.get("ind")) |ind| try indicatorLabel(a, ind) else try oracleLabel(a, plan, term);
            entry.* = .{ .column = @intCast(index.get(label) orelse return report(source, error.ModelDiffers)), .value = try oracle_check.oracleNumber(term.object.get("coef").?) };
        }
        starts.appendAssumeCapacity(@intCast(columns.items.len));
        for (Terms.canonical(entries)) |entry| {
            try columns.append(a, entry.column);
            try values.append(a, entry.value);
        }
        const lo = row.object.get("lo").?;
        const hi = row.object.get("hi").?;
        lower.appendAssumeCapacity(if (lo == .null) -std.math.inf(f64) else try oracle_check.oracleNumber(lo));
        upper.appendAssumeCapacity(if (hi == .null) std.math.inf(f64) else try oracle_check.oracleNumber(hi));
        row_roots.appendAssumeCapacity(0);
    }
    starts.appendAssumeCapacity(@intCast(columns.items.len));
    var roots: std.ArrayList(SolverModel.Root) = .empty;
    try roots.append(a, .{ .declaration = 0, .keys = &.{}, .name = "requirements", .root = 0, .kind = .requirement });
    var objectives: std.ArrayList(SolverModel.Matrix.Objective) = .empty;
    var objective_columns: std.ArrayList(u32) = .empty;
    var objective_values: std.ArrayList(f64) = .empty;
    if (declaration) |id| for (oracle.objectives) |goal| {
        if (goal.declaration != id) continue;
        const maximize = std.mem.eql(u8, goal.sense, "maximize");
        try roots.append(a, .{ .declaration = id, .keys = &.{}, .name = "objective", .root = 1, .kind = if (maximize) .maximize else .minimize });
        const entries = try a.alloc(Entry, goal.value.labels.len);
        for (entries, goal.value.labels, goal.value.values) |*entry, label, value| {
            entry.* = .{ .column = @intCast(index.get(label) orelse return report(source, error.ModelDiffers)), .value = value };
        }
        for (Terms.canonical(entries)) |entry| {
            try objective_columns.append(a, entry.column);
            try objective_values.append(a, entry.value);
        }
        try objectives.append(a, .{ .root = 1, .maximize = maximize, .offset = goal.value.constant, .start = 0, .end = @intCast(objective_columns.items.len) });
        break;
    };
    // The objective the native solve optimized is not in the oracle's model.
    if (declaration != null and objectives.items.len == 0) return;
    const lean: SolverModel = .{
        .arena = undefined,
        .variables = variables.items,
        .roots = roots.items,
        .matrix = .{
            .lower = lower.items,
            .upper = upper.items,
            .starts = starts.items,
            .columns = columns.items,
            .values = values.items,
            .roots = row_roots.items,
            .objectives = objectives.items,
            .objective_columns = objective_columns.items,
            .objective_values = objective_values.items,
        },
    };
    try lean.matrix.validate(variables.items.len, roots.items.len);
    var instance = try backend.Instance.init(.highs, gpa, variables.items.len, null);
    defer instance.deinit();
    const solver = instance.interface();
    try solver.setOptions(&exact_gap);
    solver.load(&lean, null) catch |err| switch (err) {
        error.ValueBeyondSolverRange => return,
        else => return err,
    };
    const solution = try a.alloc(f64, variables.items.len);
    const result = try solver.run(solution);
    const optimal = Solver.Status.optimal;
    const infeasible = Solver.Status.infeasible;
    if ((native.status == optimal and result.status == infeasible) or (native.status == infeasible and result.status == optimal)) {
        std.debug.print("native solve is {s}, the Lean big-M program {s}\n", .{ Solver.statusName(native.status), Solver.statusName(result.status) });
        return report(source, error.OptimumDiffers);
    }
    if (declaration == null or native.status != optimal or result.status != optimal) return;
    const want = result.objective orelse return;
    const got = native.objective orelse return;
    if (@abs(want - got) <= 1e-6 * @max(1, @abs(want))) return;
    std.debug.print("optimum: native {d}, Lean big-M program {d}\n", .{ got, want });
    return report(source, error.OptimumDiffers);
}

/// Label of an indicator `[instance, alternative]` of the oracle's big-M
/// program.
fn indicatorLabel(a: std.mem.Allocator, indicator: std.json.Value) ![]const u8 {
    const pair = indicator.array.items;
    return std.fmt.allocPrint(a, "ind {d} {d}", .{ pair[0].integer, pair[1].integer });
}

fn keysEqual(a: []const types.Value, b: []const types.Value) bool {
    if (a.len != b.len) return false;
    for (a, b) |x, y| {
        if (std.meta.activeTag(x) != std.meta.activeTag(y)) return false;
        const same = switch (x) {
            .string => |text| std.mem.eql(u8, text, y.string),
            inline else => |v, tag| v == @field(y, @tagName(tag)),
        };
        if (!same) return false;
    }
    return true;
}

/// Reads external tables from DuckDB for the oracle (`core_export.External`):
/// rows allocated in the oracle's arena `a`.
const OracleLoader = struct {
    gpa: std.mem.Allocator,
    connection: DuckDbLibrary.Connection,

    fn load(context: *anyopaque, a: std.mem.Allocator, table: []const u8, width: u32, columns: []const u32, column_types: []const types.Type) anyerror![]const []const types.Value {
        const self: *OracleLoader = @ptrCast(@alignCast(context));
        var relation = try duckdb.load(self.gpa, self.connection, .{ .table = table, .width = width, .columns = columns, .types = column_types }, null);
        defer relation.deinit(self.gpa);
        const tuples = try a.alloc([]const types.Value, relation.row_count);
        for (tuples, 0..) |*tuple, row| {
            const values = try a.alloc(types.Value, columns.len);
            for (values, 0..) |*value, col| value.* = switch (relation.value(row, col)) {
                .string => |text| .{ .string = try a.dupe(u8, text) },
                else => |v| v,
            };
            tuple.* = values;
        }
        return tuples;
    }
};

/// The oracle must report a duplicate key for exactly the data relations
/// native evaluation finds one in (`Mica.Exec.duplicateKeys_correct`).
fn checkDuplicateKeys(native: []const Evaluator.Duplicate, expected: oracle_check.Report, source: []const u8) !void {
    for (native) |duplicate| {
        // The oracle evaluates the decision-independent relations only.
        if (expected.relations[duplicate.relation] == null) continue;
        if (std.mem.indexOfScalar(Air.RelationId, expected.duplicate_keys, duplicate.relation) == null) {
            std.debug.print("native finds a duplicate key in relation {d}, the Lean oracle none\n", .{duplicate.relation});
            return report(source, error.DuplicateKeyMismatch);
        }
    }
    for (expected.duplicate_keys) |id| {
        const found = for (native) |duplicate| {
            if (duplicate.relation == id) break true;
        } else false;
        if (!found) {
            std.debug.print("the Lean oracle finds a duplicate key in relation {d}, native none\n", .{id});
            return report(source, error.DuplicateKeyMismatch);
        }
    }
}

/// Documented rejections are expected outcomes (see `Outcome`); any other
/// native failure is reported.
fn failed(source: []const u8, err: anyerror) anyerror!Outcome {
    return switch (err) {
        error.TooManyAlternatives, error.UnboundedDisjunct, error.AmbiguousDecisionBounds, error.ObjectiveNotUnique, error.InexactObjectiveValue, error.DuplicateKey => .{ .rejected = @errorName(err) },
        else => report(source, err),
    };
}

fn report(source: []const u8, err: anyerror) anyerror {
    std.debug.print("differential failure ({t}) for program:\n{s}\n", .{ err, source });
    return err;
}

pub fn snap(comptime location: std.builtin.SourceLocation, comptime expected: []const u8, actual: anyerror![]u8) !void {
    try snaptest.snapOwned(location, expected, actual);
}

/// Canonical text of a solver model, independent of variable/root/row IDs.
fn renderModel(gpa: std.mem.Allocator, model: *const SolverModel, writer: *std.Io.Writer, recorded: ?Recorded) !void {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var lines: std.ArrayList([]const u8) = .empty;
    try lines.appendSlice(a, try nativeModelLines(a, model, recorded, null));
    // By the name a run reports: which conjunct is `{name}${i}` depends on
    // the order the conjuncts are written in.
    for (model.expect_failures) |failure| {
        var keys: std.Io.Writer.Allocating = .init(a);
        for (failure.samples, 0..) |sample, i| try keys.writer.print("{s}{f}", .{ if (i == 0) "" else " ", Keys{ .values = sample } });
        try lines.append(a, try std.fmt.allocPrint(a, "expectation {s} fails: {d} {s}", .{ Air.displayName(failure.expectation), failure.count, keys.written() }));
    }
    std.mem.sort([]const u8, lines.items, {}, lessThan);
    try writer.writeAll("\nmodel\n");
    for (lines.items) |line| try writer.print("{s}\n", .{line});
}

/// A row in a form shared by all equivalent rows: `true`/`false` without
/// terms, otherwise scaled by -1 if needed so that the term of the smallest
/// variable label has a positive coefficient (`t <= 4` and `-t >= -4` agree).
fn comparisonRow(a: std.mem.Allocator, labels: []const []const u8, columns: []const u32, values: []const f64, lower: f64, upper: f64) ![]const u8 {
    if (columns.len == 0) return if (lower <= 0 and 0 <= upper) "true" else "false";
    var first: usize = 0;
    for (columns, 0..) |column, i| if (std.mem.order(u8, labels[column], labels[columns[first]]) == .lt) {
        first = i;
    };
    if (values[first] > 0) return std.fmt.allocPrint(a, "{s} <= {s} <= {s}", .{ try number(a, lower), try terms(a, labels, columns, values), try number(a, upper) });
    const negated = try a.alloc(f64, values.len);
    for (negated, values) |*dest, value| dest.* = -value;
    return std.fmt.allocPrint(a, "{s} <= {s} <= {s}", .{ try number(a, -upper), try terms(a, labels, columns, negated), try number(a, -lower) });
}

fn terms(a: std.mem.Allocator, labels: []const []const u8, columns: []const u32, values: []const f64) ![]const u8 {
    const parts = try a.alloc([]const u8, columns.len);
    for (parts, columns, values) |*part, column, value| part.* = try std.fmt.allocPrint(a, "{s}*{s}", .{ try number(a, value), labels[column] });
    std.mem.sort([]const u8, parts, {}, lessThan);
    return if (parts.len == 0) "0" else std.mem.join(a, " + ", parts);
}

/// Rounded like relation floats; signed zeros and infinities print plainly.
fn number(a: std.mem.Allocator, value: f64) ![]const u8 {
    if (std.math.isInf(value)) return if (value > 0) "inf" else "-inf";
    var out: std.Io.Writer.Allocating = .init(a);
    try text_table.writeFloat(&out.writer, value, significant_digits);
    return out.written();
}

fn lessThan(_: void, lhs: []const u8, rhs: []const u8) bool {
    return std.mem.order(u8, lhs, rhs) == .lt;
}

const Keys = struct {
    values: []const types.Value,
    pub fn format(keys: Keys, writer: *std.Io.Writer) std.Io.Writer.Error!void {
        try writer.writeByte('(');
        for (keys.values, 0..) |value, i| {
            if (i != 0) try writer.writeByte(',');
            switch (value) {
                .string => |text| try writer.print("\"{s}\"", .{text}),
                inline else => |v| try writer.print("{}", .{v}),
            }
        }
        try writer.writeByte(')');
    }
};

fn exec(connection: DuckDbLibrary.Connection, sql: [:0]const u8, verbose: bool) !void {
    const duck = DuckDbLibrary.loaded();
    var result: DuckDbLibrary.Result = undefined;
    defer duck.destroy_result(&result);
    if (duck.query(connection, sql, &result) != .success) {
        if (verbose) std.debug.print("DuckDB: {?s}\n", .{duck.result_error(&result)});
        return error.QueryFailed;
    }
}

test "differential: joins, projection, literals, and recursion" {
    try snap(@src(),
        \\edge:
        \\k0 | k1
        \\---+---
        \\1  | 2
        \\2  | 3
        \\3  | 4
        \\(3 rows)
        \\
        \\reachable:
        \\x | y
        \\--+--
        \\1 | 2
        \\1 | 3
        \\1 | 4
        \\2 | 3
        \\2 | 4
        \\3 | 4
        \\(6 rows)
        \\
    , run(
        \\define edge { (1, 2); (2, 3); (3, 4) }
        \\define reachable(x: i64, y: i64) { (x, y) in edge }
        \\define reachable(x: i64, z: i64) { exists y { (x, y) in reachable and (y, z) in reachable } }
    , .{}));
}

test "differential: changes apply after the fixed point of the relation they change" {
    // `reach` extends (1, 3) to (1, 4) although it is removed, and does not
    // extend the inserted (9, 1); `twice` reads `reach` changed.
    try snap(@src(),
        \\edge:
        \\k0 | k1
        \\---+---
        \\1  | 2
        \\2  | 3
        \\3  | 4
        \\(3 rows)
        \\
        \\reach:
        \\a | b
        \\--+--
        \\1 | 2
        \\1 | 4
        \\2 | 3
        \\2 | 4
        \\3 | 4
        \\9 | 1
        \\(6 rows)
        \\
        \\remove$0:
        \\a | b
        \\--+--
        \\1 | 3
        \\(1 row)
        \\
        \\insert$1:
        \\k0 | k1
        \\---+---
        \\9  | 1
        \\(1 row)
        \\
        \\twice:
        \\a | b
        \\--+--
        \\1 | 3
        \\1 | 4
        \\2 | 4
        \\9 | 2
        \\9 | 4
        \\(5 rows)
        \\
        \\reach$base:
        \\a | b
        \\--+--
        \\1 | 2
        \\1 | 3
        \\1 | 4
        \\2 | 3
        \\2 | 4
        \\3 | 4
        \\(6 rows)
        \\
    , run(
        \\define edge { (1, 2); (2, 3); (3, 4) }
        \\define reach(a: i64, b: i64) { (a, b) in edge or exists m { (a, m) in reach and (m, b) in edge } }
        \\remove reach(a, b) { a = 1 and b = 3 }
        \\insert reach { (9, 1) }
        \\define twice(a: i64, b: i64) { exists m { (a, m) in reach and (m, b) in reach } }
    , .{}));
}

test "differential: updates replace rows by key, keeping `_` columns" {
    // `cost` triples where it was 1.5 or more, reading its unchanged rows; a
    // key the relation lacks (9) is not inserted; `limit` changes one row.
    try snap(@src(),
        \\cost:
        \\item | kind | value
        \\-----+------+------
        \\1    | a    | 1
        \\2    | b    | 4.5
        \\3    | c    | 6
        \\(3 rows)
        \\
        \\limit:
        \\item | site | cap
        \\-----+------+----
        \\1    | 1    | 10
        \\1    | 2    | 5
        \\(2 rows)
        \\
        \\update$0:
        \\i | _ | v
        \\--+---+----
        \\2 | b | 4.5
        \\3 | c | 6
        \\(2 rows)
        \\
        \\update$1:
        \\i | _ | v
        \\--+---+--
        \\(0 rows)
        \\
        \\update$2:
        \\i | s | c
        \\--+---+--
        \\1 | 2 | 5
        \\(1 row)
        \\
        \\total:
        \\t
        \\----
        \\11.5
        \\(1 row)
        \\
        \\cost$base:
        \\item | kind | value
        \\-----+------+------
        \\1    | a    | 1
        \\2    | b    | 1.5
        \\3    | c    | 2
        \\(3 rows)
        \\
        \\limit$base:
        \\item | site | cap
        \\-----+------+----
        \\1    | 1    | 10
        \\1    | 2    | 20
        \\(2 rows)
        \\
    , run(
        \\use std::{sum};
        \\define cost(item: i64) -> (kind: string, value: f64) { (1, "a", 1.0); (2, "b", 1.5); (3, "c", 2.0) }
        \\define limit(item: i64, site: i64) -> (cap: i64) { (1, 1, 10); (1, 2, 20) }
        \\update cost(i, _, v) { exists old { (i, _, old) in cost and old >= 1.5 and v = 3.0 * old } }
        \\update cost(i, _, v) { i = 9 and v = 0.0 }
        \\update limit(i, s, c) { i = 1 and s = 2 and c = 5 }
        \\define total -> (t: f64) { t = sum { v for i, v where (i, _, v) in cost } }
    , .{}));
}

test "differential: wildcards preserve update values and match removed rows" {
    try snap(@src(),
        \\route:
        \\w | s | cost | cap
        \\--+---+------+----
        \\1 | 1 | 2    | 10
        \\1 | 2 | 3    | 25
        \\(2 rows)
        \\
        \\remove$0:
        \\w | s | _ | _
        \\--+---+---+---
        \\2 | 1 | 4 | 30
        \\(1 row)
        \\
        \\update$1:
        \\w | s | _ | c
        \\--+---+---+---
        \\1 | 2 | 3 | 25
        \\(1 row)
        \\
        \\warehouse:
        \\w
        \\-
        \\1
        \\(1 row)
        \\
        \\capacity:
        \\w | s | c
        \\--+---+---
        \\1 | 1 | 10
        \\1 | 2 | 25
        \\(2 rows)
        \\
        \\every:
        \\w | s | x | c
        \\--+---+---+---
        \\1 | 1 | 2 | 10
        \\1 | 2 | 3 | 25
        \\(2 rows)
        \\
        \\lonely:
        \\w
        \\-
        \\1
        \\(1 row)
        \\
        \\route$base:
        \\w | s | cost | cap
        \\--+---+------+----
        \\1 | 1 | 2    | 10
        \\1 | 2 | 3    | 20
        \\2 | 1 | 4    | 30
        \\(3 rows)
        \\
    , run(
        \\define route(w: i64, s: i64) -> (cost: f64, cap: f64) { (1, 1, 2.0, 10.0); (1, 2, 3.0, 20.0); (2, 1, 4.0, 30.0) }
        \\remove route(w, s, _, _) { w = 2 and s = 1 }
        \\update route(w, s, _, c) { w = 1 and s = 2 and c = 25.0 }
        \\define warehouse(w: i64) { (w, _, _, _) in route }
        \\define capacity(w: i64, s: i64, c: f64) { (w, s, _, c) in route }
        \\define every(w: i64, s: i64, x: f64, c: f64) { (w, s, x, c) in route }
        \\define lonely(w: i64) { w in warehouse and not (_, _, _, 20.0) in route }
    , .{}));
}

test "differential: field access reads the entity row; casts check key membership" {
    // The cast outside `not` excludes "z" from both results. The integrity
    // report retains the missing key even though `under` has no such row.
    try snap(@src(),
        \\Site:
        \\id | region | cap
        \\---+--------+----
        \\a  | n      | 2
        \\b  | s      | 5
        \\(2 rows)
        \\
        \\ask:
        \\s | amount
        \\--+-------
        \\a | 1
        \\b | 7
        \\z | 1
        \\(3 rows)
        \\
        \\over:
        \\s | amount
        \\--+-------
        \\b | 7
        \\(1 row)
        \\
        \\under:
        \\s
        \\-
        \\a
        \\(1 row)
        \\
        \\north:
        \\s
        \\-
        \\a
        \\(1 row)
        \\
        \\Site$as0:
        \\$key
        \\----
        \\a
        \\b
        \\(2 rows)
        \\
        \\Site$as0$missing:
        \\$value
        \\------
        \\(0 rows)
        \\
        \\Site$as1:
        \\$key
        \\----
        \\a
        \\b
        \\(2 rows)
        \\
        \\Site$as1$missing:
        \\$value
        \\------
        \\z
        \\(1 row)
        \\
        \\Site$keys:
        \\$key
        \\----
        \\a
        \\b
        \\(2 rows)
        \\
    , run(
        \\entity Site(id: string) { region: string, cap: f64 }
        \\define Site { ("a", "n", 2.0); ("b", "s", 5.0) }
        \\define ask(s: string) -> (amount: f64) { ("a", 1.0); ("b", 7.0); ("z", 1.0) }
        \\define over(s: Site, amount: f64) { exists raw { (raw, amount) in ask and s = raw as Site and amount > s.cap } }
        \\define under(s: Site) { exists raw, amount { (raw, amount) in ask and s = raw as Site and not (amount > s.cap) } }
        \\define north(s: Site) { (s, _, _) in Site and s.region = "n" }
    , .{}));
}

test "differential: a read under `not` is scoped inside it, so `not` is classical" {
    // `c` has no `cap` row, so `cap[m] > 0.0` is false for it and its
    // negation true: `implies` is `not a or b`, both De Morgan laws hold,
    // and the expectation holds for `c`.
    try snap(@src(),
        \\machine:
        \\m | hours
        \\--+------
        \\a | 4
        \\b | 0
        \\c | 0
        \\(3 rows)
        \\
        \\cap:
        \\m | c
        \\--+--
        \\a | 1
        \\b | 1
        \\(2 rows)
        \\
        \\implied:
        \\m
        \\-
        \\a
        \\c
        \\(2 rows)
        \\
        \\disjunct:
        \\m
        \\-
        \\a
        \\c
        \\(2 rows)
        \\
        \\notBoth:
        \\m
        \\-
        \\b
        \\c
        \\(2 rows)
        \\
        \\eitherNot:
        \\m
        \\-
        \\b
        \\c
        \\(2 rows)
        \\
        \\notEither:
        \\m
        \\-
        \\c
        \\(1 row)
        \\
        \\neither:
        \\m
        \\-
        \\c
        \\(1 row)
        \\
        \\bounded$domain:
        \\m
        \\-
        \\a
        \\b
        \\c
        \\(3 rows)
        \\
        \\model
        \\
    , run(
        \\define machine(m: string) -> (hours: f64) { ("a", 4.0); ("b", 0.0); ("c", 0.0) }
        \\define cap(m: string) -> (c: f64) { ("a", 1.0); ("b", 1.0) }
        \\define implied(m: string) { m in machine and (cap[m] > 0.0 implies machine[m] > 0.0) }
        \\define disjunct(m: string) { m in machine and (not (cap[m] > 0.0) or machine[m] > 0.0) }
        \\define notBoth(m: string) { m in machine and not (cap[m] > 0.0 and machine[m] > 0.0) }
        \\define eitherNot(m: string) { m in machine and (not (cap[m] > 0.0) or not (machine[m] > 0.0)) }
        \\define notEither(m: string) { m in machine and not (cap[m] > 0.0 or machine[m] > 0.0) }
        \\define neither(m: string) { m in machine and not (cap[m] > 0.0) and not (machine[m] > 0.0) }
        \\expect bounded { forall m in machine { not cap[m] > 9.0 } }
    , .{}));
}

test "differential: a negated decision read holds for a key without the decision" {
    // `n` has no key 3, so `not (n[3] <= 4)` holds without a constraint; keys
    // 1 and 2 get `n >= 5`.
    try snap(@src(),
        \\item:
        \\k0
        \\--
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\has:
        \\k0
        \\--
        \\1
        \\2
        \\(2 rows)
        \\
        \\above$domain:
        \\k
        \\-
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\model
        \\choose n(1)#0 integer [0, 10]
        \\choose n(2)#0 integer [0, 10]
        \\minimize total(): 0 + 1*n(1)#0 + 1*n(2)#0
        \\requirement above(1): 5 <= 1*n(1)#0 <= inf
        \\requirement above(2): 5 <= 1*n(2)#0 <= inf
        \\requirement above(3): 
        \\
    , run(
        \\use std::{sum};
        \\define item { 1; 2; 3 }
        \\define has { 1; 2 }
        \\choose n(k: i64) -> (v: integer) { k in has and v >= 0 and v <= 10 }
        \\require above { forall k in item { not (n[k] <= 4) } }
        \\minimize total { sum { n[k] for k } }
    , .{}));
}

test "differential: data comparisons in a selecting part select requirement instances; expectations report failures" {
    // `cap` has no instance for `b` (no capacity) or `c` (not open); an
    // `or` and a `not` of data comparisons select too. The expectations fail for
    // `b` and for `c`.
    try snap(@src(),
        \\site:
        \\s | open  | cap
        \\--+-------+----
        \\a | true  | 4
        \\b | true  | 0
        \\c | false | 9
        \\(3 rows)
        \\
        \\cap$domain:
        \\s
        \\-
        \\a
        \\(1 row)
        \\
        \\either$domain:
        \\s
        \\-
        \\b
        \\c
        \\(2 rows)
        \\
        \\small$domain:
        \\s
        \\-
        \\a
        \\b
        \\(2 rows)
        \\
        \\positive$domain:
        \\s
        \\-
        \\a
        \\b
        \\c
        \\(3 rows)
        \\
        \\openSites$domain:
        \\s
        \\-
        \\a
        \\b
        \\c
        \\(3 rows)
        \\
        \\openSites$2$domain:
        \\s
        \\-
        \\a
        \\b
        \\c
        \\(3 rows)
        \\
        \\model
        \\choose x("a")#0 continuous [0, inf]
        \\choose x("b")#0 continuous [0, inf]
        \\choose x("c")#0 continuous [0, inf]
        \\expectation openSites fails: 1 ("c")
        \\expectation positive fails: 1 ("b")
        \\minimize cost(): 0 + 1*x("a")#0 + 1*x("b")#0 + 1*x("c")#0
        \\requirement cap("a"): -inf <= 1*x("a")#0 <= 4
        \\requirement either("b"): 1 <= 1*x("b")#0 <= inf
        \\requirement either("c"): 1 <= 1*x("c")#0 <= inf
        \\requirement small("a"): -inf <= 1*x("a")#0 <= 3
        \\requirement small("b"): -inf <= 1*x("b")#0 <= 3
        \\
    , run(
        \\use std::{sum};
        \\define site(s: string) -> (open: bool, cap: f64) { ("a", true, 4.0); ("b", true, 0.0); ("c", false, 9.0) }
        \\choose x(s: string) -> (v: continuous) { (s, _, _) in site and v >= 0.0 }
        \\require cap { forall s where exists o, c { (s, o, c) in site and o = true and c > 0.0 } { exists c, v { (s, _, c) in site and (s, v) in x and v <= c } } }
        \\require either { forall s where exists c { (s, _, c) in site and (c = 0.0 or c > 5.0) } { exists v { (s, v) in x and v >= 1.0 } } }
        \\require small { forall s where exists c { (s, _, c) in site and not (c > 5.0) } { exists v { (s, v) in x and v <= 3.0 } } }
        \\expect positive { forall s where (s, _, _) in site { exists c { (s, _, c) in site and c > 0.0 } } }
        \\expect openSites { forall s where (s, _, _) in site { exists o { (s, o, _) in site and (o = true or s = "c") } and exists c { (s, _, c) in site and c < 5.0 } } }
        \\minimize cost { sum { v for s, v where (s, v) in x } }
    , .{}));
}

test "differential: an or of data calls in a selecting part gives a requirement's instances, as in a definition" {
    try snap(@src(),
        \\a:
        \\k0
        \\--
        \\1
        \\2
        \\(2 rows)
        \\
        \\b:
        \\k0
        \\--
        \\3
        \\(1 row)
        \\
        \\cap$domain:
        \\i
        \\-
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\model
        \\choose x()#0 continuous [-inf, inf]
        \\requirement cap(1): -inf <= 1*x()#0 <= 1
        \\requirement cap(2): -inf <= 1*x()#0 <= 1
        \\requirement cap(3): -inf <= 1*x()#0 <= 1
        \\
    , run(
        \\define a { 1; 2 }
        \\define b { 3 }
        \\choose x -> (v: continuous);
        \\require cap { forall i where i in a or i in b { exists v { v in x and v <= 1.0 } } }
    , .{}));
}

test "differential: a conjunction of many negations opens each input once" {
    // Opened as planned, each `not` would open the conjunction before it
    // twice: 2^24 operators.
    try snap(@src(),
        \\a:
        \\k0
        \\--
        \\1
        \\2
        \\30
        \\(3 rows)
        \\
        \\b1:
        \\k0
        \\--
        \\1
        \\(1 row)
        \\
        \\b2:
        \\k0
        \\--
        \\2
        \\(1 row)
        \\
        \\b3:
        \\k0
        \\--
        \\3
        \\(1 row)
        \\
        \\b4:
        \\k0
        \\--
        \\4
        \\(1 row)
        \\
        \\b5:
        \\k0
        \\--
        \\5
        \\(1 row)
        \\
        \\b6:
        \\k0
        \\--
        \\6
        \\(1 row)
        \\
        \\b7:
        \\k0
        \\--
        \\7
        \\(1 row)
        \\
        \\b8:
        \\k0
        \\--
        \\8
        \\(1 row)
        \\
        \\b9:
        \\k0
        \\--
        \\9
        \\(1 row)
        \\
        \\b10:
        \\k0
        \\--
        \\10
        \\(1 row)
        \\
        \\b11:
        \\k0
        \\--
        \\11
        \\(1 row)
        \\
        \\b12:
        \\k0
        \\--
        \\12
        \\(1 row)
        \\
        \\b13:
        \\k0
        \\--
        \\13
        \\(1 row)
        \\
        \\b14:
        \\k0
        \\--
        \\14
        \\(1 row)
        \\
        \\b15:
        \\k0
        \\--
        \\15
        \\(1 row)
        \\
        \\b16:
        \\k0
        \\--
        \\16
        \\(1 row)
        \\
        \\b17:
        \\k0
        \\--
        \\17
        \\(1 row)
        \\
        \\b18:
        \\k0
        \\--
        \\18
        \\(1 row)
        \\
        \\b19:
        \\k0
        \\--
        \\19
        \\(1 row)
        \\
        \\b20:
        \\k0
        \\--
        \\20
        \\(1 row)
        \\
        \\b21:
        \\k0
        \\--
        \\21
        \\(1 row)
        \\
        \\b22:
        \\k0
        \\--
        \\22
        \\(1 row)
        \\
        \\b23:
        \\k0
        \\--
        \\23
        \\(1 row)
        \\
        \\b24:
        \\k0
        \\--
        \\24
        \\(1 row)
        \\
        \\out:
        \\x
        \\--
        \\30
        \\(1 row)
        \\
    , run(
        \\define a { 1; 2; 30 }
        \\define b1 { 1 }
        \\define b2 { 2 }
        \\define b3 { 3 }
        \\define b4 { 4 }
        \\define b5 { 5 }
        \\define b6 { 6 }
        \\define b7 { 7 }
        \\define b8 { 8 }
        \\define b9 { 9 }
        \\define b10 { 10 }
        \\define b11 { 11 }
        \\define b12 { 12 }
        \\define b13 { 13 }
        \\define b14 { 14 }
        \\define b15 { 15 }
        \\define b16 { 16 }
        \\define b17 { 17 }
        \\define b18 { 18 }
        \\define b19 { 19 }
        \\define b20 { 20 }
        \\define b21 { 21 }
        \\define b22 { 22 }
        \\define b23 { 23 }
        \\define b24 { 24 }
        \\define out(x: i64) { x in a and not x in b1 and not x in b2 and not x in b3 and not x in b4 and not x in b5 and not x in b6 and not x in b7 and not x in b8 and not x in b9 and not x in b10 and not x in b11 and not x in b12 and not x in b13 and not x in b14 and not x in b15 and not x in b16 and not x in b17 and not x in b18 and not x in b19 and not x in b20 and not x in b21 and not x in b22 and not x in b23 and not x in b24 }
    , .{}));
}

test "differential: external tables with constants, repeated variables, and string joins" {
    try snap(@src(),
        \\same:
        \\i
        \\-
        \\1
        \\2
        \\(2 rows)
        \\
        \\ones:
        \\b
        \\-
        \\1
        \\2
        \\(2 rows)
        \\
        \\labelled:
        \\i | l
        \\--+----
        \\1 | ex
        \\3 | zed
        \\(2 rows)
        \\
    , run(
        \\define same(i: i64) { @"duckdb://pairs"(i, i) }
        \\define ones(b: i64) { @"duckdb://pairs"(1, b) }
        \\define labelled(i: i64, l: string) { exists n { @"duckdb://pairs"(i, _) and @"duckdb://labels"(i, n) and @"duckdb://names"(n, l) } }
    , .{ .setup =
        \\CREATE TABLE pairs (a BIGINT, b BIGINT);
        \\INSERT INTO pairs VALUES (1, 1), (1, 2), (2, 2), (3, 1);
        \\CREATE TABLE labels (id BIGINT, name VARCHAR);
        \\INSERT INTO labels VALUES (1, 'x'), (2, 'y'), (3, 'z,q');
        \\CREATE TABLE names (name VARCHAR, label VARCHAR);
        \\INSERT INTO names VALUES ('x', 'ex'), ('z,q', 'zed'), ('w', 'unused');
    }));
}

test "differential: aggregates with groups, set semantics, and empty inputs" {
    try snap(@src(),
        \\cost:
        \\k0 | k1 | k2
        \\---+----+---
        \\a  | 1  | 5
        \\a  | 2  | 5
        \\b  | 1  | 8
        \\(3 rows)
        \\
        \\item:
        \\k0
        \\--
        \\a
        \\b
        \\c
        \\(3 rows)
        \\
        \\total:
        \\k | t
        \\--+---
        \\a | 10
        \\b | 8
        \\c | 0
        \\(3 rows)
        \\
        \\distinctTotal:
        \\k | t
        \\--+--
        \\a | 5
        \\b | 8
        \\c | 0
        \\(3 rows)
        \\
        \\anchored:
        \\k | t
        \\--+---
        \\a | 10
        \\b | 8
        \\c | 0
        \\(3 rows)
        \\
        \\counted:
        \\k | n
        \\--+--
        \\a | 2
        \\b | 1
        \\c | 0
        \\(3 rows)
        \\
        \\smallest:
        \\k | m
        \\--+---
        \\a | 5
        \\b | 8
        \\c | -1
        \\(3 rows)
        \\
        \\largest:
        \\m
        \\-
        \\8
        \\(1 row)
        \\
        \\mean:
        \\k | m
        \\--+--
        \\a | 5
        \\b | 8
        \\c | 0
        \\(3 rows)
        \\
        \\nothing:
        \\t
        \\-
        \\0
        \\(1 row)
        \\
        \\noneMin:
        \\t
        \\--
        \\-1
        \\(1 row)
        \\
    , run(
        \\use std::{sum, count, min, max, avg};
        \\define cost { ("a", 1, 5.0); ("a", 2, 5.0); ("b", 1, 8.0) }
        \\define item { "a"; "b"; "c" }
        \\define total(k: string, t: f64) { k in item and t = sum { c for i, c where (k, i, c) in cost } }
        \\define distinctTotal(k: string, t: f64) { k in item and t = sum { c for c where (k, _, c) in cost } }
        \\define anchored(k: string, t: f64) { k in item and t = sum { c for i, c where (k, i, c) in cost } }
        \\define counted(k: string, n: u64) { k in item and n = count { for i, c where (k, i, c) in cost } }
        \\define smallest(k: string, m: f64) { k in item and m = min { c for i, c where (k, i, c) in cost } orelse -1.0 }
        \\define largest(m: f64) { m = max { c for k, i, c where (k, i, c) in cost } orelse 0.0 }
        \\define mean(k: string, m: f64) { k in item and m = avg { c for i, c where (k, i, c) in cost } orelse 0.0 }
        \\define nothing(t: f64) { t = sum { c for k, i, c where (k, i, c) in cost and c > 100.0 } }
        \\define noneMin(t: f64) { t = min { c for k, i, c where (k, i, c) in cost and c > 100.0 } orelse -1.0 }
    , .{}));
}

test "differential: binders range by reads, `in` and `where` alike" {
    try snap(@src(),
        \\rate:
        \\k | v
        \\--+--
        \\1 | 2
        \\2 | 3
        \\(2 rows)
        \\
        \\pair:
        \\a | b | v
        \\--+---+--
        \\1 | 1 | 2
        \\2 | 1 | 3
        \\2 | 2 | 4
        \\(3 rows)
        \\
        \\item:
        \\k0
        \\--
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\total:
        \\t
        \\-
        \\5
        \\(1 row)
        \\
        \\joined:
        \\t
        \\--
        \\25
        \\(1 row)
        \\
        \\perItem:
        \\k | t
        \\--+--
        \\1 | 2
        \\2 | 7
        \\3 | 0
        \\(3 rows)
        \\
        \\least:
        \\k | m
        \\--+---
        \\1 | 2
        \\2 | 3
        \\3 | -1
        \\(3 rows)
        \\
        \\filtered:
        \\t
        \\-
        \\3
        \\(1 row)
        \\
        \\anchored:
        \\t
        \\--
        \\15
        \\(1 row)
        \\
        \\late:
        \\t
        \\-
        \\3
        \\(1 row)
        \\
        \\keys:
        \\t
        \\-
        \\7
        \\(1 row)
        \\
        \\items:
        \\n
        \\-
        \\3
        \\(1 row)
        \\
        \\some:
        \\k
        \\-
        \\2
        \\(1 row)
        \\
        \\every:
        \\k
        \\-
        \\2
        \\3
        \\(2 rows)
        \\
        \\rated:
        \\n
        \\-
        \\2
        \\(1 row)
        \\
        \\low$domain:
        \\k
        \\-
        \\1
        \\2
        \\(2 rows)
        \\
        \\late$contribution17:
        \\$value
        \\------
        \\(0 rows)
        \\
        \\keys$contribution18:
        \\$value | $value
        \\-------+-------
        \\(0 rows)
        \\
        \\low$left:
        \\k | value
        \\--+------
        \\1 | 2
        \\2 | 3
        \\(2 rows)
        \\
        \\model
        \\
    , run(
        \\use std::{sum, count, min};
        \\define rate(k: i64) -> (v: f64) { (1, 2.0); (2, 3.0) }
        \\define pair(a: i64, b: i64) -> (v: f64) { (1, 1, 2.0); (2, 1, 3.0); (2, 2, 4.0) }
        \\define item { 1; 2; 3 }
        \\// The reads of the value range the `for` variables.
        \\define total -> (t: f64) { t = sum { rate[k] for k } }
        \\define joined(t: f64) { t = sum { rate[a] * pair[a, b] for a, b } }
        \\define perItem(k: i64, t: f64) { k in item and t = sum { pair[k, b] for b } }
        \\define least(k: i64, m: f64) { k in item and m = min { pair[k, b] for b } orelse -1.0 }
        \\define filtered(t: f64) { t = sum { pair[a, b] for a, b where a != b } }
        \\// `in` gives a domain, also to a read with a default; `where` filters.
        \\define anchored(t: f64) { t = sum { rate[k] orelse 10.0 for k in item } }
        \\define late(t: f64) { t = sum { rate[k] for k in item where k > 1 and k < 3 } }
        \\define keys(t: f64) { t = sum { pair[a, b] for (a, b) in pair where a > 1 } }
        \\define items(n: u64) { n = count { for k in item } }
        \\// Quantifiers take the same binder.
        \\define some(k: i64) { k in item and exists (a, b) in pair where a = k { pair[a, b] > 2.5 } }
        \\define every(k: i64) { k in item and forall (a, b) in pair where a = k { pair[a, b] > 2.5 } }
        \\define rated(n: u64) { n = count { for k in item where exists j in rate where j = k { rate[j] > 0.0 } } }
        \\expect low { forall k in item where k < 3 { rate[k] > 1.0 } }
    , .{}));
}

test "differential: sibling forms of reads, `in` and defaults agree" {
    try snap(@src(),
        \\Site:
        \\id | cap
        \\---+----
        \\a  | 1
        \\b  | 2
        \\(2 rows)
        \\
        \\rate:
        \\k | v
        \\--+--
        \\1 | 2
        \\2 | 3
        \\(2 rows)
        \\
        \\pair:
        \\a | b | v
        \\--+---+--
        \\1 | 1 | 2
        \\2 | 1 | 3
        \\(2 rows)
        \\
        \\link:
        \\a | b
        \\--+--
        \\1 | 2
        \\2 | 3
        \\(2 rows)
        \\
        \\item:
        \\k0
        \\--
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\site:
        \\k | s
        \\--+--
        \\1 | a
        \\2 | b
        \\(2 rows)
        \\
        \\field:
        \\k | c
        \\--+--
        \\1 | 1
        \\2 | 2
        \\(2 rows)
        \\
        \\member:
        \\k
        \\-
        \\1
        \\2
        \\(2 rows)
        \\
        \\outside:
        \\k
        \\-
        \\2
        \\3
        \\(2 rows)
        \\
        \\after:
        \\a | t
        \\--+--
        \\1 | 2
        \\2 | 3
        \\3 | 0
        \\(3 rows)
        \\
        \\equation$domain:
        \\k
        \\-
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\bounds$domain:
        \\k
        \\-
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\model
        \\choose x(1)#0 continuous [0, 1]
        \\choose x(2)#0 continuous [0, 1]
        \\requirement bounds(1): -inf <= 4*x(1)#0 <= 2; 2 <= 4*x(1)#0 <= inf
        \\requirement bounds(2): -inf <= 4*x(2)#0 <= 3; 3 <= 4*x(2)#0 <= inf
        \\requirement bounds(3): true; true
        \\requirement equation(1): 2 <= 4*x(1)#0 <= 2
        \\requirement equation(2): 3 <= 4*x(2)#0 <= 3
        \\requirement equation(3): true
        \\
    , run(
        \\use std::{min};
        \\entity Site(id: string) { cap: f64 }
        \\define Site { ("a", 1.0); ("b", 2.0) }
        \\define rate(k: i64) -> (v: f64) { (1, 2.0); (2, 3.0) }
        \\define pair(a: i64, b: i64) -> (v: f64) { (1, 1, 2.0); (2, 1, 3.0) }
        \\define link(a: i64, b: i64) { (1, 2); (2, 3) }
        \\define item { 1; 2; 3 }
        \\define site(k: i64) -> (s: Site) { (1, "a"); (2, "b") }
        \\// A read whose value is a key of an entity has its fields.
        \\define field(k: i64, c: f64) { c = site[k].cap }
        \\// `in` takes terms, as a call does.
        \\define member(k: i64) { k in item and k + 1 in item and (k, k + 1) in link and 1 in rate and (k) in item }
        \\define outside(k: i64) { k in item and not k + 1 in rate }
        \\// A reducer's default follows its braces.
        \\define after(a: i64, t: f64) { a in item and t = min { pair[a, b] for b } orelse 0.0 }
        \\// An equation with defaulted reads, as two inequalities.
        \\choose x(k: i64) -> (u: continuous) { k in rate and u >= 0.0 and u <= 1.0 }
        \\require equation { forall k in item { (x[k] orelse 0.0) * 4.0 = rate[k] orelse 0.0 } }
        \\require bounds { forall k in item { (x[k] orelse 0.0) * 4.0 <= rate[k] orelse 0.0 and (x[k] orelse 0.0) * 4.0 >= rate[k] orelse 0.0 } }
    , .{}));
}

test "differential: negation, forall, disjunction, and ranges" {
    try snap(@src(),
        \\node:
        \\k0
        \\--
        \\0
        \\1
        \\2
        \\3
        \\4
        \\5
        \\(6 rows)
        \\
        \\edge:
        \\k0 | k1
        \\---+---
        \\0  | 1
        \\1  | 2
        \\2  | 0
        \\4  | 5
        \\(4 rows)
        \\
        \\source:
        \\x
        \\-
        \\3
        \\4
        \\(2 rows)
        \\
        \\sink:
        \\x
        \\-
        \\3
        \\5
        \\(2 rows)
        \\
        \\small:
        \\x
        \\-
        \\0
        \\1
        \\(2 rows)
        \\
        \\either:
        \\x
        \\-
        \\1
        \\5
        \\(2 rows)
        \\
        \\unit:
        \\value
        \\-----
        \\true
        \\(1 row)
        \\
        \\never:
        \\value
        \\-----
        \\false
        \\(1 row)
        \\
    , run(
        \\define node { 0..6 }
        \\define edge { (0, 1); (1, 2); (2, 0); (4, 5) }
        \\define source(x: i64) { x in node and not (_, x) in edge }
        \\define sink(x: i64) { x in node and not (x, _) in edge }
        \\define small(x: i64) { x in node and forall y in node { y >= 0 } and x < 2 }
        \\define either(x: i64) { x in node and (x = 1 or x = 5) }
        \\define unit -> bool { (4, 5) in edge }
        \\define never -> bool { (5, 4) in edge }
    , .{}));
}

test "differential: arithmetic, conversions, math, and strings" {
    try snap(@src(),
        \\n:
        \\k0 | k1
        \\---+---
        \\-7 | 2
        \\7  | 2
        \\9  | 3
        \\(3 rows)
        \\
        \\ops:
        \\a  | b | s  | d  | p   | q
        \\---+---+----+----+-----+---
        \\-7 | 2 | -5 | -9 | -14 | -3
        \\7  | 2 | 9  | 5  | 14  | 3
        \\9  | 3 | 12 | 6  | 27  | 3
        \\(3 rows)
        \\
        \\halves:
        \\a  | f  | h
        \\---+----+-----
        \\-7 | -7 | -3.5
        \\7  | 7  | 3.5
        \\9  | 9  | 4.5
        \\(3 rows)
        \\
        \\rounded:
        \\f  | r  | i
        \\---+----+---
        \\-7 | -4 | -4
        \\7  | 3  | 3
        \\9  | 4  | 4
        \\(3 rows)
        \\
        \\roots:
        \\x  | r
        \\---+--
        \\16 | 4
        \\(1 row)
        \\
        \\word:
        \\k0
        \\------
        \\apple
        \\banana
        \\cherry
        \\(3 rows)
        \\
        \\hasAn:
        \\w
        \\------
        \\banana
        \\(1 row)
        \\
        \\startsC:
        \\w
        \\------
        \\cherry
        \\(1 row)
        \\
        \\flags:
        \\w      | b
        \\-------+------
        \\apple  | true
        \\banana | false
        \\cherry | false
        \\(3 rows)
        \\
    , run(
        \\define n { (7, 2); (-7, 2); (9, 3) }
        \\define ops(a: i64, b: i64, s: i64, d: i64, p: i64, q: i64) { (a, b) in n and s = a + b and d = a - b and p = a * b and q = a / b }
        \\define halves(a: i64, f: f64, h: f64) { (a, _) in n and f = a as f64 and h = f / 2.0 }
        \\define rounded(f: f64, r: f64, i: i64) { exists a { (a, _) in n and f = a as f64 and r = std::math::floor(f / 2.0) and i = r as i64 } }
        \\define roots(x: f64, r: f64) { x = 16.0 and r = std::math::sqrt(x) }
        \\define word { "apple"; "banana"; "cherry" }
        \\define hasAn(w: string) { w in word and std::string::contains(w, "an") }
        \\define startsC(w: string) { w in word and std::string::startsWith(w, "c") }
        \\define flags(w: string, b: bool) { w in word and (b = true and w = "apple" or b = false and w != "apple") }
    , .{}));
}

test "differential: decisions, requirements, and an objective" {
    try snap(@src(),
        \\source::warehouse:
        \\w | supply
        \\--+-------
        \\1 | 35
        \\2 | 50
        \\(2 rows)
        \\
        \\source::store:
        \\s   | demand
        \\----+-------
        \\101 | 45
        \\102 | 20
        \\(2 rows)
        \\
        \\source::route:
        \\k0 | k1  | k2 | k3
        \\---+-----+----+---
        \\1  | 101 | 2  | 30
        \\1  | 102 | 4  | 20
        \\2  | 101 | 3  | 30
        \\2  | 102 | 1  | 20
        \\(4 rows)
        \\
        \\plan::supplyLimit$domain:
        \\w
        \\-
        \\1
        \\2
        \\(2 rows)
        \\
        \\plan::demandMet$domain:
        \\s
        \\---
        \\101
        \\102
        \\(2 rows)
        \\
        \\model
        \\choose plan::shipment(1,101)#0 integer [1, 30]
        \\choose plan::shipment(1,102)#0 integer [1, 20]
        \\choose plan::shipment(2,101)#0 integer [1, 30]
        \\choose plan::shipment(2,102)#0 integer [1, 20]
        \\minimize plan::shippingCost(): 0 + 1*plan::shipment(2,102)#0 + 2*plan::shipment(1,101)#0 + 3*plan::shipment(2,101)#0 + 4*plan::shipment(1,102)#0
        \\requirement plan::demandMet(101): 45 <= 1*plan::shipment(1,101)#0 + 1*plan::shipment(2,101)#0 <= 45
        \\requirement plan::demandMet(102): 20 <= 1*plan::shipment(1,102)#0 + 1*plan::shipment(2,102)#0 <= 20
        \\requirement plan::supplyLimit(1): -inf <= 1*plan::shipment(1,101)#0 + 1*plan::shipment(1,102)#0 <= 35
        \\requirement plan::supplyLimit(2): -inf <= 1*plan::shipment(2,101)#0 + 1*plan::shipment(2,102)#0 <= 50
        \\
    , run(
        \\use std::{sum};
        \\module source {
        \\    define warehouse(w: i64) -> (supply: f64) { (1, 35.0); (2, 50.0) }
        \\    define store(s: i64) -> (demand: f64) { (101, 45.0); (102, 20.0) }
        \\    define route { (1, 101, 2.0, 30.0); (1, 102, 4.0, 20.0); (2, 101, 3.0, 30.0); (2, 102, 1.0, 20.0) }
        \\}
        \\module plan {
        \\    use source::{warehouse, store, route};
        \\    choose shipment(w: i64, s: i64) -> (pallets: integer) {
        \\        exists cost, capacity { (w, s, cost, capacity) in route and pallets >= 1 and pallets <= capacity }
        \\    }
        \\    define sent(w: i64, total: f64) {
        \\        exists supply { (w, supply) in warehouse } and
        \\        total = sum { pallets for s, pallets where (w, s, pallets) in shipment }
        \\    }
        \\    require supplyLimit { forall w where
        \\        (w, _) in warehouse { exists supply, total { (w, supply) in warehouse and (w, total) in sent and total <= supply }
        \\    } }
        \\    require demandMet { forall s where
        \\        (s, _) in store { exists demand, total {
        \\            (s, demand) in store and
        \\            total = sum { pallets for w, pallets where (w, s, pallets) in shipment } and
        \\            total = demand
        \\        }
        \\    } }
        \\    minimize shippingCost { sum { cost * pallets for w, s, cost, capacity, pallets where (w, s, cost, capacity) in route and (w, s, pallets) in shipment } }
        \\}
    , .{}));
}

test "differential: a decision sum equals a value a call or `in` binds" {
    // `d` is bound by the data, so `sum { ... } = d` compares the sum with
    // it, rather than defining `d` by the sum and joining on a decision value.
    try snap(@src(),
        \\stock:
        \\s | m
        \\--+--
        \\1 | 1
        \\1 | 2
        \\2 | 1
        \\2 | 2
        \\(4 rows)
        \\
        \\demand:
        \\m | d
        \\--+--
        \\1 | 5
        \\2 | 7
        \\(2 rows)
        \\
        \\byCall$domain:
        \\m | d
        \\--+--
        \\1 | 5
        \\2 | 7
        \\(2 rows)
        \\
        \\byIn$domain:
        \\m | d
        \\--+--
        \\1 | 5
        \\2 | 7
        \\(2 rows)
        \\
        \\model
        \\choose make(1,1)#0 continuous [0, 10]
        \\choose make(1,2)#0 continuous [0, 10]
        \\choose make(2,1)#0 continuous [0, 10]
        \\choose make(2,2)#0 continuous [0, 10]
        \\minimize cost(): 0 + 1*make(1,1)#0 + 1*make(1,2)#0 + 1*make(2,1)#0 + 1*make(2,2)#0
        \\requirement byCall(1,5): 5 <= 1*make(1,1)#0 + 1*make(2,1)#0 <= 5
        \\requirement byCall(2,7): 7 <= 1*make(1,2)#0 + 1*make(2,2)#0 <= 7
        \\requirement byIn(1,5): 5 <= 1*make(1,1)#0 + 1*make(2,1)#0 <= 5
        \\requirement byIn(2,7): 7 <= 1*make(1,2)#0 + 1*make(2,2)#0 <= 7
        \\
    , run(
        \\use std::{sum};
        \\define stock(s: i64, m: i64) { (1, 1); (1, 2); (2, 1); (2, 2) }
        \\define demand(m: i64) -> (d: f64) { (1, 5.0); (2, 7.0) }
        \\choose make(s: i64, m: i64) -> (x: continuous) { (s, m) in stock and x >= 0.0 and x <= 10.0 }
        \\require byCall { forall m, d where (m, d) in demand { sum { x for s, x where (s, m, x) in make } = d } }
        \\require byIn { forall (m, d) in demand { sum { x for s, x where (s, m, x) in make } = d } }
        \\minimize cost { sum { x for s, m, x where (s, m, x) in make } }
    , .{}));
}

/// Compare two surface programs independently against Lean, then compare
/// their rendered results, including generated checks.
fn equivalent(left: [:0]const u8, right: [:0]const u8) !void {
    const a = std.testing.allocator;
    const lhs = try run(left, .{});
    defer a.free(lhs);
    const rhs = try run(right, .{});
    defer a.free(rhs);
    try std.testing.expect(!std.mem.eql(u8, lhs, "unsupported\n"));
    try std.testing.expectEqualStrings(lhs, rhs);
}

test "differential: nested Boolean guards preserve partial reads and false results" {
    const data =
        \\define item { 1; 2; 3 }
        \\define flag(i: i64) -> bool { (1, true); (2, false) }
        \\
    ;
    try equivalent(data ++
        \\define ok(i in item) -> bool { (flag[i] = false) = false }
        \\define safe(i in item) -> bool { i > 1 and (10 / (i - 1) > 5) = true }
        \\define status(i in item) -> i64 {
        \\    if (if i > 1 { flag[i] } else { true }) = false { 10 } else { 20 }
        \\}
    , data ++
        \\define ok(i in item) -> bool { (1, true); (2, false); (3, true) }
        \\define safe(i in item) -> bool { (1, false); (2, true); (3, false) }
        \\define status(i in item) -> i64 { (1, 20); (2, 10); (3, 20) }
    );
}

test "differential: surface Boolean conditions, guarded locals and missing branches" {
    const data =
        \\define item { 0; 1; 2; 3 }
        \\define active(i: i64) -> bool { (0, false); (1, true); (3, true) }
        \\define price(i: i64) -> i64 { (1, 12) }
        \\define backup(i: i64) -> i64 { (0, 2); (2, 4); (3, 6) }
        \\
    ;
    try equivalent(data ++
        \\define excluded(i: i64) { i in item and not active[i] }
        \\define disabled(i: i64) { i in item and active[i] = false }
        \\define guarded(i: i64) -> (v: i64) {
        \\    let unused = price[99];
        \\    let per = 12 / i;
        \\    i in item and v = if i = 0 { 0 } else { per }
        \\}
        \\define chosen(i: i64) -> (v: i64) {
        \\    let regular = price[i];
        \\    let other = backup[i];
        \\    i in item and v = if active[i] { regular } else { other }
        \\}
        \\define filled(i: i64) -> (v: i64) { i in item and v = price[i] orelse backup[i] }
    , data ++
        \\define excluded(i: i64) { 0; 2 }
        \\define disabled(i: i64) { 0 }
        \\define guarded(i: i64) -> (v: i64) { (0, 0); (1, 12); (2, 6); (3, 4) }
        \\define chosen(i: i64) -> (v: i64) { (0, 2); (1, 12); (2, 4) }
        \\define filled(i: i64) -> (v: i64) { (0, 2); (1, 12); (2, 4); (3, 6) }
    );
}

test "differential: surface comprehension projection, formula aliases and nested groups" {
    const data =
        \\define items { 1..5 }
        \\define calendar { 1..4 }
        \\define price(p: i64) -> i64 { (1, 5); (2, 5); (3, 2) }
        \\define edge { (1, 2); (2, 3); (4, 5) }
        \\
    ;
    try equivalent(data ++
        \\define path(x: i64, z: i64) {
        \\    exists y { let first = (x, y) in edge; let second = (y, z) in edge; first and second }
        \\}
        \\define distinctPrices -> u64 {
        \\    let prices = { price[p] for p in items };
        \\    std::count { for n in prices }
        \\}
        \\define expensive -> i64 {
        \\    let rows = { let c = price[p]; let high = c > 3; p, c for p where high };
        \\    std::sum { n for (p, n) in rows }
        \\}
        \\define remaining -> i64 {
        \\    let days = calendar;
        \\    let work = { d for d in days where d > 1 };
        \\    std::sum { std::sum { j for j in work where j > i } for i in work }
        \\}
    , data ++
        \\define path(x: i64, z: i64) { (1, 3) }
        \\define distinctPrices -> u64 { 2 }
        \\define expensive -> i64 { 10 }
        \\define remaining -> i64 { 3 }
    );
}

test "differential: surface coverage checks whole contributions per outer binding" {
    const rendered = try run(
        \\define item { 1; 2; 3 }
        \\define groups { "a"; "b" }
        \\define price(i: i64) -> i64 { (1, 5) }
        \\define units(i: i64) -> i64 { (1, 2) }
        \\define total(g: string) -> (v: i64) {
        \\    g in groups and v = std::sum { if i = 3 { 1 } else { price[i] * units[i] } for i in item where g != "c" }
        \\}
        \\define inferred -> i64 { std::sum { price[i] * units[i] for i } }
        \\expect results { inferred = 10 and forall g in groups { total[g] = 11 } }
    , .{});
    defer std.testing.allocator.free(rendered);
    const report_rows = std.mem.cut(u8, rendered, "total$contribution") orelse return error.MissingCoverage;
    const section = std.mem.cut(u8, report_rows[1], "\n\n") orelse return error.MissingCoverage;
    try std.testing.expectEqualStrings(
        \\$value | $value
        \\-------+-------
        \\a      | 2
        \\b      | 2
        \\(2 rows)
    , std.mem.cut(u8, section[0], ":\n").?[1]);
    try std.testing.expect(std.mem.indexOf(u8, rendered, " fails:") == null);
}

test "differential: surface saved outputs and deferred checks use concrete decision values" {
    const model =
        \\define item { 1; 2 }
        \\choose x(i in item) -> continuous;
        \\define square(i: i64) -> f64 { x[i] * x[i] }
        \\expect small { forall i in item { square[i] < 8.0 } }
        \\output report { for i in item { let v = x[i]; i, squared: v * v } }
    ;
    const wrapped = "module model {\n" ++ model ++ "\n}\n";
    const saved = wrapped ++ "define model::x(i: i64, v: f64) { (1, 2.0); (2, 3.0) }\n";
    const a = std.testing.allocator;
    var tree = try Ast.parse(a, model);
    defer tree.deinit(a);
    var air = try Air.analyze(a, &tree);
    defer air.deinit();
    try std.testing.expectEqual(0, air.diagnostics.len);
    try std.testing.expectEqual(1, air.after_solve.len);
    try std.testing.expectEqualStrings("small", air.after_solve[0]);
    const rendered = try run(saved ++ "output large { for i in model::item where model::square[i] > 8.0 { i } }", .{
        .saved = .{ .prelude_start = wrapped.len, .query_start = saved.len, .after_solve = air.after_solve },
    });
    defer a.free(rendered);
    try std.testing.expect(std.mem.indexOf(u8, rendered, "model::report:\ni | squared\n--+--------\n1 | 4\n2 | 9\n(2 rows)") != null);
    try std.testing.expect(std.mem.indexOf(u8, rendered, "model::small:\ni\n-\n1\n(1 row)") != null);
    try std.testing.expect(std.mem.indexOf(u8, rendered, "model::small$domain:\ni\n-\n1\n2\n(2 rows)") != null);
    try std.testing.expect(std.mem.indexOf(u8, rendered, "large:\ni\n-\n2\n(1 row)") != null);
}

test "differential: joining a decision preserves distinct projected contributions" {
    const text = try run(
        \\define offers { (false, -2.5, 1); (false, -2.5, 2); (true, 3.0, 1) }
        \\choose x(k: bool) -> (v: binary) { (k, _, _) in offers }
        \\minimize cost { std::sum { w * v + 0.5 for k, v, w where (k, v) in x and (k, w, _) in offers } }
    , .{ .require_model = true });
    defer std.testing.allocator.free(text);
}

test "differential: disconnected binary bounds can make the model infeasible" {
    const text = try run(
        \\choose disconnected -> (v: binary) { v >= 1.5 }
        \\choose x -> binary;
        \\minimize cost { x[] }
    , .{ .require_model = true });
    defer std.testing.allocator.free(text);
}

test "differential: surface changes use original values and exact domains check the result" {
    const rendered = try run(
        \\define keys { 1; 2 }
        \\define stock(k in keys) -> (cost: i64, units: i64) { (1, 5, 10); (2, 3, 20) }
        \\remove stock(k, _, _) { k = 2 }
        \\update stock(k, _, units) { let old = stock[k].units; k = 1 and units = old + 2 }
        \\insert stock { (3, 4, 30) }
        \\expect changed { (1, 5, 12) in stock and not (2, _, _) in stock and (3, 4, 30) in stock }
    , .{});
    defer std.testing.allocator.free(rendered);
    try std.testing.expectEqual(2, std.mem.count(u8, rendered, " fails:"));
    try std.testing.expect(std.mem.indexOf(u8, rendered, "stock::complete fails: 1 (2)") != null);
    try std.testing.expect(std.mem.indexOf(u8, rendered, "stock::withinDomain fails: 1 (3)") != null);
}

test "differential: record projection and local bindings read the same keyed row" {
    const routes =
        \\define route(w: string, s: string) -> (cost: f64, cap: f64) {
        \\    ("A", "X", 2.0, 3.0); ("A", "Y", 4.0, 5.0); ("B", "X", 3.0, 7.0)
        \\}
        \\
    ;
    const explicit = try run(routes ++
        \\define charge(w: string, s: string) -> (v: f64) {
        \\    exists c, n { (w, s, c, n) in route and v = c * n + 1.0 }
        \\}
    , .{});
    defer std.testing.allocator.free(explicit);
    for ([_][:0]const u8{
        routes ++ "define charge(w: string, s: string) -> (v: f64) { let r = route[w, s]; let total = r.cost * r.cap; v = total + 1.0 }",
        routes ++ "define charge(w: string, s: string) -> (v: f64) { let (c, n) = route[w, s]; v = c * n + 1.0 }",
        routes ++ "define charge(w: string, s: string) -> (v: f64) { v = route[w, s].cost * route[w, s].cap + 1.0 }",
    }) |source| {
        const actual = try run(source, .{});
        defer std.testing.allocator.free(actual);
        try std.testing.expectEqualStrings(explicit, actual);
    }
}

/// Compare the public choice against a separately modeled binary family.
/// The generated relations differ; the solver matrix and objective must agree.
fn compareChoice(choice: [:0]const u8, binary: [:0]const u8) !void {
    const a = std.testing.allocator;
    const rendered = try run(choice, .{ .require_model = true });
    defer a.free(rendered);
    const explicit = try run(binary, .{ .require_model = true });
    defer a.free(explicit);
    const expected = try std.mem.replaceOwned(u8, a, explicit, "requirement one(", "requirement plan(");
    defer a.free(expected);
    const want = std.mem.cut(u8, expected, "\nmodel\n") orelse return error.MissingModel;
    const got = std.mem.cut(u8, rendered, "\nmodel\n") orelse return error.MissingModel;
    try std.testing.expectEqualStrings(want[1], got[1]);
}

test "differential: entity choices with sparse joint candidates" {
    const data =
        \\entity Job(id: string);
        \\define Job { "A"; "B" }
        \\entity Slot(day: i64, hour: i64) { cost: f64 }
        \\define Slot { (1, 1, 5.0); (2, 1, 2.0) }
        \\entity Machine(id: string);
        \\define Machine { "M1"; "M2" }
        \\
    ;
    try compareChoice(data ++
        \\choose plan(j in Job) -> (m: Machine, s: Slot) {
        \\    j = "B" and ((m = "M1" and s.day = 1) or (m = "M2" and s.day = 2))
        \\}
        \\minimize cost { std::sum { plan[j].s.cost for j in plan } }
    , data ++
        \\define allowed(j: Job, m: Machine, day: i64, hour: i64) -> f64 {
        \\    ("B", "M1", 1, 1, 5.0); ("B", "M2", 2, 1, 2.0)
        \\}
        \\choose plan((j, m, d, h) in allowed) -> binary;
        \\require one { forall j in Job { std::sum { plan[j, m, d, h] for m, d, h } = 1 } }
        \\minimize cost { std::sum { plan[j, m, d, h] * allowed[j, m, d, h] for j, m, d, h } }
    );
}

test "differential: entity choices infer surviving keys and weight selected fields" {
    const data =
        \\entity Job(id: string);
        \\define Job { "A"; "B" }
        \\entity Machine(id: string) { rate: f64 }
        \\define Machine { ("M1", 5.0); ("M2", 2.0) }
        \\
    ;
    try compareChoice(data ++
        \\choose plan(j: Job) -> Machine { j = "B" }
        \\minimize cost { std::sum { plan[j].rate for j in plan } }
    , data ++
        \\define active(j: Job) { j = "B" }
        \\choose plan(j in active, m in Machine) -> binary;
        \\require one { forall j in active { std::sum { plan[j, m] for m in Machine } = 1 } }
        \\minimize cost { std::sum { plan[j, m] * m.rate for j in active, m in Machine } }
    );
    try compareChoice(data ++
        \\choose plan -> Machine;
        \\minimize cost { plan[].rate }
    , data ++
        \\choose plan(m in Machine) -> binary;
        \\require one { std::sum { plan[m] for m in Machine } = 1 }
        \\minimize cost { std::sum { plan[m] * m.rate for m in Machine } }
    );
}

test "differential: exact decision domains compare keys once across decision columns" {
    const rendered = try run(
        \\define promised { 1; 2 }
        \\define actual { 1; 3 }
        \\choose make(k in promised) -> (x: continuous, y: binary) { k in actual }
    , .{});
    defer std.testing.allocator.free(rendered);
    try std.testing.expect(std.mem.indexOf(u8, rendered, "expectation make::complete fails: 1 (2)") != null);
    try std.testing.expect(std.mem.indexOf(u8, rendered, "expectation make::withinDomain fails: 1 (3)") != null);
}

test "differential: domain provenance preserves missing keys and contribution reports" {
    const rendered = try run(
        \\define site { 1; 2 }
        \\choose ship(i in site) -> binary { i in site and i < 2 }
        \\maximize volume { std::sum { ship[i] for i in site } }
    , .{});
    defer std.testing.allocator.free(rendered);
    try std.testing.expect(std.mem.indexOf(u8, rendered, "ship::complete fails: 1 (2)") != null);
}

test "differential: exact domains over sparse tuples, fields and forward references" {
    const rendered = try run(
        \\define route { ("A", 1); ("B", 2) }
        \\entity Day(id: i64) { price: f64 }
        \\define Day { (1, 4.0); (2, 5.0) }
        \\choose ship((w, s, d) in rate) -> binary;
        \\define rate((w, s) in route, d in Day) -> f64 { d.price }
    , .{});
    defer std.testing.allocator.free(rendered);
    try std.testing.expectEqual(4, std.mem.count(u8, rendered, "choose ship("));
}

test "differential: bundled examples" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    for ([_][]const u8{ "transportation", "staffing", "nurse_rostering", "multi_commodity_network", "workshop_schedule", "shard_balancing", "job_shop" }) |name| {
        // The model and its file modules, combined as a run saves them.
        var arena: std.heap.ArenaAllocator = .init(gpa);
        defer arena.deinit();
        const path = try std.fmt.allocPrint(arena.allocator(), "examples/{s}/src/model.mica", .{name});
        var diagnostic: file_modules.Diagnostic = .{};
        const files = try file_modules.load(arena.allocator(), io, .cwd(), &.{path}, &diagnostic);
        var sources = try SourceSet.init(gpa, files);
        defer sources.deinit(gpa);
        const rendered = run(sources.text, .{}) catch |err| {
            std.debug.print("example {s}: {t}\n", .{ name, err });
            return err;
        };
        gpa.free(rendered);
    }
}

test "differential: identity extension preserves a guard" {
    const gpa = std.testing.allocator;
    const rendered = try run(
        \\define node { 0..3 }
        \\choose q(k: i64) -> (v: binary) { k in node and k < 2 }
        \\require copy { forall k, j where k in node and j = k { exists v, i { (k, v) in q and v <= 0 and i = k and i in node } } }
    , .{});
    defer gpa.free(rendered);
}

test "differential: a duplicate key is found by native and the oracle alike" {
    // Literal rows, a derived relation whose rule maps two rows to one key,
    // an entity, and relations read by value with two rows; the last
    // programs' keys are unique.
    for ([_][:0]const u8{
        "define price(item: i64) -> (amount: f64) { (1, 2.0); (1, 3.0); (2, 4.0) }",
        "define edge { (1, 5); (2, 5); (3, 6) } define owner(to: i64) -> (from: i64) { (from, to) in edge }",
        "entity Job(id: string) { cpu: f64 } define Job(id, cpu) { (\"a\", 1.0); (\"a\", 2.0) } define big(j: Job) { j.cpu > 1.5 }",
        // A keyed relation read once stays materialized, so its key is checked.
        "define raw { (1, 1.0); (1, 2.0) } define c(k: i64) -> (v: f64) { (k, v) in raw and v > 0.0 } define d(k: i64, t: f64) { k = 1 and t = c[k] * 2.0 }",
        // Read by value, a relation has a key of no columns: one row at most.
        "define x -> (v: f64) { 1.0; 2.0 } define y -> (v: f64) { 10.0; 20.0 } define s(t: f64) { t = x[] + y[] }",
        "define raw { 1.0; 2.0 } define fee -> (f: f64) { f in raw and f > 0.0 } define doubled(t: f64) { t = fee * 2.0 }",
        // The arrow checks the whole domain, even keys not read here.
        "define price(item: i64) -> f64 { (1, 2.0); (1, 3.0); (2, 4.0) } define d(k: i64, t: f64) { k = 2 and t = price[k] }",
    }) |source| try std.testing.expectEqual(Outcome{ .rejected = "DuplicateKey" }, try compare(std.testing.allocator, source, .{}));
    const rendered = try run("define edge { (1, 5); (2, 5); (3, 6) } define owner(from: i64) -> (to: i64) { (from, to) in edge }", .{});
    std.testing.allocator.free(rendered);
    const single = try run("define fee -> f64 { 1.5 } define doubled(t: f64) { t = fee * 2.0 }", .{});
    std.testing.allocator.free(single);
    const keyed = try run("define route(i: i64, j: i64) -> f64 { (1, 5, 2.0); (1, 6, 3.0) } define d -> f64 { route[1, 5] + route[1, 6] }", .{});
    std.testing.allocator.free(keyed);
}

test "differential: edge-case models" {
    const gpa = std.testing.allocator;
    for (differential_cases.models) |source| {
        const rendered = run(source, .{}) catch |err| {
            std.debug.print("model: {s}\n", .{source});
            return err;
        };
        gpa.free(rendered);
    }
}

test "differential: expectation failures and undefined operations match the Lean semantics" {
    // `covered(2)` fails its comparison and `covered(3)` has an empty sum;
    // `ratio` divides by zero once. `checkReport` compares with the oracle.
    try snap(@src(),
        \\k:
        \\k0
        \\--
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\a:
        \\k0 | k1
        \\---+---
        \\1  | 4
        \\2  | 0
        \\(2 rows)
        \\
        \\total:
        \\i | s
        \\--+--
        \\1 | 4
        \\2 | 0
        \\3 | 0
        \\(3 rows)
        \\
        \\ratio:
        \\i | q
        \\--+--
        \\1 | 2
        \\(1 row)
        \\
        \\covered$domain:
        \\i
        \\-
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\model
        \\expectation covered fails: 2 (2) (3)
        \\
    , run(
        \\use std::{sum};
        \\define k { 1; 2; 3 }
        \\define a { (1, 4); (2, 0) }
        \\define total(i: i64, s: i64) { i in k and s = sum { y for y where (i, y) in a } }
        \\define ratio(i: i64, q: i64) { exists y { (i, y) in a and q = 8 / y } }
        \\expect covered { forall i in k { exists s { (i, s) in total and s > 1 } } }
        \\
    , .{}));
}

test "differential: DuckDB inputs feeding an infeasible model" {
    try snap(@src(),
        \\source::machine:
        \\m | h
        \\--+---
        \\A | 40
        \\B | 20
        \\(2 rows)
        \\
        \\source::recipe:
        \\p      | m | r
        \\-------+---+--
        \\gizmo  | A | 5
        \\widget | A | 2
        \\widget | B | 3
        \\(3 rows)
        \\
        \\source::demand:
        \\p      | n
        \\-------+---
        \\gizmo  | 4
        \\widget | 15
        \\(2 rows)
        \\
        \\plan::capacity$domain:
        \\m
        \\-
        \\A
        \\B
        \\(2 rows)
        \\
        \\plan::meetDemand$domain:
        \\p
        \\------
        \\gizmo
        \\widget
        \\(2 rows)
        \\
        \\model
        \\choose plan::make("gizmo","A")#0 continuous [0, inf]
        \\choose plan::make("widget","A")#0 continuous [0, inf]
        \\choose plan::make("widget","B")#0 continuous [0, inf]
        \\requirement plan::capacity("A"): -inf <= 2*plan::make("widget","A")#0 + 5*plan::make("gizmo","A")#0 <= 40
        \\requirement plan::capacity("B"): -inf <= 3*plan::make("widget","B")#0 <= 20
        \\requirement plan::meetDemand("gizmo"): 400 <= 1*plan::make("gizmo","A")#0 <= inf
        \\requirement plan::meetDemand("widget"): 1500 <= 1*plan::make("widget","A")#0 + 1*plan::make("widget","B")#0 <= inf
        \\
    , run(
        \\use std::{sum};
        \\module source {
        \\    define machine(m: string, h: f64) { @"duckdb://machines"(m, h) }
        \\    define recipe(p: string, m: string, r: f64) { @"duckdb://recipes"(p, m, r) }
        \\    define demand(p: string, n: f64) { @"duckdb://demand"(p, n) }
        \\}
        \\module plan {
        \\    use source::{machine, recipe, demand};
        \\    choose make(p: string, m: string) -> (units: continuous) { (p, m, _) in recipe and units >= 0.0 }
        \\    require capacity { forall m where
        \\        (m, _) in machine { exists cap, used {
        \\            (m, cap) in machine and
        \\            used = sum { r * u for p, u, r where (p, m, u) in make and (p, m, r) in recipe } and
        \\            used <= cap
        \\        }
        \\    } }
        \\    require meetDemand { forall p where
        \\        (p, _) in demand { exists need, made { (p, need) in demand and made = sum { u for m, u where (p, m, u) in make } and made >= 100.0 * need }
        \\    } }
        \\}
    , .{ .setup =
        \\CREATE TABLE machines(id VARCHAR, hours DOUBLE); INSERT INTO machines VALUES ('A',40),('B',20);
        \\CREATE TABLE recipes(product VARCHAR, machine VARCHAR, rate DOUBLE); INSERT INTO recipes VALUES ('widget','A',2),('widget','B',3),('gizmo','A',5);
        \\CREATE TABLE demand(product VARCHAR, need DOUBLE); INSERT INTO demand VALUES ('widget',15),('gizmo',4);
    }));
}

test "differential: constant comparisons in a selecting part select requirement instances, as in a definition" {
    try snap(@src(),
        \\node:
        \\k0
        \\--
        \\0
        \\1
        \\2
        \\(3 rows)
        \\
        \\keyed$domain:
        \\k
        \\-
        \\(0 rows)
        \\
        \\narrowed$domain:
        \\k
        \\-
        \\1
        \\2
        \\(2 rows)
        \\
        \\model
        \\choose x(0)#0 continuous [-inf, inf]
        \\choose x(1)#0 continuous [-inf, inf]
        \\choose x(2)#0 continuous [-inf, inf]
        \\requirement narrowed(1): -inf <= 1*x(1)#0 <= 1
        \\requirement narrowed(2): -inf <= 1*x(2)#0 <= 1
        \\
    , run(
        \\define node { 0..3 }
        \\choose x(k: i64) -> (v: continuous) { k in node }
        \\require keyed { forall k where k in node and 1 = 2 { exists v { (k, v) in x and v >= 0.0 } } }
        \\require narrowed { forall k where k in node and k >= 1 { exists v { (k, v) in x and v <= 1.0 } } }
    , .{}));
}

test "differential: an instance whose sum of decisions is empty stays, as a false instance" {
    try snap(@src(),
        \\store:
        \\k0
        \\--
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\route:
        \\k0 | k1
        \\---+---
        \\1  | 1
        \\2  | 2
        \\(2 rows)
        \\
        \\demand$domain:
        \\s
        \\-
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\model
        \\choose ship(1,1)#0 continuous [0, 5]
        \\choose ship(2,2)#0 continuous [0, 5]
        \\requirement demand(1): 1 <= 1*ship(1,1)#0 <= inf
        \\requirement demand(2): 1 <= 1*ship(2,2)#0 <= inf
        \\requirement demand(3): false
        \\
    , run(
        \\use std::{sum};
        \\define store { 1; 2; 3 }
        \\define route { (1, 1); (2, 2) }
        \\choose ship(w: i64, s: i64) -> (n: continuous) { (w, s) in route and n >= 0.0 and n <= 5.0 }
        \\require demand { forall s where
        \\    s in store { exists t {
        \\        t = sum { n for w, n where (w, s) in route and (w, s, n) in ship } and
        \\        t >= 1.0
        \\    }
        \\} }
    , .{}));
}

test "differential: decision guards in a requirement's body do not depend on conjunct order" {
    try snap(@src(),
        \\store:
        \\k0
        \\--
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\route:
        \\k0 | k1
        \\---+---
        \\1  | 1
        \\2  | 2
        \\(2 rows)
        \\
        \\demand$domain:
        \\s
        \\-
        \\1
        \\2
        \\3
        \\(3 rows)
        \\
        \\fixed$domain:
        \\w | s
        \\--+--
        \\1 | 1
        \\2 | 2
        \\(2 rows)
        \\
        \\model
        \\choose ship(1,1)#0 continuous [0, 5]
        \\choose ship(2,2)#0 continuous [0, 5]
        \\requirement demand(1): 1 <= 1*ship(1,1)#0 <= inf
        \\requirement demand(2): 1 <= 1*ship(2,2)#0 <= inf
        \\requirement demand(3): false
        \\requirement fixed(1,1): 2 <= 1*ship(1,1)#0 <= 2
        \\requirement fixed(2,2): 2 <= 1*ship(2,2)#0 <= 2
        \\
    , run(
        \\use std::{sum};
        \\define store { 1; 2; 3 }
        \\define route { (1, 1); (2, 2) }
        \\choose ship(w: i64, s: i64) -> (n: continuous) { (w, s) in route and n >= 0.0 and n <= 5.0 }
        \\require demand { forall s where
        \\    s in store { exists t {
        \\        1.0 <= t and
        \\        t = sum { n for w, n where (w, s, n) in ship and (w, s) in route }
        \\    }
        \\} }
        \\require fixed { forall w, s where (w, s) in route { exists n { 2.0 = n and (w, s, n) in ship } } }
    , .{}));
}

test "differential: decision clauses run after data clauses, whatever their order" {
    // An `or` over data and an aggregate over data in a requirement's body
    // both see a stream without decision guards, wherever the decision call
    // and comparison are written (`early`, `late`, `mixed`). `keyed` takes
    // its one key from an aggregate of data in its selecting part.
    try snap(@src(),
        \\r0:
        \\k0
        \\--
        \\0
        \\1
        \\(2 rows)
        \\
        \\keyed$domain:
        \\k
        \\-
        \\0
        \\(1 row)
        \\
        \\mixed$domain:
        \\k
        \\-
        \\0
        \\1
        \\(2 rows)
        \\
        \\model
        \\choose q()#0 continuous [0, inf]
        \\requirement early(): -inf <= 1*q()#0 <= 1
        \\requirement keyed(0): -inf <= 1*q()#0 <= 1.5
        \\requirement late(): -inf <= 1*q()#0 <= 1
        \\requirement mixed(0): -inf <= 1*q()#0 <= 2.5
        \\requirement mixed(1): -inf <= 1*q()#0 <= 2.5
        \\
    , run(
        \\use std::{sum, min};
        \\define r0 { 0; 1 }
        \\choose q -> (v: continuous) { v >= 0.0 }
        \\require early { exists v, x { v <= 1.0 and v in q and (x in r0 or x in r0) } }
        \\require late { exists v, x { (x in r0 or x in r0) and v in q and v <= 1.0 } }
        \\require keyed { forall k where k = (min { y for y where y in r0 } orelse 0) { exists t { t = sum { v for v where v in q } and t <= 1.5 } } }
        \\require mixed { forall k where k in r0 { exists t, m { t = sum { v for v where v in q } and t <= 2.5 and m = min { y for y where y in r0 } orelse 0 and m <= k } } }
    , .{}));
}

test "differential: a requirement's data assertion does not guard a later aggregate" {
    // Data in a requirement's body asserts: `k != j` lowers to a guard; an
    // aggregate planned after it would read as filtered by decisions, so
    // assertions wait for the other data clauses wherever they are written.
    try snap(@src(),
        \\r1:
        \\k | n
        \\--+--
        \\a | 1
        \\b | 2
        \\(2 rows)
        \\
        \\early$domain:
        \\k
        \\-
        \\a
        \\b
        \\(2 rows)
        \\
        \\late$domain:
        \\k
        \\-
        \\a
        \\b
        \\(2 rows)
        \\
        \\nested$domain:
        \\k
        \\-
        \\a
        \\b
        \\(2 rows)
        \\
        \\model
        \\choose q0()#0 continuous [-inf, inf]
        \\requirement early("a"): 1 <= 1*q0()#0 <= inf
        \\requirement early("b"): 1 <= 1*q0()#0 <= inf
        \\requirement late("a"): 1 <= 1*q0()#0 <= inf
        \\requirement late("b"): 1 <= 1*q0()#0 <= inf
        \\requirement nested("a"): 1 <= 1*q0()#0 <= inf
        \\requirement nested("b"): 1 <= 1*q0()#0 <= inf
        \\
    , run(
        \\use std::{count};
        \\define r1(k: string) -> (n: i64) { ("a", 1); ("b", 2) }
        \\choose q0 -> (v: continuous);
        \\require early { forall k where (k, _) in r1 { exists t, w, j { w >= 1.0 and w in q0 and k != j and t = count { for y where std::string::like(k, "") and (y, 2) in r1 } and (j, _) in r1 and (k, _) in r1 } } }
        \\require late { forall k where (k, _) in r1 { exists t, w, j { (k, _) in r1 and (j, _) in r1 and t = count { for y where (y, 2) in r1 and std::string::like(k, "") } and k != j and w in q0 and w >= 1.0 } } }
        \\require nested { forall k where (k, _) in r1 { exists t, w, n { w >= 1.0 and w in q0 and (exists j { (j, n) in r1 and n > 1 }) and t = count { for y where std::string::like(k, "") and (y, 2) in r1 } and (k, _) in r1 } } }
    , .{}));
}

test "differential: a comparison on a key does not guard an aggregate of decisions" {
    // In the selecting part `k = 8` narrows the instances (`selected`). In
    // the body it asserts, so `asserted(1)` is a false instance; the sum over
    // decisions written after it must not read as filtered by decisions.
    try snap(@src(),
        \\r0:
        \\k0
        \\--
        \\1
        \\8
        \\(2 rows)
        \\
        \\selected$domain:
        \\k
        \\-
        \\8
        \\(1 row)
        \\
        \\asserted$domain:
        \\k
        \\-
        \\1
        \\8
        \\(2 rows)
        \\
        \\model
        \\choose q(1)#0 continuous [0, inf]
        \\choose q(8)#0 continuous [0, inf]
        \\requirement asserted(1): false
        \\requirement asserted(8): -inf <= 1*q(1)#0 + 1*q(8)#0 <= 1.5
        \\requirement selected(8): -inf <= 1*q(1)#0 + 1*q(8)#0 <= 1.5
        \\
    , run(
        \\use std::{sum};
        \\define r0 { 1; 8 }
        \\choose q(i: i64) -> (v: continuous) { i in r0 and v >= 0.0 }
        \\require selected { forall k where k in r0 and k = 8 { exists t { t = sum { v for i, v where (i, v) in q } and t <= 1.5 } } }
        \\require asserted { forall k where k in r0 { k = 8 and (exists t { t = sum { v for i, v where (i, v) in q } and t <= 1.5 }) } }
    , .{}));
}

test "differential: a clause that binds its aggregate's groups itself is not postponed behind decisions" {
    // The second clause of the body binds `k` by its own call `r1(k, j)`;
    // waiting for the decision clause (which also binds `k`) put its
    // aggregate on a stream guarded by `1.0 <= t`.
    try snap(@src(),
        \\r1:
        \\k | i
        \\--+--
        \\a | 1
        \\b | 2
        \\(2 rows)
        \\
        \\c$domain:
        \\k
        \\-
        \\a
        \\b
        \\(2 rows)
        \\
        \\model
        \\choose q("a")#0 continuous [0, inf]
        \\choose q("b")#0 continuous [0, inf]
        \\requirement c("a"): 1 <= 1*q("a")#0 <= inf
        \\requirement c("b"): 1 <= 1*q("b")#0 <= inf
        \\
    , run(
        \\use std::{sum};
        \\define r1(k: string) -> (i: i64) { ("a", 1); ("b", 2) }
        \\choose q(k: string) -> (v: continuous) { (k, _) in r1 and v >= 0.0 }
        \\require c { forall k where (k, _) in r1 { (exists t { 1.0 <= t and t = sum { v for v where (k, v) in q } }) and (exists s, j { s = sum { 10 / i for i where (k, i) in r1 } and (k, j) in r1 }) } }
    , .{}));
}

test "differential: comparisons of values computed from keys in a selecting part narrow the instances" {
    // `(k * k) = k` and `contains(s, "a")` select instances as in a `define`
    // (no false instances for k = 2 or s = "").
    try snap(@src(),
        \\r0:
        \\k0 | k1
        \\---+---
        \\   | 0
        \\ab | 1
        \\(2 rows)
        \\
        \\r2:
        \\k0
        \\--
        \\0
        \\1
        \\2
        \\(3 rows)
        \\
        \\square$domain:
        \\k
        \\-
        \\0
        \\1
        \\(2 rows)
        \\
        \\text$domain:
        \\s
        \\--
        \\ab
        \\(1 row)
        \\
        \\model
        \\choose q()#0 continuous [-inf, inf]
        \\requirement square(0): 1 <= 1*q()#0 <= inf
        \\requirement square(1): 1 <= 1*q()#0 <= inf
        \\requirement text("ab"): 1 <= 1*q()#0 <= inf
        \\
    , run(
        \\define r0 { ("", 0); ("ab", 1) }
        \\define r2 { 0; 1; 2 }
        \\choose q -> (v: continuous);
        \\require square { forall k where k in r2 and (k * k) = k { exists v { v in q and v >= 1.0 } } }
        \\require text { forall s where exists n { (s, n) in r0 and std::string::contains(s, "a") } { exists v { v in q and v >= 1.0 } } }
    , .{}));
}

test "differential: an aggregate that reads nothing outside it ignores earlier assertions" {
    // `j = 2` in the body asserts (a guard, false for 9); the sum over
    // decisions reads no outer variable, so it is computed on its own instead
    // of on the guarded stream.
    try snap(@src(),
        \\r2:
        \\k0 | k1
        \\---+---
        \\7  | 2
        \\9  | 0
        \\(2 rows)
        \\
        \\c$domain:
        \\k
        \\-
        \\7
        \\9
        \\(2 rows)
        \\
        \\model
        \\choose q(7)#0 continuous [0, inf]
        \\choose q(9)#0 continuous [0, inf]
        \\requirement c(7): -inf <= 1*q(7)#0 + 1*q(9)#0 <= 8
        \\requirement c(9): false
        \\
    , run(
        \\use std::{sum};
        \\define r2 { (7, 2); (9, 0) }
        \\choose q(i: i64) -> (v: continuous) { (i, _) in r2 and v >= 0.0 }
        \\require c { forall k where (k, _) in r2 { (exists j { (k, j) in r2 and j = 2 }) and (exists t { t = sum { v for i, v where (i, v) in q } and t <= 8.0 }) } }
    , .{}));
}

test "differential: an empty conjunct guards a partial operation computed on its own" {
    // `r4` is empty. Each aggregate reads nothing bound outside it, so it is
    // computed on its own stream; its `sqrt` of a negative number is reached
    // only where the rest of the conjunction has a row (`reached`), so only
    // there is it reported (checked against the Lean semantics). `extended`
    // has no aggregate: the empty join runs before the partial operation.
    try snap(@src(),
        \\r3:
        \\k0
        \\--
        \\3
        \\5
        \\(2 rows)
        \\
        \\r4:
        \\x
        \\-
        \\(0 rows)
        \\
        \\r5:
        \\k0 | k1
        \\---+---
        \\1  | 5
        \\2  | 3
        \\(2 rows)
        \\
        \\r6:
        \\k0
        \\--
        \\1
        \\2
        \\(2 rows)
        \\
        \\guarded:
        \\value
        \\-----
        \\false
        \\(1 row)
        \\
        \\grouped:
        \\y | g | t
        \\--+---+--
        \\(0 rows)
        \\
        \\reached:
        \\y | g | t
        \\--+---+--
        \\3 | 1 | 0
        \\3 | 2 | 0
        \\5 | 1 | 0
        \\5 | 2 | 0
        \\(4 rows)
        \\
        \\extended:
        \\value
        \\-----
        \\false
        \\(1 row)
        \\
    , run(
        \\use std::{max};
        \\define r3 { 5; 3 }
        \\define r4(x: i64) { x in r3 and x = 0 }
        \\define r5 { (1, 5); (2, 3) }
        \\define r6 { 1; 2 }
        \\define guarded -> bool { exists t, y { t = max { b for a, b where a in r3 and b = std::math::sqrt((1 - a)) } orelse 0.0 and y in r4 } }
        \\define grouped(y: i64, g: i64, t: f64) { y in r4 and g in r6 and t = max { b for a, b where (g, a) in r5 and b = std::math::sqrt((1 - a)) } orelse 0.0 }
        \\define reached(y: i64, g: i64, t: f64) { y in r3 and g in r6 and t = max { b for a, b where (g, a) in r5 and b = std::math::sqrt((1 - a)) } orelse 0.0 }
        \\define extended -> bool { exists a, y { a in r3 and (exists b { b = std::math::sqrt((1 - a)) }) and y in r4 } }
    , .{}));
}

test "differential: a total out of range written first is guarded by later empty conjuncts" {
    // The `u8` sum is 256, out of range. Written before two empty calls, the
    // aggregate still runs after them (it is a partial clause) and is joined
    // provisionally, so `guarded` does not reach it; `reached` does. Found by
    // the engine fuzzer: with the aggregate first, a join region evaluated
    // it before the empty calls and reported it.
    try snap(@src(),
        \\raw:
        \\k0  | k1
        \\----+---
        \\1   | 5
        \\255 | 0
        \\(2 rows)
        \\
        \\t:
        \\c0  | c1
        \\----+---
        \\1   | 5
        \\255 | 0
        \\(2 rows)
        \\
        \\guarded:
        \\t
        \\-
        \\(0 rows)
        \\
        \\reached:
        \\t
        \\-
        \\(0 rows)
        \\
    , run(
        \\use std::{sum};
        \\define raw { (255, 0); (1, 5) }
        \\define t(c0: u8, c1: u8) { (c0, c1) in raw }
        \\define guarded(t: u8) { t = sum { v for k, v where (v, k) in t } and (255, 255) in t and (9, 9) in t }
        \\define reached(t: u8) { t = sum { v for k, v where (v, k) in t } and (255, 0) in t and (1, 5) in t }
    , .{}));
}

test "differential: a Boolean scalar can be tested repeatedly" {
    const text = try run(
        \\define ok -> bool { 1 = 1 }
        \\expect seen { ok and ok }
    , .{});
    defer std.testing.allocator.free(text);
}

test "differential: concrete rows of a symbolic column round before contribution deduplication" {
    // The empty sum is data zero. Both values of t give the same f64
    // contribution for each key, so the objective is 2e30.
    const text = try run(
        \\define keys { 1; 2 }
        \\choose x(k: i64) -> (v: continuous) { k in keys and v >= 0.0 }
        \\define terms(k: i64, t: f64) { k in keys and t = std::sum { v for i, v where (i, v) in x and i = 3 } }
        \\define terms(k: i64, t: f64) { k in keys and t = -0.5 }
        \\maximize total { std::sum { t * 0.5 + 1e30 for k, t where (k, t) in terms } }
    , .{});
    defer std.testing.allocator.free(text);
}

test "differential: disjunction candidates keep a helper's guard on a partial value" {
    const text = try run(
        \\define node { 0..6 }
        \\define above(x: i64) { x in node and forall y in node { y > x } }
        \\define result(x: i64) {
        \\    exists z {
        \\        ((x in above and exists w { w = (x + 7) % x and z >= w }) or x in node) and
        \\        z = x + 2
        \\    }
        \\}
        \\expect seen { forall x where x in result { x >= 0 } }
    , .{});
    defer std.testing.allocator.free(text);
}

test "differential: disjunction candidates guard a partial definition before negation" {
    const text = try run(
        \\define data { (9, 8); (3, 5) }
        \\define other { (0, 2) }
        \\define absent -> bool { (1, 2) in other }
        \\define guarded(x: i64) { exists k, v { ((k, v) in data or (k, v) in data) and x = v % 0 and ((exists j { (j, v) in data and (1, 2) in other }) or absent and not (x, k) in other and not (8, 2) in data) } }
        \\define reached(x: i64) { exists k, v { (k, v) in data and x = v % 0 and (absent or (0, 2) in other and not (x, k) in other) } }
    , .{});
    defer std.testing.allocator.free(text);
}

test "differential: a definition is reached unless a guard that does not read it is false" {
    // `to_i64(0.5)` has no value. In `reached` the `or` reads `x8`, so it does
    // not guard the definition (an evaluator runs the definition first): the
    // conversion is reported although every branch is false. In `guarded`
    // the comparison `x6 = 1` reads neither `x8` nor anything defined from
    // it and is false, so the definition is never reached.
    try snap(@src(),
        \\r0:
        \\k0 | k1
        \\---+----
        \\2  | 0.2
        \\5  | 0
        \\(2 rows)
        \\
        \\r2:
        \\k0 | k1 | k2
        \\---+----+----
        \\5  | ba | 0.5
        \\(1 row)
        \\
        \\reached:
        \\x6
        \\--
        \\(0 rows)
        \\
        \\guarded:
        \\x6
        \\--
        \\(0 rows)
        \\
    , run(
        \\define r0 { (5, 0.0); (2, 0.2) }
        \\define r2 { (5, "ba", 0.5) }
        \\define reached(x6: i64) { exists x8 { (x6, _, _) in r2 and x8 = 0.5 as i64 and ((x6, "ab", 3.0) in r2 or (x8, 0.0) in r0) } }
        \\define guarded(x6: i64) { exists x8 { (x6, _, _) in r2 and x6 = 1 and x8 = 0.5 as i64 and ((x6, "ab", 3.0) in r2 or (x8, 0.0) in r0) } }
    , .{}));
}

test "differential: an aggregate of data without groups in a requirement's body makes its instances false" {
    // `b` is a group the average binds itself; its anchor `r2(b, a)` matches
    // nothing. The instances come from `r1(k)`, and both are false.
    try snap(@src(),
        \\r1:
        \\k0
        \\--
        \\0
        \\3
        \\(2 rows)
        \\
        \\r2:
        \\k0 | k1
        \\---+---
        \\7  | 9
        \\(1 row)
        \\
        \\c0$domain:
        \\k
        \\-
        \\0
        \\3
        \\(2 rows)
        \\
        \\model
        \\choose q0()#0 continuous [0, inf]
        \\requirement c0(0): 3 <= 1*q0()#0 <= inf
        \\requirement c0(3): 3 <= 1*q0()#0 <= inf
        \\
    , run(
        \\use std::{avg};
        \\define r1 { 0; 3 }
        \\define r2 { (7, 9) }
        \\choose q0 -> (v: continuous) { v >= 0.0 }
        \\require c0 { forall k where k in r1 { exists a, b, t, v { (b, a) in r2 and t = avg { b for x where x = 1 } orelse 0.0 and v in q0 and v >= 3.0 } } }
    , .{}));
}

test "differential: a correlated aggregate of decisions after a data assertion" {
    // `k = j` in the body is an assertion, true for 7 and false for 9. The
    // sum groups by `k` from the asserting stream; it is computed over the
    // unguarded rows and joined back, so c(9) is a false instance.
    try snap(@src(),
        \\r2:
        \\i | j
        \\--+--
        \\7 | 7
        \\9 | 3
        \\(2 rows)
        \\
        \\c$domain:
        \\k
        \\-
        \\7
        \\9
        \\(2 rows)
        \\
        \\model
        \\choose q(7)#0 continuous [0, inf]
        \\choose q(9)#0 continuous [0, inf]
        \\requirement c(7): -inf <= 1*q(7)#0 <= 8
        \\requirement c(9): false
        \\
    , run(
        \\use std::{sum};
        \\define r2(i: i64) -> (j: i64) { (7, 7); (9, 3) }
        \\choose q(i: i64) -> (v: continuous) { (i, _) in r2 and v >= 0.0 }
        \\require c { forall k where (k, _) in r2 { (exists j { (k, j) in r2 and k = j }) and (exists t { t = sum { v for v where (k, v) in q } and t <= 8.0 }) } }
    , .{}));
}

test "differential: a data test on a non-key in a choose body is an assertion" {
    // `c > 0.0` tests a non-key value: `x(2)` still exists, with bounds no
    // value satisfies, so the model is infeasible (filter in a `define` first to
    // restrict the decisions).
    try snap(@src(),
        \\cap:
        \\k0 | k1
        \\---+---
        \\1  | 5
        \\2  | 0
        \\(2 rows)
        \\
        \\rx$domain:
        \\k
        \\-
        \\1
        \\(1 row)
        \\
        \\ry$domain:
        \\k
        \\-
        \\1
        \\2
        \\(2 rows)
        \\
        \\model
        \\choose x(1)#0 continuous [-inf, 5]
        \\choose y(1)#0 continuous [-inf, 2]
        \\choose y(2)#0 continuous [inf, -inf]
        \\requirement rx(1): 1 <= 1*x(1)#0 <= inf
        \\requirement ry(1): 1 <= 1*y(1)#0 <= inf
        \\requirement ry(2): 1 <= 1*y(2)#0 <= inf
        \\
    , run(
        \\define cap { (1, 5.0); (2, 0.0) }
        \\choose x(k: i64) -> (v: continuous) { exists c { (k, c) in cap and c > 0.0 and v <= c } }
        \\choose y(k: i64) -> (v: continuous) { exists c { (k, c) in cap and v <= 10.0 / c } }
        \\require rx { forall k where (k, _) in x { exists v { (k, v) in x and v >= 1.0 } } }
        \\require ry { forall k where (k, _) in y { exists v { (k, v) in y and v >= 1.0 } } }
    , .{}));
}

test "differential: a call that binds no key in a selecting part selects requirement instances, as in a definition" {
    // `r1(1)` and `e(x)` share no variable with the keys: as in a definition, they
    // select, so a requirement whose such call fails has no instances, with
    // or without keys. A call joined to a key through another call (`r3(j)`)
    // selects too.
    try snap(@src(),
        \\r1:
        \\k0
        \\--
        \\2
        \\(1 row)
        \\
        \\e:
        \\x
        \\-
        \\(0 rows)
        \\
        \\node:
        \\k0
        \\--
        \\1
        \\2
        \\(2 rows)
        \\
        \\r2:
        \\k0 | k1
        \\---+---
        \\1  | 5
        \\(1 row)
        \\
        \\r3:
        \\k0
        \\--
        \\5
        \\(1 row)
        \\
        \\d0$domain:
        \\(0 rows)
        \\
        \\d1$domain:
        \\(0 rows)
        \\
        \\c$domain:
        \\k
        \\-
        \\(0 rows)
        \\
        \\chained$domain:
        \\k
        \\-
        \\1
        \\(1 row)
        \\
        \\model
        \\choose q()#0 continuous [0, inf]
        \\requirement chained(1): 1 <= 1*q()#0 <= inf
        \\
    , run(
        \\define r1 { 2 }
        \\define e(x: i64) { x in r1 and x = 0 }
        \\define node { 1; 2 }
        \\define r2 { (1, 5) }
        \\define r3 { 5 }
        \\choose q -> (v: continuous) { v >= 0.0 }
        \\require d0 { 1 in r1 implies exists v { v in q and v >= 1.0 } }
        \\require d1 { exists x { x in e } implies exists v { v in q and v >= 1.0 } }
        \\require c { forall k where k in node and 1 in r1 { exists v { v in q and v >= 1.0 } } }
        \\require chained { forall k where k in node and (exists j { (k, j) in r2 and j in r3 }) { exists v { v in q and v >= 1.0 } } }
    , .{}));
}

test "differential: definitions in a selecting part select transitively, under exists and through aggregates of data" {
    // `n = 3` is defined inside `exists`, the aggregate of data reads it, and
    // its result `m` is compared: all of it selects, as in a definition, so `low` and
    // `chained` have no instance.
    try snap(@src(),
        \\r1:
        \\k0
        \\--
        \\2
        \\3
        \\(2 rows)
        \\
        \\low$domain:
        \\(0 rows)
        \\
        \\high$domain:
        \\(1 row)
        \\
        \\chained$domain:
        \\(0 rows)
        \\
        \\model
        \\choose q()#0 continuous [0, inf]
        \\requirement high(): 1 <= 1*q()#0 <= inf
        \\
    , run(
        \\use std::{sum};
        \\define r1 { 2; 3 }
        \\choose q -> (v: continuous) { v >= 0.0 }
        \\require low { (exists n, m { n = 3 and m = sum { x for x where x in r1 and x >= n } and m >= 4 }) implies exists v { v in q and v >= 1.0 } }
        \\require high { (exists n, m { n = 2 and m = sum { x for x where x in r1 and x >= n } and m >= 5 }) implies exists v { v in q and v >= 1.0 } }
        \\require chained { (exists j, i { j = 1 and i = j + 1 and i = 3 }) implies exists v { v in q and v >= 2.0 } }
    , .{}));
}

test "differential: a data comparison inside a requirement's aggregate filters contributions" {
    try snap(@src(),
        \\r1:
        \\k0
        \\--
        \\5
        \\8
        \\(2 rows)
        \\
        \\model
        \\choose q(5)#0 continuous [-inf, 0.5]
        \\choose q(8)#0 continuous [-inf, 0.5]
        \\requirement cap(): -inf <= 1*q(8)#0 <= 0.5
        \\
    , run(
        \\use std::{sum};
        \\define r1 { 5; 8 }
        \\choose q(k: i64) -> (v: continuous) { k in r1 and v <= 0.5 }
        \\require cap { exists t { t = sum { v for y, v where y in r1 and y > 6 and (y, v) in q } and t <= 0.5 } }
    , .{}));
}

test "differential: keys from decision calls stay instances when the constraint has no value" {
    try snap(@src(),
        \\r0:
        \\k0
        \\--
        \\5
        \\7
        \\(2 rows)
        \\
        \\w:
        \\k0 | k1
        \\---+---
        \\5  | 0
        \\7  | 2
        \\(2 rows)
        \\
        \\ratio$domain:
        \\k
        \\-
        \\5
        \\7
        \\(2 rows)
        \\
        \\nothing$domain:
        \\k
        \\-
        \\5
        \\7
        \\(2 rows)
        \\
        \\model
        \\choose q(5)#0 continuous [0, inf]
        \\choose q(7)#0 continuous [0, inf]
        \\requirement nothing(5): false
        \\requirement nothing(7): false
        \\requirement ratio(5): false
        \\requirement ratio(7): -inf <= 0.5*q(7)#0 <= 1
        \\
    , run(
        \\define r0 { 5; 7 }
        \\define w { (5, 0.0); (7, 2.0) }
        \\choose q(k: i64) -> (v: continuous) { k in r0 and v >= 0.0 }
        \\require ratio { forall k where (k, _) in q { exists v, c { (k, v) in q and (k, c) in w and v / c <= 1.0 } } }
        \\require nothing { forall k where (k, _) in q { exists v { (k, v) in q and v >= 0.5 / 0.0 } } }
    , .{}));
}

test "differential: a key equal to a constant narrows instances wherever the selecting part writes it" {
    try snap(@src(),
        \\r0:
        \\k0
        \\--
        \\1
        \\2
        \\(2 rows)
        \\
        \\before$domain:
        \\k
        \\-
        \\2
        \\(1 row)
        \\
        \\after$domain:
        \\k
        \\-
        \\2
        \\(1 row)
        \\
        \\none$domain:
        \\k
        \\-
        \\(0 rows)
        \\
        \\model
        \\choose q(1)#0 continuous [0, inf]
        \\choose q(2)#0 continuous [0, inf]
        \\requirement after(2): -inf <= 1*q(2)#0 <= 1
        \\requirement before(2): -inf <= 1*q(2)#0 <= 1
        \\
    , run(
        \\define r0 { 1; 2 }
        \\choose q(k: i64) -> (v: continuous) { k in r0 and v >= 0.0 }
        \\require before { forall k where k = 2 and k in r0 { exists v { (k, v) in q and v <= 1.0 } } }
        \\require after { forall k where k in r0 and k = 2 { exists v { (k, v) in q and v <= 1.0 } } }
        \\require none { forall k where k = 9 and k in r0 { exists v { (k, v) in q and v <= 1.0 } } }
    , .{}));
}

test "differential: a false assertion in an expectation guards a partial operation" {
    // `1 >= 9` makes every instance false; `asin` of 8 has no value, but a
    // false conjunct guards it, so nothing is reported as undefined.
    try snap(@src(),
        \\r2:
        \\k0
        \\--
        \\-1
        \\8
        \\(2 rows)
        \\
        \\d0$domain:
        \\k
        \\--
        \\-1
        \\8
        \\(2 rows)
        \\
        \\model
        \\expectation d0 fails: 2 (-1) (8)
        \\
    , run(
        \\define r2 { -1; 8 }
        \\expect d0 { forall k where k in r2 { exists r { r = std::math::asin(k) and 1 >= 9 } } }
    , .{}));
}

test "differential: data comparisons under negation in an expectation select witnesses" {
    try snap(@src(),
        \\r1:
        \\k0
        \\--
        \\5
        \\7
        \\(2 rows)
        \\
        \\r2:
        \\k0
        \\--
        \\1
        \\5
        \\(2 rows)
        \\
        \\covered$domain:
        \\x
        \\-
        \\1
        \\5
        \\(2 rows)
        \\
        \\model
        \\expectation covered fails: 1 (1)
        \\
    , run(
        \\define r1 { 7; 5 }
        \\define r2 { 1; 5 }
        \\expect absent { not (exists x { x in r1 and 1 = x }) }
        \\expect covered { forall x in r2 { exists y { y in r1 and y = x } } }
    , .{}));
}

test "differential: a negated data call in a selecting part selects requirement instances, as in a definition" {
    try snap(@src(),
        \\r1:
        \\k0
        \\--
        \\1
        \\2
        \\(2 rows)
        \\
        \\r2:
        \\k0
        \\--
        \\2
        \\(1 row)
        \\
        \\c$domain:
        \\k
        \\-
        \\1
        \\(1 row)
        \\
        \\d$domain:
        \\k | x
        \\--+--
        \\1 | 2
        \\2 | 2
        \\(2 rows)
        \\
        \\e$domain:
        \\k
        \\-
        \\1
        \\2
        \\(2 rows)
        \\
        \\e$2$domain:
        \\k
        \\-
        \\1
        \\2
        \\(2 rows)
        \\
        \\model
        \\choose q(1)#0 continuous [-inf, 5]
        \\choose q(2)#0 continuous [-inf, 5]
        \\expectation d fails: 1 (2,2)
        \\expectation e fails: 1 (2)
        \\expectation e fails: 2 (1) (2)
        \\requirement c(1): 1 <= 1*q(1)#0 <= inf
        \\
    , run(
        \\define r1 { 1; 2 }
        \\define r2 { 2 }
        \\choose q(k: i64) -> (v: continuous) { k in r1 and v <= 5.0 }
        \\require c { forall k where k in r1 and not k in r2 { exists v { (k, v) in q and v >= 1.0 } } }
        \\expect d { forall k where k in r1 { forall x in r2 { x != k } } }
        \\expect e { forall k where k in r1 { 1 > 2 and not k in r2 } }
    , .{}));
}

test "differential: an inlined helper keeps the rows its consumer's requirement sees" {
    // `hop` is called once and inlined into `far`, whose filter then applies
    // inside the join; `ratio` divides, so it stays a relation of its own and
    // every row of `edge` still reaches its division.
    try snap(@src(),
        \\edge:
        \\k0 | k1
        \\---+---
        \\1  | 2
        \\2  | 0
        \\2  | 3
        \\3  | 1
        \\(4 rows)
        \\
        \\hop:
        \\x | z
        \\--+--
        \\1 | 0
        \\1 | 3
        \\2 | 1
        \\3 | 2
        \\(4 rows)
        \\
        \\far:
        \\x | z
        \\--+--
        \\1 | 0
        \\1 | 3
        \\2 | 1
        \\(3 rows)
        \\
        \\ratio:
        \\x | r
        \\--+--
        \\1 | 0
        \\2 | 0
        \\3 | 3
        \\(3 rows)
        \\
        \\small:
        \\x | r
        \\--+--
        \\1 | 0
        \\(1 row)
        \\
        \\seen$domain:
        \\x | z
        \\--+--
        \\1 | 0
        \\1 | 3
        \\2 | 1
        \\(3 rows)
        \\
        \\kept$domain:
        \\x | r
        \\--+--
        \\1 | 0
        \\(1 row)
        \\
        \\model
        \\
    , run(
        \\define edge { (1, 2); (2, 0); (2, 3); (3, 1) }
        \\define hop(x: i64, z: i64) { exists y { (x, y) in edge and (y, z) in edge } }
        \\define far(x: i64, z: i64) { (x, z) in hop and x < 3 }
        \\define ratio(x: i64, r: i64) { exists y { (x, y) in edge and r = x / y } }
        \\define small(x: i64, r: i64) { (x, r) in ratio and x = 1 }
        \\expect seen { forall x, z where (x, z) in far { 1 = 1 } }
        \\expect kept { forall x, r where (x, r) in small { 1 = 1 } }
    , .{}));
}

test "differential: two head variables equated by a comparison join on it" {
    try snap(@src(),
        \\left:
        \\k0 | k1
        \\---+---
        \\1  | 10
        \\2  | 20
        \\3  | 30
        \\(3 rows)
        \\
        \\right:
        \\k0 | k1
        \\---+---
        \\10 | a
        \\30 | b
        \\40 | c
        \\(3 rows)
        \\
        \\pair:
        \\i | s | a  | b
        \\--+---+----+---
        \\1 | a | 10 | 10
        \\3 | b | 30 | 30
        \\(2 rows)
        \\
        \\seen$domain:
        \\i | s | a  | b
        \\--+---+----+---
        \\1 | a | 10 | 10
        \\3 | b | 30 | 30
        \\(2 rows)
        \\
        \\model
        \\
    , run(
        \\define left { (1, 10); (2, 20); (3, 30) }
        \\define right { (10, "a"); (30, "b"); (40, "c") }
        \\define pair(i: i64, s: string, a: i64, b: i64) { (i, a) in left and (b, s) in right and a = b }
        \\expect seen { forall i, s, a, b where (i, s, a, b) in pair { 1 = 1 } }
    , .{}));
}

test "differential: a multi-way join with filters across and within its leaves" {
    try snap(@src(),
        \\e:
        \\k0 | k1
        \\---+---
        \\1  | 2
        \\2  | 2
        \\2  | 3
        \\3  | 4
        \\4  | 1
        \\(5 rows)
        \\
        \\path:
        \\x | w
        \\--+--
        \\1 | 2
        \\1 | 3
        \\1 | 4
        \\2 | 1
        \\2 | 3
        \\2 | 4
        \\3 | 2
        \\(7 rows)
        \\
        \\seen$domain:
        \\x | w
        \\--+--
        \\1 | 2
        \\1 | 3
        \\1 | 4
        \\2 | 1
        \\2 | 3
        \\2 | 4
        \\3 | 2
        \\(7 rows)
        \\
        \\model
        \\
    , run(
        \\define e { (1, 2); (2, 3); (3, 4); (4, 1); (2, 2) }
        \\define path(x: i64, w: i64) { exists y, z { (x, y) in e and (y, z) in e and (z, w) in e and x != w and y > 1 and z = z } }
        \\expect seen { forall x, w where (x, w) in path { 1 = 1 } }
    , .{}));
}

test "differential: missing rows use explicit alternatives and keyed read defaults" {
    try snap(@src(),
        \\loc:
        \\k0
        \\--
        \\a
        \\b
        \\c
        \\(3 rows)
        \\
        \\raw:
        \\k0 | k1
        \\---+---
        \\a  | 10
        \\c  | 3
        \\(2 rows)
        \\
        \\fixed:
        \\l | c
        \\--+---
        \\a | 10
        \\b | 0
        \\c | 3
        \\(3 rows)
        \\
        \\special:
        \\k0
        \\--
        \\a
        \\b
        \\(2 rows)
        \\
        \\unfixed:
        \\l
        \\-
        \\b
        \\(1 row)
        \\
        \\need$domain:
        \\l
        \\-
        \\a
        \\b
        \\c
        \\(3 rows)
        \\
        \\model
        \\choose open("a")#0 continuous [0, 1]
        \\choose open("b")#0 continuous [0, 1]
        \\choose open("c")#0 continuous [0, 1]
        \\minimize total(): 1 + 12*open("a")#0 + 2*open("b")#0 + 3*open("c")#0
        \\requirement need("a"): 2 <= 12*open("a")#0 <= inf
        \\requirement need("b"): 2 <= 2*open("b")#0 <= inf
        \\requirement need("c"): 1 <= 3*open("c")#0 <= inf
        \\
    , run(
        \\use std::{sum};
        \\define loc { "a"; "b"; "c" }
        \\define raw { ("a", 10.0); ("c", 3.0) }
        \\define fixed(l: string, c: f64) { l in loc and ((l, c) in raw or (not (l, _) in raw and c = 0.0)) }
        \\define special { "a"; "b" }
        \\choose open(l: string) -> (y: continuous) { l in loc and y >= 0.0 and y <= 1.0 }
        \\define extra(l: string, t: f64) { l in special and exists y { (l, y) in open and t = 2.0 * y } }
        \\define cost(l: string, t: f64) { exists c, e, y { (l, c) in fixed and (l, y) in open and ((l, e) in extra or (not (l, _) in extra and e = 1.0)) and t = c * y + e } }
        \\define unfixed(l: string) { exists c { l in loc and ((l, c) in raw or (not (l, _) in raw and c = 0.0)) and c = 0.0 } }
        \\require need { forall l where (l, _) in cost { exists t { (l, t) in cost and t >= 2.0 } } }
        \\minimize total { sum { c for l, c where (l, c) in cost } }
    , .{}));
}

test "differential: a requirement's stated domain gives its instances; body data makes false instances" {
    // `cap` selects open sites; `limited` ranges over the keys of `x` and
    // reads a limit only `a` has, so its instance for `b` is false; `total`
    // has no chain and one instance.
    try snap(@src(),
        \\site:
        \\s | open  | cap
        \\--+-------+----
        \\a | true  | 4
        \\b | true  | 0
        \\c | false | 9
        \\(3 rows)
        \\
        \\limit:
        \\s | l
        \\--+--
        \\a | 2
        \\(1 row)
        \\
        \\cap$domain:
        \\s | c
        \\--+--
        \\a | 4
        \\(1 row)
        \\
        \\limited$domain:
        \\s
        \\-
        \\a
        \\b
        \\(2 rows)
        \\
        \\model
        \\choose x("a")#0 continuous [0, inf]
        \\choose x("b")#0 continuous [0, inf]
        \\minimize cost(): 0 + 1*x("a")#0 + 1*x("b")#0
        \\requirement cap("a",4): -inf <= 1*x("a")#0 <= 4
        \\requirement limited("a"): -inf <= 1*x("a")#0 <= 2
        \\requirement limited("b"): false
        \\requirement total(): -inf <= 1*x("a")#0 + 1*x("b")#0 <= 10
        \\
    , run(
        \\use std::{sum};
        \\define site(s: string) -> (open: bool, cap: f64) { ("a", true, 4.0); ("b", true, 0.0); ("c", false, 9.0) }
        \\define limit(s: string) -> (l: f64) { ("a", 2.0) }
        \\choose x(s: string) -> (v: continuous) { (s, true, _) in site and v >= 0.0 }
        \\require cap { forall s, c where (s, true, c) in site and c > 0.0 { exists v { (s, v) in x and v <= c } } }
        \\require limited { forall s where (s, _) in x { exists l, v { (s, l) in limit and (s, v) in x and v <= l } } }
        \\require total { exists t { t = sum { v for s, v where (s, v) in x } and t <= 10.0 } }
        \\minimize cost { sum { v for s, v where (s, v) in x } }
    , .{}));
}

test "differential: a selecting part with a negation and an aggregate of data" {
    // `heavy` ranges over the items that are not banned and whose total
    // weight, an aggregate of data, reaches 3.
    try snap(@src(),
        \\item:
        \\k0 | k1
        \\---+---
        \\a  | 1
        \\a  | 2
        \\b  | 5
        \\c  | 4
        \\d  | 1
        \\(5 rows)
        \\
        \\banned:
        \\k0
        \\--
        \\c
        \\(1 row)
        \\
        \\name:
        \\k0
        \\--
        \\a
        \\b
        \\c
        \\d
        \\(4 rows)
        \\
        \\heavy$domain:
        \\s
        \\-
        \\a
        \\b
        \\(2 rows)
        \\
        \\model
        \\choose x("a")#0 continuous [0, inf]
        \\choose x("b")#0 continuous [0, inf]
        \\choose x("c")#0 continuous [0, inf]
        \\choose x("d")#0 continuous [0, inf]
        \\requirement heavy("a"): 1 <= 1*x("a")#0 <= inf
        \\requirement heavy("b"): 1 <= 1*x("b")#0 <= inf
        \\
    , run(
        \\use std::{sum};
        \\define item { ("a", 1.0); ("a", 2.0); ("b", 5.0); ("c", 4.0); ("d", 1.0) }
        \\define banned { "c" }
        \\define name { "a"; "b"; "c"; "d" }
        \\choose x(s: string) -> (v: continuous) { (s, _) in item and v >= 0.0 }
        \\require heavy { forall s where exists t { s in name and not s in banned and t = sum { w for w where (s, w) in item } and t >= 3.0 } { exists v { (s, v) in x and v >= 1.0 } } }
    , .{}));
}

test "differential: a nested chain's keys are the head's, then the forall's" {
    // `cap` has an instance per shift of a machine with capacity; `m2` has
    // none.
    try snap(@src(),
        \\machine:
        \\k0 | k1
        \\---+---
        \\m1 | 8
        \\m2 | 0
        \\(2 rows)
        \\
        \\shift:
        \\k0 | k1
        \\---+---
        \\m1 | 1
        \\m1 | 2
        \\m2 | 1
        \\(3 rows)
        \\
        \\cap$domain:
        \\m  | h
        \\---+--
        \\m1 | 1
        \\m1 | 2
        \\(2 rows)
        \\
        \\model
        \\choose usage("m1",1)#0 continuous [0, inf]
        \\choose usage("m1",2)#0 continuous [0, inf]
        \\choose usage("m2",1)#0 continuous [0, inf]
        \\requirement cap("m1",1): -inf <= 1*usage("m1",1)#0 <= 4
        \\requirement cap("m1",2): -inf <= 1*usage("m1",2)#0 <= 4
        \\
    , run(
        \\define machine { ("m1", 8.0); ("m2", 0.0) }
        \\define shift { ("m1", 1); ("m1", 2); ("m2", 1) }
        \\choose usage(m: string, h: i64) -> (u: continuous) { (m, h) in shift and u >= 0.0 }
        \\require cap { forall m where exists c { (m, c) in machine and c > 0.0 } { forall h where (m, h) in shift { exists c, u { (m, c) in machine and (m, h, u) in usage and u <= c / 2.0 } } } }
    , .{}));
}

test "differential: a selecting part ranges over a derived relation, its symbolic column written `_`" {
    // `load` has a row per machine, also for `m3` without shifts (an empty
    // sum), so `busy("m3")` is a false instance.
    try snap(@src(),
        \\machine:
        \\k0
        \\--
        \\m1
        \\m2
        \\m3
        \\(3 rows)
        \\
        \\shift:
        \\k0 | k1
        \\---+---
        \\m1 | 1
        \\m1 | 2
        \\m2 | 1
        \\(3 rows)
        \\
        \\busy$domain:
        \\m
        \\--
        \\m1
        \\m2
        \\m3
        \\(3 rows)
        \\
        \\model
        \\choose usage("m1",1)#0 continuous [0, inf]
        \\choose usage("m1",2)#0 continuous [0, inf]
        \\choose usage("m2",1)#0 continuous [0, inf]
        \\requirement busy("m1"): 1 <= 1*usage("m1",1)#0 + 1*usage("m1",2)#0 <= inf
        \\requirement busy("m2"): 1 <= 1*usage("m2",1)#0 <= inf
        \\requirement busy("m3"): false
        \\
    , run(
        \\use std::{sum};
        \\define machine { "m1"; "m2"; "m3" }
        \\define shift { ("m1", 1); ("m1", 2); ("m2", 1) }
        \\choose usage(m: string, h: i64) -> (u: continuous) { (m, h) in shift and u >= 0.0 }
        \\define load(m: string, t: f64) { m in machine and t = sum { u for h, u where (m, h, u) in usage } }
        \\require busy { forall m where (m, _) in load { exists t { (m, t) in load and t >= 1.0 } } }
    , .{}));
}
