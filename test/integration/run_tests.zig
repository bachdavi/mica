//! End-to-end tests of runs as `mica run` and `mica query` perform
//! them: models analyzed against DuckDB input tables, the tables they read
//! staged in `mica.db`, grounding, HiGHS, publication and historical queries.
//!
//! Grounding semantics are checked independently by `differential.zig`
//! against the Lean oracle; these tests pin concrete solved outcomes,
//! saved-run relations, and diagnosis text.
const std = @import("std");
const mica = @import("mica");
const c = mica.c;
const DuckDbLibrary = mica.DuckDbLibrary;
const types = mica.types;
const Ast = mica.Ast;
const Air = mica.Air;
const Plan = mica.Plan;
const SolverModel = mica.SolverModel;
const Solver = mica.Solver;
const Highs = mica.Highs;
const Conflict = mica.Conflict;
const DuckDbCatalog = mica.DuckDbCatalog;
const Inputs = mica.Inputs;
const external_sources = mica.external;
const DatabaseFile = mica.DatabaseFile;
const run_results = mica.run_results;
const NativeDatabase = mica.Database;
const Evaluator = mica.evaluator;
const Grounding = mica.Grounding;
const native_model = mica.model_builder;
const RoundResults = mica.RoundResults;
const run_query = mica.query;
const diagnosis = mica.diagnosis;
const source_map = mica.source_map;
const snaptest = mica.snaptest;
const differential = @import("differential.zig");
const verify = mica.verify;

/// An in-memory DuckDB database holding a test's input tables, and every
/// model compiled against it. Solver models borrow names from their plan, so
/// compiled models live until `deinit`.
const Harness = struct {
    db: DuckDbLibrary.Database,
    connection: DuckDbLibrary.Connection,
    compiled: std.ArrayList(*Compiled) = .empty,

    fn init() !Harness {
        const duck = try DuckDbLibrary.load();
        var db: DuckDbLibrary.Database = null;
        try std.testing.expect(duck.open(null, &db) == .success);
        errdefer duck.close(&db);
        var connection: DuckDbLibrary.Connection = null;
        try std.testing.expect(duck.connect(db, &connection) == .success);
        return .{ .db = db, .connection = connection };
    }

    fn deinit(self: *Harness) void {
        const duck = DuckDbLibrary.loaded();
        const a = std.testing.allocator;
        for (self.compiled.items) |compiled| {
            compiled.deinit(a);
            a.destroy(compiled);
        }
        self.compiled.deinit(a);
        duck.disconnect(&self.connection);
        duck.close(&self.db);
    }

    fn exec(self: *Harness, sql: []const u8) !void {
        const duck = DuckDbLibrary.loaded();
        const z = try std.testing.allocator.dupeSentinel(u8, sql, 0);
        defer std.testing.allocator.free(z);
        var result: DuckDbLibrary.Result = undefined;
        defer duck.destroy_result(&result);
        if (duck.query(self.connection, z, &result) != .success) {
            std.debug.print("DuckDB: {?s}\n", .{duck.result_error(&result)});
            return error.QueryFailed;
        }
    }

    /// Grounds `source` over this database's tables, as `mica run` does,
    /// with the input snapshot in a temporary directory. The model is owned
    /// by the caller.
    fn ground(self: *Harness, a: std.mem.Allocator, source: [:0]const u8) !SolverModel {
        var temporary = std.testing.tmpDir(.{});
        defer temporary.cleanup();
        const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
        defer a.free(directory);
        const compiled = try self.compile(a, source);
        return compiled.ground(a, directory);
    }

    /// Owned by the harness; `a` must be `std.testing.allocator`.
    fn compile(self: *Harness, a: std.mem.Allocator, source: [:0]const u8) !*Compiled {
        try self.compiled.ensureUnusedCapacity(a, 1);
        const compiled = try a.create(Compiled);
        errdefer a.destroy(compiled);
        compiled.connection = self.connection;
        compiled.tree = try Ast.parse(a, source);
        errdefer compiled.tree.deinit(a);
        var adapter = DuckDbCatalog.init(self.connection);
        compiled.air = try Air.analyzeWithCatalog(a, &compiled.tree, adapter.catalog());
        errdefer compiled.air.deinit();
        for (compiled.air.diagnostics) |d| std.debug.print("AIR: {s}\n", .{d.message});
        try std.testing.expectEqual(@as(usize, 0), compiled.air.diagnostics.len);
        compiled.plan = try Plan.init(a, &compiled.air);
        self.compiled.appendAssumeCapacity(compiled);
        return compiled;
    }

    /// Solves `source` (its first objective, if any), saves the run under
    /// `directory` as `mica run` does, infeasibility diagnosis included,
    /// and returns the results path (owned by the caller).
    fn solveAndSave(self: *Harness, a: std.mem.Allocator, directory: []const u8, source: [:0]const u8) ![]const u8 {
        return self.solveAndSaveAs(a, directory, source, "model.mica");
    }

    fn solveAndSaveAs(self: *Harness, a: std.mem.Allocator, directory: []const u8, source: [:0]const u8, model_path: []const u8) ![]const u8 {
        const compiled = try self.compile(a, source);
        var grounding = try Grounding.init(a);
        defer grounding.deinit();
        var snapshot: DatabaseFile = undefined;
        var state = try compiled.evaluate(a, directory, &snapshot, &grounding, null);
        defer snapshot.deinit();
        defer state.deinit(a);
        var model = try native_model.build(a, &compiled.plan, &state, &grounding, .{});
        defer model.deinit();
        var solver = try Highs.init(a, model.variables.len);
        defer solver.deinit();
        const selected: ?SolverModel.RootIndex = for (model.roots, 0..) |root, i| {
            if (root.kind != .requirement) break @fromBackingInt(@as(u32, @intCast(i)));
        } else null;
        try solver.load(&model, selected);
        const values = try a.alloc(f64, model.variables.len);
        defer a.free(values);
        const result = try solver.run(values);
        var analysis: ?Conflict = if (result.status == c.kHighsModelStatusInfeasible) try Conflict.analyze(a, &model, Highs.diagnostics) else null;
        defer if (analysis) |*diagnosed| diagnosed.deinit(a);
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const path = try std.fs.path.join(a, &.{ directory, "mica.db" });
        errdefer a.free(path);
        try run_results.stage(a, &snapshot, .{
            .model = &model,
            .selected = selected,
            .result = result,
            .values = values,
            .diagnosis = if (analysis) |*diagnosed| run_results.diagnosis(diagnosed) else null,
            .sources = try source_map.entries(arena.allocator(), .{ .path = model_path, .tree = &compiled.tree, .air = &compiled.air }),
        });
        try snapshot.commit(source, "");
        return path;
    }

    /// Replaces every saved decision value of the run at `path`, e.g. to test
    /// the checks of a tampered assignment.
    fn edit(_: *Harness, a: std.mem.Allocator, path: []const u8, value: f64) !void {
        var loaded = try run_results.load(a, std.testing.io, path);
        defer loaded.deinit();
        const values = try a.alloc(f64, loaded.results.values.len);
        defer a.free(values);
        @memset(values, value);
        var snapshot = try DatabaseFile.begin(a, std.testing.io, path);
        defer snapshot.deinit();
        for (snapshot.base) |*entry| if (entry.name[0] == '@') try snapshot.reuse(entry);
        try run_results.stage(a, &snapshot, .{
            .model = &loaded.results.model,
            .selected = loaded.results.selected,
            .result = .{ .status = loaded.results.status, .has_primal = loaded.results.has_primal, .objective = loaded.results.objective, .backend = .{ .name = loaded.results.solver, .version = loaded.results.solver_version } },
            .values = values,
            .sources = loaded.results.sources,
        });
        try snapshot.commit("", "");
    }

    /// Evaluates a query over a saved run (inputs and results in one catalog).
    fn query(_: *Harness, a: std.mem.Allocator, saved: run_query.Saved, request: run_query.Request, out: *std.Io.Writer, err: *std.Io.Writer) !bool {
        return run_query.run(a, std.testing.io, saved, request, out, err);
    }

    /// The diagnosis text of a saved run without an assignment (caller frees).
    fn diagnose(_: *Harness, a: std.mem.Allocator, path: []const u8) ![]u8 {
        var loaded = try run_results.load(a, std.testing.io, path);
        defer loaded.deinit();
        var arena: std.heap.ArenaAllocator = .init(a);
        defer arena.deinit();
        // What `run` saves, recomputed: the models here are small.
        const conflict = try Conflict.analyze(arena.allocator(), &loaded.results.model, Highs.diagnostics);
        var out: std.Io.Writer.Allocating = .init(a);
        errdefer out.deinit();
        try diagnosis.write(arena.allocator(), loaded.results.sources, &out.writer, &loaded.results.model, .{
            .certificate = if (conflict.method == .lp_certificate) conflict.certificate else null,
            .integrality = conflict.method == .integrality,
            .note = conflict.note,
        });
        return out.toOwnedSlice();
    }

    /// Prints relations of a saved run as `mica query <names>` does
    /// (caller frees); fails on any diagnostic.
    fn show(self: *Harness, a: std.mem.Allocator, path: []const u8, source: [:0]const u8, names: []const []const u8) ![]u8 {
        var out: std.Io.Writer.Allocating = .init(a);
        errdefer out.deinit();
        var err: std.Io.Writer.Allocating = .init(a);
        defer err.deinit();
        const ok = try self.query(a, .{ .results = path }, .{ .diagnostics = Highs.diagnostics, .model = source, .mode = .{ .show = names } }, &out.writer, &err.writer);
        try std.testing.expectEqualStrings("", err.written());
        try std.testing.expect(ok);
        return out.toOwnedSlice();
    }

    fn expectChecksPass(self: *Harness, a: std.mem.Allocator, path: []const u8, source: [:0]const u8) !void {
        const text = try self.show(a, path, source, &.{"solution::checks"});
        defer a.free(text);
        try std.testing.expectEqualStrings(
            \\solution::checks:
            \\name         | failures
            \\-------------+---------
            \\decisions    | 0
            \\objective    | 0
            \\requirements | 0
            \\(3 rows)
            \\
        , text);
    }
};

/// A model analyzed and planned against a harness's tables. Not movable: the
/// plan points into the AIR.
const Compiled = struct {
    connection: DuckDbLibrary.Connection,
    tree: Ast,
    air: Air,
    plan: Plan,

    fn deinit(self: *Compiled, a: std.mem.Allocator) void {
        self.plan.deinit();
        self.air.deinit();
        self.tree.deinit(a);
    }

    /// Snapshots the tables the plan reads into `directory/mica.db`, then
    /// grounds. The model is owned by the caller.
    fn ground(self: *const Compiled, a: std.mem.Allocator, directory: []const u8) !SolverModel {
        var grounding = try Grounding.init(a);
        defer grounding.deinit();
        var snapshot: DatabaseFile = undefined;
        var state = try self.evaluate(a, directory, &snapshot, &grounding, null);
        defer snapshot.deinit();
        defer state.deinit(a);
        return native_model.build(a, &self.plan, &state, &grounding, .{});
    }

    /// Snapshots the tables the plan reads into `directory/mica.db`, opens
    /// it as `snapshot`, and evaluates the plan into the returned database.
    /// The caller owns both; the database reads `snapshot`, so deinit it
    /// first. A plan that reads the run's results needs `results`, attached
    /// before the evaluation and without rows; the caller owns it too.
    fn evaluate(self: *const Compiled, a: std.mem.Allocator, directory: []const u8, snapshot: *DatabaseFile, grounding: *Grounding, results: ?*RoundResults) !NativeDatabase {
        const io = std.testing.io;
        const path = try std.fs.path.join(a, &.{ directory, "mica.db" });
        defer a.free(path);
        const sources = try external_sources.sources(a, &self.plan);
        defer external_sources.freeSources(a, sources);
        const inputs: Inputs = .{ .io = io, .connection = self.connection };
        var diagnostic: external_sources.Diagnostic = .{};
        snapshot.* = try DatabaseFile.begin(a, io, path);
        errdefer snapshot.deinit();
        try inputs.stage(a, sources, snapshot, &diagnostic);
        var state = try NativeDatabase.init(a, &self.plan);
        errdefer state.deinit(a);
        try state.attach(a, &self.plan, snapshot, null);
        if (results) |out| out.* = try RoundResults.init(a, &self.plan, &state);
        errdefer if (results) |out| out.deinit(a);
        try Evaluator.execute(a, &self.plan, &state, .{ .grounding = grounding });
        return state;
    }

    /// One line per entity-typed column (`Plan.Relation.entities.key_of`) with values
    /// that are not keys of its entity, as `mica run` reports them.
    fn missingKeys(self: *const Compiled, a: std.mem.Allocator, directory: []const u8) ![]u8 {
        var grounding = try Grounding.init(a);
        defer grounding.deinit();
        var snapshot: DatabaseFile = undefined;
        var state = try self.evaluate(a, directory, &snapshot, &grounding, null);
        defer snapshot.deinit();
        defer state.deinit(a);
        var out: std.Io.Writer.Allocating = .init(a);
        errdefer out.deinit();
        for (self.plan.relations, 0..) |relation, id| {
            for (relation.entities.key_of, 0..) |maybe_entity, column| {
                const entity = maybe_entity orelse continue;
                const missing = try Evaluator.missingKeys(a, &state.relations[id], &.{@intCast(column)}, &state.relations[entity], self.plan.relations[entity].checked_key.?) orelse continue;
                defer a.free(missing.sample);
                try out.writer.print("{s} column {d}: {d} no key of {s}, e.g. {s}\n", .{ relation.name, column + 1, missing.count, self.plan.relations[entity].name, missing.sample });
            }
            for (relation.entities.key_groups) |group| {
                const keys = self.plan.relations[group.entity].checked_key.?;
                const columns = try a.alloc(u32, keys.len);
                defer a.free(columns);
                for (columns, 0..) |*column, i| column.* = group.column + @as(u32, @intCast(i));
                const missing = try Evaluator.missingKeys(a, &state.relations[id], columns, &state.relations[group.entity], keys) orelse continue;
                defer a.free(missing.sample);
                try out.writer.print("{s} columns {d}..{d}: {d} no key of {s}, e.g. {s}\n", .{ relation.name, group.column + 1, group.column + keys.len, missing.count, self.plan.relations[group.entity].name, missing.sample });
            }
        }
        for (self.air.integrity_checks) |cast| {
            if (cast.kind != .cast) continue;
            const keys = self.plan.relations[cast.kind.cast].checked_key.?;
            const columns = try a.alloc(u32, keys.len);
            defer a.free(columns);
            for (columns, 0..) |*column, i| column.* = @intCast(i);
            const missing = try Evaluator.missingKeys(a, &state.relations[cast.report], columns, &state.relations[cast.kind.cast], keys) orelse continue;
            defer a.free(missing.sample);
            try out.writer.print("as {s} at {d}:{d}: {d} no key, e.g. {s}\n", .{ self.plan.relations[cast.kind.cast].name, cast.location.line, cast.location.column, missing.count, missing.sample });
        }
        return out.toOwnedSlice();
    }
};

/// Solves `model` for its first objective (feasibility without one).
fn solve(a: std.mem.Allocator, model: *const SolverModel, values: []f64) !Solver.Result {
    var solver = try Highs.init(a, model.variables.len);
    defer solver.deinit();
    const selected: ?SolverModel.RootIndex = for (model.roots, 0..) |root, i| {
        if (root.kind != .requirement) break @fromBackingInt(@as(u32, @intCast(i)));
    } else null;
    try solver.load(model, selected);
    return solver.run(values);
}

fn countRoots(model: *const SolverModel, name: []const u8) usize {
    var count: usize = 0;
    for (model.roots) |root| count += @intFromBool(std.mem.eql(u8, root.name, name));
    return count;
}

/// Objective coefficients of the variables of declaration `name`.
fn objectiveCoefficients(model: *const SolverModel, name: []const u8) struct { count: usize, sum: f64 } {
    const m = model.matrix;
    var count: usize = 0;
    var sum: f64 = 0;
    for (m.objective_columns, m.objective_values) |column, value| if (std.mem.eql(u8, model.variables[column].name, name)) {
        count += 1;
        sum += value;
    };
    return .{ .count = count, .sum = sum };
}

test "grounding frees everything when an allocation fails" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    // Per-key and keyless requirements, a sum, a planned domain and an objective.
    const compiled = try db.compile(a, "use std::{sum}; define node { 1; 2; 3 } choose x(k: i64) -> (v: continuous) { k in node and v >= 0.0 } " ++
        "require cap { forall k where k in node { exists v { (k, v) in x and v <= 2.0 } } } " ++
        "require total { exists t { t = sum { v for k, v where (k, v) in x } and t >= 1.0 } } " ++
        "minimize cost { sum { 2.0 * v for k, v where (k, v) in x } }");
    // Resizes fail, so arenas take a new buffer every time they grow: whether
    // the testing allocator could extend one in place depends on what earlier
    // iterations left, which would make allocation counts vary.
    var backing = std.testing.FailingAllocator.init(a, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), struct {
        fn run(gpa: std.mem.Allocator, program: *const Compiled) !void {
            // This inline model needs no external sources. Keep allocation
            // failure injection independent of durable run ID reservations.
            var grounding = try Grounding.init(gpa);
            defer grounding.deinit();
            var state = try NativeDatabase.init(gpa, &program.plan);
            defer state.deinit(gpa);
            try Evaluator.execute(gpa, &program.plan, &state, .{ .grounding = &grounding });
            var model = try native_model.build(gpa, &program.plan, &state, &grounding, .{});
            model.deinit();
        }
    }.run, .{compiled});
}

test "scalar reads, grouping, composite membership and literal conversions" {
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(std.testing.allocator,
        \\define x -> i64 { 1 }
        \\update x { 7 }
        \\define fallback -> i64 { std::min { x for x in 0..0 } orelse x }
        \\define pair -> (a: i64, b: i64) { (1, 2) }
        \\define copy -> (a: i64, b: i64) { (pair) }
        \\define price(i: i64) -> (cost: i64) { (1, 4) }
        \\define flag(i: i64) -> bool { (1, true) }
        \\entity Op(a: i64, b: i64);
        \\define Op { (1, 2) }
        \\define r(j: Op) -> i64 { (1, 2, 3) }
        \\let text = 3 as string;
        \\define strings { 3 as string }
        \\define low -> i64 { -9223372036854775808 as i64 }
        \\define ok -> bool {
        \\    let (a, b) = (copy);
        \\    fallback = 7 and (std::min { x for x in 0..0 }) orelse x = 7 and
        \\    (x) orelse 0 = 7 and (pair).a = a and b = 2 and
        \\    (price[1]).cost = 4 and (price[2]) orelse 5 = 5 and
        \\    not flag[2] and not (flag[2] = false) and not (flag[2] = true) and
        \\    (flag[2] orelse false) = false and
        \\    (a, b) in r and (_, 2) in r and not (_, 3) in r and
        \\    (_, _, 3) in r and r[a, b] = 3 and
        \\    text in strings and text = (3 as string) and low = -9223372036854775808
        \\}
        \\choose verified -> binary { ok }
    );
    defer model.deinit();
    try std.testing.expectEqual(@as(usize, 1), model.variables.len);
}

test "literal bindings preserve tuple types, escaping, and set semantics" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(
        a,
        "define fact(k: i64,s: string,b: bool,n: f64) { (k=1 and s=\"O'Brien\" and b=true and n=2.5) or " ++
            "(k=1 and s=\"O'Brien\" and b=true and n=2.5) or (k=2 and s=\"other\" and b=false and n=3.0) } " ++
            "define selected(k: i64) { exists s,b,n { (k,s,b,n) in fact and s=\"O'Brien\" and b=true and n=2.5 } } " ++
            "choose x(k: i64) -> (v: binary) { k in selected } " ++
            "choose y(k: i64) -> (v: binary) { exists s,b,n { (k,s,b,n) in fact } }",
    );
    defer model.deinit();
    try std.testing.expectEqual(@as(usize, 3), model.variables.len);
    var x: usize = 0;
    for (model.variables) |variable| x += @intFromBool(std.mem.eql(u8, variable.name, "x"));
    try std.testing.expectEqual(@as(usize, 1), x);
}

test "entity fields typed by another entity are checked against its keys" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    try db.exec("CREATE TABLE u(k BIGINT, p VARCHAR); INSERT INTO u VALUES(1,'x'),(2,'Y'),(3,'')");
    const compiled = try db.compile(a,
        \\use std::{sum};
        \\entity P(id: string);
        \\define P { "x" }
        \\entity S(id: i64) { p: P }
        \\define S(id, p) { @"duckdb://u"(id, p) }
        \\define uses(k: S) -> (p: P) { @"duckdb://u"(k, p) }
        \\choose o(k: S) -> (v: continuous) { (k, _) in S and (k, _) in uses and v >= 0.0 and v <= 1.0 }
        \\maximize m { sum { v for k, v where (k, v) in o } }
    );
    const report = try compiled.missingKeys(a, directory);
    defer a.free(report);
    // The entity's own key column `S.id` is never compared with `S`.
    try snaptest.snap(@src(),
        \\S column 2: 2 no key of P, e.g. ""
        \\uses column 2: 2 no key of P, e.g. ""
        \\
    ).diff(report);
}

test "a literal table of entity keys is checked even when nothing observable reads it" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const compiled = try db.compile(a,
        \\entity P(id: string) { cap: f64 }
        \\define P { ("a", 9.0) }
        \\define site(s: P) { "a"; "c" }
        \\choose x(s: P) -> (v: continuous) { s in site and v >= 0.0 }
    );
    const report = try compiled.missingKeys(a, directory);
    defer a.free(report);
    try snaptest.snap(@src(),
        \\site column 1: 1 no key of P, e.g. "c"
        \\
    ).diff(report);
}

test "values cast to an entity that are not keys of it are reported where the cast is reached" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    // "b" is a store: the kind guards the cast. "c" reaches it.
    const compiled = try db.compile(a,
        \\entity P(id: string) { cap: f64 }
        \\define P { ("a", 9.0) }
        \\define site(id: string) -> (kind: string) { ("a", "p"); ("b", "s"); ("c", "p") }
        \\define picked(p: P) { exists id { (id, "p") in site and p = id as P } }
        \\choose x(p: P) -> (v: continuous) { p in picked and v >= 0.0 }
    );
    const report = try compiled.missingKeys(a, directory);
    defer a.free(report);
    try snaptest.snap(@src(),
        \\as P at 3:63: 1 no key, e.g. "c"
        \\
    ).diff(report);
}

test "keys of an entity with a composite key are checked as tuples, in data and casts" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    // ("b", 1) has an order and a step of order "a", but is no step.
    const compiled = try db.compile(a,
        \\entity O(id: string);
        \\entity Op(order: O, step: i64);
        \\define O { "a"; "b" }
        \\define Op { ("a", 1); ("a", 2) }
        \\define window(j: Op) -> (opens: f64) { ("a", 1, 0.0); ("b", 1, 1.0) }
        \\define next(j: Op) -> (n: Op) { j in Op and n = (j.order, j.step + 1) as Op }
        \\choose x(j: Op) -> (v: continuous) { (j, _) in window and (j, _) in next and v >= 0.0 }
    );
    const report = try compiled.missingKeys(a, directory);
    defer a.free(report);
    try snaptest.snap(@src(),
        \\window columns 1..2: 1 no key of Op, e.g. ("b", 1)
        \\as Op at 5:70: 1 no key, e.g. ("a", 3)
        \\
    ).diff(report);
}

test "choose body bounds intersect per key; several witnesses with different limits are rejected" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(a,
        \\define route { (1,3.0); (2,0.0) }
        \\choose shipment(k: i64) -> (n: integer, enabled: binary) {
        \\    exists cap { 2 <= n and n <= cap+1 and n <= 5 and (k,cap) in route and enabled = 1 }
        \\}
        \\choose empty -> (v: continuous) { 1=2 and v<=1 }
    );
    defer model.deinit();
    var report: std.Io.Writer.Allocating = .init(a);
    defer report.deinit();
    for (model.variables) |v| try report.writer.print("{s}{any}#{d} {t} [{d}, {d}]\n", .{ v.name, v.keys, v.column, v.kind, v.lower, v.upper });
    // `1=2` reads no decision, so it selects, as in a definition: `empty()` has no
    // instance and no decision. `shipment(2)` has bounds [2, 1], which no
    // value satisfies.
    var values: [5]f64 = undefined;
    try std.testing.expectEqual(c.kHighsModelStatusInfeasible, (try solve(a, &model, values[0..model.variables.len])).status);
    try snaptest.snap(@src(),
        \\shipment{ .{ .i64 = 1 } }#0 integer [2, 4]
        \\shipment{ .{ .i64 = 1 } }#1 binary [1, 1]
        \\shipment{ .{ .i64 = 2 } }#0 integer [2, 1]
        \\shipment{ .{ .i64 = 2 } }#1 binary [1, 1]
        \\
    ).diff(report.written());
    // Two limits for key 1: `exists cap` would mean "below one of them".
    try std.testing.expectError(error.AmbiguousDecisionBounds, db.ground(a,
        \\define route { (1,3.0); (1,5.0); (2,0.0) }
        \\choose shipment(k: i64) -> (n: integer) { exists cap { n <= cap and (k,cap) in route } }
    ));
    // The same limit twice is one witness, and a keyed table has one per key.
    var same = try db.ground(a,
        \\define route { (1,3.0); (1,3.0) }
        \\choose shipment(k: i64) -> (n: integer) { exists cap { n <= cap and (k,cap) in route } }
    );
    defer same.deinit();
    try std.testing.expectEqual(@as(usize, 1), same.variables.len);
}

test "MTZ constraints ground to unique flat coefficients" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(a, "define nodes(i: i64) { i in 0..3 } choose load(i: i64) -> (u: integer) { i in nodes } " ++
        "choose arc(i: i64,j: i64) -> (x: binary) { i in nodes and j in nodes } " ++
        "require mtz { forall i, j where i in nodes and j in nodes and i!=j { exists u,v,x { (i,u) in load and (j,v) in load and (i,j,x) in arc and u-v+3*x<=2 } } }");
    defer model.deinit();
    const m = model.matrix;
    // `i!=j` is part of the selection: no diagonal rows.
    try std.testing.expectEqual(@as(usize, 6), m.lower.len);
    try std.testing.expectEqual(@as(usize, 18), m.values.len);
    var arc_threes: usize = 0;
    for (0..m.lower.len) |row| {
        const columns = m.columns[m.starts[row]..m.starts[row + 1]];
        for (columns, 0..) |column, i| {
            for (columns[i + 1 ..]) |other| try std.testing.expect(column != other);
            arc_threes += @intFromBool(std.mem.eql(u8, model.variables[column].name, "arc") and m.values[m.starts[row] + i] == 3);
        }
    }
    try std.testing.expectEqual(@as(usize, 6), arc_threes);
}

test "whole-model affine constraints solve and persist with check" {
    const a = std.testing.allocator;
    const source = "choose x -> (v: continuous); choose y -> (v: continuous); " ++
        "require weighted { exists v,w { v in x and w in y and 2.0*v+3.0*w-v>=8.0 } } " ++
        "require equal { exists v,w { v in x and w in y and v-w=0.0 } } " ++
        "require nonnegative { exists v,w { v in x and w in y and v>=0.0 and w>=0.0 } } " ++
        "minimize cost { x+y }";
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(a, source);
    defer model.deinit();
    var values: [2]f64 = undefined;
    const result = try solve(a, &model, &values);
    try std.testing.expectEqual(c.kHighsModelStatusOptimal, result.status);
    try std.testing.expectEqual(@as(f64, 4), result.objective.?);
    for (values) |v| try std.testing.expectEqual(@as(f64, 2), v);
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    try db.expectChecksPass(a, path, source);
}

test "entity choices: capacity, field costs and saved selections" {
    const a = std.testing.allocator;
    const source =
        \\entity Job(id: string) { hours: f64 }
        \\define Job { ("A", 4.0); ("B", 3.0); ("C", 5.0) }
        \\entity Machine(id: string) { rate: f64 }
        \\define Machine { ("M1", 10.0); ("M2", 15.0) }
        \\choose assigned(j in Job) -> (m: Machine) { j.id != "B" or m.id = "M1" }
        \\define load(m in Machine) -> f64 { std::sum { j.hours for j in Job where (j, m) in selected } }
        \\define selected(j: Job, m: Machine) { assigned[j] = m }
        \\require capacity { forall m in Machine { load[m] <= 8.0 } }
        \\define chosen(j in Job) -> Machine { assigned[j] }
        \\define price(j in Job) -> f64 { let m = chosen[j]; m.rate * j.hours }
        \\minimize cost { std::sum { price[j] for j in Job } }
    ;
    var db = try Harness.init();
    defer db.deinit();
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    try db.expectChecksPass(a, path, source);
    const text = try db.show(a, path, source, &.{ "assigned", "load", "cost" });
    defer a.free(text);
    const selected = try db.show(a, path, source, &.{"solution::assigned::value"});
    defer a.free(selected);
    try std.testing.expectEqualStrings(
        \\solution::assigned::value:
        \\j | m
        \\--+---
        \\A | M2
        \\B | M1
        \\C | M1
        \\(3 rows)
        \\
    , selected);
    try snaptest.snap(@src(),
        \\model::assigned:
        \\j | m
        \\--+---
        \\A | M2
        \\B | M1
        \\C | M1
        \\(3 rows)
        \\
        \\model::load:
        \\m  | value
        \\---+------
        \\M1 | 8
        \\M2 | 4
        \\(2 rows)
        \\
        \\model::cost:
        \\value
        \\-----
        \\140
        \\(1 row)
        \\
    ).diff(text);
}

test "entity choices: sparse joint candidates and composite keys" {
    const a = std.testing.allocator;
    const source =
        \\entity Job(id: string);
        \\define Job { "A"; "B" }
        \\entity Slot(day: i64, hour: i64) { cost: f64 }
        \\define Slot { (1, 1, 5.0); (2, 1, 2.0) }
        \\entity Machine(id: string);
        \\define Machine { "M1"; "M2" }
        \\choose plan(j: Job) -> (m: Machine, s: Slot) {
        \\    j = "B" and ((m = "M1" and s.day = 1) or (m = "M2" and s.day = 2))
        \\}
        \\minimize cost { std::sum { plan[j].s.cost for j in plan } }
    ;
    var db = try Harness.init();
    defer db.deinit();
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    const text = try db.show(a, path, source, &.{"plan"});
    defer a.free(text);
    try snaptest.snap(@src(),
        \\model::plan:
        \\j | m  | s_day | s_hour
        \\--+----+-------+-------
        \\B | M2 | 2     | 1
        \\(1 row)
        \\
    ).diff(text);
}

test "entity choices: anonymous result over a composite input survives a saved query" {
    const a = std.testing.allocator;
    const source =
        \\entity Slot(day: i64, hour: i64);
        \\define Slot { (1, 2); (1, 3) }
        \\entity Machine(id: string) { rate: f64 }
        \\define Machine { ("M1", 5.0); ("M2", 2.0) }
        \\choose assigned(s in Slot) -> Machine;
        \\minimize cost { std::sum { assigned[s].rate for s in Slot } }
    ;
    var db = try Harness.init();
    defer db.deinit();
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    const text = try db.show(a, path, source, &.{ "solution::assigned::value", "cost" });
    defer a.free(text);
    try snaptest.snap(@src(),
        \\solution::assigned::value:
        \\s_day | s_hour | candidate
        \\------+--------+----------
        \\1     | 2      | M2
        \\1     | 3      | M2
        \\(2 rows)
        \\
        \\model::cost:
        \\value
        \\-----
        \\4
        \\(1 row)
        \\
    ).diff(text);
}

test "entity choices: required keys and comparisons constrain the same selections" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    const data =
        \\entity Job(id: string);
        \\define Job { "A"; "B" }
        \\entity Machine(id: string);
        \\define Machine { "M1"; "M2" }
        \\
    ;
    for ([_][:0]const u8{
        data ++ "choose assigned(j in Job) -> (m: Machine) { j = \"B\" }",
        data ++ "choose assigned(j in Job) -> Machine; require same { assigned[\"A\"] = assigned[\"B\"] } require a { (\"A\", \"M1\") in assigned } require b { assigned[\"B\"] != \"M1\" }",
        data ++ "choose assigned(j in Job) -> Machine; require diff { assigned[\"A\"] != assigned[\"B\"] } require both { forall j in Job { (j, \"M2\") in assigned } }",
        data ++ "choose assigned(j: Job) -> (m: Machine) { j = \"B\" } require missing { assigned[\"A\"] = \"M1\" }",
    }) |source| {
        var model = try db.ground(a, source);
        defer model.deinit();
        var values: [4]f64 = undefined;
        try std.testing.expectEqual(c.kHighsModelStatusInfeasible, (try solve(a, &model, values[0..model.variables.len])).status);
    }
}

test "a saved model combined from file modules can still be evaluated" {
    const a = std.testing.allocator;
    // What `run` saves for a model with the file module `data` (see
    // SourceSet).
    const source =
        \\// file: model.mica
        \\module data;
        \\choose x -> (v: continuous) { v >= 0.0 }
        \\require enough { exists v, n { v in x and n in data::need and v >= n } }
        \\minimize cost { x }
        \\module data { // file: data.mica
        \\define need { 3.0 }
        \\}
        \\
    ;
    var db = try Harness.init();
    defer db.deinit();
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    const text = try db.show(a, path, source, &.{"x"});
    defer a.free(text);
    try snaptest.snap(@src(),
        \\model::x:
        \\v
        \\-
        \\3
        \\(1 row)
        \\
    ).diff(text);
}

test "literal decision arguments impose equality constraints" {
    const a = std.testing.allocator;
    const sources = [_][:0]const u8{
        \\use std::{sum};
        \\define time(t: i64) { t = 0 or t = 6 }
        \\choose stored(t: i64) -> (s: continuous) { t in time }
        \\require startEmpty { (0, 0.0) in stored }
        \\require endEmpty { (6, 0.0) in stored }
        \\maximize total { sum { s for t, s where (t,s) in stored } }
        ,
        \\use std::{sum};
        \\define time(t: i64) { t = 0 or t = 6 }
        \\choose stored(t: i64) -> (s: continuous) { t in time }
        \\require startEmpty { exists s { (0,s) in stored and s=0.0 } }
        \\require endEmpty { exists s { (6,s) in stored and s=0.0 } }
        \\maximize total { sum { s for t, s where (t,s) in stored } }
        ,
        \\use std::{sum};
        \\define time(t: i64) { t = 0 or t = 6 }
        \\choose stored(t: i64) -> (s: continuous) { t in time }
        \\require fixed { forall t where t in time { (t, 3.0) in stored } }
        \\maximize total { sum { s for t, s where (t,s) in stored } }
        ,
    };
    for (sources, [_]f64{ 0, 0, 3 }) |source, expected| {
        var db = try Harness.init();
        defer db.deinit();
        var model = try db.ground(a, source);
        defer model.deinit();
        try std.testing.expectEqual(@as(usize, 2), model.variables.len);
        var values: [2]f64 = undefined;
        const result = try solve(a, &model, &values);
        try std.testing.expectEqual(c.kHighsModelStatusOptimal, result.status);
        for (values) |value| try std.testing.expectEqual(expected, value);
        try std.testing.expectEqual(2 * expected, result.objective.?);
    }
}

test "mixed decision arithmetic solves with integer and binary domains" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(a,
        \\choose choice -> (b: binary, n: integer, r: continuous);
        \\require bounds {
        \\    exists b,n,r { (b,n,r) in choice and b>=0.25 and n>=1.25 and r>=0 }
        \\}
        \\require mixed {
        \\    exists b,n,r { (b,n,r) in choice and r=n/2-0.5*b-0.25 }
        \\}
        \\define total -> (t: f64) { exists b,n,r { (b,n,r) in choice and t=0.5*b+n/2+r } }
        \\minimize cost { total }
    );
    defer model.deinit();
    var values: [3]f64 = undefined;
    const result = try solve(a, &model, &values);
    try std.testing.expectEqual(c.kHighsModelStatusOptimal, result.status);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    try out.writer.print("objective={d}\n", .{result.objective.?});
    for (model.variables, values) |variable, value| {
        try out.writer.print("{s}={d}\n", .{ @tagName(variable.kind), value });
    }
    try snaptest.snap(@src(),
        \\objective=1.75
        \\binary=1
        \\integer=2
        \\continuous=0.25
        \\
    ).diff(out.written());
}

test "nonlinear models are rejected before grounding" {
    try expectUnsupported("choose x -> (v: continuous); require linear { exists v { v in x and v>=1.0 } } require nonlinear { exists v { v in x and v*v>=1.0 } }");
}

test "disjunctions and negations of decision comparisons plan in requirements; a definition comparing decisions does not" {
    const prefix = "define domain(k: i64) { k = 1 or k =  2 } choose x(k: i64) -> (v: binary) { k in domain } ";
    const cases = [_][:0]const u8{
        prefix ++ "require either { exists a,b { (1,a) in x and (2,b) in x and (a=1 or b=1) } }",
        prefix ++ "require neither { not (x[1] >= 1 and x[2] >= 1) }",
        prefix ++ "require gate { forall k in domain { x[1] >= 1 implies x[k] >= 1 } }",
        prefix ++ "define selected(k: i64) { exists v { (k,v) in x and v=1 } } require some { exists k { k in selected } }",
    };
    var report: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer report.deinit();
    for (cases) |source| {
        var tree = try Ast.parse(std.testing.allocator, source);
        defer tree.deinit(std.testing.allocator);
        var air = try Air.analyze(std.testing.allocator, &tree);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
        var plan = try Plan.init(std.testing.allocator, &air);
        defer plan.deinit();
        const ineligible = plan.affine.ineligible orelse {
            try report.writer.writeAll("eligible\n");
            continue;
        };
        const location = plan.graph.get(ineligible.op.?).location;
        try report.writer.print("{s}: {s}\n", .{ source[location.start..location.end], ineligible.reason });
    }
    try snaptest.snap(@src(),
        \\eligible
        \\eligible
        \\eligible
        \\=: a comparison of decision-dependent values constrains them, so it belongs in a `require` body, not a `define`
        \\
    ).diff(report.written());
}

test "a decision-dependent value is compared, not matched, except a constant in a choose's decision column" {
    const prefix = "use std::sum; define demand(m: i64) -> (d: f64) { (1, 5.0); (2, 7.0) } " ++
        "choose make(m: i64) -> (x: continuous) { (m, _) in demand } " ++
        "define tot(m: i64) -> (t: f64) { (m, _) in demand and t = sum { x for x where (m, x) in make } } ";
    const cases = [_][:0]const u8{
        prefix ++ "require decision { (1, 5.0) in make }",
        prefix ++ "require read { tot[1] = 5.0 }",
        prefix ++ "require explicit { exists t { (1, t) in tot and t = 5.0 } }",
        prefix ++ "require total { forall m, d where (m, d) in demand { sum { x for x where (m, x) in make } = d } }",
        prefix ++ "require constant { (1, 5.0) in tot }",
        prefix ++ "require variable { forall m, d where (m, d) in demand { (m, d) in tot } }",
    };
    var report: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer report.deinit();
    for (cases) |source| {
        var tree = try Ast.parse(std.testing.allocator, source);
        defer tree.deinit(std.testing.allocator);
        var air = try Air.analyze(std.testing.allocator, &tree);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
        var plan = try Plan.init(std.testing.allocator, &air);
        defer plan.deinit();
        const ineligible = plan.affine.ineligible orelse {
            try report.writer.writeAll("eligible\n");
            continue;
        };
        const location = plan.graph.get(ineligible.op.?).location;
        try report.writer.print("{s}: {s}\n", .{ source[location.start..location.end], ineligible.reason });
    }
    try snaptest.snap(@src(),
        \\eligible
        \\eligible
        \\eligible
        \\eligible
        \\tot: this call matches a decision-dependent value against a constant, and a decision value selects no row; give it its own variable and compare the two, e.g. `r[k] = c` or `exists t { r(k, t) and t = c }` rather than `r(k, c)`
        \\tot: this matches a decision-dependent value against another value of the same variable, and a decision value selects no row; give it its own variable and compare the two, e.g. `r[k] = v` or `exists t { r(k, t) and t = v }` rather than `r(k, v)`
        \\
    ).diff(report.written());
}

fn expectUnsupported(source: [:0]const u8) !void {
    var tree = try Ast.parse(std.testing.allocator, source);
    defer tree.deinit(std.testing.allocator);
    var air = try Air.analyze(std.testing.allocator, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
    try std.testing.expectEqual(Air.Diagnostic.Tag.nonlinear, air.diagnostics[0].tag);
}

/// The model's columns (decisions and indicators) and rows per root, rows
/// of alternatives marked with their indicator at its active value.
fn renderLowered(a: std.mem.Allocator, model: *const SolverModel) ![]u8 {
    var out: std.Io.Writer.Allocating = .init(a);
    errdefer out.deinit();
    for (model.variables, 0..) |v, i| try out.writer.print("x{d}: {s}#{d} {t} {t} [{d}, {d}]\n", .{ i, v.name, v.column, v.origin, v.kind, v.lower, v.upper });
    const m = model.matrix;
    for (model.roots, 0..) |root, id| {
        if (root.kind != .requirement) continue;
        try out.writer.print("{s}:\n", .{root.name});
        for (m.roots, 0..) |owner, row| if (owner == id) {
            try out.writer.print("  {d} <=", .{m.lower[row]});
            for (m.columns[m.starts[row]..m.starts[row + 1]], m.values[m.starts[row]..m.starts[row + 1]]) |col, value| try out.writer.print(" {d}*x{d}", .{ value, col });
            try out.writer.print(" <= {d}", .{m.upper[row]});
            for (model.alternatives) |alternative| if (row >= alternative.start and row < alternative.end) try out.writer.print("  (alternative: x{d} = {d})", .{ alternative.indicator, @intFromBool(alternative.active) });
            try out.writer.writeByte('\n');
        };
        for (model.alternatives) |alternative| if (alternative.root == id and alternative.literal) try out.writer.print("  literal alternative: x{d} = {d}\n", .{ alternative.indicator, @intFromBool(alternative.active) });
    }
    return out.toOwnedSlice();
}

test "disjunctions lower to big-M rows; binary literals are their own indicators" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(a,
        \\choose x -> (v: continuous) { v >= 0.0 and v <= 10.0 }
        \\choose y -> (v: continuous) { v >= -5.0 and v <= 5.0 }
        \\choose b -> (u: binary);
        \\choose n -> (k: integer) { k >= 0 and k <= 9 }
        \\require split { x <= 2.0 or x >= 8.0 }
        \\require link { b >= 1 or y <= 0.0 }
        \\require skip { n != 4 }
        \\require shared { (x >= 1.0 and y <= 3.0) or (x >= 1.0 and n >= 2) }
        \\require implied { x <= 20.0 or y >= 1.0 }
        \\require closed { not (b >= 1) or n < 3 }
        \\minimize cost { x - y + n }
    );
    defer model.deinit();
    const rendered = try renderLowered(a, &model);
    defer a.free(rendered);
    try snaptest.snap(@src(),
        \\x0: x#0 decision continuous [0, 10]
        \\x1: y#0 decision continuous [-5, 5]
        \\x2: b#0 decision binary [0, 1]
        \\x3: n#0 decision integer [0, 9]
        \\x4: split#0 indicator binary [0, 1]
        \\x5: split#1 indicator binary [0, 1]
        \\x6: skip#0 indicator binary [0, 1]
        \\x7: skip#1 indicator binary [0, 1]
        \\x8: shared#0 indicator binary [0, 1]
        \\x9: shared#1 indicator binary [0, 1]
        \\split:
        \\  -inf <= 1*x0 8*x4 <= 10  (alternative: x4 = 1)
        \\  0.9999989999999999 <= 1*x0 -7.000001*x5 <= inf  (alternative: x5 = 1)
        \\  1 <= 1*x4 1*x5 <= inf
        \\link:
        \\  -inf <= 1*x1 -5*x2 <= 0  (alternative: x2 = 0)
        \\  literal alternative: x2 = 1
        \\skip:
        \\  -inf <= 1*x3 6*x6 <= 9  (alternative: x6 = 1)
        \\  0 <= 1*x3 -5*x7 <= inf  (alternative: x7 = 1)
        \\  1 <= 1*x6 1*x7 <= inf
        \\shared:
        \\  1 <= 1*x0 <= inf
        \\  -inf <= 1*x1 2*x8 <= 5  (alternative: x8 = 1)
        \\  0 <= 1*x3 -2*x9 <= inf  (alternative: x9 = 1)
        \\  1 <= 1*x8 1*x9 <= inf
        \\implied:
        \\closed:
        \\  -inf <= 7*x2 1*x3 <= 9  (alternative: x2 = 1)
        \\  literal alternative: x2 = 0
        \\
    ).diff(rendered);
    // The solution satisfies the alternatives as stated.
    const values = try a.alloc(f64, model.variables.len);
    defer a.free(values);
    const result = try solve(a, &model, values);
    try std.testing.expect(result.has_primal);
    const report = try verify.solution(a, &model, model.selectObjective(null) catch null, values, result.objective, null);
    try std.testing.expect(report.passed());
}

test "an alternative over an unbounded decision has no big-M" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    try std.testing.expectError(error.UnboundedDisjunct, db.ground(a, "choose z -> (v: continuous); require gap { z <= 1.0 or z >= 2.0 }"));
    // The fixed value makes the disjunction true in either order.
    for ([_][:0]const u8{ "z <= 1.0 or y <= 3.0", "y <= 3.0 or z <= 1.0" }) |arms| {
        const source = try std.fmt.allocPrintSentinel(a, "choose z -> continuous; choose y -> continuous; require fixed {{ y = 2.0 }} require gap {{ {s} }}", .{arms}, 0);
        defer a.free(source);
        var implied = try db.ground(a, source);
        defer implied.deinit();
        try std.testing.expectEqual(0, implied.alternatives.len);
    }
    // Bounds other requirements imply give it one.
    var model = try db.ground(a, "choose z -> (v: continuous); require range { z >= -3.0 and z <= 3.0 } require gap { z <= 1.0 or z >= 2.0 }");
    defer model.deinit();
    try std.testing.expectApproxEqAbs(@as(f64, 5), model.largest_big_m.value, 1e-4);
}

test "a symbolic scan equality is not affine, and the planner names the call" {
    const source = "choose x -> (v: integer); define domain(k: f64) { k = 1 or k =  2 } " ++
        "define pairs(v: f64,k: f64) { v in x and k in domain } " ++
        "define matches(v: f64) { (v,v) in pairs } " ++
        "require possible { exists v { v in matches } }";
    var tree = try Ast.parse(std.testing.allocator, source);
    defer tree.deinit(std.testing.allocator);
    var air = try Air.analyze(std.testing.allocator, &tree);
    defer air.deinit();
    var plan = try Plan.init(std.testing.allocator, &air);
    defer plan.deinit();
    const ineligible = plan.affine.ineligible.?;
    const location = plan.graph.get(ineligible.op.?).location;
    try std.testing.expectEqualStrings("pairs", source[location.start..location.end]);
    try std.testing.expect(ineligible.reason.len > 0);
}

test "an objective over a guarded definition names the comparison; a definition that sums aggregates is eligible" {
    const prefix = "use std::{sum}; define item { 0..3 } choose x(k: i64) -> (v: continuous) { k in item and v >= 1.0 } " ++
        "define a(t: f64) { t = sum { v for k, v where (k, v) in x } } ";
    const cases = [_][:0]const u8{
        prefix ++ "define both -> (t: f64) { exists p, q { p in a and q in a and t = p + q } } minimize total { both }",
        prefix ++ "define capped -> (t: f64) { t in a and t <= 5.0 } minimize total { capped }",
    };
    var report: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer report.deinit();
    for (cases) |source| {
        var tree = try Ast.parse(std.testing.allocator, source);
        defer tree.deinit(std.testing.allocator);
        var air = try Air.analyze(std.testing.allocator, &tree);
        defer air.deinit();
        var plan = try Plan.init(std.testing.allocator, &air);
        defer plan.deinit();
        const ineligible = plan.affine.ineligible orelse {
            try report.writer.writeAll("eligible\n");
            continue;
        };
        const location = plan.graph.get(ineligible.op.?).location;
        try report.writer.print("{s}: {s}\n", .{ source[location.start..location.end], ineligible.reason });
    }
    try snaptest.snap(@src(),
        \\eligible
        \\<=: an objective cannot depend on this comparison of decision-dependent values; constrain decisions in a `require` instead
        \\
    ).diff(report.written());
}

test "objective coefficients merge equal forms and keep distinct ones" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    {
        var model = try db.ground(a, "use std::{sum}; define item(k: i64,a: f64,b: f64) { (k=1 and a=2.0 and b=0.0) or (k=2 and a=4.0 and b=0.0) or " ++
            "(k=3 and a=0.0 and b=3.0) or (k=4 and a=2.0 and b=0.0) } " ++
            "choose x -> (v: continuous); choose y -> (v: continuous); choose z -> (v: continuous); choose w -> (v: continuous); " ++
            "minimize total { sum { xv+a*yv+b*zv+wv for a, b, xv, yv, zv, wv where (_,a,b) in item and xv in x and yv in y and zv in z and wv in w } }");
        defer model.deinit();
        try std.testing.expectEqual(@as(usize, 4), model.matrix.objective_values.len);
        try std.testing.expectEqual(@as(f64, 6), objectiveCoefficients(&model, "y").sum);
    }
    {
        var model = try db.ground(a, "use std::{sum}; choose x -> (v: continuous); choose y -> (v: continuous); choose z -> (v: continuous); choose w -> (v: continuous); " ++
            "minimize one { sum { a+2.0*b+c for a, b, c where a in x and b in y and c in w } } " ++
            "minimize two { sum { a+4.0*b+c for a, b, c where a in x and b in y and c in w } } " ++
            "minimize three { sum { a+3.0*b+c for a, b, c where a in x and b in z and c in w } } " ++
            "minimize again { sum { a+2.0*b+c for a, b, c where a in x and b in y and c in w } }");
        defer model.deinit();
        try std.testing.expectEqual(@as(usize, 12), model.matrix.objective_values.len);
        try std.testing.expectEqual(@as(f64, 8), objectiveCoefficients(&model, "y").sum);
        try std.testing.expectEqual(@as(f64, 3), objectiveCoefficients(&model, "z").sum);
    }
    {
        var model = try db.ground(a, "use std::{sum}; define item(k: f64) { k=1 or k=2 } choose x -> (v: integer); " ++
            "define subtotal(k: f64,t: f64) { k in item and t = sum { k*v for v where v in x } } " ++
            "minimize total { sum { v for k, v where (k,v) in subtotal } }");
        defer model.deinit();
        try std.testing.expectEqual(@as(usize, 1), model.matrix.objective_values.len);
        try std.testing.expectEqual(@as(f64, 3), model.matrix.objective_values[0]);
    }
}

test "affine sums count each item once, whatever rows of the source project to it" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    try db.exec("CREATE TABLE items(k BIGINT, line BIGINT); INSERT INTO items VALUES(2,0),(1,1),(1,2)");
    const source = "use std::{sum}; define item(k: i64) { @\"duckdb://items\"(k, _) } choose x -> (v: integer); minimize total { sum { v*2 for k, v where k in item and v in x } }";
    for (0..2) |iteration| {
        if (iteration == 1) try db.exec("DELETE FROM items; INSERT INTO items VALUES(1,0),(2,1),(2,2)");
        var model = try db.ground(a, source);
        defer model.deinit();
        try std.testing.expectEqual(@as(usize, 1), model.matrix.objective_values.len);
        try std.testing.expectEqual(@as(f64, 4), model.matrix.objective_values[0]);
    }
}

/// `x` and `y` over two items, at least 1 and 2.
const item_bounds = "define item { 1; 2 } choose x(k: i64) -> (v: continuous) { k in item and v >= 1.0 } choose y(k: i64) -> (v: continuous) { k in item and v >= 2.0 } ";

/// `c0 + ... + c14`, each `ci` a sum over its own decision.
const many_terms = blk: {
    var source: [:0]const u8 = "use std::{sum}; define item { 1; 2; 3 } ";
    var sum: []const u8 = "";
    for (0..15) |i| {
        const n = std.fmt.comptimePrint("{d}", .{i});
        source = source ++ "choose x" ++ n ++ "(k: i64) -> (v: continuous) { k in item and v >= 1.0 } " ++
            "define c" ++ n ++ " -> f64 { sum { v for k, v where (k, v) in x" ++ n ++ " } } ";
        sum = sum ++ (if (i == 0) "" else " + ") ++ "c" ++ n;
    }
    break :blk source ++ "minimize total { " ++ sum ++ " }";
};

test "solved models reach their optimal objectives" {
    const a = std.testing.allocator;
    const cases = [_]struct { model: [:0]const u8, objective: f64 }{
        // Duplicate witnesses of one constraint do not change it.
        .{ .model = "define witnesses(k: i64) { k = 1 or k =  2 } choose x -> (v: continuous); require bound { exists k,v { k in witnesses and v in x and v>=3.0 } } minimize cost { x }", .objective = 3 },
        // Rounded real costs multiply binary decisions directly.
        .{ .model = "use std::math::{sqrt,floor}; " ++
            "define cost -> (c: f64) { exists d { d = sqrt(10.0) and c = floor(d+0.5) } } " ++
            "choose chosen -> (v: binary); require take { exists v { v in chosen and v=1 } } " ++
            "expect conversions { exists a,b,c { a = 3 as u64 and b = a as f64 and c = b as i64 and c=3 } } " ++
            "minimize total { cost*chosen }", .objective = 3 },
        // Aggregates beside decision values solve like their define workarounds.
        // A later call already binds the target. The sum must constrain
        // that decision even when its equality comes first.
        .{ .model = "use std::sum; define price(i: i64, p: f64) { (1, 2.0); (2, 5.0) } " ++
            "choose cost -> (v: continuous) { v >= 0.0 and v <= 10.0 } " ++
            "require exact { exists t { sum { p for i, p where (i, p) in price } = t and t in cost } } " ++
            "minimize total { cost }", .objective = 7 },
        // Pattern A: a decision value in the same scope as a sum (max coverage).
        .{ .model = "use std::{sum}; define area(a: i64) { a in 0..3 } define tower(t: i64) { t in 0..3 } define covers(a: i64, t: i64) { a in area and t in tower and t >= a } " ++
            "choose build(t: i64) -> (x: binary) { t in tower } choose cover(a: i64) -> (y: binary) { a in area } " ++
            "require budget { exists n { n = sum { x for t, x where (t, x) in build } and n <= 1.0 } } " ++
            "require coverage { forall a where (a, _) in cover { exists y, s { (a, y) in cover and s = sum { x for t, x where (a, t) in covers and (t, x) in build } and y <= s } } } " ++
            "maximize covered { sum { y for a, y where (a, y) in cover } }", .objective = 3 },
        // Pattern B: two sums combined in one objective.
        .{ .model = "use std::{sum}; define item(i: i64) { i in 0..3 } choose x(i: i64) -> (v: continuous) { i in item } choose y(i: i64) -> (v: continuous) { i in item } " ++
            "require xb { forall i where (i, _) in x { exists v { (i, v) in x and v >= 1.0 } } } require yb { forall i where (i, _) in y { exists v { (i, v) in y and v >= 2.0 } } } " ++
            "minimize total { sum { v for i, v where (i, v) in x } + sum { v for i, v where (i, v) in y } }", .objective = 9 },
        // The CFLP capacity shape: open(i, y) beside the load sum.
        .{ .model = "use std::{sum}; define facility(i: i64) -> (capacity: f64, fixed: f64) { (1, 10.0, 5.0); (2, 10.0, 7.0) } define customer(j: i64) -> (demand: f64) { (1, 6.0); (2, 6.0) } " ++
            "choose open(i: i64) -> (y: continuous) { (i, _, _) in facility } choose serve(i: i64, j: i64) -> (x: continuous) { (i, _, _) in facility and (j, _) in customer } " ++
            "require bounds { forall i where (i, _) in open { exists y { (i, y) in open and y >= 0.0 and y <= 1.0 } } } require share { forall i, j where (i, j, _) in serve { exists x { (i, j, x) in serve and x >= 0.0 } } } " ++
            "require assigned { forall j where (j, _) in customer { exists t { t = sum { x for i, x where (i, j, x) in serve } and t = 1.0 } } } " ++
            "require capacityLimit { forall i where (i, _, _) in facility { exists capacity, fixed_cost, y, used { (i, capacity, fixed_cost) in facility and (i, y) in open and " ++
            "used = sum { demand * x for j, demand, x where (i, j, x) in serve and (j, demand) in customer } and used <= capacity * y } } } " ++
            "minimize cost { sum { f * y for i, y, f where (i, y) in open and (i, _, f) in facility } }", .objective = 6.4 },
        // A define whose decision-dependent column adds two aggregates.
        .{ .model = item_bounds ++ "use std::{sum}; define both -> (t: f64) { exists a, b { a = sum { v for k, v where (k, v) in x } and " ++
            "b = sum { v for k, v where (k, v) in y } and t = a + b } } minimize total { both }", .objective = 6 },
        // A union of decision-dependent defs, tagged by data, then summed.
        .{ .model = item_bounds ++ "use std::{sum}; define cx(t: f64) { t = sum { v for k, v where (k, v) in x } } " ++
            "define cy(t: f64) { t = sum { v for k, v where (k, v) in y } } " ++
            "define line(name: string, c: f64) { (name = \"x\" and c in cx) or (name = \"y\" and c in cy) } " ++
            "minimize total { sum { c for n, c where (n, c) in line } }", .objective = 6 },
        // Many summands, each a sum over its own decision.
        .{ .model = many_terms, .objective = 45 },
        // A sum plus a defaulted read (a union with a constant branch) added
        // to another sum: "b" has no members, so its total is 0 plus 1.
        .{ .model = "use std::{sum}; define item { 1; 2; 3 } define grp { (1, \"a\"); (2, \"a\") } define g { \"a\"; \"b\" } " ++
            "define extra(k: string) -> (e: f64) { (\"b\", 1.0) } " ++
            "choose x(i: i64) -> (v: continuous) { i in item and v >= 0.0 and v <= 5.0 } " ++
            "define s(k: string) -> (t: f64) { k in g and t = sum { v for i, v where (i, k) in grp and (i, v) in x } + (extra[k] orelse 0.0) } " ++
            "define u(k: string, t: f64) { k in g and t = sum { v for i, v where (i, k) in grp and (i, v) in x } } " ++
            "require cap { forall k where k in g { exists a, b { (k, a) in s and (k, b) in u and a + b <= 4.0 } } } " ++
            "maximize total { s[\"b\"] + sum { v for i, v where (i, v) in x } }", .objective = 8 },
        // A decision value beside `not` and `forall` on its data keys.
        .{ .model = "use std::{sum}; define item { 1; 2; 3 } define bad { 2 } define tag { (1, 1); (3, 1) } define ones { 1 } " ++
            "choose x(i: i64) -> (v: continuous) { i in item and v >= 0.0 and v <= 5.0 } " ++
            "define ok(i: i64, t: f64) { exists v { (i, v) in x and not i in bad and forall o in ones { (i, o) in tag } and t = v } } " ++
            "require r { forall i where (i, _) in ok { exists t { (i, t) in ok and t + 1.0 <= 3.0 } } } " ++
            "maximize total { sum { v for i, v where (i, v) in x } }", .objective = 9 },
    };
    for (cases) |case| {
        var db = try Harness.init();
        defer db.deinit();
        var model = try db.ground(a, case.model);
        defer model.deinit();
        const values = try a.alloc(f64, model.variables.len);
        defer a.free(values);
        const result = try solve(a, &model, values);
        try std.testing.expectEqual(c.kHighsModelStatusOptimal, result.status);
        try std.testing.expectApproxEqAbs(case.objective, result.objective.?, 1e-6);
    }
}

test "equal constraints retain both named requirements" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(a, "define keys(k: i64) { k in 0..4 } define threshold(t: f64) { exists i { i in 0..3 and t = i as f64 } } choose x(k: i64) -> (v: integer) { k in keys } require first { forall k, t where k in keys and t in threshold { exists v { (k,v) in x and v>=t } } } require second { forall k, t where k in keys and t in threshold { exists v { (k,v) in x and v>=t } } }");
    defer model.deinit();
    try std.testing.expectEqual(@as(usize, 24), model.matrix.lower.len);
    try std.testing.expectEqual(@as(usize, 12), countRoots(&model, "first"));
    try std.testing.expectEqual(@as(usize, 12), countRoots(&model, "second"));
}

test "numeric `as` converts exact representations only" {
    const a = std.testing.allocator;
    const cases = [_]struct { expression: []const u8, target: []const u8, valid: bool }{
        .{ .expression = "-1", .target = "u64", .valid = false },
        .{ .expression = "18446744073709551615", .target = "i64", .valid = false },
        .{ .expression = "18446744073709551615", .target = "u64", .valid = true },
        .{ .expression = "18446744073709551615", .target = "f64", .valid = false },
        .{ .expression = "1.5", .target = "i64", .valid = false },
        .{ .expression = "-1.5", .target = "i64", .valid = false },
        .{ .expression = "9223372036854775808.0", .target = "i64", .valid = false },
        .{ .expression = "18446744073709551616.0", .target = "u64", .valid = false },
        .{ .expression = "9007199254740993", .target = "f64", .valid = false },
        .{ .expression = "9007199254740992", .target = "f64", .valid = true },
        .{ .expression = "9007199254740994", .target = "f64", .valid = true },
        .{ .expression = "-9223372036854775808.0", .target = "i64", .valid = true },
        .{ .expression = "-2.0", .target = "i64", .valid = true },
        .{ .expression = "3.0", .target = "u64", .valid = true },
        .{ .expression = "3", .target = "i64", .valid = true },
        .{ .expression = "1.25", .target = "f64", .valid = true },
        .{ .expression = "1.0/0.0", .target = "i64", .valid = false },
    };
    for (cases) |case| {
        const source = try std.fmt.allocPrintSentinel(a, "define converted(x: {s}) {{ x = ({s}) as {s} }}", .{ case.target, case.expression, case.target }, 0);
        defer a.free(source);
        // The native evaluator and the Lean oracle agree on the rows.
        const rendered = try differential.run(source, .{});
        defer a.free(rendered);
        try std.testing.expect(std.mem.endsWith(u8, rendered, if (case.valid) "(1 row)\n" else "(0 rows)\n"));
    }
}

test "std functions and statistics evaluate over a saved run" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const model =
        \\// (item, depot, cost, day)
        \\define item { (1, " North-Depot ", 5, "2026-11-27"); (2, "south-dock", 5, "2026-02-30"); (3, " North-Depot ", 8, "2024-12-30"); (4, "south-dock", 2, "2026-01-01") }
        \\choose x -> (v: continuous) { v >= 0.0 }
        \\minimize cost { x }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    // Some dates do not parse: their rows are left out, and the query fails.
    const ok = try db.query(a, .{ .results = path }, .{ .model = model, .query =
        \\use std::{argmin, argmax, median, quantile, stddev, stringAgg};
        \\use std::string::{trim, lower, upper, length, splitPart, concat, substring, replace, endsWith};
        \\use std::math::{abs, min, max, pow, atan2, round, ceil, trunc, exp, ln, log10};
        \\use std::date::{parseDate, formatDate, makeDate, year, month, day, weekday, dayOfYear, isoWeek, isoYear};
        \\output text { for i, word, n, head, tag, cut, swapped, dock where
        \\    exists raw, t, k, t2 { (i, raw, _, _) in model::item and t = trim(raw) and word = lower(t) and n = length(word) and
        \\        head = splitPart(word, "-", 0) and k = i as string and t2 = upper(head) and tag = concat(t2, "#", k) and
        \\        cut = substring(word, 1, 3) and swapped = replace(word, "-", "_") and
        \\        ((endsWith(word, "dock") and dock = true) or (not endsWith(word, "dock") and dock = false)) }
        \\{ i, word, n, head, tag, cut, swapped, dock } }
        \\output dates { for i, d, y, m, dd, wd, yd, w, wy, later where
        \\    exists s { (i, _, _, s) in model::item and d = parseDate(s) and y = year(d) and m = month(d) and dd = day(d) and
        \\        wd = weekday(d) and yd = dayOfYear(d) and w = isoWeek(d) and wy = isoYear(d) and later = formatDate(d + 7) }
        \\{ i, d, y, m, dd, wd, yd, w, wy, later } }
        \\output numbers { for a, lo, hi, p, angle, r, c, t where
        \\    a = abs(-4) and lo = min(3, -9) and hi = max("a", "b") and p = pow(2, 10) and angle = atan2(1, 0) and
        \\    r = round(-2.5) and c = ceil(1.2) and t = trunc(-1.7)
        \\{ a, lo, hi, p, angle, r, c, t } }
        \\output conversions { for e, l, g, n, f, made where
        \\    e = exp(0) and l = ln(1) and g = log10(1000) and n = "-12" as i64 and f = "2.5e1" as f64 and made = makeDate(1970, 1, 2)
        \\{ e, l, g, n, f, made } }
        \\define depots(d: string) { exists raw { (_, raw, _, _) in model::item and d = trim(raw) } }
        \\output stats { for depot in depots {
        \\    depot,
        \\    cheapest: argmin { i, c for i, c, r where (i, r, c, _) in model::item and depot = trim(r) } orelse 0,
        \\    dearest: argmax { i, c for i, c, r where (i, r, c, _) in model::item and depot = trim(r) } orelse 0,
        \\    median: median { c for i, c, r where (i, r, c, _) in model::item and depot = trim(r) } orelse 0.0,
        \\    p90: quantile { c, 0.9 for i, c, r where (i, r, c, _) in model::item and depot = trim(r) } orelse 0.0,
        \\    spread: stddev { c for i, c, r where (i, r, c, _) in model::item and depot = trim(r) } orelse 0.0,
        \\    items: stringAgg { s, "+" for i, r, s where (i, r, _, _) in model::item and depot = trim(r) and s = i as string } orelse "",
        \\} }
    }, &out.writer, &err.writer);
    try snaptest.snap(@src(),
        \\query:12:52: error: 'parseDate' has no result for 1 row of 'dates' (the text is not a valid YYYY-MM-DD date)
        \\   |
        \\12 |     exists s { (i, _, _, s) in model::item and d = parseDate(s) and y = year(d) and m = month(d) and dd = day(d) and
        \\   |                                                    ^~~~~~~~~
        \\Rows are missing above: operations without a result are errors; guard them (e.g. `c != 0.0 and r = l / c`).
        \\
    ).diff(err.written());
    try std.testing.expect(!ok);
    try snaptest.snap(@src(),
        \\text:
        \\i | word        | n  | head  | tag     | cut | swapped     | dock
        \\--+-------------+----+-------+---------+-----+-------------+------
        \\1 | north-depot | 11 | north | NORTH#1 | ort | north_depot | false
        \\2 | south-dock  | 10 | south | SOUTH#2 | out | south_dock  | true
        \\3 | north-depot | 11 | north | NORTH#3 | ort | north_depot | false
        \\4 | south-dock  | 10 | south | SOUTH#4 | out | south_dock  | true
        \\(4 rows)
        \\
        \\dates:
        \\i | d     | y    | m  | dd | wd | yd  | w  | wy   | later
        \\--+-------+------+----+----+----+-----+----+------+-----------
        \\1 | 20784 | 2026 | 11 | 27 | 5  | 331 | 48 | 2026 | 2026-12-04
        \\3 | 20087 | 2024 | 12 | 30 | 1  | 365 | 1  | 2025 | 2025-01-06
        \\4 | 20454 | 2026 | 1  | 1  | 4  | 1   | 1  | 2026 | 2026-01-08
        \\(3 rows)
        \\
        \\numbers:
        \\a | lo | hi | p    | angle              | r  | c | t
        \\--+----+----+------+--------------------+----+---+---
        \\4 | -9 | b  | 1024 | 1.5707963267948966 | -3 | 2 | -1
        \\(1 row)
        \\
        \\conversions:
        \\e | l | g | n   | f  | made
        \\--+---+---+-----+----+-----
        \\1 | 0 | 3 | -12 | 25 | 1
        \\(1 row)
        \\
        \\stats:
        \\depot       | cheapest | dearest | median | p90 | spread             | items
        \\------------+----------+---------+--------+-----+--------------------+------
        \\North-Depot | 1        | 3       | 6.5    | 7.7 | 2.1213203435596424 | 1+3
        \\south-dock  | 4        | 2       | 3.5    | 4.7 | 2.1213203435596424 | 2+4
        \\(2 rows)
        \\
        \\
    ).diff(out.written());
}

test "reads, function terms, key iteration and element bounds solve, and queries read saved decisions by key" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const model =
        \\use std::{sum};
        \\use std::math::{abs, max, sqrt};
        \\define item(i: i64) -> (w: f64) { (1, 1.0); (2, 3.0) }
        \\define target(i: i64) -> (t: f64) { (1, 4.0); (2, 2.0) }
        \\define extra(i: i64) -> (e: f64) { (2, 0.5) }
        \\choose take(i: i64) -> (x: continuous) { i in item and x >= item[i] and x <= 10.0 }
        \\choose peak -> (v: continuous);
        \\choose dev(i: i64) -> (d: continuous) { i in item }
        \\require top { peak >= std::max { 2.0 * take[i] for i where i in item } }
        \\require near { forall i in item { dev[i] >= abs(take[i] - target[i]) } }
        \\minimize spread { peak + sum { dev[i] for i where i in item } }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const ok = try db.query(a, .{ .results = path }, .{ .model = model, .query =
        \\use std::math::{abs, max, sqrt};
        \\output plan { for i, x, d, top where i in model::item and x = model::take[i] and d = model::dev[i] and top = model::peak { i, x, d, top } }
        \\output data { for i, e, r, m where i in model::item and e = model::extra[i] orelse 0.0 and r = sqrt(model::target[i]) and m = max(abs(e - 1.0), model::item[i]) { i, e, r, m } }
        \\output heavy { for i where i in model::item and not model::item[i] < 2.0 { i } }
        \\output elements { for i, s where (i, s) in solution::top::status { i, s } }
    }, &out.writer, &err.writer);
    try snaptest.snap(@src(),
        \\
    ).diff(err.written());
    try std.testing.expect(ok);
    try snaptest.snap(@src(),
        \\plan:
        \\i | x | d | top
        \\--+---+---+----
        \\1 | 3 | 1 | 6
        \\2 | 3 | 1 | 6
        \\(2 rows)
        \\
        \\data:
        \\i | e   | r                  | m
        \\--+-----+--------------------+--
        \\1 | 0   | 2                  | 1
        \\2 | 0.5 | 1.4142135623730951 | 3
        \\(2 rows)
        \\
        \\heavy:
        \\i
        \\-
        \\2
        \\(1 row)
        \\
        \\elements:
        \\i | s
        \\--+--------
        \\1 | binding
        \\2 | binding
        \\(2 rows)
        \\
    ).diff(out.written());
}

test "floor and sqrt ground numeric data and roundtrip through solve and check" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    try db.exec("CREATE TABLE measurements(id BIGINT, value DOUBLE, expected DOUBLE); INSERT INTO measurements VALUES(1,-1.2,-2.0),(2,3.9,3.0),(3,4.0,4.0)");
    const source = "use std::math::{floor,sqrt}; " ++
        "define rounded(k: i64,n: f64) { exists v { @\"duckdb://measurements\"(k, v, _) and n = floor(v) } } " ++
        "choose x -> (v: continuous); " ++
        "require lower { exists v,s,n { v in x and s = sqrt(10) and n = floor(s) and v>=n } } " ++
        "expect rounding { forall k, n where (k,n) in rounded { @\"duckdb://measurements\"(k, _, n) } } " ++
        "minimize cost { x }";
    var model = try db.ground(a, source);
    defer model.deinit();
    var values: [1]f64 = undefined;
    const result = try solve(a, &model, &values);
    try std.testing.expectEqual(c.kHighsModelStatusOptimal, result.status);
    try std.testing.expectEqual(@as(f64, 3), values[0]);
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    try db.expectChecksPass(a, path, source);
}

test "grounded keys preserve exact scalar types from DuckDB inputs" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    const duck = DuckDbLibrary.loaded();
    try db.exec("CREATE TABLE data(i BIGINT, u UBIGINT, f DOUBLE, s VARCHAR, b BOOLEAN)");
    // A bound parameter carries the embedded NUL, which SQL text cannot.
    var insert: DuckDbLibrary.PreparedStatement = null;
    defer duck.destroy_prepare(&insert);
    try std.testing.expect(duck.prepare(db.connection, "INSERT INTO data VALUES(-7,18446744073709551615,1.25,$1,true)", &insert) == .success);
    try std.testing.expect(duck.bind_varchar_length(insert, 1, "a\x00b", 3) == .success);
    var inserted: DuckDbLibrary.Result = undefined;
    defer duck.destroy_result(&inserted);
    try std.testing.expect(duck.execute_prepared(insert, &inserted) == .success);
    var model = try db.ground(a, "choose x(i: i64,u: u64,f: f64,s: string,b: bool) -> (v: integer) { @\"duckdb://data\"(i, u, f, s, b) } require bound { forall i, u, f, s, b where (i,u,f,s,b,_) in x { exists v { (i,u,f,s,b,v) in x and v>=2 } } }");
    defer model.deinit();
    try std.testing.expectEqual(@as(usize, 1), model.variables.len);
    for ([_][]const types.Value{ model.variables[0].keys, model.roots[0].keys }) |keys| {
        try std.testing.expectEqual(@as(i64, -7), keys[0].i64);
        try std.testing.expectEqual(std.math.maxInt(u64), keys[1].u64);
        try std.testing.expectEqual(@as(f64, 1.25), keys[2].f64);
        try std.testing.expectEqualStrings("a\x00b", keys[3].string);
        try std.testing.expect(keys[4].bool);
    }
    try std.testing.expectEqual(@as(f64, 2), model.matrix.lower[0]);
    try std.testing.expectEqual(@as(f64, 3), model.matrix.activity(0, &.{3}));
}

test "exact domains check both differences, including external rows" {
    var db = try Harness.init();
    defer db.deinit();
    try db.exec("CREATE TABLE prices(k BIGINT, v DOUBLE); INSERT INTO prices VALUES(1, 4), (3, 6)");
    var model = try db.ground(std.testing.allocator,
        \\define product { 1; 2 }
        \\define price(k in product) -> (v: f64) { @"duckdb://prices"(k, v) }
        \\define cap(k: i64) -> f64 { (1, 5.0) }
        \\choose make(k in product) -> (x: continuous) { x <= cap[k] }
    );
    defer model.deinit();
    try std.testing.expectEqual(3, model.expect_failures.len);
    for ([_][]const u8{ "price::complete", "price::withinDomain", "make::complete" }, [_]i64{ 2, 3, 2 }) |name, key| {
        for (model.expect_failures) |failure| {
            if (!std.mem.eql(u8, failure.expectation, name)) continue;
            try std.testing.expectEqual(1, failure.count);
            try std.testing.expectEqual(key, failure.samples[0][0].i64);
            break;
        } else return error.MissingExpectation;
    }
}

test "typed keys keep sparse rows while exact heads supply empty groups" {
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(std.testing.allocator,
        \\entity Plant(id: string) { capacity: i64 }
        \\define Plant { ("a", 2); ("b", 0) }
        \\define busy(p: Plant) { p.capacity > 0 }
        \\define loads(p: Plant) -> i64 { ("a", 4) }
        \\define units(p in Plant) -> i64 { loads[p] orelse 0 }
        \\define total(p in Plant) -> i64 { std::sum { v for v where (p, v) in loads } }
        \\define jobs(p in Plant) -> u64 { std::count { for v where (p, v) in loads } }
        \\expect empty { units["b"] = 0 and total["b"] = 0 and jobs["b"] = 0 }
        \\choose active(p: Plant) -> binary { p in busy }
        \\choose open(p in Plant) -> binary;
    );
    defer model.deinit();
    try std.testing.expectEqual(0, model.expect_failures.len);
    try std.testing.expectEqual(3, model.variables.len);
}

test "exact domains cross sparse tuples with independent keys" {
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(std.testing.allocator,
        \\define route { ("A", 1); ("B", 2) }
        \\entity Day(id: i64) { price: f64 }
        \\define Day { (1, 4.0); (2, 5.0); (3, 6.0) }
        \\define rate((w, s) in route, d in Day) -> f64 { d.price }
        \\choose ship((w, s, d) in rate) -> binary;
    );
    defer model.deinit();
    try std.testing.expectEqual(0, model.expect_failures.len);
    try std.testing.expectEqual(6, model.variables.len);
}

test "exact domains inherit composite keys through forward references" {
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(std.testing.allocator,
        \\entity Op(job: string, step: i64);
        \\define Op { ("A", 1); ("A", 2) }
        \\choose pick(o in rate) -> binary;
        \\define rate(o in Op) -> i64 { o.step }
    );
    defer model.deinit();
    try std.testing.expectEqual(0, model.expect_failures.len);
    try std.testing.expectEqual(2, model.variables.len);
    for (model.variables) |v| try std.testing.expectEqual(2, v.keys.len);
}

test "quoted table and column names, and a failing expectation" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    try db.exec("CREATE TABLE \"odd.name\" (\"a'\"\"b\" BIGINT, label VARCHAR); INSERT INTO \"odd.name\" VALUES(1,'wrong')");
    var model = try db.ground(a, "define row(k: i64,label: string) { @\"duckdb://\\\"odd.name\\\"\"(k, label) } expect valid { forall k, label where (k,label) in row { label=\"right\" } }");
    defer model.deinit();
    // The instance exists (its key is data) and fails; an expectation adds no roots.
    try std.testing.expectEqual(@as(usize, 0), model.roots.len);
    try std.testing.expectEqual(@as(usize, 1), model.expect_failures.len);
    try std.testing.expectEqual(@as(u64, 1), model.expect_failures[0].count);
    try std.testing.expectEqual(@as(i64, 1), model.expect_failures[0].samples[0][0].i64);
}

test "staffing model solves and satisfies every requirement" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(a, @embedFile("staffing_example"));
    defer model.deinit();
    try std.testing.expectEqual(@as(usize, 27), model.variables.len);
    try std.testing.expectEqual(@as(usize, 19), model.roots.len);
    try model.matrix.validate(model.variables.len, model.roots.len);
    var solver = try Highs.init(a, model.variables.len);
    defer solver.deinit();
    var objective: ?SolverModel.RootIndex = null;
    for (model.roots, 0..) |root, i| if (std.mem.eql(u8, root.name, "plan::operatingCost")) {
        objective = @fromBackingInt(@intCast(i));
    };
    try solver.load(&model, objective.?);
    const solution = try a.alloc(f64, model.variables.len);
    defer a.free(solution);
    const result = try solver.run(solution);
    try std.testing.expectEqual(c.kHighsModelStatusOptimal, result.status);
    try std.testing.expect(result.objective.? <= 215.000001);
    const m = model.matrix;
    for (0..m.lower.len) |row| {
        const activity = m.activity(row, solution);
        try std.testing.expect(activity >= m.lower[row] - 1e-6 and activity <= m.upper[row] + 1e-6);
    }
}

test "the selecting part of a requirement states its instances" {
    const a = std.testing.allocator;
    const Case = struct { source: [:0]const u8, requirement: []const u8, instances: usize, constant_rows: usize };
    for ([_]Case{
        // `i > 0` selects instances 1 and 2.
        .{ .source = "define city { 0..3 } choose u(i: i64) -> (p: continuous) { i in city } require pinned { forall i where i in city and i > 0 { exists p { (i, p) in u and p >= 1.0 } } }", .requirement = "pinned", .instances = 2, .constant_rows = 0 },
        // Filters on several keys of one call (the MTZ pattern).
        .{ .source = "define node { 0..3 } define arc(i: i64, j: i64) { i in node and j in node and i != j } choose u(i: i64) -> (p: continuous) { i in node } require mtz { forall i, j where (i, j) in arc and i > 0 and j > 0 { exists a, b { (i, a) in u and (j, b) in u and a - b <= 1.0 } } }", .requirement = "mtz", .instances = 2, .constant_rows = 0 },
        // A comparison on a data value (not a key) selects too.
        .{ .source = "define cap { (1, 2.0); (2, 0.0); (3, 5.0) } choose y(i: i64) -> (v: continuous) { (i, _) in cap } require positive { forall i where exists c { (i, c) in cap and c > 0.0 } { exists c, v { (i, c) in cap and (i, v) in y and v <= c } } }", .requirement = "positive", .instances = 2, .constant_rows = 0 },
        // So do `or` and `not` of data comparisons, and one that compares a
        // key with another data value.
        .{ .source = "define cap { (1, 2.0); (2, 0.0); (3, 5.0) } choose y(i: i64) -> (v: continuous) { (i, _) in cap } require edges { forall i where exists c { (i, c) in cap and (c = 0.0 or not (c < 4.0)) } { exists c, v { (i, c) in cap and (i, v) in y and v <= c } } }", .requirement = "edges", .instances = 2, .constant_rows = 0 },
        .{ .source = "define cap { (1, 2.0); (2, 0.0); (3, 5.0) } choose y(i: i64) -> (v: continuous) { (i, _) in cap } require larger { forall i where exists j { (i, _) in cap and (j, _) in cap and i < j } { exists v { (i, v) in y and v <= 1.0 } } }", .requirement = "larger", .instances = 2, .constant_rows = 0 },
        // A key without a decision still yields a false instance.
        .{ .source = "define city { 0..3 } choose u(i: i64) -> (p: continuous) { i in city and i < 2 } require pinned { forall i where i in city { exists p { (i, p) in u and p >= 1.0 } } }", .requirement = "pinned", .instances = 3, .constant_rows = 1 },
        // So does an empty demand sum.
        .{ .source = "use std::{sum}; define store { (1, 5.0); (2, 3.0) } define route { (10, 1) } choose ship(w: i64, s: i64) -> (x: continuous) { (w, s) in route } require demand { forall s where (s, _) in store { exists d, t { (s, d) in store and t = sum { x for w, x where (w, s, x) in ship } and t >= d } } }", .requirement = "demand", .instances = 2, .constant_rows = 1 },
    }) |case| {
        var db = try Harness.init();
        defer db.deinit();
        var model = try db.ground(a, case.source);
        defer model.deinit();
        var constant_rows: usize = 0;
        for (model.matrix.roots, 0..) |root, row| {
            if (!std.mem.eql(u8, model.roots[root].name, case.requirement)) continue;
            constant_rows += @intFromBool(model.matrix.starts[row] == model.matrix.starts[row + 1]);
        }
        try std.testing.expectEqual(case.instances, countRoots(&model, case.requirement));
        try std.testing.expectEqual(case.constant_rows, constant_rows);
    }
}

/// Solves `source` as `mica run` solves a model with lazy
/// requirements: again after each solve whose solution makes them add
/// constraint rows, at most `limit` times. Writes one line per solve to
/// `trace` (objective, rows added), then the rows of every lazy
/// requirement's instances in the last model.
fn solveLazy(db: *Harness, a: std.mem.Allocator, source: [:0]const u8, limit: usize, trace: *std.Io.Writer) !void {
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const compiled = try db.compile(a, source);
    const plan = &compiled.plan;
    var grounding = try Grounding.init(a);
    defer grounding.deinit();
    var snapshot: DatabaseFile = undefined;
    var results: RoundResults = undefined;
    var state = try compiled.evaluate(a, directory, &snapshot, &grounding, &results);
    defer snapshot.deinit();
    defer state.deinit(a);
    defer results.deinit(a);
    var lazy = try native_model.Lazy.init(a, plan);
    defer lazy.deinit(a);
    _ = try native_model.absorb(a, plan, &state, &grounding, .{}, &lazy);
    var model = try native_model.build(a, plan, &state, &grounding, .{ .lazy = &lazy });
    defer model.deinit();
    var solves: usize = 0;
    while (true) {
        solves += 1;
        const values = try a.alloc(f64, model.variables.len);
        defer a.free(values);
        const result = try solve(a, &model, values);
        try trace.print("solve {d}: {s}", .{ solves, Solver.statusName(result.status) });
        if (!result.has_primal) break try trace.writeByte('\n');
        try trace.print(", objective {d}", .{result.objective.?});
        try results.fill(a, plan, .{ .model = &model, .values = values, .objective = result.objective, .status = Solver.statusName(result.status), .round = @intCast(solves) });
        try Evaluator.executeRound(a, plan, &state, .{ .grounding = &grounding });
        const added = try native_model.absorb(a, plan, &state, &grounding, .{}, &lazy);
        try trace.print(", {d} row{s} added\n", .{ added, if (added == 1) "" else "s" });
        if (added == 0) break;
        if (solves == limit) break try trace.writeAll("limit reached\n");
        const next = try native_model.build(a, plan, &state, &grounding, .{ .lazy = &lazy });
        model.deinit();
        model = next;
    }
    const m = model.matrix;
    for (model.roots, 0..) |root, id| {
        if (root.kind != .requirement or !plan.relations[root.declaration].round) continue;
        try trace.print("{s}(", .{root.name});
        for (root.keys, 0..) |key, i| {
            if (i != 0) try trace.writeAll(", ");
            switch (key) {
                .string => |text| try trace.print("\"{s}\"", .{text}),
                inline else => |value| try trace.print("{any}", .{value}),
            }
        }
        try trace.writeAll("):");
        for (m.roots, 0..) |owner, row| if (owner == id) {
            try trace.print(" [{d} <=", .{m.lower[row]});
            for (m.columns[m.starts[row]..m.starts[row + 1]], m.values[m.starts[row]..m.starts[row + 1]]) |col, value| try trace.print(" {d}*{s}#{d}", .{ value, model.variables[col].name, col });
            try trace.print(" <= {d}]", .{m.upper[row]});
        };
        try trace.writeByte('\n');
    }
}

test "a lazy requirement adds the instances each solution selects until a solve adds no row" {
    const a = std.testing.allocator;
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    const data =
        \\use solution;
        \\use std::sum;
        \\define need(k: i64) -> (n: f64) { (1, 3.0); (2, 0.0); (3, 1.0) }
        \\choose x(k: i64) -> (v: continuous) { k in need and v >= 0.0 and v <= 9.0 }
        \\minimize total { sum { x[k] for k } }
        \\define short(k: i64) { solution::x::value[k] < need[k] }
        \\
    ;
    const cases = [_]struct { title: []const u8, requirement: []const u8 }{
        // Selected once: the instance states the whole constraint.
        .{ .title = "whole", .requirement = "require enough { forall k in short { x[k] >= need[k] } }" },
        // The body reads the results as data of its round, so an instance
        // selected again gets one more row each time.
        .{ .title = "stepwise", .requirement = "require enough { forall k in short { x[k] >= (solution::x::value[k] orelse 0.0) + 1.0 } }" },
        // The round names the instances; `solution::status` filters.
        .{ .title = "by round", .requirement = "require enough { forall r, k where r in solution::round and \"optimal\" in solution::status and k in short { x[k] >= need[k] } }" },
        // Selecting what already holds adds its rows once, then nothing.
        .{ .title = "satisfied", .requirement = "require enough { forall k, v where (k, v) in solution::x::value { x[k] >= need[k] - 9.0 } }" },
        // Nothing is selected: one solve.
        .{ .title = "never", .requirement = "require enough { forall k in short where k > 9 { x[k] >= need[k] } }" },
        // Never satisfied: the caller's limit ends it.
        .{ .title = "endless", .requirement = "require more { forall k, v where (k, v) in solution::x::value and v < 8.5 { x[k] >= v + 1.0 } }" },
    };
    for (cases) |case| {
        var db = try Harness.init();
        defer db.deinit();
        const source = try std.mem.concatWithSentinel(a, u8, &.{ data, case.requirement }, 0);
        defer a.free(source);
        try out.writer.print("{s}:\n", .{case.title});
        try solveLazy(&db, a, source, 4, &out.writer);
    }
    try snaptest.snap(@src(),
        \\whole:
        \\solve 1: optimal, objective 0, 2 rows added
        \\solve 2: optimal, objective 4, 0 rows added
        \\enough(1): [3 <= 1*x#0 <= inf]
        \\enough(3): [1 <= 1*x#2 <= inf]
        \\stepwise:
        \\solve 1: optimal, objective 0, 2 rows added
        \\solve 2: optimal, objective 2, 1 row added
        \\solve 3: optimal, objective 3, 1 row added
        \\solve 4: optimal, objective 4, 0 rows added
        \\enough(1): [1 <= 1*x#0 <= inf] [2 <= 1*x#0 <= inf] [3 <= 1*x#0 <= inf]
        \\enough(3): [1 <= 1*x#2 <= inf]
        \\by round:
        \\solve 1: optimal, objective 0, 2 rows added
        \\solve 2: optimal, objective 4, 0 rows added
        \\enough(1, 1): [3 <= 1*x#0 <= inf]
        \\enough(1, 3): [1 <= 1*x#2 <= inf]
        \\satisfied:
        \\solve 1: optimal, objective 0, 3 rows added
        \\solve 2: optimal, objective 0, 0 rows added
        \\enough(1, 0): [-6 <= 1*x#0 <= inf]
        \\enough(2, 0): [-9 <= 1*x#1 <= inf]
        \\enough(3, 0): [-8 <= 1*x#2 <= inf]
        \\never:
        \\solve 1: optimal, objective 0, 0 rows added
        \\endless:
        \\solve 1: optimal, objective 0, 3 rows added
        \\solve 2: optimal, objective 3, 3 rows added
        \\solve 3: optimal, objective 6, 3 rows added
        \\solve 4: optimal, objective 9, 3 rows added
        \\limit reached
        \\more(1, 0): [1 <= 1*x#0 <= inf]
        \\more(1, 1): [2 <= 1*x#0 <= inf]
        \\more(1, 2): [3 <= 1*x#0 <= inf]
        \\more(2, 0): [1 <= 1*x#1 <= inf]
        \\more(2, 1): [2 <= 1*x#1 <= inf]
        \\more(2, 2): [3 <= 1*x#1 <= inf]
        \\more(3, 0): [1 <= 1*x#2 <= inf]
        \\more(3, 1): [2 <= 1*x#2 <= inf]
        \\more(3, 2): [3 <= 1*x#2 <= inf]
        \\
    ).diff(out.written());
}

test "a lazy requirement's instance is one conjunction" {
    const a = std.testing.allocator;
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var db = try Harness.init();
    defer db.deinit();
    // Two alternatives per instance cannot be added to the rows of an
    // earlier round.
    try std.testing.expectError(error.LazyAlternatives, solveLazy(&db, a,
        \\use solution;
        \\define d { 1; 2 }
        \\choose x(k: i64) -> (v: integer) { k in d and v >= 0 and v <= 9 }
        \\minimize total { std::sum { x[k] for k } }
        \\require apart { forall k, v where (k, v) in solution::x::value and v < 1.0 { x[k] >= 5 or x[k] >= 7 } }
    , 3, &out.writer));
}

test "diagnostic views distinguish failed rows and unsatisfied alternatives from instances" {
    const a = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const directory = try tmp.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const source =
        \\choose x -> (v: continuous) { v >= 0.0 and v <= 10.0 }
        \\require split { x <= 2.0 or x >= 8.0 }
        \\minimize cost { x }
    ;
    var db = try Harness.init();
    defer db.deinit();
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    try db.edit(a, path, 5);
    const text = try db.show(a, path, source, &.{ "solution::violations", "solution::verificationFailures" });
    defer a.free(text);
    try snaptest.snap(@src(),
        \\solution::violations:
        \\name  | keys | slack
        \\------+------+------
        \\split |      | -35
        \\(1 row)
        \\
        \\solution::verificationFailures:
        \\id | kind        | name  | keys | index | excess
        \\---+-------------+-------+------+-------+-------------
        \\0  | upper_bound | split |      | 1     | 3.999998995
        \\1  | upper_bound | split |      | 2     | 3.999998995
        \\2  | constraint  | split |      | 0     | 34.999998955
        \\3  | constraint  | split |      | 1     | 34.999998965
        \\4  | alternative | split |      | 0     | 2.999998992
        \\(5 rows)
        \\
    ).diff(text);
}

test "assignment checks detect modified assignments" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const source: [:0]const u8 = "choose x -> (v: binary); require positive { exists v { v in x and v>=1 } } minimize cost { x }";
    var db = try Harness.init();
    defer db.deinit();
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    const names = [_][]const u8{ "solution::checks", "solution::invalidDecision" };
    var report: std.Io.Writer.Allocating = .init(a);
    defer report.deinit();
    for ([_]?f64{ null, 0.5, 2 }) |change| {
        if (change) |value| try db.edit(a, path, value);
        const text = try db.show(a, path, source, &names);
        defer a.free(text);
        if (change) |value| try report.writer.print("-- value {d}\n{s}", .{ value, text }) else try report.writer.print("-- saved\n{s}", .{text});
    }
    try snaptest.snap(@src(),
        \\-- saved
        \\solution::checks:
        \\name         | failures
        \\-------------+---------
        \\decisions    | 0
        \\objective    | 0
        \\requirements | 0
        \\(3 rows)
        \\
        \\solution::invalidDecision:
        \\name | keys | column | value | problem
        \\-----+------+--------+-------+--------
        \\(0 rows)
        \\-- value 0.5
        \\solution::checks:
        \\name         | failures
        \\-------------+---------
        \\decisions    | 1
        \\objective    | 1
        \\requirements | 1
        \\(3 rows)
        \\
        \\solution::invalidDecision:
        \\name | keys | column | value | problem
        \\-----+------+--------+-------+------------
        \\x    |      | 0      | 0.5   | integrality
        \\(1 row)
        \\-- value 2
        \\solution::checks:
        \\name         | failures
        \\-------------+---------
        \\decisions    | 1
        \\objective    | 1
        \\requirements | 0
        \\(3 rows)
        \\
        \\solution::invalidDecision:
        \\name | keys | column | value | problem
        \\-----+------+--------+-------+--------
        \\x    |      | 0      | 2     | bounds
        \\(1 row)
        \\
    ).diff(report.written());
}

test "query distinguishes indirect objective connections and unused decisions without a primal" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const source: [:0]const u8 = "choose x -> (v: binary); choose y -> (v: binary); choose z -> (v: binary); choose spare -> (v: binary); " ++
        "require couple { exists a,b { a in x and b in y and a+b=1.0 } } " ++
        "require separate { exists v { v in z and v=1.0 } } " ++
        "require impossible { 1=2 implies exists v { v in spare and v=1.0 } } minimize cost { x }";
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    const text = try db.show(a, path, source, &.{ "solution::disconnected", "solution::constant" });
    defer a.free(text);
    try snaptest.snap(@src(),
        \\solution::disconnected:
        \\name  | keys | column
        \\------+------+-------
        \\spare |      | 0
        \\z     |      | 0
        \\(2 rows)
        \\
        \\solution::constant:
        \\name | keys | satisfied
        \\-----+------+----------
        \\(0 rows)
        \\
    ).diff(text);
}

test "without an objective, disconnected lists the decisions in no comparison" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const source: [:0]const u8 = "choose x -> (v: binary); choose spare -> (v: binary); " ++
        "require fixed { exists v { v in x and v=1.0 } }";
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    const text = try db.show(a, path, source, &.{"solution::disconnected"});
    defer a.free(text);
    try snaptest.snap(@src(),
        \\solution::disconnected:
        \\name  | keys | column
        \\------+------+-------
        \\spare |      | 0
        \\(1 row)
        \\
    ).diff(text);
}

test "assignment checks use the status tolerances and recompute the objective" {
    const a = std.testing.allocator;
    const source: [:0]const u8 =
        "choose amount(k: i64) -> (value: continuous) { k=7 } " ++
        "require limits { forall k where (k, _) in amount { exists v { (k,v) in amount and v>=2.0 and v<=5.0 } } } " ++
        "require balance { forall k where (k, _) in amount { exists v { (k,v) in amount and v=2.0 } } } " ++
        "minimize cost { 10.0-3.0*amount[7] }";
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    const names = [_][]const u8{ "solution::checks", "solution::balance::status", "solution::balance::slack", "solution::limits::status", "solution::limits::slack" };
    var report: std.Io.Writer.Allocating = .init(a);
    defer report.deinit();
    for ([_]?f64{ null, 2.0000001, 6 }) |change| {
        if (change) |value| try db.edit(a, path, value);
        const text = try db.show(a, path, source, &names);
        defer a.free(text);
        if (change) |value| try report.writer.print("-- value {d}\n{s}", .{ value, text }) else try report.writer.print("-- saved\n{s}", .{text});
    }
    try snaptest.snap(@src(),
        \\-- saved
        \\solution::checks:
        \\name         | failures
        \\-------------+---------
        \\decisions    | 0
        \\objective    | 0
        \\requirements | 0
        \\(3 rows)
        \\
        \\solution::balance::status:
        \\k | status
        \\--+--------
        \\7 | binding
        \\(1 row)
        \\
        \\solution::balance::slack:
        \\k | slack
        \\--+------
        \\7 | 0
        \\(1 row)
        \\
        \\solution::limits::status:
        \\k | status
        \\--+--------
        \\7 | binding
        \\(1 row)
        \\
        \\solution::limits::slack:
        \\k | slack
        \\--+------
        \\7 | 0
        \\(1 row)
        \\-- value 2.0000001
        \\solution::checks:
        \\name         | failures
        \\-------------+---------
        \\decisions    | 0
        \\objective    | 0
        \\requirements | 0
        \\(3 rows)
        \\
        \\solution::balance::status:
        \\k | status
        \\--+--------
        \\7 | binding
        \\(1 row)
        \\
        \\solution::balance::slack:
        \\k | slack
        \\--+----------------------
        \\7 | -9.999999983634211e-8
        \\(1 row)
        \\
        \\solution::limits::status:
        \\k | status
        \\--+--------
        \\7 | binding
        \\(1 row)
        \\
        \\solution::limits::slack:
        \\k | slack
        \\--+---------------------
        \\7 | 9.999999983634211e-8
        \\(1 row)
        \\-- value 6
        \\solution::checks:
        \\name         | failures
        \\-------------+---------
        \\decisions    | 0
        \\objective    | 1
        \\requirements | 2
        \\(3 rows)
        \\
        \\solution::balance::status:
        \\k | status
        \\--+---------
        \\7 | violated
        \\(1 row)
        \\
        \\solution::balance::slack:
        \\k | slack
        \\--+------
        \\7 | -4
        \\(1 row)
        \\
        \\solution::limits::status:
        \\k | status
        \\--+---------
        \\7 | violated
        \\(1 row)
        \\
        \\solution::limits::slack:
        \\k | slack
        \\--+------
        \\7 | -1
        \\(1 row)
        \\
    ).diff(report.written());
}

test "a false selecting part leaves a requirement without instances, so checks and diagnosis find no conflict" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const source: [:0]const u8 = "choose x -> (v: continuous);\nrequire impossible { 1=2 implies exists v { v in x and v>=1.0 } }";
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    const checks = try db.show(a, path, source, &.{"solution::checks"});
    defer a.free(checks);
    const text = try db.diagnose(a, path);
    defer a.free(text);
    const combined = try std.mem.concat(a, u8, &.{ checks, text });
    defer a.free(combined);
    try snaptest.snap(@src(),
        \\solution::checks:
        \\name         | failures
        \\-------------+---------
        \\decisions    | 0
        \\requirements | 0
        \\(2 rows)
        \\Conflicting requirements and decision bounds:
        \\  None without integrality: the LP relaxation (integer decisions may take fractional values) is feasible.
        \\
        \\Next steps:
        \\  Soften the requirements you suspect in a copy of the model; see "Soft requirements" in `mica docs --full`.
        \\
    ).diff(combined);
}

test "infeasibility check maps continuous and integer conflicts to requirements" {
    const a = std.testing.allocator;
    const Case = struct { model: [:0]const u8, found: bool, integral: bool = false, source: []const u8 = "Source for low" };
    const cases = [_]Case{
        .{ .model = "choose x -> (v: continuous); require low { exists v { v in x and v>=2.0 } } require high { exists v { v in x and v<=1.0 } }", .found = true },
        .{ .model = "choose x -> (v: integer); require half { exists v { v in x and 2*v=1 } }", .found = true, .integral = true, .source = "Source for half" },
        .{ .model = "choose x -> (v: binary); require low { exists v { v in x and v>=2 } }", .found = true },
        .{ .model = "choose x -> (v: binary); choose y -> (w: binary); require one { exists v,w { v in x and w in y and v+w=1 } } require same { exists v,w { v in x and w in y and v-w=0 } }", .found = false },
    };
    for (cases) |case| {
        var temporary = std.testing.tmpDir(.{});
        defer temporary.cleanup();
        const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
        defer a.free(directory);
        var db = try Harness.init();
        defer db.deinit();
        var model = try db.ground(a, case.model);
        defer model.deinit();
        var solver = try Highs.init(a, model.variables.len);
        defer solver.deinit();
        try solver.load(&model, null);
        var buffer: [2]f64 = undefined;
        const values = buffer[0..model.variables.len];
        const result = try solver.run(values);
        try std.testing.expectEqual(c.kHighsModelStatusInfeasible, result.status);
        var diagnosed = try Conflict.analyze(a, &model, Highs.diagnostics);
        defer diagnosed.deinit(a);
        if (!case.found) {
            var without_certificate = try Conflict.analyze(a, &model, .{});
            defer without_certificate.deinit(a);
            try std.testing.expectEqual(Conflict.Method.none, without_certificate.method);
            try std.testing.expectEqualStrings("the solver does not support LP certificates", without_certificate.note.?);
        }
        const path = try db.solveAndSaveAs(a, directory, case.model, "missing/model.mica");
        defer a.free(path);
        const report = try db.diagnose(a, path);
        defer a.free(report);
        if (case.found) {
            try std.testing.expect(std.mem.indexOf(u8, report, case.source) != null);
            try std.testing.expect(std.mem.indexOf(u8, report, "missing/model.mica:1\nrequire ") != null);
            try std.testing.expectEqual(!case.integral, std.mem.indexOf(u8, report, "conflict even when integer decisions may take fractional values") != null);
            try std.testing.expectEqual(case.integral, std.mem.indexOf(u8, report, "rounded to an integer") != null);
        } else {
            try std.testing.expect(std.mem.indexOf(u8, report, "None without integrality") != null);
        }
        try std.testing.expect(std.mem.indexOf(u8, report, "Next steps:") != null);
    }
}

test "conflicts name binary decisions forced to zero by oversized coefficients" {
    const a = std.testing.allocator;
    // Each agent's load 3 exceeds its capacity 2, so no agent can take the
    // task; the LP relaxation (half an assignment each) is feasible.
    const source: [:0]const u8 =
        \\use std::{sum};
        \\define agent(a: i64) { a in 0..8 }
        \\choose assign(a: i64) -> (v: binary) { a in agent }
        \\require capacity { forall a where a in agent { exists v { (a, v) in assign and 3*v <= 2 } } }
        \\require cover { exists t { t = sum { v for a, v where (a, v) in assign } and t >= 1 } }
    ;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(a, source);
    defer model.deinit();
    var solver = try Highs.init(a, model.variables.len);
    defer solver.deinit();
    try solver.load(&model, null);
    var values: [8]f64 = undefined;
    const result = try solver.run(&values);
    try std.testing.expectEqual(c.kHighsModelStatusInfeasible, result.status);
    var diagnosed = try Conflict.analyze(a, &model, Highs.diagnostics);
    defer diagnosed.deinit(a);
    const path = try db.solveAndSaveAs(a, directory, source, "agents.mica");
    defer a.free(path);
    const report = try db.diagnose(a, path);
    defer a.free(report);
    // Every grouped reduction, instance, and term is listed.
    try snaptest.snap(@src(),
        \\Conflicting requirements and decision bounds:
        \\  Derivation by bound propagation (8 reductions in 1 group):
        \\  1. capacity [upper] implies assign.v <= 0 for 8 decisions; rounded to an integer
        \\     capacity(a=0) [upper]: (3 * assign(a=0).v) <= 2
        \\       => assign(a=0).v <= 0 (was 1)
        \\     capacity(a=1) [upper]: (3 * assign(a=1).v) <= 2
        \\       => assign(a=1).v <= 0 (was 1)
        \\     capacity(a=2) [upper]: (3 * assign(a=2).v) <= 2
        \\       => assign(a=2).v <= 0 (was 1)
        \\     capacity(a=3) [upper]: (3 * assign(a=3).v) <= 2
        \\       => assign(a=3).v <= 0 (was 1)
        \\     capacity(a=4) [upper]: (3 * assign(a=4).v) <= 2
        \\       => assign(a=4).v <= 0 (was 1)
        \\     capacity(a=5) [upper]: (3 * assign(a=5).v) <= 2
        \\       => assign(a=5).v <= 0 (was 1)
        \\     capacity(a=6) [upper]: (3 * assign(a=6).v) <= 2
        \\       => assign(a=6).v <= 0 (was 1)
        \\     capacity(a=7) [upper]: (3 * assign(a=7).v) <= 2
        \\       => assign(a=7).v <= 0 (was 1)
        \\  Contradiction: cover() [lower]: 1 <= (1 * assign(a=0).v) + (1 * assign(a=1).v) + (1 * assign(a=2).v) + (1 * assign(a=3).v) + (1 * assign(a=4).v) + (1 * assign(a=5).v) + (1 * assign(a=6).v) + (1 * assign(a=7).v)
        \\     the largest achievable activity is 0, but the lower bound is 1 (short by 1)
        \\
        \\Source for capacity (8 instances, e.g. capacity(a=0), capacity(a=1), capacity(a=2), capacity(a=3), capacity(a=4); `solution::capacity::inConflict` lists all):
        \\  agents.mica:4
        \\require capacity { forall a where a in agent { exists v { (a, v) in assign and 3*v <= 2 } } }
        \\
        \\Source for cover():
        \\  agents.mica:5
        \\require cover { exists t { t = sum { v for a, v where (a, v) in assign } and t >= 1 } }
        \\
        \\Each step follows from the listed requirement and decision bounds after rounding integer decisions; the steps marked as rounded do not hold when integer decisions may take fractional values.
        \\The displayed conflict is not necessarily the only conflict.
        \\
        \\Next steps:
        \\  Check the data behind it: evaluate the `model::` data relations these requirements read.
        \\  Decide what may give: soften requirements in a copy of the model, e.g. `capacity`, `cover`; see "Soft requirements" in `mica docs --full`.
        \\
    ).diff(report);
}

const query_model: [:0]const u8 =
    \\use std::{sum};
    \\define item(k: i64) { k in 0..3 }
    \\define size(k: i64, s: f64) { @"duckdb://sizes"(k, s) }
    \\choose take(k: i64) -> (v: binary) { k in item }
    \\require budget { exists t { t = sum { s * v for k, v, s where (k, v) in take and (k, s) in size } and t <= 4.0 } }
    \\maximize chosen { sum { v for k, v where (k, v) in take } }
;

test "an query expression reads model definitions at the saved solution" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    try db.exec("CREATE TABLE sizes(k BIGINT, s DOUBLE); INSERT INTO sizes VALUES (0, 1.0), (1, 3.0), (2, 5.0)");
    const path = try db.solveAndSave(a, directory, query_model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const ok = try db.query(a, .{ .results = path }, .{ .model = query_model, .query =
        \\define size(k: i64, s: f64) { (k, s) in model::size }
        \\output taken { for k, size where (k, 1.0) in model::take and (k, size) in size { k, size } }
        \\output objective { for n where n in model::chosen { n } }
        \\output slack { for s where s in solution::budget::slack { s } }
        \\output status { for s where s in solution::status { s } }
        \\output wild { for k where (k, _) in model::take and @"duckdb://sizes"(k, _) { k } }
        \\output unsized { for k where k in model::item and not (k, _) in size { k } }
    }, &out.writer, &err.writer);
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    try snaptest.snap(@src(),
        \\taken:
        \\k | size
        \\--+-----
        \\0 | 1
        \\1 | 3
        \\(2 rows)
        \\
        \\objective:
        \\n
        \\-
        \\2
        \\(1 row)
        \\
        \\slack:
        \\s
        \\-
        \\0
        \\(1 row)
        \\
        \\status:
        \\s
        \\-------
        \\optimal
        \\(1 row)
        \\
        \\wild:
        \\k
        \\-
        \\0
        \\1
        \\2
        \\(3 rows)
        \\
        \\unsized:
        \\k
        \\-
        \\(0 rows)
        \\
    ).diff(out.written());
    // JSONL rows carry the output relation and its column names.
    out.clearRetainingCapacity();
    try std.testing.expect(try db.query(a, .{ .results = path }, .{ .model = query_model, .query = "output result { for k, v where (k, v) in model::take { k, v } }", .format = .jsonl }, &out.writer, &err.writer));
    try snaptest.snap(@src(),
        \\{"relation":"result","k":0,"v":1}
        \\{"relation":"result","k":1,"v":1}
        \\{"relation":"result","k":2,"v":0}
        \\
    ).diff(out.written());
}

test "query rejects redefinitions, decisions, and missing output" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    try db.exec("CREATE TABLE sizes(k BIGINT, s DOUBLE); INSERT INTO sizes VALUES (0, 1.0), (1, 3.0), (2, 5.0)");
    const path = try db.solveAndSave(a, directory, query_model);
    defer a.free(path);
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    for ([_][]const u8{
        "define model::size(k: i64, s: f64) { k in model::item and s = 0.0 } output result { for k where k in model::item { k } }",
        "module solution { define mine(k: i64) { k in model::item } } output result { for k where k in model::item { k } }",
        "output result { for k where (k, _) in take { k } }",
        "output result { for s where s in model::solution::status { s } }",
        "choose extra -> (v: continuous); output result { for k where k in model::item { k } }",
        "define other(k: i64) { k in model::item }",
        "output result { for _ where 0 in model::item { _ } }",
        "output result { for k where k in model::item and k = _ { k } }",
    }) |source| {
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        try std.testing.expect(!try db.query(a, .{ .results = path }, .{ .model = query_model, .query = source }, &out.writer, &err.writer));
        try err.writer.writeAll("--\n");
    }
    try snaptest.snap(@src(),
        \\query:1:1: error: 'model::size' belongs to the saved run; expressions may not declare into 'model'
        \\  |
        \\1 | define model::size(k: i64, s: f64) { k in model::item and s = 0.0 } output result { for k where k in model::item { k } }
        \\  | ^~~~~~
        \\--
        \\query:1:1: error: 'solution' is reserved for the run's results; rename 'solution'
        \\  |
        \\1 | module solution { define mine(k: i64) { k in model::item } } output result { for k where k in model::item { k } }
        \\  | ^~~~~~
        \\--
        \\query:1:39: error: unknown relation 'take'
        \\  |
        \\1 | output result { for k where (k, _) in take { k } }
        \\  |                                       ^~~~
        \\help: did you mean 'model::take'?
        \\--
        \\query:1:34: error: unknown relation 'model::solution::status'
        \\  |
        \\1 | output result { for s where s in model::solution::status { s } }
        \\  |                                  ^~~~~
        \\help: did you mean 'solution::status'?
        \\--
        \\query:1:1: error: expressions may not declare decisions or requirements
        \\  |
        \\1 | choose extra -> (v: continuous); output result { for k where k in model::item { k } }
        \\  | ^~~~~~
        \\--
        \\The expression must declare an output, e.g. `output shipped { for (w, s) in model::ship { w, s, units: model::ship[w, s] } }`.
        \\--
        \\query:1:48: error: '_' stands for any value and cannot be declared
        \\  |
        \\1 | output result { for _ where 0 in model::item { _ } }
        \\  |                                                ^
        \\--
        \\query:1:54: error: '_' (any value) is only allowed in a membership test or external table pattern
        \\  |
        \\1 | output result { for k where k in model::item and k = _ { k } }
        \\  |                                                      ^
        \\--
        \\
    ).diff(err.written());
}

test "query exposes LP sensitivity, requirement status, and solver metrics" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model: [:0]const u8 =
        \\use std::{sum};
        \\define item(k: i64) { k in 0..2 }
        \\choose amount(k: i64) -> (v: continuous) { k in item }
        \\require minimum { forall k where k in item { exists v { (k, v) in amount and v >= 2.0 } } }
        \\require cap { exists t { t = sum { v for k, v where (k, v) in amount } and t <= 10.0 } }
        \\minimize total { sum { 3.0 * v for k, v where (k, v) in amount } }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    try std.testing.expect(try db.query(a, .{ .results = path }, .{ .model = model, .query =
        \\output minimum { for k, status, slack, price where (k, status) in solution::minimum::status and (k, slack) in solution::minimum::slack and (k, price) in solution::minimum::shadowPrice { k, status, slack, price } }
        \\output cap { for status, slack where status in solution::cap::status and slack in solution::cap::slack { status, slack } }
        \\output reducedCost { for k, r where (k, r) in solution::amount::reducedCost { k, r } }
        \\output metrics { for name where (name, _) in solution::metric { name } }
        \\output contribution { for objective, k, v where (objective, k, v) in solution::amount::contribution { objective, k, v } }
        \\output conflicts { for present where solution::cap::inConflict and present = true { present } }
    }, &out.writer, &err.writer));
    try std.testing.expectEqualStrings("", err.written());
    try snaptest.snap(@src(),
        \\minimum:
        \\k | status  | slack | price
        \\--+---------+-------+------
        \\0 | binding | 0     | 3
        \\1 | binding | 0     | 3
        \\(2 rows)
        \\
        \\cap:
        \\status | slack
        \\-------+------
        \\slack  | 6
        \\(1 row)
        \\
        \\reducedCost:
        \\k | r
        \\--+--
        \\0 | 0
        \\1 | 0
        \\(2 rows)
        \\
        \\metrics:
        \\name
        \\--------------------
        \\best_bound
        \\crossover_iterations
        \\ipm_iterations
        \\pdlp_iterations
        \\simplex_iterations
        \\solve_seconds
        \\(6 rows)
        \\
        \\contribution:
        \\objective | k | v
        \\----------+---+--
        \\total     | 0 | 6
        \\total     | 1 | 6
        \\(2 rows)
        \\
        \\conflicts:
        \\present
        \\-------
        \\(0 rows)
        \\
    ).diff(out.written());
}

test "query exposes the grounded terms and limits of requirements and the bounds of decisions" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model: [:0]const u8 =
        \\use std::{sum};
        \\define site { "a"; "b" }
        \\choose open(s: string) -> (v: binary) { s in site }
        \\choose ship(s: string) -> (q: continuous) { s in site and q >= 0.0 and q <= 50.0 }
        \\require cap { 2.0 * ship["a"] + ship["b"] <= 60.0 }
        \\require needOpen { forall s in site { open[s] >= 1 or ship[s] <= 0.0 } }
        \\maximize total { sum { ship[s] for s } - 5.0 * sum { open[s] for s } }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    try std.testing.expect(try db.query(a, .{ .results = path }, .{ .model = model, .query =
        \\output capTerm { for i, kind, d, keys, column, c where (i, kind, d, keys, column, c) in solution::cap::term { i, kind, d, keys, column, c } }
        \\output capLimit { for i, bound, limit where (i, bound, limit) in solution::cap::limit { i, bound, limit } }
        \\output needOpenTerm { for s, i, kind, d, keys, column, c where (s, i, kind, d, keys, column, c) in solution::needOpen::term and s = "a" { s, i, kind, d, keys, column, c } }
        \\output needOpenLimit { for s, i, bound, limit where (s, i, bound, limit) in solution::needOpen::limit and s = "a" { s, i, bound, limit } }
        \\output shipBound { for s, column, bound, limit where (s, column, bound, limit) in solution::ship::bound and s = "a" { s, column, bound, limit } }
    }, &out.writer, &err.writer));
    try std.testing.expectEqualStrings("", err.written());
    try snaptest.snap(@src(),
        \\capTerm:
        \\i | kind     | d    | keys | column | c
        \\--+----------+------+------+--------+--
        \\0 | decision | ship | "a"  | 0      | 2
        \\0 | decision | ship | "b"  | 0      | 1
        \\(2 rows)
        \\
        \\capLimit:
        \\i | bound | limit
        \\--+-------+------
        \\0 | upper | 60
        \\(1 row)
        \\
        \\needOpenTerm:
        \\s | i | kind     | d    | keys | column | c
        \\--+---+----------+------+------+--------+----------
        \\a | 0 | decision | open | "a"  | 0      | -30.00003
        \\a | 0 | decision | ship | "a"  | 0      | 1
        \\(2 rows)
        \\
        \\needOpenLimit:
        \\s | i | bound | limit
        \\--+---+-------+------
        \\a | 0 | upper | 0
        \\(1 row)
        \\
        \\shipBound:
        \\s | column | bound | limit
        \\--+--------+-------+------
        \\a | 0      | lower | 0
        \\a | 0      | upper | 50
        \\(2 rows)
        \\
    ).diff(out.written());
}

test "query lists model and solution relations with typed columns" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    try db.exec("CREATE TABLE sizes(k BIGINT, s DOUBLE); INSERT INTO sizes VALUES (0, 1.0), (1, 3.0), (2, 5.0)");
    const path = try db.solveAndSave(a, directory, query_model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    try std.testing.expect(try db.query(a, .{ .results = path }, .{ .model = query_model, .mode = .{ .list = &.{} } }, &out.writer, &err.writer));
    try std.testing.expectEqualStrings("", err.written());
    try snaptest.snap(@src(),
        \\model:: (`model::` may be omitted)
        \\   rows  relation  meaning
        \\      3  item(k: i64)  relation
        \\      3  size(k: i64, s: f64)  relation
        \\      3  take(k: i64, v: f64)  decision (binary) at its saved value
        \\      1  chosen(value: f64)  objective (maximize), one value
        \\
        \\solution::
        \\   rows  relation  meaning
        \\      1  solution::status(status: string)  solver status, e.g. "optimal"
        \\      1  solution::round(round: i64)  number of solves of the run
        \\      1  solution::objective(value: f64)  saved value of the selected objective
        \\      5  solution::metric(name: string, value: f64)  solver metrics: best_bound, mip_gap, solve_seconds, grounding_seconds, iterations, mip_nodes
        \\      0  solution::certificate(name: string, keys: string, bound: string, limit: f64, multiplier: f64)  LP infeasibility proof: comparison bounds whose weighted sum is contradictory (empty: feasible run)
        \\      5  solution::source(name: string, kind: string, line: i64, text: string)  first source line of every declaration in the saved model
        \\      -  solution::disconnected(name: string, keys: string, column: i64)  decision columns the solve cannot depend on: no constraint path to the selected objective, or in no comparison when there is none (computed when queried)
        \\      0  solution::constant(name: string, keys: string, satisfied: bool)  comparisons without decisions, and whether they hold
        \\      0  solution::emptyRequirement(name: string, keys: string)  requirement instances without comparisons
        \\      3  solution::checks(name: string, failures: i64)  assignment check failures: decisions (invalid or missing values), violated requirements, objective mismatch
        \\      0  solution::invalidDecision(name: string, keys: string, column: i64, value: f64, problem: string)  decision values outside their bounds or not integral
        \\      0  solution::violations(name: string, keys: string, slack: f64)  violated requirement instances and signed slack
        \\      -  solution::verificationFailures(id: i64, kind: string, name: string, keys: string, index: i64, excess: f64)  one row per primal verification failure; index is column, row or alternative root (computed when queried)
        \\      -  solution::indicators(requirement: string, keys: string, alternative: i64, column: i64, origin: string, controller: string, controllerKeys: string, activeWhen: bool, value: f64, active: bool, excess: f64)  logical alternatives, controlling binaries and excess as stated (computed when queried)
        \\      0  solution::solverWarnings(id: i64, round: i64, category: string, message: string, occurrences: i64)  solver warnings captured during optimization, grouped by round and message
        \\      -  solution::diagnosis(line: i64, text: string)  the infeasibility diagnosis as text: derivation or certificate, sources, next steps (computed when queried)
        \\      -  solution::iis(kind: string, name: string, keys: string, bound: string)  a minimal conflicting set of the LP relaxation; computed when queried, can take seconds (computed when queried)
        \\      0  solution::domainChange(change: string, kind: string, name: string, keys: string, column: i64)  instances added or removed relative to the --baseline run (empty: no --baseline run given)
        \\      3  solution::take::value(k: i64, v: f64)  saved value of each decision column
        \\      0  solution::take::reducedCost(k: i64, v: f64)  LP reduced cost of each decision column (empty: no LP duals saved (MIP or not optimal))
        \\      3  solution::take::contribution(objective: string, k: i64, v: f64)  coefficient times saved value of each decision column, per objective
        \\      6  solution::take::bound(k: i64, column: i64, bound: string, limit: f64)  finite bounds of each decision column in the solver model
        \\      1  solution::budget::slack(slack: f64)  tightest normalized slack; negative when violated
        \\      1  solution::budget::status(status: string)  "binding", "slack", or "violated"
        \\      1  solution::budget::comparison(index: i64, activity: f64, bound: string, limit: f64)  each grounded comparison's activity and finite bounds (normalized units)
        \\      3  solution::budget::term(index: i64, kind: string, decision: string, decisionKeys: string, column: i64, coefficient: f64)  each grounded comparison's terms: coefficient times a decision column (kind "decision") or the indicator of an alternative (kind "indicator")
        \\      1  solution::budget::limit(index: i64, bound: string, limit: f64)  each grounded comparison's finite bounds, as the solver model has them
        \\      0  solution::budget::shadowPrice(price: f64)  LP dual of single-comparison instances (empty: no LP duals saved (MIP or not optimal))
        \\      1  solution::budget::inConflict(value: bool)  instance takes part in the diagnosed conflict
        \\
    ).diff(out.written());
}

test "query explores a run by overview, relation names, and description" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    try db.exec("CREATE TABLE sizes(k BIGINT, s DOUBLE); INSERT INTO sizes VALUES (0, 1.0), (1, 3.0), (2, 5.0)");
    const path = try db.solveAndSave(a, directory, query_model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const modes = [_]run_query.Mode{ .overview, .{ .show = &.{ "take", "solution::budget::status" } }, .{ .describe = "size" } };
    for (modes) |mode| {
        try std.testing.expect(try db.query(a, .{ .results = path }, .{ .model = query_model, .model_path = "model.mica", .mode = mode }, &out.writer, &err.writer));
        try out.writer.writeAll("====\n");
    }
    try std.testing.expectEqualStrings("", err.written());
    // Solve time varies between runs.
    var stable: std.Io.Writer.Allocating = .init(a);
    defer stable.deinit();
    var lines = std.mem.splitScalar(u8, out.written(), '\n');
    while (lines.next()) |line| if (!std.mem.startsWith(u8, line, "Metrics:")) try stable.writer.print("{s}\n", .{line});
    try snaptest.snap(@src(),
        \\Status: optimal
        \\Objective: chosen = 2
        \\Decisions: 3 columns (take 3)
        \\Requirements: 1 instance of 1 declaration (budget 1): 0 violated, 1 binding, 0 slack
        \\
        \\Next:
        \\  mica query --list                             every relation with its row count
        \\  mica query model::take                        saved decision values
        \\  mica query solution::budget::status           binding, slack, or violated per instance
        \\  mica query --describe <relation>              columns, meaning, definition, first rows
        \\  mica query 'for s in solution::status { s }'  custom queries in Mica
        \\====
        \\model::take:
        \\k | v
        \\--+--
        \\0 | 1
        \\1 | 1
        \\2 | 0
        \\(3 rows)
        \\
        \\solution::budget::status:
        \\status
        \\-------
        \\binding
        \\(1 row)
        \\====
        \\model::size(k: i64, s: f64)
        \\  relation
        \\  rows: 3
        \\  defined at model.mica:3: define size(k: i64, s: f64) { @"duckdb://sizes"(k, s) }
        \\
        \\k | s
        \\--+--
        \\0 | 1
        \\1 | 3
        \\2 | 5
        \\(3 rows)
        \\====
        \\
        \\
    ).diff(stable.written());
}

test "query rejects unknown relation names with suggestions" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    try db.exec("CREATE TABLE sizes(k BIGINT, s DOUBLE); INSERT INTO sizes VALUES (0, 1.0), (1, 3.0), (2, 5.0)");
    const path = try db.solveAndSave(a, directory, query_model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    try std.testing.expect(!try db.query(a, .{ .results = path }, .{ .model = query_model, .mode = .{ .show = &.{"budget::stat"} } }, &out.writer, &err.writer));
    try snaptest.snap(@src(),
        \\Unknown relation `budget::stat`.
        \\Did you mean:
        \\  solution::status
        \\  solution::budget::status
        \\`mica query --list` lists every relation.
        \\
    ).diff(err.written());
}

test "query exposes structure, assignment checks, and sources as relations" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    // Coverage ranges over the candidates, so it has no (1, "night"); `spare` is unused.
    const model: [:0]const u8 =
        \\use std::{sum};
        \\define demand(day: i64, shift: string) { day in 0..2 and (shift = "day" or shift = "night") }
        \\define candidate(day: i64, shift: string) { (day, shift) in demand and not (day = 1 and shift = "night") }
        \\choose assigned(day: i64, shift: string) -> (v: binary) { (day, shift) in candidate }
        \\choose spare -> (v: continuous);
        \\require coverage { forall day, shift where (day, shift) in candidate and (day, shift) in demand { exists v { (day, shift, v) in assigned and v >= 1 } } }
        \\choose anchor -> (v: continuous);
        \\require fixed { exists v { v in anchor and 1 <= 2 } }
        \\minimize cost { sum { v for d, s, v where (d, s, v) in assigned } }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const names = [_][]const u8{ "solution::checks", "solution::disconnected", "solution::constant", "solution::emptyRequirement", "solution::invalidDecision" };
    const shown = try db.query(a, .{ .results = path }, .{ .model = model, .mode = .{ .show = &names } }, &out.writer, &err.writer);
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(shown);
    try std.testing.expect(try db.query(a, .{ .results = path }, .{ .model = model, .query =
        \\output source { for name, kind, line where (name, kind, line, _) in solution::source and kind != "relation" { name, kind, line } }
    }, &out.writer, &err.writer));
    try std.testing.expectEqualStrings("", err.written());
    try snaptest.snap(@src(),
        \\solution::checks:
        \\name         | failures
        \\-------------+---------
        \\decisions    | 0
        \\objective    | 0
        \\requirements | 0
        \\(3 rows)
        \\
        \\solution::disconnected:
        \\name   | keys | column
        \\-------+------+-------
        \\anchor |      | 0
        \\spare  |      | 0
        \\(2 rows)
        \\
        \\solution::constant:
        \\name | keys | satisfied
        \\-----+------+----------
        \\(0 rows)
        \\
        \\solution::emptyRequirement:
        \\name  | keys
        \\------+-----
        \\fixed | 
        \\(1 row)
        \\
        \\solution::invalidDecision:
        \\name | keys | column | value | problem
        \\-----+------+--------+-------+--------
        \\(0 rows)
        \\name     | kind        | line
        \\---------+-------------+-----
        \\anchor   | decision    | 7
        \\assigned | decision    | 4
        \\cost     | minimize    | 9
        \\coverage | requirement | 6
        \\fixed    | requirement | 8
        \\spare    | decision    | 5
        \\(6 rows)
        \\
    ).diff(out.written());
}

test "query compares instances against a baseline run" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    try temporary.dir.createDirPath(std.testing.io, "before");
    try temporary.dir.createDirPath(std.testing.io, "after");
    const before_directory = try temporary.dir.realPathFileAlloc(std.testing.io, "before", a);
    defer a.free(before_directory);
    const after_directory = try temporary.dir.realPathFileAlloc(std.testing.io, "after", a);
    defer a.free(after_directory);
    var db = try Harness.init();
    defer db.deinit();
    const before: [:0]const u8 =
        \\choose take(k: i64) -> (v: binary) { k in 0..2 }
        \\require one { forall k where k in 0..2 { exists v { (k, v) in take and v <= 1 } } }
    ;
    const after: [:0]const u8 =
        \\choose take(k: i64) -> (v: binary) { k in 1..3 }
        \\require one { forall k where k in 1..3 { exists v { (k, v) in take and v <= 1 } } }
    ;
    const baseline = try db.solveAndSave(a, before_directory, before);
    defer a.free(baseline);
    const path = try db.solveAndSave(a, after_directory, after);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const ok = try db.query(a, .{ .results = path, .baseline = baseline }, .{ .model = after, .mode = .{ .show = &.{"solution::domainChange"} } }, &out.writer, &err.writer);
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    try snaptest.snap(@src(),
        \\solution::domainChange:
        \\change  | kind        | name | keys | column
        \\--------+-------------+------+------+-------
        \\added   | decision    | take | 2    | 0
        \\added   | requirement | one  | 2    | 0
        \\removed | decision    | take | 0    | 0
        \\removed | requirement | one  | 0    | 0
        \\(4 rows)
        \\
    ).diff(out.written());
}

test "query prints the infeasibility diagnosis as text" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model: [:0]const u8 =
        \\choose x -> (v: continuous);
        \\require low { exists v { v in x and v >= 3.0 } }
        \\require high { exists v { v in x and v <= 1.0 } }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const ok = try db.query(a, .{ .results = path }, .{ .model = model, .model_path = "model.mica", .query = "output result { for line, text where (line, text) in solution::diagnosis { line, text } }", .format = .csv }, &out.writer, &err.writer);
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    try snaptest.snap(@src(),
        \\line,text
        \\1,Conflicting requirements and decision bounds:
        \\2,  Derivation by bound propagation (1 reductions in 1 group):
        \\3,  1. low [lower] implies x.v >= 3
        \\4,     low() [lower]: 3 <= (1 * x().v)
        \\5,       => x().v >= 3 (was -inf)
        \\6,  Contradiction: high() [upper]: (1 * x().v) <= 1
        \\7,"     the smallest achievable activity is 3, but the upper bound is 1 (short by 2)"
        \\8,
        \\9,Source for low():
        \\10,  model.mica:2
        \\11,require low { exists v { v in x and v >= 3.0 } }
        \\12,
        \\13,Source for high():
        \\14,  model.mica:3
        \\15,require high { exists v { v in x and v <= 1.0 } }
        \\16,
        \\17,Each step follows from the listed requirement and decision bounds; these requirements conflict even when integer decisions may take fractional values.
        \\18,The displayed conflict is not necessarily the only conflict.
        \\19,
        \\20,Next steps:
        \\21,  Check the data behind it: evaluate the `model::` data relations these requirements read.
        \\22,"  Decide what may give: soften requirements in a copy of the model, e.g. `low`, `high`; see ""Soft requirements"" in `mica docs --full`."
        \\
    ).diff(out.written());
}

test "query exposes the conflict and certificate of an infeasible run" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    // Each agent's load 3 exceeds its capacity 2, but one must cover the task.
    const model: [:0]const u8 =
        \\use std::{sum};
        \\define agent(a: i64) { a in 0..3 }
        \\choose assign(a: i64) -> (v: binary) { a in agent }
        \\require capacity { forall a where a in agent { exists v { (a, v) in assign and 3*v <= 2 } } }
        \\require cover { exists t { t = sum { v for a, v where (a, v) in assign } and t >= 1 } }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const ok = try db.query(a, .{ .results = path }, .{ .model = model, .query =
        \\output status { for s where s in solution::status { s } }
        \\output capacity { for agent where agent in solution::capacity::inConflict { agent } }
        \\output cover { for present where solution::cover::inConflict and present = true { present } }
        \\output certificate { for name, keys, bound, limit, weight where (name, keys, bound, limit, weight) in solution::certificate { name, keys, bound, limit, weight } }
        \\output assigned { for agent where (agent, _) in model::assign { agent } }
    }, &out.writer, &err.writer);
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    try snaptest.snap(@src(),
        \\status:
        \\s
        \\----------
        \\infeasible
        \\(1 row)
        \\
        \\capacity:
        \\agent
        \\-----
        \\0
        \\1
        \\2
        \\(3 rows)
        \\
        \\cover:
        \\present
        \\-------
        \\true
        \\(1 row)
        \\
        \\certificate:
        \\name | keys | bound | limit | weight
        \\-----+------+-------+-------+-------
        \\(0 rows)
        \\
        \\assigned:
        \\agent
        \\-----
        \\(0 rows)
        \\
    ).diff(out.written());
}

test "query reads the run's input snapshot and diagnoses maximizing models" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    // The budget needs 100 but all items together reach only 1+3+5=9, so the
    // diagnosis is the same even though the objective maximizes.
    const model: [:0]const u8 =
        \\use std::{sum};
        \\define item(k: i64) { @"duckdb://sizes"(k, _) }
        \\choose take(k: i64) -> (v: binary) { k in item }
        \\require budget { exists t { t = sum { s * v for k, v, s where (k, v) in take and @"duckdb://sizes"(k, s) } and t >= 100.0 } }
        \\maximize chosen { sum { v for k, v where (k, v) in take } }
    ;
    const path = blk: {
        var db = try Harness.init();
        defer db.deinit();
        try db.exec("CREATE TABLE sizes(k BIGINT, s DOUBLE); INSERT INTO sizes VALUES (0, 1.0), (1, 3.0), (2, 5.0)");
        break :blk try db.solveAndSave(a, directory, model);
    };
    defer a.free(path);
    // The input database is gone; the query reads `mica.db`.
    var db = try Harness.init();
    defer db.deinit();
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const ok = try db.query(a, .{ .results = path }, .{ .model = model, .query =
        \\output taken { for k where (k, _) in model::take { k } }
        \\output conflict { for present where solution::budget::inConflict and present = true { present } }
        \\output certificate { for name, bound, limit where (name, _, bound, limit, _) in solution::certificate { name, bound, limit } }
    }, &out.writer, &err.writer);
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    try snaptest.snap(@src(),
        \\taken:
        \\k
        \\-
        \\(0 rows)
        \\
        \\conflict:
        \\present
        \\-------
        \\true
        \\(1 row)
        \\
        \\certificate:
        \\name | bound | limit
        \\-----+-------+------
        \\(0 rows)
        \\
    ).diff(out.written());
}

test "the LP certificate sums capacity against demand" {
    const a = std.testing.allocator;
    // Each region has two facilities for 25 customers needing 1. Region 0's
    // capacity 2 * 10 is 5 short; region 1 is too when its capacity is 10.
    // Propagation cannot add rows up; the certificate does.
    const template =
        \\use std::{{sum}};
        \\define facility(r: i64, f: i64) {{ exists k {{ r in 0..3 and k in 0..2 and f = r * 2 + k }} }}
        \\define customer(c: i64) -> (r: i64) {{ exists k {{ r in 0..3 and k in 0..25 and c = r * 25 + k }} }}
        \\define capacity(f: i64) -> (cap: f64) {{ exists r {{ (r, f) in facility and ((r = 0 and cap = 10.0) or (r = 1 and cap = {d}.0) or (r = 2 and cap = 20.0)) }} }}
        \\choose ship(f: i64, c: i64) -> (x: continuous) {{ exists r {{ (r, f) in facility and (c, r) in customer }} }}
        \\require nonnegative {{ forall f, c where (f, c, _) in ship {{ exists x {{ (f, c, x) in ship and x >= 0.0 }} }} }}
        \\require supply {{ forall f where (f, _) in capacity {{ exists cap {{ (f, cap) in capacity and sum {{ x for c, x where (f, c, x) in ship }} <= cap }} }} }}
        \\require demand {{ forall c in customer {{ sum {{ x for f, x where (f, c, x) in ship }} >= 1.0 }} }}
    ;
    for ([_]struct { capacity: u32, expected: []const u8 }{
        .{ .capacity = 20, .expected = "  supply [upper]: 2 instances, bounds sum to 20, allowed at most" },
        .{ .capacity = 10, .expected = "Together: needed at least 25, but at most 20 is possible (short by 5)." },
    }) |case| {
        var temporary = std.testing.tmpDir(.{});
        defer temporary.cleanup();
        const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
        defer a.free(directory);
        var db = try Harness.init();
        defer db.deinit();
        const source = try std.fmt.allocPrintSentinel(a, template, .{case.capacity}, 0);
        defer a.free(source);
        const path = try db.solveAndSave(a, directory, source);
        defer a.free(path);
        // Through `query`, from the certificate saved with the run.
        const report = try db.show(a, path, source, &.{ "solution::diagnosis", "solution::certificate" });
        defer a.free(report);
        try std.testing.expect(std.mem.indexOf(u8, report, case.expected) != null);
        try std.testing.expect(std.mem.indexOf(u8, report, "| upper | 10    | ") != null);
    }
}

test "query computes a minimal conflicting set only when asked" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    // Two units are needed but one is allowed; `spare` and its bound are not
    // part of the conflict, and the certificate step finds it first.
    const source: [:0]const u8 =
        \\use std::{sum};
        \\choose x(k: i64) -> (v: continuous) { k in 0..2 }
        \\choose spare -> (v: continuous);
        \\require nonnegative { forall k where (k, _) in x { exists v { (k, v) in x and v >= 0.0 } } }
        \\require need { exists t { t = sum { v for k, v where (k, v) in x } and t >= 2.0 } }
        \\require cap { exists t { t = sum { v for k, v where (k, v) in x } and t <= 1.0 } }
        \\require loose { exists v { v in spare and v <= 5.0 } }
    ;
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    const text = try db.show(a, path, source, &.{"solution::iis"});
    defer a.free(text);
    try snaptest.snap(@src(),
        \\solution::iis:
        \\kind        | name | keys | bound
        \\------------+------+------+------
        \\requirement | cap  |      | upper
        \\requirement | need |      | lower
        \\(2 rows)
        \\
    ).diff(text);
}

test "literal rows feed a solve and an query expression" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model: [:0]const u8 =
        \\use std::{sum};
        \\define prices { (1, 5.0); (2, 7.5); (3, -1.0) }
        \\define price(item: i64, cost: f64) { (item, cost) in prices and cost > 0.0 }
        \\choose buy(i: i64) -> (n: integer) { (i, _) in price }
        \\require some { forall i where (i, _) in buy { exists n { (i, n) in buy and n >= 1 } } }
        \\minimize total { sum { c * n for i, n, c where (i, n) in buy and (i, c) in price } }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const ok = try db.query(a, .{ .results = path }, .{ .model = model, .query =
        \\output bought { for item, n where (item, n) in model::buy { item, n } }
        \\output total { for t where t in model::total { t } }
        \\output extra { for item where (exists c { (item, c) in model::prices }) and not (item, _) in model::price { item } }
    }, &out.writer, &err.writer);
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    try snaptest.snap(@src(),
        \\bought:
        \\item | n
        \\-----+--
        \\1    | 1
        \\2    | 1
        \\(2 rows)
        \\
        \\total:
        \\t
        \\----
        \\12.5
        \\(1 row)
        \\
        \\extra:
        \\item
        \\----
        \\3
        \\(1 row)
        \\
    ).diff(out.written());
}

test "a sparse lookup joins within its branch of `or`, takes a default, and a sum equals a decision" {
    // "west" is a valid site, but has no plant.
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model: [:0]const u8 =
        \\use std::{sum, min};
        \\entity Plant(id: string) { capacity: f64 }
        \\define Plant { ("north", 120.0); ("south", 90.0) }
        \\define site(s: string) { "north"; "south"; "west" }
        \\define cap(s: string) -> (c: f64) { exists p in Plant { s = p.id and c = p.capacity } }
        \\define wanted(s: string) { s in site and (s = "west" or cap[s] > 100.0) }
        \\define unwanted(s: string) { s in site and not (cap[s] > 100.0) }
        \\define room(s: string, c: f64) { s in site and c = cap[s] orelse 0.0 }
        \\define least(c: f64) { c = min { x for s, x where s in site and s != "north" and x = cap[s] orelse -1.0 } orelse -2.0 }
        \\define none(c: f64) { c = min { x for s, x where s in site and s = "west" and x = cap[s] } orelse -1.0 }
        \\choose make(p: Plant) -> (units: continuous) { exists c { (p, c) in Plant and units >= 0.0 and units <= c } }
        \\choose total -> (t: continuous);
        \\require sums { exists t { t in total and t = sum { u for p, u where (p, u) in make } } }
        \\maximize all { total }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const ok = try db.query(a, .{ .results = path }, .{ .model = model, .query =
        \\output wanted { for s where s in model::wanted { s } }
        \\output unwanted { for s where s in model::unwanted { s } }
        \\output room { for s, c where (s, c) in model::room { s, c } }
        \\output total { for t where t in model::total { t } }
        \\output least { for c, d where c in model::least and d in model::none { c, d } }
    }, &out.writer, &err.writer);
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    try snaptest.snap(@src(),
        \\wanted:
        \\s
        \\-----
        \\north
        \\west
        \\(2 rows)
        \\
        \\unwanted:
        \\s
        \\-----
        \\south
        \\west
        \\(2 rows)
        \\
        \\room:
        \\s     | c
        \\------+----
        \\north | 120
        \\south | 90
        \\west  | 0
        \\(3 rows)
        \\
        \\total:
        \\t
        \\---
        \\210
        \\(1 row)
        \\
        \\least:
        \\c  | d
        \\---+---
        \\-1 | -1
        \\(1 row)
        \\
    ).diff(out.written());
}

test "a saved decision's keys keep their entity types in a query" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    // Both entities have `cpu`, so `j.cpu` needs `j`'s type from `assign`.
    const model: [:0]const u8 =
        \\use std::{sum};
        \\entity Machine(id: string) { cpu: f64 }
        \\entity Job(id: string) { cpu: f64 }
        \\define Machine { ("m1", 8.0); ("m2", 4.0) }
        \\define Job { ("a", 3.0); ("b", 2.0) }
        \\choose assign(j: Job, m: Machine) -> (x: binary) { (j, _) in Job and (m, _) in Machine }
        \\require placed { forall j where (j, _) in Job { exists n { n = sum { x for m, x where (j, m, x) in assign } and n = 1 } } }
        \\define used(m: Machine) -> (total: f64) { (m, _) in Machine and total = sum { j.cpu * x for j, x where (j, m, x) in assign } }
        \\require fits { forall m where (m, _) in Machine { exists total { (m, total) in used and total <= m.cpu } } }
        \\minimize onM2 { used["m2"] }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const ok = try db.query(a, .{ .results = path }, .{ .model = model, .query =
        \\output used { for m, total where (m, total) in model::used { m, total } }
    }, &out.writer, &err.writer);
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    try snaptest.snap(@src(),
        \\m  | total
        \\---+------
        \\m1 | 5
        \\m2 | 0
        \\(2 rows)
        \\
    ).diff(out.written());
}

test "output aggregates check the declared domain, including through a definition" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model: [:0]const u8 =
        \\define item { 1; 2; 3 }
        \\define cost(k: i64) -> (v: i64) { (1, 5); (2, 4) }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    const total = "std::sum { model::cost[k] for k in model::item }";
    {
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        var err: std.Io.Writer.Allocating = .init(a);
        defer err.deinit();
        const ok = try db.query(a, .{ .results = path }, .{ .model = model, .format = .csv, .query =
            \\use std::{sum, min};
            \\define works { (1, "A"); (1, "B"); (2, "B") }
            \\define extra(k: i64) -> i64 { (3, 5) }
            \\define contribution(k in model::item) -> i64 {
            \\    if k = 3 { extra[k] } else { model::cost[k] }
            \\}
            \\output result {
            \\    direct: sum { if k = 3 { extra[k] } else { model::cost[k] } for k in model::item },
            \\    keyed: sum { contribution[k] for k },
            \\    employees: sum { model::cost[k] for k where (k, _) in works },
            \\    projects: sum { model::cost[k] for k, p where (k, p) in works },
            \\    nested: sum { sum { model::cost[j] for j where j = k } for k in model::item where k < 3 },
            \\    sparse: sum { model::cost[k] for k },
            \\    fallback: sum { min { model::cost[j] for j where j > k } orelse k for k in model::item }
            \\}
        }, &out.writer, &err.writer);
        try std.testing.expectEqualStrings("", err.written());
        try std.testing.expect(ok);
        try snaptest.snap(@src(),
            \\direct,keyed,employees,projects,nested,sparse,fallback
            \\14,14,9,14,9,9,9
            \\
        ).diff(out.written());
    }
    {
        // The same absent read is needed by two bindings. Count the
        // missing contributions, not the distinct lookup arguments.
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        var err: std.Io.Writer.Allocating = .init(a);
        defer err.deinit();
        const ok = try db.query(a, .{ .results = path }, .{ .model = model, .query =
            \\output result { t: std::sum { model::cost[3] + model::cost[k] for k in model::item where k < 3 } }
        }, &out.writer, &err.writer);
        try std.testing.expect(!ok);
        try std.testing.expectEqual(1, std.mem.count(u8, err.written(), "has no row for 2 keys"));
    }
    {
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        var err: std.Io.Writer.Allocating = .init(a);
        defer err.deinit();
        const ok = try db.query(a, .{ .results = path }, .{ .model = model, .format = .csv, .query =
            \\define fee -> i64 { 5 }
            \\output result {
            \\    for i in model::item where std::count { for k in model::item } = 3 {
            \\        i,
            \\        amount: if model::cost[i] > 0 and std::sum { model::cost[j] for j } > 0 {
            \\            (fee orelse 2) * 3
            \\        } else { fee orelse (2 * 3) }
            \\    }
            \\}
        }, &out.writer, &err.writer);
        try std.testing.expectEqualStrings("", err.written());
        try std.testing.expect(ok);
        try snaptest.snap(@src(),
            \\i,amount
            \\1,15
            \\2,15
            \\3,5
            \\
        ).diff(out.written());
    }
    for ([_][:0]const u8{
        "output result { t: " ++ total ++ " }",
        "define total -> i64 { " ++ total ++ " } output result { t: total }",
    }) |query| {
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        var err: std.Io.Writer.Allocating = .init(a);
        defer err.deinit();
        const ok = try db.query(a, .{ .results = path }, .{ .model = model, .query = query }, &out.writer, &err.writer);
        try std.testing.expect(!ok);
        try std.testing.expect(std.mem.indexOf(u8, err.written(), "has no row for 1 key the aggregate's `in` or `where` ranges, e.g. 3") != null);
        try std.testing.expectEqualStrings("", out.written());
    }
}

test "local formulas constrain decisions only at their uses" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(a,
        \\choose x -> (v: continuous) {
        \\    let unused = v >= 10.0;
        \\    let lower = v >= 3.0;
        \\    lower
        \\}
        \\choose y -> continuous;
        \\require floor { let enough = y >= 2.0; enough }
        \\minimize cost { x + y }
    );
    defer model.deinit();
    var values: [2]f64 = undefined;
    const result = try solve(a, &model, &values);
    try std.testing.expectEqual(c.kHighsModelStatusOptimal, result.status);
    try std.testing.expectEqual(@as(f64, 5), result.objective.?);
}

test "local domains project sets and correlated reductions agree with quantified predicates" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model: [:0]const u8 =
        \\define item { 0; 1; 2 }
        \\define price(i: i64) -> i64 { (1, 5); (2, 5) }
        \\define rate(i: i64, j: i64) -> i64 { (1, 2, 3); (2, 1, 4); (0, 1, 8) }
        \\expect inferred {
        \\    let prices = { price[i] for i };
        \\    let costs = {
        \\        let cost = price[i] * rate[i, j];
        \\        let high = cost > 15;
        \\        i, j, cost for i, j where high
        \\    };
        \\    std::count { for v in prices } = 1 and
        \\    std::sum { price[i] for i } = 10 and
        \\    std::count { for (k, v) in { i, price[i] for i } } = 2 and
        \\    std::sum { v for (a, b, v) in costs } = 20
        \\}
        \\entity Slot(day: i64, hour: i64);
        \\define Slot { (1, 2); (1, 3) }
        \\expect inlineKeys {
        \\    std::sum { k.hour for k in { let keyPair = s; keyPair for s in Slot } } = 5
        \\}
        \\expect substitution {
        \\    let items = item;
        \\    let indices = 0..3;
        \\    let same = forall i in indices { i in items };
        \\    same and std::count { for p in { price[j] for j in items } } = 1 and
        \\    std::sum { let paid = price[k] > 0; k for k in items where paid } = 3
        \\}
        \\entity Product(id: i64) { stock: i64 }
        \\define Product { (1, 3); (2, 0) }
        \\define available -> i64 {
        \\    let stocked = { p for p in Product where p.stock > 0 };
        \\    std::sum { q.stock for q in stocked }
        \\}
        \\define nested(i in item) -> i64 {
        \\    let later = { x for x in item where x > i };
        \\    std::sum { std::sum { z for z in later where z > y } for y in later }
        \\}
        \\expect byKey {
        \\    forall i in item { i = std::sum { j for j in item where j = i } }
        \\}
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const ok = try db.query(a, .{ .results = path }, .{ .model = model, .format = .csv, .query =
        \\output result {
        \\    for i in model::item {
        \\        let keys = { x for x in model::item where x >= i };
        \\        let pairs = { y, model::price[y] for y in keys };
        \\        let prices = { v for (k, v) in pairs };
        \\        let later = { n for n in keys where n > i };
        \\        i, stocked: model::available, nested: model::nested[i],
        \\        distinct: std::count { for p in prices },
        \\        total: std::sum { v for (k, v) in pairs },
        \\        covered: if forall j in keys { model::price[j] > 0 } { true } else { false },
        \\        dual: if not exists j in keys { not model::price[j] > 0 } { true } else { false },
        \\        missing: std::count { for j in keys where not exists v { (j, v) in pairs } },
        \\        all: if forall j in later { not std::count { for k in keys where k = j } = 0 } { true } else { false },
        \\        any: if exists j in later { j in keys } { true } else { false },
        \\        check: if std::sum { j for j in later } > 0 or i = 2 { true } else { false }
        \\    }
        \\}
    }, &out.writer, &err.writer);
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    try snaptest.snap(@src(),
        \\i,stocked,nested,distinct,total,covered,dual,missing,all,any,check
        \\0,3,2,1,10,false,false,1,true,true,true
        \\1,3,0,1,10,true,true,0,true,true,true
        \\2,3,0,1,5,true,true,0,true,false,true
        \\
    ).diff(out.written());
}

test "saved queries enforce the integrity checks of reachable expressions" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model: [:0]const u8 =
        \\define item { 0; 1 }
        \\entity Product(id: i64) { stock: i64 }
        \\define Product { (1, 3) }
        \\define price(i: i64) -> i64 { (1, 5) }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    inline for (.{
        .{ "output o { for i in model::item { i, stock: (i as model::Product).stock } }", "not a key of it" },
        .{ "output o { value: if forall i in model::item { std::sum { model::price[j] for j where j=i } > 0 } { 1 } else { 0 } }", "has no row for 1 key" },
        .{ "define bad(p: model::Product) { 0 } output o { for p in bad { p } }", "not a key of 'model::Product'" },
        .{ "define bad(i:i64) -> i64 { (1,2); (1,3) } output o { v: bad[1] }", "two rows with key" },
    }) |case| {
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        var err: std.Io.Writer.Allocating = .init(a);
        defer err.deinit();
        const ok = try db.query(a, .{ .results = path }, .{ .model = model, .query = case[0] }, &out.writer, &err.writer);
        try std.testing.expect(!ok);
        if (std.mem.count(u8, err.written(), case[1]) != 1) {
            std.debug.print("{s}\n", .{err.written()});
            return error.UnexpectedDiagnostic;
        }
    }
}

test "local let reads follow their uses through guards, defaults and aggregates" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model: [:0]const u8 =
        \\define item { 0; 1 }
        \\define regular(i: i64) -> i64 { (0, 10) }
        \\define sale(i: i64) -> i64 { (1, 5) }
        \\define pair(i: i64) -> (price: i64, units: i64) { (1, 5, 3) }
        \\define price(i in item) -> i64 {
        \\    let normal = regular[i];
        \\    let special = sale[i];
        \\    let unused = sale[1 / 0];
        \\    let ignored = std::sum { sale[j] for j in item };
        \\    if special = 5 { special } else { normal }
        \\}
        \\define ordinary(i: i64) {
        \\    let s = sale[i];
        \\    let discounted = s = 5;
        \\    let alias = discounted;
        \\    i in item and not alias
        \\}
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    const ok = try db.query(a, .{ .results = path }, .{ .model = model, .format = .csv, .query =
        \\output result {
        \\    for i in model::item {
        \\        let s = model::sale[i];
        \\        let r = model::pair[i];
        \\        let (p, n) = model::pair[i];
        \\        let amount = p * n;
        \\        let total = std::sum { model::sale[j] for j where j = i };
        \\        i, price: model::price[i], ordinary: if i in model::ordinary { true } else { false },
        \\        chosen: s orelse model::regular[i],
        \\        row: if i = 1 { r.price * r.units } else { 0 },
        \\        parts: if i = 1 { amount + amount } else { 0 },
        \\        units: n orelse 0, reduced: if i = 1 { total } else { 0 }
        \\    }
        \\}
    }, &out.writer, &err.writer);
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    try snaptest.snap(@src(),
        \\i,price,ordinary,chosen,row,parts,units,reduced
        \\0,10,true,10,0,0,0,0
        \\1,5,false,5,15,30,3,5
        \\
    ).diff(out.written());
}

test "if and orelse restrict reads, partial operations and coverage to selected bindings" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model: [:0]const u8 =
        \\define item { 0; 1 }
        \\define primary(i: i64) -> i64 { (1, 5) }
        \\define backup(i: i64) -> i64 { (0, 10) }
        \\define nested(i: i64) -> i64 {
        \\    if i = 1 { primary[i] } else { if i = 1 { 1 / 0 } else { backup[i] } }
        \\}
        \\define fallback(i in item) -> i64 { primary[i] orelse backup[i] }
        \\define called(i: i64) -> (v: i64) { i in item and v = primary[i] orelse backup[i] }
        \\define least(i in item) -> i64 {
        \\    std::min { j for j in item where j = i and j = 1 } orelse backup[i]
        \\}
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    {
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        var err: std.Io.Writer.Allocating = .init(a);
        defer err.deinit();
        const ok = try db.query(a, .{ .results = path }, .{ .model = model, .format = .csv, .query =
            \\output result {
            \\    for i in model::item {
            \\        i, nested: model::nested[i], fallback: model::fallback[i],
            \\        called: model::called[i], least: model::least[i],
            \\        safe: if i = 0 { 1 / (i - 1) } else { 1 / i },
            \\        key: model::primary[i] orelse model::backup[0 / (i - 1)],
            \\        reduced: model::primary[i] orelse std::sum { model::backup[j] for j where j = i },
            \\        total: if i = 1 { std::sum { model::primary[j] for j where j = i } } else { 0 }
            \\    }
            \\}
        }, &out.writer, &err.writer);
        try std.testing.expectEqualStrings("", err.written());
        try std.testing.expect(ok);
        try snaptest.snap(@src(),
            \\i,nested,fallback,called,least,safe,key,reduced,total
            \\0,10,10,10,10,-1,10,10,0
            \\1,5,5,5,1,1,5,5,5
            \\
        ).diff(out.written());
    }
    {
        // A nonempty domain with no projected rows is incomplete, not empty.
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        var err: std.Io.Writer.Allocating = .init(a);
        defer err.deinit();
        const ok = try db.query(a, .{ .results = path }, .{ .model = model, .query =
            \\output result { for i in model::item {
            \\    i, v: std::min { model::primary[j] for j where j = i } orelse model::backup[i]
            \\} }
        }, &out.writer, &err.writer);
        try std.testing.expect(!ok);
        try std.testing.expectEqual(1, std.mem.count(u8, err.written(), "has no row for 1 key"));
    }
    inline for (.{ "if i = 0 { 1 / i } else { 5 }", "model::primary[i] orelse (1 / i)" }) |expr| {
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        var err: std.Io.Writer.Allocating = .init(a);
        defer err.deinit();
        const ok = try db.query(a, .{ .results = path }, .{ .model = model, .format = .csv, .query = "output result { for i in model::item { i, v: " ++ expr ++ " } }" }, &out.writer, &err.writer);
        try std.testing.expect(!ok);
        try std.testing.expectEqualStrings("i,v\n1,5\n", out.written());
        try std.testing.expectEqual(1, std.mem.count(u8, err.written(), "'/' has no result for 1 row"));
    }
}

test "an output reports operations without a result, as an error" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model: [:0]const u8 =
        \\use std::{sum};
        \\define cap { (1, 8.0); (2, 0.0) }
        \\define ratio(i: i64, r: f64) { exists c { (i, c) in cap and r = 4.0 / c } }
        \\choose x(i: i64) -> (v: continuous) { (i, _) in cap and v >= 0.0 and v <= 1.0 }
        \\maximize all { sum { v for i, v where (i, v) in x } }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(a);
    defer err.deinit();
    // The model's `ratio` and the expression's own subtraction.
    const ok = try db.query(a, .{ .results = path }, .{ .model = model, .format = .csv, .query =
        \\use std::{count};
        \\output result { for i, r, n where ((i, r) in model::ratio and n = count { for j where (j, _) in model::cap } - 3) { i, r, n } }
    }, &out.writer, &err.writer);
    try out.writer.print("ok {}\n{s}", .{ ok, err.written() });
    try snaptest.snap(@src(),
        \\i,r,n
        \\ok false
        \\model.mica:3:69: error: '/' has no result for 1 row of 'ratio' (division by zero, overflow, or a non-finite float)
        \\  |
        \\3 | define ratio(i: i64, r: f64) { exists c { (i, c) in cap and r = 4.0 / c } }
        \\  |                                                                     ^
        \\query:2:110: error: '-' has no result for 1 row of 'result' (overflow or a non-finite float)
        \\  |
        \\2 | output result { for i, r, n where ((i, r) in model::ratio and n = count { for j where (j, _) in model::cap } - 3) { i, r, n } }
        \\  |                                                                                                              ^
        \\Rows are missing above: operations without a result are errors; guard them (e.g. `c != 0.0 and r = l / c`).
        \\
    ).diff(out.written());
}

test "removes and updates that match no row keep their relations, which a run counts" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const compiled = try db.compile(a,
        \\use std::{sum};
        \\module data { define site(s: string) -> (c: f64) { ("a", 10.0); ("b", 5.0) } }
        \\choose x(s: string) -> (v: continuous) { exists c { (s, c) in data::site and v >= 0.0 and v <= c } }
        \\maximize all { sum { v for s, v where (s, v) in x } }
        \\remove data::site(s, _) { s = "z" }
        \\remove data::site(s, c) { c > 7.0 }
        \\update data::site(s, c) { s = "bb" and c = 1.0 }
        \\update data::site(s, c) { s = "b" and c = 1.0 }
    );
    var grounding = try Grounding.init(a);
    defer grounding.deinit();
    var snapshot: DatabaseFile = undefined;
    var state = try compiled.evaluate(a, directory, &snapshot, &grounding, null);
    defer snapshot.deinit();
    defer state.deinit(a);
    var out: std.Io.Writer.Allocating = .init(a);
    defer out.deinit();
    for (compiled.air.selections) |selection| {
        try out.writer.print("{t} of {s} at line {d}: {d} rows\n", .{ selection.kind, compiled.plan.relations[selection.target].name, selection.location.line, state.relations[selection.relation].row_count });
    }
    try snaptest.snap(@src(),
        \\remove of data::site at line 4: 0 rows
        \\remove of data::site at line 5: 1 rows
        \\update of data::site at line 6: 0 rows
        \\update of data::site at line 7: 1 rows
        \\
    ).diff(out.written());
}

test "a what-if reports the requirement instances its changes drop" {
    const a = std.testing.allocator;
    const model =
        \\module data { define site { ("a", 10.0); ("b", 5.0); ("c", 3.0) } }
        \\module plan {
        \\    use data;
        \\    define open(s: string) { exists c { (s, c) in data::site and c > 1.0 } }
        \\    choose x(s: string) -> (v: continuous) { exists c { (s, c) in data::site and v >= 0.0 } }
        \\    require cap { forall s where (s, _) in data::site { exists c, v { (s, c) in data::site and (s, v) in x and v <= c } } }
        \\    require used { forall s where s in open { exists v { (s, v) in x and v >= 1.0 } } }
        \\}
        \\
    ;
    var db = try Harness.init();
    defer db.deinit();
    var report: std.Io.Writer.Allocating = .init(a);
    defer report.deinit();
    // A removed row drops instances; a row replaced drops none, unless the
    // new row fails a filter on the way (`open` requires c > 1.0).
    for ([_][]const u8{
        \\remove data::site(s, _) { s = "a" or s = "b" }
        ,
        \\remove data::site(s, _) { s = "a" }
        \\insert data::site { ("a", 7.0) }
        ,
        \\remove data::site(s, _) { s = "c" }
        \\insert data::site { ("c", 0.5) }
        ,
        // A derived relation: only what reads it changes.
        \\remove plan::open(s) { s = "b" }
        ,
    }) |what_if| {
        const source = try std.mem.concatWithSentinel(a, u8, &.{ model, what_if }, 0);
        defer a.free(source);
        var grounded = try db.ground(a, source);
        defer grounded.deinit();
        try report.writer.print("{d} drops\n", .{grounded.drops.len});
        for (grounded.drops) |drop| {
            try report.writer.print("{s} by {s}: {t} {d}", .{ drop.requirement, drop.changed, drop.kind, drop.count });
            for (drop.samples) |keys| try report.writer.print(" {s}", .{keys[0].string});
            try report.writer.writeAll("\n");
        }
    }
    // `used` reads the sites through `open`, evaluated again without changes.
    try snaptest.snap(@src(),
        \\2 drops
        \\plan::cap by data::site: instances 2 a b
        \\plan::used by data::site: instances 2 a b
        \\0 drops
        \\1 drops
        \\plan::used by data::site: instances 1 c
        \\1 drops
        \\plan::used by plan::open: instances 1 b
        \\
    ).diff(report.written());
}

test "a requirement over an empty aggregate group keeps its instance" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    var model = try db.ground(a, "use std::{sum}; define demand(k: i64) -> (n: f64) { k in 0..2 and n=1.0 } " ++
        "choose x(k: i64) -> (v: binary) { k=0 } " ++
        "define coverage(k: i64,total: f64) { (k, _) in demand and total = sum { v for v where (k,v) in x } } " ++
        "require cover { forall k where (k, _) in demand { exists n,total { (k,n) in demand and (k,total) in coverage and total=n } } }");
    defer model.deinit();
    try std.testing.expectEqual(@as(usize, 2), countRoots(&model, "cover"));
}

test "an instance whose body data has no row is false, and the diagnosis names it" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    try db.exec("CREATE TABLE stores(id BIGINT); INSERT INTO stores VALUES (1),(2),(3)");
    // Every store is an instance; store 3 has no route, so its body has no
    // witness and no assignment satisfies it.
    const source: [:0]const u8 =
        \\define store(s: i64) { @"duckdb://stores"(s) }
        \\define route { (10, 1); (11, 2) }
        \\choose ship(w: i64, s: i64) -> (x: continuous) { (w, s) in route and x >= 0.0 }
        \\require served { forall s where s in store { exists w, x { (w, s) in route and (w, s, x) in ship and x >= 1.0 } } }
    ;
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    const relations = try db.show(a, path, source, &.{ "solution::status", "solution::constant", "solution::served::inConflict" });
    defer a.free(relations);
    const text = try db.diagnose(a, path);
    defer a.free(text);
    const combined = try std.mem.concat(a, u8, &.{ relations, "\n", text });
    defer a.free(combined);
    try snaptest.snap(@src(),
        \\solution::status:
        \\status
        \\----------
        \\infeasible
        \\(1 row)
        \\
        \\solution::constant:
        \\name   | keys | satisfied
        \\-------+------+----------
        \\served | 3    | false
        \\(1 row)
        \\
        \\solution::served::inConflict:
        \\s
        \\-
        \\3
        \\(1 row)
        \\
        \\Conflicting requirements and decision bounds:
        \\  served(s=3) [constant contradiction]: 1 <= 0
        \\
        \\Source for served(s=3):
        \\  model.mica:4
        \\require served { forall s where s in store { exists w, x { (w, s) in route and (w, s, x) in ship and x >= 1.0 } } }
        \\
        \\A constant requirement is false, independently of any decisions.
        \\
        \\Next steps:
        \\  Check the data behind it: evaluate the `model::` data relations these requirements read.
        \\  Decide what may give: soften requirements in a copy of the model, e.g. `served`; see "Soft requirements" in `mica docs --full`.
        \\
    ).diff(combined);
}

test "a headless requirement's status relation has the forall variables as columns" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    // Machine "b" fails the filter, so it has no instance.
    const source: [:0]const u8 =
        \\use std::{sum};
        \\define machine { ("a", 4.0); ("b", 0.0); ("c", 6.0) }
        \\choose usage(m: string) -> (u: continuous) { (m, _) in machine and u >= 0.0 and u <= 5.0 }
        \\require capacity { forall m, cap where (m, cap) in machine and cap > 0.0 { exists u { (m, u) in usage and u <= cap } } }
        \\maximize total { sum { u for m, u where (m, u) in usage } }
    ;
    const path = try db.solveAndSave(a, directory, source);
    defer a.free(path);
    const text = try db.show(a, path, source, &.{ "solution::capacity::status", "solution::capacity::slack" });
    defer a.free(text);
    try snaptest.snap(@src(),
        \\solution::capacity::status:
        \\m | cap | status
        \\--+-----+--------
        \\a | 4   | binding
        \\c | 6   | slack
        \\(2 rows)
        \\
        \\solution::capacity::slack:
        \\m | cap | slack
        \\--+-----+------
        \\a | 4   | 0
        \\c | 6   | 1
        \\(2 rows)
        \\
    ).diff(text);
}

test "a requirement must state its instances once, from data and decision keys" {
    const a = std.testing.allocator;
    const prefix = "define machine { (\"a\", 4.0) } choose usage(m: string) -> (u: continuous) { (m, _) in machine } ";
    var report: std.Io.Writer.Allocating = .init(a);
    defer report.deinit();
    for ([_][:0]const u8{
        // A head.
        prefix ++ "require cap(m: string) { exists c, u { (m, c) in machine and (m, u) in usage and u <= c } }",
        // Two chains.
        prefix ++ "require cap { forall m, c where (m, c) in machine { exists u { (m, u) in usage and u <= c } } and forall m where (m, _) in machine { exists u { (m, u) in usage and u >= 0.0 } } }",
        // The selecting part compares a decision value.
        prefix ++ "require cap { forall m where exists u { (m, u) in usage and u >= 1.0 } { exists u { (m, u) in usage and u <= 4.0 } } }",
    }) |source| {
        var tree = try Ast.parse(a, source);
        defer tree.deinit(a);
        var air = try Air.analyze(a, &tree);
        defer air.deinit();
        for (air.diagnostics) |d| try report.writer.print("{s}\n", .{d.message});
        if (air.diagnostics.len != 0) continue;
        var diagnostic: Plan.Diagnostic = .{};
        if (Plan.initWithDiagnostic(a, &air, &diagnostic)) |planned| {
            var plan = planned;
            plan.deinit();
            try report.writer.writeAll("planned\n");
        } else |e| try report.writer.print("{t}: {s}\n", .{ e, diagnostic.message() });
    }
    try snaptest.snap(@src(),
        \\a requirement or expectation has no head: `forall` states its instances, e.g. require cap { forall m in machine { load[m] <= machine[m] } }, or forall m, h where machine(m, h) { ... }
        \\requirement 'cap' states instances more than once; a requirement has one `forall` chain, so declare one requirement for each
        \\ConditionalDecisionDomain: the instances of requirement 'cap' depend on a comparison of decision values; select instances from data and the keys of decisions, and compare decision values in the body
        \\
    ).diff(report.written());
}

test "a shared affine definition feeds both the solver and nonlinear solution helpers" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model =
        \\define item { 1; 2 }
        \\choose x(i in item) -> (v: continuous) { v >= 2.0 }
        \\define twice(i in item) -> f64 { 2.0 * x[i] }
        \\choose chosen(i in twice) -> binary;
        \\minimize cost { std::sum { twice[i] - chosen[i] for i in item } }
        \\define square(i in item) -> f64 { twice[i] * twice[i] }
        \\define positive(i in item) -> bool { if square[i] > 0.0 { true } else { false } }
        \\define active(i: i64) { i in item and positive[i] }
        \\define n -> u64 { std::count { for i in active } }
        \\expect two { n = 2 }
        \\expect allChosen { forall i in x { chosen[i] = 1.0 } }
        \\output result { for i in active { i, value: square[i] } }
    ;
    const path = try db.solveAndSave(a, directory, model);
    defer a.free(path);
    for ([_]?[:0]const u8{ null, "output result { for i in model::active { i, value: model::square[i] } }" }) |query| {
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        var err: std.Io.Writer.Allocating = .init(a);
        defer err.deinit();
        const ok = try db.query(a, .{ .results = path }, .{ .model = model, .format = .csv, .mode = if (query == null) .outputs else .query, .query = query orelse "" }, &out.writer, &err.writer);
        try std.testing.expectEqualStrings("", err.written());
        try std.testing.expect(ok);
        try std.testing.expectEqualStrings("i,value\n1,16\n2,16\n", out.written());
    }
}

test "expectations of decisions and the solution are checked after solving, with the outputs" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var db = try Harness.init();
    defer db.deinit();
    const model =
        \\use solution;
        \\use std::{sum, median};
        \\define item(k: i64) -> (value: f64, weight: f64) { (1, 4.0, 2.0); (2, 3.0, 2.0); (3, 5.0, 3.0) }
        \\choose take(k: i64) -> (x: binary) { (k, _, _) in item }
        \\define weight -> (w: f64) { w = sum { x * wt for k, x, wt where (k, x) in take and (k, _, wt) in item } }
        \\require limit { weight <= LIMIT }
        \\maximize value { sum { x * v for k, x, v where (k, x) in take and (k, v, _) in item } }
        \\expect positive { forall k in item { exists w { (k, _, w) in item and w > 0.0 } } }
        \\expect solved { "optimal" in solution::status }
        \\expect light { weight <= 4.0 }
        \\expect taken { forall k in item { take[k] * take[k] > 0.5 } }
        \\expect chosenHeavy { forall k where take[k] > 0.5 { exists w { (k, _, w) in item and w >= 3.0 } } }
        \\expect typical { median { take[k] for k in item } orelse 0.0 > 0.5 }
        \\output chosen { for k where (k, 1.0) in take { k } }
        \\
    ;
    var report: std.Io.Writer.Allocating = .init(a);
    defer report.deinit();
    // Feasible: items 1 and 3 (weight 5); infeasible: no assignment.
    for ([_][]const u8{ "5.0", "-1.0" }) |limit| {
        const split = std.mem.indexOf(u8, model, "LIMIT").?;
        const source = try std.mem.concatWithSentinel(a, u8, &.{ model[0..split], limit, model[split + "LIMIT".len ..] }, 0);
        defer a.free(source);
        const path = try db.solveAndSave(a, directory, source);
        defer a.free(path);
        var out: std.Io.Writer.Allocating = .init(a);
        defer out.deinit();
        var err: std.Io.Writer.Allocating = .init(a);
        defer err.deinit();
        const ok = try db.query(a, .{ .results = path }, .{ .model = source, .mode = .outputs }, &out.writer, &err.writer);
        try report.writer.print("limit {s}: {s}\n{s}{s}", .{ limit, if (ok) "ok" else "failed", out.written(), err.written() });
    }
    try snaptest.snap(@src(),
        \\limit 5.0: failed
        \\chosen:
        \\k
        \\-
        \\1
        \\3
        \\(2 rows)
        \\
        \\model.mica:10:16: error: expectation light fails: weight is 5
        \\   |
        \\10 | expect light { weight <= 4.0 }
        \\   |                ^~~~~~
        \\model.mica:11:35: error: expectation taken fails for 1 instance
        \\   |
        \\11 | expect taken { forall k in item { take[k] * take[k] > 0.5 } }
        \\   |                                   ^~~~
        \\k | take[k] * take[k]
        \\--+------------------
        \\2 | 0
        \\model.mica:12:53: error: expectation chosenHeavy fails for k = 1
        \\   |
        \\12 | expect chosenHeavy { forall k where take[k] > 0.5 { exists w { (k, _, w) in item and w >= 3.0 } } }
        \\   |                                                     ^~~~~~
        \\Expectations fail after solving (see above).
        \\limit -1.0: failed
        \\chosen:
        \\k
        \\-
        \\(0 rows)
        \\
        \\model.mica:9:30: error: expectation solved fails: solution::status is "infeasible"
        \\  |
        \\9 | expect solved { "optimal" in solution::status }
        \\  |                              ^~~~~~~~
        \\note: the run has no saved assignment, so these expectations of decision values were not checked: light, taken, chosenHeavy, typical
        \\Expectations fail after solving (see above).
        \\
    ).diff(report.written());
}

test "expectations in entities report failing rows by key, under the entity's name" {
    const a = std.testing.allocator;
    var db = try Harness.init();
    defer db.deinit();
    // Both entities name an expectation `positive`; `cpu` names a relation too,
    // but in the expectations it is the field.
    var model = try db.ground(a,
        \\entity Machine(id: string) {
        \\    cpu: f64,
        \\    memory: f64,
        \\    expect positive { cpu > 0.0 }
        \\    expect enoughMemory { memory >= cpu }
        \\}
        \\entity Op(machine: Machine, step: i64) { expect positive { step >= 1 } }
        \\define Machine { ("a", 2.0, 4.0); ("b", -1.0, 4.0); ("c", 8.0, 4.0) }
        \\define Op { ("a", 1); ("b", 0) }
        \\define cpu(x: f64) { x = 1.0 }
    );
    defer model.deinit();
    var rendered: std.Io.Writer.Allocating = .init(a);
    defer rendered.deinit();
    for (model.expect_failures) |failure| {
        try rendered.writer.print("{s}:", .{failure.expectation});
        for (failure.samples) |keys| for (keys) |key| switch (key) {
            .string => |text| try rendered.writer.print(" {s}", .{text}),
            inline else => |value| try rendered.writer.print(" {any}", .{value}),
        };
        try rendered.writer.writeByte('\n');
    }
    try snaptest.snap(@src(),
        \\Machine::positive: b
        \\Machine::enoughMemory: c
        \\Op::positive: b 0
        \\
    ).diff(rendered.written());
}
