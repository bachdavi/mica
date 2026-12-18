//! One source -> solved model. Only source-fixture preparation and post-run
//! validation are untimed. Includes compiler work, grounding, solver
//! model construction, solver workspace allocation, HiGHS ingestion, solving
//! and extraction into a caller-owned result slice.
const std = @import("std");
const mica = @import("mica");
const Ast = mica.Ast;
const Air = mica.Air;
const Plan = mica.Plan;
const Database = mica.Database;
const Evaluator = mica.evaluator;
const Grounding = mica.Grounding;
const model_builder = mica.model_builder;
const Highs = mica.Highs;
const Bench = mica.Bench;
const options = @import("test_options");
const profile = mica.profile;
const c = mica.c;

fn now() i128 {
    return std.Io.Timestamp.now(std.testing.io, .awake).toNanoseconds();
}
fn elapsed(start: i128, end: i128) u64 {
    return @intCast(end - start);
}

// Run the same project as `mica run` in a fresh directory. Report
// grounding separately from HiGHS and replay the outputs on the saved
// assignment: a fast solve can otherwise hide a slow reporting join.
test "benchmark: supply chain" {
    try Bench.expect(@src(), benchSupplyChain,
        \\compilation: 6.098 ms
        \\run including solve, publication and outputs: 1673.934 ms
        \\compaction: 16.694 ms
        \\grounding: 395.858 ms
        \\solve: 1033.132 ms
        \\saved outputs: 230.506 ms
    );
}

fn benchSupplyChain(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, "inputs");
    inline for (.{ "mica.zon", "inputs/weeks.mica", "weeks.csv" }) |file| {
        try tmp.dir.writeFile(io, .{ .sub_path = file, .data = @embedFile("supply_chain/" ++ file) });
    }
    const source = @embedFile("supply_chain/model.mica");
    const model = if (options.benchmark) source else try std.mem.replaceOwned(u8, a, source, "0..128", "0..8");
    try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data = model });

    var out = std.Io.Writer.Allocating.init(a);
    var err = std.Io.Writer.Allocating.init(a);
    errdefer std.debug.print("{s}\n{s}\n", .{ err.written(), out.written() });
    const config = try mica.ProjectConfig.load(gpa, a, io, tmp.dir, &err.writer);
    var compilation: mica.Compilation = undefined;
    defer compilation.deinit();
    bench.start();
    try std.testing.expect(try compilation.init(gpa, a, io, .{
        .dir = tmp.dir,
        .roots = &.{config.model},
        .modules = config.modules,
        .csv = config.external.csv,
    }, &err.writer));
    bench.timing("compilation", bench.stop());
    const text = compilation.sources.?.text;
    {
        var artifact = try mica.Artifact.create(gpa, a, io, tmp.dir, compilation.paths, text, .{ .csv = config.external.csv });
        defer artifact.deinit();
        bench.start();
        const status = try mica.execute.run(gpa, io, &compilation, &config, &artifact, .table, &out.writer, &err.writer);
        bench.timing("run including solve, publication and outputs", bench.stop());
        try std.testing.expectEqual(0, status);
    }
    bench.start();
    try std.testing.expect(try mica.DatabaseFile.compact(gpa, io, tmp.dir));
    bench.timing("compaction", bench.stop());
    const path = try tmp.dir.realPathFileAlloc(io, mica.DatabaseFile.path, a);
    var snapshot = try mica.DatabaseFile.open(gpa, io, path);
    defer snapshot.deinit();
    var loaded = try mica.run_results.fromSnapshot(gpa, &snapshot);
    defer loaded.deinit();
    const results = &loaded.results;
    var violations: ?f64 = null;
    for (results.metrics) |metric| {
        if (std.mem.eql(u8, metric.name, "verification_violations")) violations = metric.value;
        inline for (.{ "grounding", "solve" }) |phase| {
            if (std.mem.eql(u8, metric.name, phase ++ "_seconds"))
                bench.timing(phase, @intFromFloat(metric.value * std.time.ns_per_s));
        }
    }
    try std.testing.expectEqual(@as(?f64, 0), violations);
    const depots: usize = if (options.benchmark) 128 else 8;
    try std.testing.expectEqual(depots * 16 * 8 * 3, results.model.variables.len);
    if (options.benchmark) {
        try std.testing.expectEqual(67_072, results.model.matrix.lower.len);
        try std.testing.expectEqual(186_368, results.model.matrix.values.len);
        try std.testing.expectApproxEqAbs(61_067.0, results.objective.?, 1e-6);
    }

    var replay = std.Io.Writer.Allocating.init(a);
    bench.start();
    const ok = try mica.query.evaluate(gpa, io, .{ .results = results, .inputs = &snapshot }, .{
        .model = snapshot.model,
        .mode = .outputs,
    }, &replay.writer, &err.writer);
    bench.timing("saved outputs", bench.stop());
    try std.testing.expect(ok);
    try std.testing.expectEqualStrings(out.written(), replay.written());
}

// A box LP: HiGHS needs only the sign of each objective coefficient.
// Time model ingestion separately so it isn't charged to either phase.
test "benchmark: independent decisions grounding vs solve" {
    try Bench.expect(@src(), benchIndependentDecisionsGroundingVsSolve,
        \\rows=0 width=0 nnz=0
        \\evaluation: 6.997 ms
        \\solver model build: 2.459 ms
        \\grounding total: 9.455 ms
        \\HiGHS setup: 0.053 ms
        \\HiGHS ingestion: 1.313 ms
        \\HiGHS solve + extraction: 3.488 ms
    );
}

fn benchIndependentDecisionsGroundingVsSolve(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const source = @embedFile("independent.mica");
    const n = if (options.benchmark) 100_000 else 100;
    const pos = comptime std.mem.indexOf(u8, source, "100000").?;
    const text = if (options.benchmark) source else source[0..pos] ++ "100" ++ source[pos + 6 ..];
    try measure(&bench, text, n, 0, 0);
}

// Each group has a budget equal to its size. The sum of the budgets
// bounds the objective, attained by all ones (not necessarily uniquely).
test "benchmark: trivial constraint scaling" {
    try Bench.expect(@src(), benchTrivialConstraintScaling,
        \\rows=100000 width=1 nnz=100000
        \\evaluation: 22.433 ms
        \\solver model build: 12.083 ms
        \\grounding total: 34.516 ms
        \\HiGHS setup: 0.047 ms
        \\HiGHS ingestion: 3.065 ms
        \\HiGHS solve + extraction: 32.781 ms
        \\rows=1000000 width=1 nnz=1000000
        \\evaluation: 257.047 ms
        \\solver model build: 104.204 ms
        \\grounding total: 361.251 ms
        \\HiGHS setup: 0.055 ms
        \\HiGHS ingestion: 21.444 ms
        \\HiGHS solve + extraction: 242.128 ms
        \\rows=50000 width=2 nnz=100000
        \\evaluation: 44.642 ms
        \\solver model build: 12.655 ms
        \\grounding total: 57.297 ms
        \\HiGHS setup: 0.050 ms
        \\HiGHS ingestion: 2.473 ms
        \\HiGHS solve + extraction: 87.927 ms
        \\rows=10000 width=10 nnz=100000
        \\evaluation: 38.411 ms
        \\solver model build: 10.175 ms
        \\grounding total: 48.586 ms
        \\HiGHS setup: 0.072 ms
        \\HiGHS ingestion: 2.153 ms
        \\HiGHS solve + extraction: 94.695 ms
        \\rows=1000 width=100 nnz=100000
        \\evaluation: 35.888 ms
        \\solver model build: 9.436 ms
        \\grounding total: 45.325 ms
        \\HiGHS setup: 0.050 ms
        \\HiGHS ingestion: 2.077 ms
        \\HiGHS solve + extraction: 195.049 ms
        \\rows=100 width=1000 nnz=100000
        \\evaluation: 40.207 ms
        \\solver model build: 9.334 ms
        \\grounding total: 49.541 ms
        \\HiGHS setup: 0.055 ms
        \\HiGHS ingestion: 3.143 ms
        \\HiGHS solve + extraction: 1218.548 ms
        \\sparse join weighted=false
        \\rows=10000 width=10 nnz=100000
        \\evaluation: 25.842 ms
        \\solver model build: 3.716 ms
        \\grounding total: 29.558 ms
        \\HiGHS setup: 0.046 ms
        \\HiGHS ingestion: 2.182 ms
        \\HiGHS solve + extraction: 94.898 ms
        \\sparse join weighted=true
        \\rows=10000 width=10 nnz=100000
        \\evaluation: 31.361 ms
        \\solver model build: 3.629 ms
        \\grounding total: 34.990 ms
        \\HiGHS setup: 0.051 ms
        \\HiGHS ingestion: 2.108 ms
        \\HiGHS solve + extraction: 94.169 ms
    );
}

fn benchTrivialConstraintScaling(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const n: usize = if (options.benchmark) 100_000 else 1_000;
    for ([_]usize{ 1, 10 }) |copies| {
        const source = try std.fmt.allocPrintSentinel(gpa,
            \\define site {{ 0..{d} }}
            \\define extra {{ 0..{d} }}
            \\choose x(i in site) -> (v: continuous) {{ v >= 0.0 }}
            \\require cap {{ forall i in site, t in extra {{ x[i] <= 1.0 + (t as f64) }} }}
            \\maximize total {{ std::sum {{ x[i] for i in site }} }}
        , .{ n, copies }, 0);
        defer gpa.free(source);
        try measure(&bench, source, n, n * copies, 1);
    }
    for ([_]usize{ 2, 10, 100, 1000 }) |width| {
        const source = try std.fmt.allocPrintSentinel(gpa,
            \\define bucket {{ 0..{d} }}
            \\define slot {{ 0..{d} }}
            \\choose x(g in bucket, j in slot) -> (v: continuous) {{ v >= 0.0 }}
            \\require cap {{ forall g in bucket {{ std::sum {{ x[g,j] for j in slot }} <= {d}.0 }} }}
            \\maximize total {{ std::sum {{ x[g,j] for g, j }} }}
        , .{ n / width, width, width }, 0);
        defer gpa.free(source);
        try measure(&bench, source, n, n / width, width);
    }
    // Same partition as width 10 via sparse membership and keyed weights.
    for ([_]bool{ false, true }) |weighted| {
        const sparse = try std.fmt.allocPrintSentinel(gpa,
            \\define bucket {{ 0..{d} }}
            \\define site {{ 0..{d} }}
            \\define edge(g: i64, i: i64) {{ g in bucket and exists j {{ j in 0..10 and i = g * 10 + j }} }}
            \\{s}
            \\choose x(i in site) -> (v: continuous) {{ v >= 0.0 }}
            \\require cap {{ forall g in bucket {{ std::sum {{ {s}x[i] for i where (g, i) in edge }} <= 10.0 }} }}
            \\maximize total {{ std::sum {{ x[i] for i in site }} }}
        , .{ n / 10, n, if (weighted) "define weight(i in site) -> f64 { 1.0 }" else "", if (weighted) "weight[i] * " else "" }, 0);
        defer gpa.free(sparse);
        bench.report("sparse join weighted={}", .{weighted});
        try measure(&bench, sparse, n, n / 10, 10);
    }
}

fn measure(bench: *Bench, text: [:0]const u8, n: usize, rows: usize, width: usize) !void {
    const gpa = std.testing.allocator;
    bench.report("rows={d} width={d} nnz={d}", .{ rows, width, rows * width });
    var tree = try Ast.parse(gpa, text);
    defer tree.deinit(gpa);
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = true });
    defer air.deinit();
    for (air.diagnostics) |diag| std.debug.print("{s}\n{s}\n", .{ text, diag.message });
    try std.testing.expectEqual(0, air.diagnostics.len);
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    profile.clearProfile();
    const start = now();
    var state = try Database.init(gpa, &plan);
    defer state.deinit(gpa);
    var grounding = try Grounding.init(gpa);
    defer grounding.deinit();
    try Evaluator.execute(gpa, &plan, &state, .{ .grounding = &grounding });
    const evaluated = now();
    var model = try model_builder.build(gpa, &plan, &state, &grounding, .{});
    defer model.deinit();
    const built = now();
    var solver = try Highs.init(gpa, model.variables.len);
    defer solver.deinit();
    const solution = try gpa.alloc(f64, model.variables.len);
    defer gpa.free(solution);
    const ready = now();
    try solver.load(&model, null);
    const loaded = now();
    const result = try solver.run(solution);
    const finished = now();
    try std.testing.expectEqual(c.kHighsModelStatusOptimal, result.status);
    try std.testing.expect(result.has_primal);
    try std.testing.expectEqual(n, model.variables.len);
    try std.testing.expectEqual(rows, model.matrix.lower.len);
    try std.testing.expectEqual(rows * width, model.matrix.values.len);
    try std.testing.expectEqual(@as(f64, @floatFromInt(n)), result.objective.?);
    if (width <= 1) for (solution) |v| try std.testing.expectEqual(1.0, v);
    bench.timing("evaluation", elapsed(start, evaluated));
    bench.timing("solver model build", elapsed(evaluated, built));
    bench.timing("grounding total", elapsed(start, built));
    bench.timing("HiGHS setup", elapsed(built, ready));
    bench.timing("HiGHS ingestion", elapsed(ready, loaded));
    bench.timing("HiGHS solve + extraction", elapsed(loaded, finished));
    if (options.benchmark) profile.report();
}

test "benchmark: end-to-end 750k constraints 75k variables" {
    try Bench.expect(@src(), benchEndToEnd750kConstraints75kVariables,
        \\variables=75000, constraints=750000, objectives=1, source bytes=337
        \\HiGHS: 4 threads
        \\parse: 0.014 ms
        \\analyze: 0.074 ms
        \\plan: 0.036 ms
        \\evaluation: 179.049 ms
        \\solver model build: 88.871 ms
        \\solver workspace + result allocation: 0.056 ms
        \\HiGHS lowering/ingestion: 13.889 ms
        \\HiGHS solve + result extraction: 232.949 ms
        \\TOTAL source-to-results: 514.938 ms
        \\matrix rows=750000, coefficients=750000
        \\validated: optimal objective=675000, all 75000 variable values=9, solution checksum=10191011175821242784
    );
}

fn benchEndToEnd750kConstraints75kVariables(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const variable_count: usize = if (options.benchmark) 75_000 else 20;
    const constraint_count = variable_count * 10;
    // For each k, x[k] >= 0, ..., x[k] >= 9. Minimizing their sum gives
    // x[k]=9 for every variable, objective=9*variable_count. This validates
    // the full returned assignment, not just a successful API status.
    const source = try std.fmt.allocPrintSentinel(gpa, "define domain(k: i64) {{ k in 0..{d} }} define threshold(t: f64) {{ exists i {{ i in 0..10 and t = i as f64 }} }} " ++
        "choose x(k: i64) -> (value: integer) {{ k in domain }} " ++
        "require bound {{ forall k, t where k in domain and t in threshold {{ exists v {{ (k,v) in x and v>=t }} }} }} " ++
        "use std::{{sum}}; minimize total {{ sum {{ v for k, v where (k,v) in x }} }}", .{variable_count}, 0);
    defer gpa.free(source);
    bench.report("variables={d}, constraints={d}, objectives=1, source bytes={d}", .{ variable_count, constraint_count, source.len });
    bench.report("HiGHS: 4 threads", .{});
    profile.clearProfile();

    // A single total wall-clock interval, with stage boundaries inside it.
    // Reporting is deferred until after result extraction to exclude printing.
    const start = now();
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    const parsed = now();
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    if (air.diagnostics.len != 0) return error.InvalidBenchmarkModel;
    const analyzed = now();
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    const planned = now();
    var state = try Database.init(gpa, &plan);
    defer state.deinit(gpa);
    var grounding = try Grounding.init(gpa);
    defer grounding.deinit();
    try Evaluator.execute(gpa, &plan, &state, .{ .grounding = &grounding });
    const grounded = now();
    var model = try model_builder.build(gpa, &plan, &state, &grounding, .{});
    defer model.deinit();
    const scanned = now();
    var solver = try Highs.init(gpa, model.variables.len);
    defer solver.deinit();
    if (c.Highs_setIntOptionValue(solver.handle, "threads", 4) != c.kHighsStatusOk) return error.HighsFailure;
    const solution = try gpa.alloc(f64, model.variables.len);
    defer gpa.free(solution);
    const workspace_ready = now();
    try solver.load(&model, null);
    const lowered = now();
    const result = try solver.run(solution);
    const finished = now();

    try std.testing.expectEqual(c.kHighsModelStatusOptimal, result.status);
    try std.testing.expect(result.has_primal);
    try std.testing.expectEqual(variable_count, model.variables.len);
    try std.testing.expectEqual(constraint_count + 1, model.roots.len);
    try std.testing.expectEqual(@as(c.HighsInt, @intCast(constraint_count)), c.Highs_getNumRow(solver.handle));
    try std.testing.expectEqual(@as(c.HighsInt, @intCast(variable_count)), c.Highs_getNumCol(solver.handle));
    const expected: f64 = @floatFromInt(variable_count * 9);
    try std.testing.expectApproxEqAbs(expected, result.objective.?, 1e-6);
    var sum: f64 = 0;
    for (solution) |value| {
        try std.testing.expectApproxEqAbs(@as(f64, 9), value, 1e-8);
        sum += value;
    }
    try std.testing.expectApproxEqAbs(expected, sum, 1e-6);
    bench.timing("parse", elapsed(start, parsed));
    bench.timing("analyze", elapsed(parsed, analyzed));
    bench.timing("plan", elapsed(analyzed, planned));
    bench.timing("evaluation", elapsed(planned, grounded));
    bench.timing("solver model build", elapsed(grounded, scanned));
    bench.timing("solver workspace + result allocation", elapsed(scanned, workspace_ready));
    bench.timing("HiGHS lowering/ingestion", elapsed(workspace_ready, lowered));
    bench.timing("HiGHS solve + result extraction", elapsed(lowered, finished));
    const total = elapsed(start, finished);
    bench.timing("TOTAL source-to-results", total);
    const seconds = @as(f64, @floatFromInt(@max(total, 1))) / std.time.ns_per_s;
    bench.report("matrix rows={d}, coefficients={d}", .{ model.matrix.lower.len, model.matrix.values.len });
    bench.info("throughput={d:.0} constraints/s", .{@as(f64, @floatFromInt(constraint_count)) / seconds});
    bench.report("validated: optimal objective={d:.0}, all {d} variable values=9, solution checksum={d}", .{ result.objective.?, solution.len, std.hash.Wyhash.hash(0, std.mem.sliceAsBytes(solution)) });
    if (options.benchmark) profile.report();
}
