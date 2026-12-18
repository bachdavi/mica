//! Grounding benchmarks: evaluation into Grounding, then building the solver
//! model. Parsing, analysis, and planning are untimed; results are validated
//! afterwards.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const Ast = mica.Ast;
const Air = mica.Air;
const Plan = mica.Plan;
const Database = mica.Database;
const Evaluator = mica.evaluator;
const Grounding = mica.Grounding;
const model_builder = mica.model_builder;
const Bench = mica.Bench;
const options = @import("test_options");
const profile = mica.profile;

fn now() i128 {
    return std.Io.Timestamp.now(std.testing.io, .awake).toNanoseconds();
}

const Counts = struct { variables: usize, requirements: usize, objectives: usize, rows: usize, coefficients: usize };

/// Ground `source` `repetitions` times (to time small models); report the
/// summed timings and return the counts of the last run for validation.
fn ground(bench: *Bench, source: [:0]const u8, repetitions: usize) !Counts {
    assert(repetitions >= 1);
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    profile.clearProfile();
    var evaluation: u64 = 0;
    var building: u64 = 0;
    var state = try Database.init(gpa, &plan);
    defer state.deinit(gpa);
    var grounding = try Grounding.init(gpa);
    defer grounding.deinit();
    var model = for (0..repetitions) |repetition| {
        const start = now();
        if (repetition != 0) {
            grounding.deinit();
            grounding = try Grounding.init(gpa);
        }
        try Evaluator.execute(gpa, &plan, &state, .{ .grounding = &grounding });
        const evaluated = now();
        var model = try model_builder.build(gpa, &plan, &state, &grounding, .{});
        const built = now();
        evaluation += @intCast(evaluated - start);
        building += @intCast(built - evaluated);
        if (repetition + 1 == repetitions) break model;
        model.deinit();
    } else unreachable;
    defer model.deinit();
    if (repetitions > 1) bench.report("repetitions={d}", .{repetitions});
    bench.timing("evaluation", evaluation);
    bench.timing("solver model build", building);
    const total: u64 = evaluation + building;
    bench.timing("TOTAL grounding", total);
    if (options.benchmark and std.process.Environ.containsConstant(std.testing.environ, "NATIVE_PROFILE")) profile.report();
    var requirements: usize = 0;
    for (model.roots) |root| requirements += @intFromBool(root.kind == .requirement);
    const counts: Counts = .{ .variables = model.variables.len, .requirements = requirements, .objectives = model.matrix.objectives.len, .rows = model.matrix.lower.len, .coefficients = model.matrix.values.len };
    const seconds = @as(f64, @floatFromInt(@max(total, 1))) / std.time.ns_per_s;
    bench.report("{d} rows, {d} coefficients; affine forms={d}", .{ counts.rows, model.matrix.values.len, grounding.form_offset.items.len });
    bench.info("throughput: {d:.0} constraints/s", .{@as(f64, @floatFromInt(counts.requirements)) / seconds});
    return counts;
}

const Scenario = enum { simple, weighted, aggregate, joined };

fn run(comptime scenario: Scenario, comptime location: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(location);
    defer bench.deinit();
    const variable_count: usize = if (!options.benchmark) 20 else switch (scenario) {
        .simple => 130_000,
        .weighted => 400_000,
        .aggregate => 1_000_000,
        .joined => 250_000,
    };
    const groups = variable_count / 10;
    const model = switch (scenario) {
        .simple => "define threshold(t: f64) { exists i { i in 0..10 and t = i as f64 } } " ++
            "require bound { forall k, t where k in domain and t in threshold { exists v { (k,v) in x and v>=t } } }",
        .weighted => "use std::{sum}; define coefficient(k: i64,c: f64) { k in domain and c = (k*2+1) as f64 } " ++
            "require capacity { forall k where k in domain { exists c,v { (k,c) in coefficient and (k,v) in x and c*v+2*v<=1000000 } } } " ++
            "minimize cost { sum { c*v for k, c, v where (k,c) in coefficient and (k,v) in x } }",
        .aggregate => "use std::{sum}; define member(k: i64,g: i64) { k in domain and g=k/10 } " ++
            "define total(g: i64,t: f64) { g in group and t = sum { v for k, v where (k,g) in member and (k,v) in x } } " ++
            "require coverage { forall g where g in group { exists t { (g,t) in total and t>=5 } } } " ++
            "minimize cost { sum { v for g, v where (g,v) in total } }",
        // Decision contributions over a many-to-many join: each variable
        // contributes once per distinct link.
        .joined => "use std::{sum}; define member(k: i64,g: i64) { k in domain and g=k/10 } define link(k: i64,j: i64) { k in domain and j in 0..4 } " ++
            "define total(g: i64,t: f64) { g in group and t = sum { v for k, j, v where (k,g) in member and (k,j) in link and (k,v) in x } } " ++
            "require coverage { forall g where g in group { exists t { (g,t) in total and t>=5 } } } " ++
            "minimize cost { sum { v for g, v where (g,v) in total } }",
    };
    const source = try std.fmt.allocPrintSentinel(gpa, "define domain(k: i64) {{ k in 0..{d} }} define group(g: i64) {{ g in 0..{d} }} choose x(k: i64) -> (value: integer) {{ k in domain }} {s}", .{ variable_count, groups, model }, 0);
    defer gpa.free(source);
    const expected: usize = switch (scenario) {
        .simple => variable_count * 10,
        .weighted => variable_count,
        .aggregate, .joined => groups,
    };
    bench.report("variables={d}, constraints={d}", .{ variable_count, expected });
    const counts = try ground(&bench, source, 1);
    try std.testing.expectEqual(variable_count, counts.variables);
    try std.testing.expectEqual(expected, counts.requirements);
    try std.testing.expectEqual(expected, counts.rows);
    try std.testing.expectEqual(@as(usize, if (scenario == .simple) 0 else 1), counts.objectives);
}

test "benchmark: grounding simple 1.3M constraints 130k variables" {
    try Bench.expect(@src(), benchGroundingSimple13MConstraints130kVariables,
        \\variables=130000, constraints=1300000
        \\evaluation: 321.480 ms
        \\solver model build: 148.572 ms
        \\TOTAL grounding: 470.052 ms
        \\1300000 rows, 1300000 coefficients; affine forms=1
    );
}

fn benchGroundingSimple13MConstraints130kVariables(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try run(.simple, benchmark_site);
}
test "benchmark: grounding weighted 400k constraints 400k variables" {
    try Bench.expect(@src(), benchGroundingWeighted400kConstraints400kVariables,
        \\variables=400000, constraints=400000
        \\evaluation: 341.927 ms
        \\solver model build: 42.372 ms
        \\TOTAL grounding: 384.299 ms
        \\400000 rows, 400000 coefficients; affine forms=1200001
    );
}

fn benchGroundingWeighted400kConstraints400kVariables(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try run(.weighted, benchmark_site);
}
test "benchmark: grounding aggregate 100k constraints 1M variables" {
    try Bench.expect(@src(), benchGroundingAggregate100kConstraints1MVariables,
        \\variables=1000000, constraints=100000
        \\evaluation: 159.853 ms
        \\solver model build: 37.209 ms
        \\TOTAL grounding: 197.062 ms
        \\100000 rows, 1000000 coefficients; affine forms=100002
    );
}

fn benchGroundingAggregate100kConstraints1MVariables(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try run(.aggregate, benchmark_site);
}

test "benchmark: grounding aggregate over a join 25k constraints 250k variables" {
    try Bench.expect(@src(), benchGroundingAggregateOverAJoin25kConstraints250kVariables,
        \\variables=250000, constraints=25000
        \\evaluation: 104.433 ms
        \\solver model build: 9.218 ms
        \\TOTAL grounding: 113.651 ms
        \\25000 rows, 250000 coefficients; affine forms=25002
    );
}

fn benchGroundingAggregateOverAJoin25kConstraints250kVariables(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try run(.joined, benchmark_site);
}

// Each correlated sum reads the group keys of the preceding stream, then
// joins its result back to that stream. Opening both paths independently
// doubles the work at each successive sum.
test "benchmark: grounding sibling function aggregates" {
    try Bench.expect(@src(), benchGroundingSiblingFunctionAggregates,
        \\repetitions=100
        \\evaluation: 199.827 ms
        \\solver model build: 6.446 ms
        \\TOTAL grounding: 206.273 ms
        \\100 rows, 1200 coefficients; affine forms=1101
    );
}

fn benchGroundingSiblingFunctionAggregates(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const source =
        \\define group(g: i64) { g in 0..100 }
        \\define member(g: i64, i: i64) { g in group and i in 0..12 }
        \\choose x(g: i64, i: i64) -> (v: continuous) { (g, i) in member }
        \\function part(g: i64, n: i64) -> f64 {
        \\    std::sum { v for i, v where (g, i, v) in x and i = n }
        \\}
        \\function total(g: i64) -> f64 {
        \\    part(g, 0) + part(g, 1) + part(g, 2) + part(g, 3) +
        \\    part(g, 4) + part(g, 5) + part(g, 6) + part(g, 7) +
        \\    part(g, 8) + part(g, 9) + part(g, 10) + part(g, 11)
        \\}
        \\require capacity { forall g in group { total(g) <= 10.0 } }
    ;
    const counts = try ground(&bench, source, if (options.benchmark) 100 else 1);
    try std.testing.expectEqual(1200, counts.variables);
    try std.testing.expectEqual(100, counts.rows);
    try std.testing.expectEqual(1200, counts.coefficients);
}

test "benchmark: grounding staffing" {
    try Bench.expect(@src(), benchGroundingStaffing,
        \\repetitions=700
        \\evaluation: 770.182 ms
        \\solver model build: 41.860 ms
        \\TOTAL grounding: 812.042 ms
        \\24 rows, 60 coefficients; affine forms=54
    );
}

fn benchGroundingStaffing(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const counts = try ground(&bench, @embedFile("staffing_example"), if (options.benchmark) 700 else 1);
    try std.testing.expectEqual(@as(usize, 27), counts.variables);
    try std.testing.expectEqual(@as(usize, 24), counts.rows);
    try std.testing.expectEqual(@as(usize, 3), counts.objectives);
}

test "benchmark: grounding sparse staffing candidates" {
    try Bench.expect(@src(), benchGroundingSparseStaffingCandidates,
        \\candidates=1000000
        \\workers=1000000, tasks=1000000, eligible pairs=999999
        \\evaluation: 133.236 ms
        \\solver model build: 23.580 ms
        \\TOTAL grounding: 156.815 ms
        \\0 rows, 0 coefficients; affine forms=1
    );
}

fn benchGroundingSparseStaffingCandidates(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const a = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const count = bench.parameter("candidates", 20, 1_000_000);
    const source = try std.fmt.allocPrintSentinel(a, "define worker(w: i64) {{ w in 0..{d} }} define task(t: i64) {{ t in 0..{d} }} " ++
        "define eligible(w: i64,t: i64) {{ w in worker and t=w }} " ++
        "define unavailable(w: i64,t: i64) {{ w=0 and t=0 }} " ++
        "define candidate(w: i64,t: i64) {{ w in worker and t in task and (w,t) in eligible and not (w,t) in unavailable }} " ++
        "choose assigned(w: i64,t: i64) -> (v: binary) {{ (w,t) in candidate }}", .{ count, count }, 0);
    defer a.free(source);
    bench.report("workers={d}, tasks={d}, eligible pairs={d}", .{ count, count, count - 1 });
    const counts = try ground(&bench, source, 1);
    try std.testing.expectEqual(count - 1, counts.variables);
}

test "benchmark: grounding a requirement whose domain is a join" {
    try Bench.expect(@src(), benchGroundingARequirementWhoseDomainIsAJoin,
        \\keys=1000000
        \\keys=1000000, instances=500000
        \\evaluation: 193.386 ms
        \\solver model build: 59.688 ms
        \\TOTAL grounding: 253.075 ms
        \\500000 rows, 500000 coefficients; affine forms=1
    );
}

fn benchGroundingARequirementWhoseDomainIsAJoin(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const a = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const count = bench.parameter("keys", 40, 1_000_000);
    // The stated domain joins `demand` with `eligible`, which holds half of its keys.
    const source = try std.fmt.allocPrintSentinel(a, "define demand(k: i64,n: f64) {{ k in 0..{d} and n=1.0 }} " ++
        "define eligible(k: i64) {{ k in 0..{d} }} " ++
        "choose x(k: i64) -> (v: binary) {{ k in 0..{d} }} " ++
        "require cover {{ forall k where (k,_) in demand and k in eligible {{ exists n,v {{ (k,n) in demand and (k,v) in x and v=n }} }} }}", .{ count, count / 2, count }, 0);
    defer a.free(source);
    bench.report("keys={d}, instances={d}", .{ count, count / 2 });
    const counts = try ground(&bench, source, 1);
    try std.testing.expectEqual(count / 2, counts.requirements);
}

// Run with `zig build bench -Doptimize=ReleaseFast -Dtest-filter='benchmark: disjunctions'`; at 200k jobs
// (400k disjunctive instances, 1.2M rows) evaluation took about 0.5 s and the
// solver model build 0.2 s on an Apple Silicon laptop (2026-11-29).
test "benchmark: disjunctions ground to big-M rows" {
    try Bench.expect(@src(), benchDisjunctionsGroundToBigMRows,
        \\jobs=200000
        \\jobs=200000
        \\evaluation: 415.244 ms
        \\solver model build: 193.036 ms
        \\TOTAL grounding: 608.279 ms
        \\1199997 rows, 2799992 coefficients; affine forms=400000
    );
}

fn benchDisjunctionsGroundToBigMRows(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    // Disjunctive scheduling on a chain of neighbors: each pair of jobs in
    // one order or the other (two alternatives with a big-M row each), and
    // each job either early or late (a negated conjunction over integer
    // starts, two tightened alternatives), so every instance lowers.
    const jobs = bench.parameter("jobs", 20, 200_000);
    const source = try std.fmt.allocPrintSentinel(gpa, "define job(j: i64) {{ j in 0..{d} }} " ++
        "define next(i: i64, j: i64) {{ i in job and j = i + 1 and j < {d} }} " ++
        "choose start(j: i64) -> (s: integer) {{ j in job and s >= 0 and s <= {d} }} " ++
        "require apart {{ forall i, j where (i, j) in next {{ start[i] + 2 <= start[j] or start[j] + 3 <= start[i] }} }} " ++
        "require window {{ forall j in job {{ not (start[j] > 10 and start[j] < 20) }} }} " ++
        "use std::{{sum}}; minimize total {{ sum {{ s for j, s where (j, s) in start }} }}", .{ jobs, jobs, 3 * jobs }, 0);
    defer gpa.free(source);
    bench.report("jobs={d}", .{jobs});
    const counts = try ground(&bench, source, 1);
    // Two indicators per instance; one row per alternative and the row
    // that one holds.
    try std.testing.expectEqual(jobs + 2 * (jobs - 1) + 2 * jobs, counts.variables);
    try std.testing.expectEqual(3 * (jobs - 1) + 3 * jobs, counts.rows);
}
