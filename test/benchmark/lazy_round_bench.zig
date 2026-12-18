//! Benchmarks one round of a run with a lazy requirement, without the solve:
//! the results of a solution are served to the plan, the stages that read
//! them are evaluated again, the instances they select join the lazy
//! requirement's pool, and the solver model is built from it.
const std = @import("std");
const mica = @import("mica");
const Ast = mica.Ast;
const Air = mica.Air;
const Plan = mica.Plan;
const Database = mica.Database;
const Evaluator = mica.evaluator;
const Grounding = mica.Grounding;
const model_builder = mica.model_builder;
const RoundResults = mica.RoundResults;
const Bench = mica.Bench;

// A tour model over `nodes` nodes whose solution is cycles of four: every
// cycle is a subtour, so the round selects one instance per cycle, each a
// row over the arcs that leave it.
// Analyzed with optimizations, as a run is: the evaluator then orders the
// joins of each rule by cost. The requirement's sum ranges over a relation
// of the leaving arcs. Ranged by two reads of `tour` instead (`where tour[i]
// = t and tour[j] != t`), it states every pair of a node on the cycle and
// one off it as its domain, and the round is quadratic in the nodes: 3.3 s
// at 4000 nodes against 5 ms.
test "benchmark: one round of a lazy requirement" {
    try Bench.expect(@src(), benchOneRoundOfALazyRequirement,
        \\nodes=200000
        \\nodes=200000 variables=1199988 instances added=50000 rows=250000
        \\results: 44.374 ms
        \\evaluate round: 374.536 ms
        \\absorb: 2.448 ms
        \\build model: 68.643 ms
    );
}

fn benchOneRoundOfALazyRequirement(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const nodes = bench.parameter("nodes", 40, 200_000);
    const source = try std.fmt.allocPrintSentinel(gpa,
        \\use solution;
        \\use std::sum;
        \\define node {{ 0..{d} }}
        \\define arc(i: i64, j: i64) {{ i in node and j in node and i != j and j - i <= 3 and i - j <= 3 }}
        \\choose go(i: i64, j: i64) -> (taken: binary) {{ (i, j) in arc }}
        \\require leave {{ forall i in node {{ sum {{ go[i, j] for j }} = 1 }} }}
        \\minimize length {{ sum {{ go[i, j] for i, j }} }}
        \\define next(i: i64, j: i64) {{ solution::go::value[i, j] > 0.5 }}
        \\define linked(i: i64, j: i64) {{ (i, j) in next }}
        \\define linked(i: i64, j: i64) {{ exists k {{ (i, k) in linked and (k, j) in next }} }}
        \\define tour(i: i64) -> (t: i64) {{ (i, t) in linked and not exists j {{ (i, j) in linked and j < t }} }}
        \\define leaves(t: i64, i: i64, j: i64) {{ (i, t) in tour and (i, j) in arc and not (j, t) in tour }}
        \\define subtour(t: i64) {{ (t, _, _) in leaves }}
        \\require connected {{ forall t in subtour {{ sum {{ go[i, j] for i, j where (t, i, j) in leaves }} >= 1 }} }}
    , .{nodes}, 0);
    defer gpa.free(source);
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = true });
    defer air.deinit();
    if (air.diagnostics.len != 0) return error.InvalidBenchmarkModel;
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    var state = try Database.init(gpa, &plan);
    defer state.deinit(gpa);
    var grounding = try Grounding.init(gpa);
    defer grounding.deinit();
    var results = try RoundResults.init(gpa, &plan, &state);
    defer results.deinit(gpa);
    try Evaluator.execute(gpa, &plan, &state, .{ .grounding = &grounding });
    var lazy = try model_builder.Lazy.init(gpa, &plan);
    defer lazy.deinit(gpa);
    var model = try model_builder.build(gpa, &plan, &state, &grounding, .{ .lazy = &lazy });
    defer model.deinit();

    // Cycles of four: i -> i + 1 within a block, and its last node back to
    // its first.
    const values = try gpa.alloc(f64, model.variables.len);
    defer gpa.free(values);
    for (values, model.variables) |*value, variable| {
        const i = variable.keys[0].i64;
        const j = variable.keys[1].i64;
        const next: i64 = if (@mod(i, 4) == 3) i - 3 else i + 1;
        value.* = if (j == next) 1 else 0;
    }

    bench.start();
    try results.fill(gpa, &plan, .{ .model = &model, .values = values, .objective = @floatFromInt(nodes), .status = "optimal", .round = 1 });
    const filled = bench.stop();
    bench.start();
    try Evaluator.executeRound(gpa, &plan, &state, .{ .grounding = &grounding });
    const evaluated = bench.stop();
    bench.start();
    const added = try model_builder.absorb(gpa, &plan, &state, &grounding, .{}, &lazy);
    const absorbed = bench.stop();
    bench.start();
    var next_model = try model_builder.build(gpa, &plan, &state, &grounding, .{ .lazy = &lazy });
    defer next_model.deinit();
    const built = bench.stop();

    try std.testing.expectEqual(nodes / 4, added);
    try std.testing.expectEqual(model.roots.len + nodes / 4, next_model.roots.len);
    bench.report("nodes={d} variables={d} instances added={d} rows={d}", .{ nodes, model.variables.len, added, next_model.matrix.lower.len });
    bench.timing("results", filled);
    bench.timing("evaluate round", evaluated);
    bench.timing("absorb", absorbed);
    bench.timing("build model", built);
}
