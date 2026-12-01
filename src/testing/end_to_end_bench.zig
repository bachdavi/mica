//! One source -> solved model. Only source-fixture preparation and post-run
//! validation are untimed. Includes compiler work, grounding, solver
//! model construction, solver workspace allocation, HiGHS ingestion, solving
//! and extraction into a caller-owned result slice.
const std = @import("std");
const Ast = @import("../language/Ast.zig");
const Air = @import("../language/Air.zig");
const Plan = @import("../planning/Plan.zig");
const Database = @import("../evaluation/Database.zig");
const Evaluator = @import("../evaluation/evaluator.zig");
const Grounding = @import("../evaluation/Grounding.zig");
const model_builder = @import("../evaluation/model.zig");
const Highs = @import("../solver/backend/Highs.zig");
const Bench = @import("Bench.zig");
const options = @import("test_options");
const profile = @import("../diagnostics/profile.zig");
const c = @import("c");

fn now() i128 {
    return std.Io.Timestamp.now(std.testing.io, .awake).toNanoseconds();
}
fn elapsed(start: i128, end: i128) u64 {
    return @intCast(end - start);
}

// Reference (2026-11-23, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, commit 1500699 + uncommitted changes):
//     variables=75000, constraints=750000, objectives=1, source bytes=344
//     HiGHS: 4 threads
//     parse: 0.063 ms
//     analyze: 0.207 ms
//     plan: 0.123 ms
//     evaluation: 166.095 ms
//     solver model build: 104.189 ms
//     solver workspace + result allocation: 0.048 ms
//     HiGHS lowering/ingestion: 17.925 ms
//     HiGHS solve + result extraction: 212.254 ms
//     TOTAL source-to-results: 500.904 ms
//     throughput=1497292 constraints/s, matrix rows=750000, coefficients=750000
//     validated: optimal objective=675000, all 75000 variable values=9, solution checksum=10191011175821242784
test "benchmark: end-to-end 750k constraints 75k variables" {
    const gpa = std.testing.allocator;
    var bench = Bench.init(@src());
    defer bench.deinit();
    const variable_count: usize = if (options.benchmark) 75_000 else 20;
    const constraint_count = variable_count * 10;
    // For each k, x[k] >= 0, ..., x[k] >= 9. Minimizing their sum gives
    // x[k]=9 for every variable, objective=9*variable_count. This validates
    // the full returned assignment, not just a successful API status.
    const source = try std.fmt.allocPrintSentinel(gpa, "def domain(k: i64) {{ k in 0..{d} }} def threshold(t: f64) {{ exists i {{ i in 0..10 and std::numeric::toF64(i,t) }} }} " ++
        "var x(k: i64) -> (value: integer) {{ domain(k) }} " ++
        "require bound {{ forall k, t where domain(k) and threshold(t) {{ exists v {{ x(k,v) and v>=t }} }} }} " ++
        "use std::{{sum}}; minimize total {{ sum {{ v for k, v where x(k,v) }} }}", .{variable_count}, 0);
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
    bench.report("throughput={d:.0} constraints/s, matrix rows={d}, coefficients={d}", .{ @as(f64, @floatFromInt(constraint_count)) / seconds, model.matrix.lower.len, model.matrix.values.len });
    bench.report("validated: optimal objective={d:.0}, all {d} variable values=9, solution checksum={d}", .{ result.objective.?, solution.len, std.hash.Wyhash.hash(0, std.mem.sliceAsBytes(solution)) });
    if (options.benchmark) profile.report();
}
