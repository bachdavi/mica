//! Measures affine CSR ingestion; preparation and solving are outside the timer.
const std = @import("std");
const mica = @import("mica");
const Highs = mica.Highs;
const fixture = mica.affine_fixture;
const Bench = mica.Bench;
const options = @import("test_options");
const c = mica.c;

test "benchmark: HiGHS affine ingestion" {
    try Bench.expect(@src(), benchHiGHSAffineIngestion,
        \\HiGHS affine ingestion: 494.783 ms
        \\variables=1800000, constraints=18000000
    );
}

fn benchHiGHSAffineIngestion(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const count: usize = if (options.benchmark) 1_800_000 else 10;
    var model = try fixture.create(std.testing.allocator, count, count * 10);
    defer model.deinit();
    var solver = try Highs.init(std.testing.allocator, count);
    defer solver.deinit();
    bench.start();
    try solver.interface().load(&model, null);
    const elapsed = bench.stop();
    try std.testing.expectEqual(@as(c.HighsInt, @intCast(count * 10)), c.Highs_getNumRow(solver.handle));
    try std.testing.expectEqual(@as(c.HighsInt, @intCast(count)), c.Highs_getNumCol(solver.handle));
    bench.timing("HiGHS affine ingestion", elapsed);
    const seconds = @as(f64, @floatFromInt(@max(elapsed, 1))) / std.time.ns_per_s;
    bench.report("variables={d}, constraints={d}", .{ count, count * 10 });
    bench.info("throughput={d:.0} constraints/s", .{@as(f64, @floatFromInt(count * 10)) / seconds});
}

test "benchmark: solver interface batched model replacement" {
    try Bench.expect(@src(), benchSolverInterfaceBatchedModelReplacement,
        \\replacement per 10000 batches: 282.634 ms
        \\rows/batch=1000
    );
}

fn benchSolverInterfaceBatchedModelReplacement(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    var model = try fixture.create(std.testing.allocator, 100, 1000);
    defer model.deinit();
    var backend = try Highs.init(std.testing.allocator, model.variables.len);
    defer backend.deinit();
    const solver = backend.interface();
    var elapsed: u64 = 0;
    var batches: usize = 0;
    while (batches == 0 or (options.benchmark and elapsed < 500 * std.time.ns_per_ms)) {
        bench.start();
        try solver.load(&model, null);
        elapsed += bench.stop();
        batches += 1;
    }
    try std.testing.expectEqual(@as(c.HighsInt, 1000), c.Highs_getNumRow(backend.handle));
    bench.timing("replacement per 10000 batches", elapsed * 10000 / batches);
    bench.report("rows/batch=1000", .{});
    bench.info("batches={d}", .{batches});
}
