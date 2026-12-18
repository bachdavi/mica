//! Linear CSR validation microbenchmark, independent of database and solver.
const std = @import("std");
const mica = @import("mica");
const fixture = mica.affine_fixture;
const Bench = mica.Bench;
const options = @import("test_options");

test "benchmark: affine CSR validation" {
    try Bench.expect(@src(), benchAffineCSRValidation,
        \\affine CSR validation: 455.969 ms
        \\variables=1200000, rows=12000000, repetitions=25
    );
}

fn benchAffineCSRValidation(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const count: usize = if (options.benchmark) 1_200_000 else 10;
    var model = try fixture.create(std.testing.allocator, count, count * 10);
    defer model.deinit();
    // Validation is a fast linear scan; repeat it rather than allocate a
    // model large enough to take ~500 ms once.
    const repetitions: usize = if (options.benchmark) 25 else 1;
    bench.start();
    for (0..repetitions) |_| {
        std.mem.doNotOptimizeAway(&model);
        try model.matrix.validate(model.variables.len, model.roots.len);
    }
    const elapsed = bench.stop();
    bench.timing("affine CSR validation", elapsed);
    const seconds = @as(f64, @floatFromInt(@max(elapsed, 1))) / std.time.ns_per_s;
    bench.report("variables={d}, rows={d}, repetitions={d}", .{ count, count * 10, repetitions });
    bench.info("throughput={d:.0} rows/s", .{@as(f64, @floatFromInt(count * 10 * repetitions)) / seconds});
}
