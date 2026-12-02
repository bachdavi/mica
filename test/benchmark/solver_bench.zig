//! Linear CSR validation microbenchmark, independent of database and solver.
const std = @import("std");
const neon = @import("neon");
const fixture = neon.affine_fixture;
const Bench = neon.Bench;
const options = @import("test_options");

// Reference (2026-11-23, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, commit 1500699 + uncommitted changes):
//     affine CSR validation: 487.584 ms
//     variables=1200000, rows=12000000, repetitions=25, throughput=615278809 rows/s
test "benchmark: affine CSR validation" {
    var bench = Bench.init(@src());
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
    bench.report("variables={d}, rows={d}, repetitions={d}, throughput={d:.0} rows/s", .{ count, count * 10, repetitions, @as(f64, @floatFromInt(count * 10 * repetitions)) / seconds });
}
