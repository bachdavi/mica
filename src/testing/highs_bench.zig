//! Measures affine CSR ingestion; preparation and solving are outside the timer.
const std = @import("std");
const Highs = @import("../solver/backend/Highs.zig");
const fixture = @import("affine_fixture.zig");
const Bench = @import("Bench.zig");
const options = @import("test_options");
const c = @import("c");

// Reference (2026-11-23, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, commit 1500699 + uncommitted changes):
//     HiGHS affine ingestion: 558.410 ms
//     variables=1800000, constraints=18000000, throughput=32234356 constraints/s
test "benchmark: HiGHS affine ingestion" {
    var bench = Bench.init(@src());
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
    bench.report("variables={d}, constraints={d}, throughput={d:.0} constraints/s", .{ count, count * 10, @as(f64, @floatFromInt(count * 10)) / seconds });
}

// Reference (2026-11-23, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, commit 1500699 + uncommitted changes):
//     batched replacement: 500.012 ms
//     batches=11259, rows/batch=1000
test "benchmark: solver interface batched model replacement" {
    var bench = Bench.init(@src());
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
    bench.timing("batched replacement", elapsed);
    bench.report("batches={d}, rows/batch=1000", .{batches});
}
