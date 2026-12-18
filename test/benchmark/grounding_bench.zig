//! Benchmarks decision creation and grounding forms with inexact coefficients.
const std = @import("std");
const mica = @import("mica");
const Bench = mica.Bench;
const Grounding = mica.Grounding;
const Counting = @import("operator_overhead_bench.zig").Counting;

// Isolate the inner part of Decisions.materialize. Reservation is timed,
// including the first writes to the reserved pages. Counts are cumulative
// requests at the backing allocator, not live memory or arena suballocations.
test "benchmark: grounding decision creation" {
    try Bench.expect(@src(), benchGroundingDecisionCreation,
        \\decisions=100000
        \\keys_only: 1.012 ms
        \\incremental: 2.668 ms
        \\reserved: 1.004 ms
    );
}

fn benchGroundingDecisionCreation(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const n: usize = @intCast(bench.parameter("decisions", 100, 100_000));
    const Mode = enum { keys_only, incremental, reserved };
    const repeats = 9;
    var samples: [3][repeats]u64 = undefined;
    for (0..repeats + 1) |trial| for (0..samples.len) |i| {
        const index = (i + trial) % samples.len;
        const mode: Mode = @fromBackingInt(@intCast(index));
        var counter: Counting = .{ .backing = std.testing.allocator };
        const a = counter.allocator();
        var g = try Grounding.init(a);
        defer g.deinit();
        counter.calls = 0;
        counter.bytes = 0;
        bench.start();
        if (mode == .reserved) try g.reserveDecisions(n, 1, 1);
        for (0..n) |k| {
            const keys = try g.ownKeys(&.{.{ .i64 = @intCast(k) }});
            if (mode == .keys_only) {
                std.mem.doNotOptimizeAway(keys.ptr);
                continue;
            }
            _ = try g.addVariableOwned(.{ .declaration = 0, .column = 0, .kind = .continuous, .lower = 0, .upper = 1, .keys = keys });
        }
        const ns = bench.stop();
        if (trial != 0) samples[index][trial - 1] = ns;
        if (mode != .keys_only) {
            try std.testing.expectEqual(n, g.variables.items.len);
            for (g.variables.items, 0..) |v, k| {
                try std.testing.expectEqual(@as(i64, @intCast(k)), v.keys[0].i64);
            }
        }
        if (trial == repeats) {
            std.mem.sort(u64, &samples[index], {}, std.sort.asc(u64));
            const count: f64 = @floatFromInt(n);
            bench.timing(@tagName(mode), samples[index][repeats / 2]);
            bench.info("{t}: {d:.1} ns/decision, {d} backing calls, {d:.1} requested bytes/decision", .{ mode, @as(f64, @floatFromInt(samples[index][repeats / 2])) / count, counter.calls, @as(f64, @floatFromInt(counter.bytes)) / count });
        }
    };
}

// Forms whose coefficients no f64 holds, as `sum(c, p, units * season * x)`
// or `rate * km * units * x` ground them: each column collects several
// inexact contributions of mixed magnitude, so accumulation takes the exact
// slow path.
test "benchmark: grounding inexact coefficients" {
    try Bench.expect(@src(), benchGroundingInexactCoefficients,
        \\forms=5000
        \\columns=32
        \\contributions=6
        \\forms=5000 terms=160000 rationals=278923 checksum=428635.916259
        \\ground: 376.967 ms
    );
}

fn benchGroundingInexactCoefficients(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const forms = bench.parameter("forms", 8, 5_000);
    const columns = bench.parameter("columns", 4, 32);
    const contributions = bench.parameter("contributions", 3, 6);
    var grounding = try Grounding.init(gpa);
    defer grounding.deinit();
    for (0..columns) |_| _ = try grounding.addVariable(.{ .declaration = 0, .column = 0, .kind = .binary, .lower = 0, .upper = 1, .keys = &.{} });
    var checksum: f64 = 0;
    var terms: usize = 0;
    bench.start();
    for (0..forms) |f| {
        grounding.begin();
        for (0..columns) |c| for (0..contributions) |k| {
            const base: f64 = @floatFromInt(1 + (f * 31 + c * 7 + k * 3) % 97);
            const season = 1.0 + @as(f64, @floatFromInt((f + k) % 13)) * 0.0371;
            const km = @sqrt(@as(f64, @floatFromInt(100 + c * 17 + k)));
            const value = try grounding.multiply(try grounding.multiply(base * 0.1, season), km * 0.004);
            try grounding.addTerm(@intCast(c), value);
        };
        const form = try grounding.finish();
        const result = grounding.termsOf(form);
        terms += result.variables.len;
        for (result.coefficients) |coefficient| checksum += grounding.rounded(coefficient);
    }
    const elapsed = bench.stop();
    bench.report("forms={d} terms={d} rationals={d} checksum={d:.6}", .{ forms, terms, grounding.rationals.items.len, checksum });
    bench.timing("ground", elapsed);
}
