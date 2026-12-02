//! Benchmarks grounding forms with inexact coefficients.
const std = @import("std");
const neon = @import("neon");
const Bench = neon.Bench;
const Grounding = neon.Grounding;

// Forms whose coefficients no f64 holds, as `sum(c, p, units * season * x)`
// or `rate * km * units * x` ground them: each column collects several
// inexact contributions of mixed magnitude, so accumulation takes the exact
// slow path.
// Reference (2026-11-24, Apple M2 Max, macOS 26.7.1, Zig 0.17.0, ReleaseFast):
//     forms=2000: dyadic exact paths 251 ms; gcd-normalized rationals 6870 ms
//     forms=5000 (default): 441 ms with dyadic paths
test "benchmark: grounding inexact coefficients" {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(@src());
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
