//! Micro benchmarking harness.
//!
//! Goals:
//! - relative (comparative) benchmarking,
//! - manual checks when refactoring/optimizing/upgrading compiler,
//! - no benchmark bitrot.
//!
//! Non-goals:
//! - absolute benchmarking,
//! - continuous benchmarking,
//! - cross-machine performance comparisons.
//!
//! `zig build bench-check -Doptimize=ReleaseFast` checks inline references.
//! `report` is exact, `timing` allows max(5 ms, 25%) extra, `info` is
//! display-only. A slow first sample triggers two retries of that workload.
//! Override the percent with `-Dbench-tolerance=15`. Refresh on the reference
//! host (Apple M2 Max) with `BENCH_UPDATE=1` and review the diff.
//!
//! Benchmarks live in test/benchmark. If you run
//!     $ zig build bench -Doptimize=ReleaseFast
//! they run with large inputs and named results on stderr; narrow them with
//! -Dtest-filter='benchmark: <name>'.
//!
//! If you run
//!     $ zig build bench -Dbench-smoke
//! the benchmarks are run in "smoke" mode which uses small inputs, finishes quickly, and doesn't
//! print anything to stdout.

// Reference (2026-11-23, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, commit 1500699 + uncommitted changes):
//     a=1000
//     b=2000
//     hash: 3000
//     elapsed: 0.000 ms
test "benchmark: API tutorial" {
    var bench: Bench = .init(@src());
    defer bench.deinit();

    // Parameters are named, and have two default values.
    // The small value is used in tests, to prevent bitrot.
    // The large value is the canonical when running benchmark "for real".
    // You can pass custom values via env variables:
    //    $ rows=1000 zig build bench -Dtest-filter='benchmark: csv parse'
    const a = bench.parameter("a", 1, 1_000);
    const b = bench.parameter("b", 2, 2_000);

    bench.start(); // Built-in timer.
    const c = a + b;
    const elapsed = bench.stop();

    // Always print a "hash" of the run:
    // - to prevent compiler from optimizing the code away,
    // - to prevent YOU from "optimizing" the code by changing semantics.
    bench.report("hash: {}", .{c});
    // Print the time, and any other metrics you find important.
    bench.timing("elapsed", elapsed);

    // NB: print as little as possible, because humans read slowly.
    // It's the job of benchmark author to optimize for conciseness.

    // `bench` runs once. `bench-check` only repeats a slow workload.
}

const std = @import("std");
const snaptest = @import("snaptest.zig");
const test_options = @import("test_options");
const assert = std.debug.assert;

const mode: enum { smoke, benchmark } =
    // See build.zig for how this is ultimately determined.
    if (test_options.benchmark) .benchmark else .smoke;

started_ns: ?i128 = null,

const Bench = @This();

// Duration in milliseconds, ms, 1/1_000 of a second.
pub fn toMs(duration: u64) f64 {
    return @as(f64, @floatFromInt(duration)) / std.time.ns_per_ms;
}

/// Pass the test's source location through workload helpers so its actual
/// name, rather than the helper's name, labels the report.
pub fn init(comptime location: std.builtin.SourceLocation) Bench {
    if (mode == .benchmark) {
        const name = if (comptime std.mem.indexOf(u8, location.fn_name, "benchmark:")) |offset|
            location.fn_name[offset..]
        else
            location.fn_name;
        std.debug.print("\n=== {s} ===\n", .{name});
    }
    return .{};
}

pub fn timing(bench: *const Bench, label: []const u8, elapsed_ns: u64) void {
    bench.report("{s}: {d:.3} ms", .{ label, toMs(elapsed_ns) });
}

pub fn deinit(bench: *Bench) void {
    assert(bench.started_ns == null);
    bench.* = undefined;
}

pub fn parameter(
    b: *const Bench,
    comptime name: []const u8,
    value_smoke: u64,
    value_benchmark: u64,
) u64 {
    assert(value_smoke < value_benchmark);
    const value = parameter_fallible(name, value_smoke, value_benchmark) catch |err| switch (err) {
        error.InvalidCharacter, error.Overflow => @panic("invalid benchmark parameter value"),
    };
    b.report("{s}={}", .{ name, value });
    return value;
}

fn parameter_fallible(
    comptime name: []const u8,
    value_smoke: u64,
    value_benchmark: u64,
) std.fmt.ParseIntError!u64 {
    assert(value_smoke < value_benchmark);
    return switch (mode) {
        .smoke => value_smoke,
        .benchmark => benchmarkParameter(name, value_benchmark),
    };
}

fn benchmarkParameter(comptime name: []const u8, default: u64) std.fmt.ParseIntError!u64 {
    var environ_map = std.process.Environ.createMap(std.testing.environ, std.testing.allocator) catch @panic("out of memory reading benchmark env");
    defer environ_map.deinit();

    const value = environ_map.get(name) orelse return default;
    return std.fmt.parseInt(u64, value, 10);
}

pub fn start(bench: *Bench) void {
    bench.started_ns = std.Io.Timestamp.now(std.testing.io, .awake).toNanoseconds();
}

pub fn stop(bench: *Bench) u64 {
    const start_ns = bench.started_ns.?;
    const now_ns = std.Io.Timestamp.now(std.testing.io, .awake).toNanoseconds();
    const elapsed: u64 = @intCast(now_ns - start_ns);
    bench.started_ns = null;
    return elapsed;
}

pub fn info(_: *const Bench, comptime fmt: []const u8, args: anytype) void {
    switch (mode) {
        .smoke => {},
        .benchmark => std.debug.print(fmt ++ "\n", args),
    }
}

// One capture spans the whole workload, including helpers that construct
// their own Bench. Never include derived throughput or speedup in it.
threadlocal var capture: ?*std.Io.Writer = null;

pub fn report(bench: *const Bench, comptime fmt: []const u8, args: anytype) void {
    bench.info(fmt, args);
    if (capture) |out| out.print(fmt ++ "\n", args) catch @panic("benchmark output allocation failed");
}

fn sample(comptime site: std.builtin.SourceLocation, comptime workload: anytype, arena: std.mem.Allocator) ![]const u8 {
    var output = std.Io.Writer.Allocating.init(arena);
    assert(capture == null);
    capture = &output.writer;
    defer capture = null;
    try workload(site);
    const text = output.written();
    if (text.len == 0) return error.EmptyBenchmark;
    return text[0 .. text.len - 1];
}

/// The workload returns (and releases its resources) before each retry.
pub fn expect(comptime site: std.builtin.SourceLocation, comptime workload: anytype, comptime reference: []const u8) !void {
    if (mode == .smoke or !std.process.Environ.containsConstant(std.testing.environ, "MICA_BENCH_TOLERANCE")) return workload(site);
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const tolerance: f64 = @floatFromInt(try benchmarkParameter("MICA_BENCH_TOLERANCE", 25));
    var samples: [3][]const u8 = undefined;
    samples[0] = try sample(site, workload, a);
    if (try benchmarkParameter("BENCH_UPDATE", 0) == 1)
        return snaptest.snap(site, reference).rewrite(samples[0]);
    if (try compare(reference, samples[0..1], tolerance, false)) return;
    std.debug.print("Slow sample, retrying {s} twice\n", .{site.fn_name});
    for (samples[1..]) |*s| s.* = try sample(site, workload, a);
    if (!try compare(reference, &samples, tolerance, true)) return error.BenchmarkRegression;
}

const Timing = struct {
    label: []const u8,
    ms: f64,

    fn parse(line: []const u8) ?Timing {
        const body = std.mem.cutSuffix(u8, line, " ms") orelse return null;
        const split = std.mem.lastIndexOf(u8, body, ": ") orelse return null;
        const ms = std.fmt.parseFloat(f64, body[split + 2 ..]) catch return null;
        if (!std.math.isFinite(ms) or ms < 0) return null;
        return .{ .label = body[0..split], .ms = ms };
    }
};

fn compare(reference: []const u8, samples: []const []const u8, tolerance: f64, verbose: bool) !bool {
    assert(samples.len == 1 or samples.len == 3);
    var lines: [3]std.mem.SplitIterator(u8, .scalar) = undefined;
    for (samples, 0..) |s, i| lines[i] = std.mem.splitScalar(u8, s, '\n');
    var expected = std.mem.splitScalar(u8, reference, '\n');
    var passed = true;
    while (expected.next()) |line| {
        const baseline = Timing.parse(line);
        var times: [3]f64 = undefined;
        for (lines[0..samples.len], 0..) |*it, i| {
            const got = it.next() orelse return error.MissingBenchmarkOutput;
            if (baseline) |before| {
                if (Timing.parse(got)) |after| if (std.mem.eql(u8, before.label, after.label)) {
                    times[i] = after.ms;
                    continue;
                };
            } else if (std.mem.eql(u8, line, got)) continue;
            if (mode == .benchmark) std.debug.print("Benchmark output mismatch\n  expected: {s}\n  received: {s}\n", .{ line, got });
            return error.BenchmarkMismatch;
        }
        const before = baseline orelse continue;
        std.mem.sort(f64, times[0..samples.len], {}, std.sort.asc(f64));
        const actual = times[samples.len / 2];
        const limit = before.ms + @max(5, before.ms * tolerance / 100);
        if (actual > limit) {
            passed = false;
            if (verbose) std.debug.print("{s}: median {d:.3} ms, reference {d:.3} ms, limit {d:.3} ms\n", .{ before.label, actual, before.ms, limit });
        }
    }
    for (lines[0..samples.len]) |*it| if (it.next() != null) return error.ExtraBenchmarkOutput;
    return passed;
}

test "timing tolerance uses per-metric medians and an absolute floor" {
    const expected = "hash: 71\nparse: 100 ms\nsave: 2 ms";
    const high = "hash: 71\nparse: 126 ms\nsave: 1 ms";
    const low = "hash: 71\nparse: 105 ms\nsave: 7 ms";
    try std.testing.expect(!try compare(expected, &.{high}, 25, false));
    try std.testing.expect(try compare(expected, &.{ high, low, low }, 25, false));
    try std.testing.expect(!try compare(expected, &.{ high, low, high }, 25, false));
    try std.testing.expect(try compare(expected, &.{low}, 1, false));
    try std.testing.expectError(error.MissingBenchmarkOutput, compare(expected, &.{"hash: 71"}, 25, false));
    try std.testing.expectError(error.BenchmarkMismatch, compare(expected, &.{"hash: 72\nparse: 1 ms\nsave: 1 ms"}, 25, false));
    try std.testing.expectError(error.BenchmarkMismatch, compare(expected, &.{ low, high, "hash: 71\nparse: 1 ms\nload: 1 ms" }, 25, false));
}
