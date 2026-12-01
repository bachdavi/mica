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
//! - automatic regression detection.
//!
//! If you run
//!     $ ./zig/zig build test
//! the benchmarks are run in "test" mode which uses small inputs, finishes quickly, and doesn't
//! print anything to stdout.
//!
//! If you run
//!     $ zig build test -Doptimize=ReleaseFast -Dtest-filter='benchmark:'
//! the benchmarks run with large inputs and named results on stderr.
//! The `benchmark` in the test name is the secret code to unlock benchmarking code.

// Reference (2026-11-23, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, commit 1500699 + uncommitted changes):
//     a=1000
//     b=2000
//     hash: 3000
//     elapsed: 0.000 ms
test "benchmark: API tutorial" { // `benchmark:` in the name is important!
    var bench: Bench = .init(@src());
    defer bench.deinit();

    // Parameters are named, and have two default values.
    // The small value is used in tests, to prevent bitrot.
    // The large value is the canonical when running benchmark "for real".
    // You can pass custom values via env variables:
    //    $ a=92 zig build test -Dtest-filter='benchmark: API tutorial'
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

    // Each benchmark runs once. Use an external runner for repeated samples.
}

const std = @import("std");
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

pub fn report(_: *const Bench, comptime fmt: []const u8, args: anytype) void {
    switch (mode) {
        .smoke => {},
        .benchmark => std.debug.print(fmt ++ "\n", args),
    }
}
