//! Evaluation kernels, each exercised by a Mica program that applies one
//! kernel (a math function, an arithmetic operator, a conversion, a
//! comparison, a string predicate, a row-wise builtin, or an aggregate) to a
//! generated relation `input`.
//!
//! Each benchmark evaluates two programs: `input` alone (the baseline), and
//! `input` with `result`, which applies the kernel. Both are checked by a
//! requirement on their row count, so neither is dropped as unobservable.
//! The difference of the two evaluation times is the kernel's cost (plus the
//! materialization of `result`). Parsing, analysis, and planning are untimed.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const Ast = mica.Ast;
const Air = mica.Air;
const Plan = mica.Plan;
const Database = mica.Database;
const Evaluator = mica.evaluator;
const Grounding = mica.Grounding;
const model_builder = mica.model_builder;
const Bench = mica.Bench;

fn now() i128 {
    return std.Io.Timestamp.now(std.testing.io, .awake).toNanoseconds();
}

/// Evaluate `model` with an expectation that `relation` has `expected` rows over
/// `columns`; returns the evaluation time.
fn evaluate(model: []const u8, relation: []const u8, columns: []const u8, expected: u64) !u64 {
    const gpa = std.testing.allocator;
    const source = try std.fmt.allocPrintSentinel(gpa,
        \\{s}
        \\expect checked {{ exists checked_rows {{ checked_rows = std::count {{ for {s} where {s}({s}) }} and checked_rows = {d} }} }}
        \\
    , .{ model, columns, relation, columns, expected }, 0);
    defer gpa.free(source);
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    for (air.diagnostics) |diagnostic| std.debug.print("{s}\n", .{diagnostic.message});
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    var state = try Database.init(gpa, &plan);
    defer state.deinit(gpa);
    var grounding = try Grounding.init(gpa);
    defer grounding.deinit();
    const start = now();
    try Evaluator.execute(gpa, &plan, &state, .{ .grounding = &grounding });
    const elapsed: u64 = @intCast(now() - start);
    var model_result = try model_builder.build(gpa, &plan, &state, &grounding, .{});
    defer model_result.deinit();
    try std.testing.expectEqual(@as(usize, 0), model_result.expect_failures.len);
    return elapsed;
}

/// A generated relation `input` with `rows` rows over `columns`.
const Input = struct {
    definition: []const u8,
    columns: []const u8,
    rows: u64,
};

/// Time `input` alone, then `input` with `kernel` (which defines `result`
/// with `expected` rows over `columns`), and report both and the difference.
fn measure(bench: *Bench, input: Input, kernel: []const u8, columns: []const u8, expected: u64) !void {
    const gpa = std.testing.allocator;
    const baseline = try evaluate(input.definition, "input", input.columns, input.rows);
    const model = try std.fmt.allocPrint(gpa, "{s}\n{s}", .{ input.definition, kernel });
    defer gpa.free(model);
    const total = try evaluate(model, "result", columns, expected);
    bench.report("input rows={d}, result rows={d}", .{ input.rows, expected });
    bench.timing("input (baseline)", baseline);
    bench.timing("input + kernel", total);
    const kernel_ns = total -| baseline;
    bench.timing("kernel", kernel_ns);
    bench.report("kernel throughput: {d:.0} rows/s", .{@as(f64, @floatFromInt(input.rows)) / (@as(f64, @floatFromInt(@max(kernel_ns, 1))) / std.time.ns_per_s)});
}

/// `rows` rows (i, x): x is a fractional f64 in [0.5, 1.5).
fn reals(gpa: std.mem.Allocator, rows: u64) !Input {
    return .{
        .definition = try std.fmt.allocPrint(gpa,
            \\define input(i: i64, x: f64) {{ i in 0..{d} and exists k {{ k = (i % 1000) as f64 and x = k / 1000.0 + 0.5 }} }}
        , .{rows}),
        .columns = "i, x",
        .rows = rows,
    };
}

/// `rows` rows (i, g, x): `groups` groups, x as in `reals`.
fn groupedReals(gpa: std.mem.Allocator, rows: u64, groups: u64) !Input {
    return .{
        .definition = try std.fmt.allocPrint(gpa,
            \\define input(i: i64, g: i64, x: f64) {{ i in 0..{d} and g = i % {d} and exists k {{ k = (i % 1000) as f64 and x = k / 1000.0 + 0.5 }} }}
        , .{ rows, groups }),
        .columns = "i, g, x",
        .rows = rows,
    };
}

/// The decimal text of row `i` of `strings`.
fn text(buffer: []u8, i: u64) []const u8 {
    return std.fmt.bufPrint(buffer, "{d}", .{(i * 7919) % 1_000_003}) catch unreachable;
}

/// `rows` rows (i, s): s is the decimal text of a scrambled `i`.
fn strings(gpa: std.mem.Allocator, rows: u64) !Input {
    return .{
        .definition = try std.fmt.allocPrint(gpa,
            \\define input(i: i64, s: string) {{ i in 0..{d} and s = ((i * 7919) % 1000003) as string }}
        , .{rows}),
        .columns = "i, s",
        .rows = rows,
    };
}

/// Rows of `strings(rows)` whose text satisfies `predicate`.
fn countStrings(rows: u64, comptime predicate: fn ([]const u8) bool) u64 {
    var buffer: [32]u8 = undefined;
    var count: u64 = 0;
    for (0..rows) |i| count += @intFromBool(predicate(text(&buffer, i)));
    return count;
}

fn mapReal(comptime location: std.builtin.SourceLocation, kernel: []const u8, smoke: u64, rows: u64) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(location);
    defer bench.deinit();
    const input = try reals(gpa, bench.parameter("rows", smoke, rows));
    defer gpa.free(input.definition);
    try measure(&bench, input, kernel, "i, y", input.rows);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=1000000
//     input rows=1000000, result rows=1000000
//     input (baseline): 36.845 ms
//     input + kernel: 57.344 ms
//     kernel: 20.499 ms
//     kernel throughput: 48782670 rows/s
test "benchmark: kernel math sqrt" {
    try mapReal(@src(), "define result(i: i64, y: f64) { exists x { input(i, x) and y = std::math::sqrt(x) } }", 3_000, 1_000_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=1000000
//     input rows=1000000, result rows=1000000
//     input (baseline): 36.366 ms
//     input + kernel: 60.759 ms
//     kernel: 24.393 ms
//     kernel throughput: 40995648 rows/s
test "benchmark: kernel math sin" {
    try mapReal(@src(), "define result(i: i64, y: f64) { exists x { input(i, x) and y = std::math::sin(x) } }", 3_000, 1_000_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=1000000
//     input rows=1000000, result rows=1000000
//     input (baseline): 35.830 ms
//     input + kernel: 65.367 ms
//     kernel: 29.537 ms
//     kernel throughput: 33855365 rows/s
test "benchmark: kernel math exp" {
    try mapReal(@src(), "define result(i: i64, y: f64) { exists x { input(i, x) and y = std::math::exp(x) } }", 3_000, 1_000_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=1000000
//     input rows=1000000, result rows=1000000
//     input (baseline): 37.467 ms
//     input + kernel: 57.537 ms
//     kernel: 20.070 ms
//     kernel throughput: 49826849 rows/s
test "benchmark: kernel f64 multiply" {
    try mapReal(@src(), "define result(i: i64, y: f64) { exists x { input(i, x) and y = x * x } }", 3_000, 100_000_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=1000000
//     input rows=1000000, result rows=1000000
//     input (baseline): 36.211 ms
//     input + kernel: 58.030 ms
//     kernel: 21.819 ms
//     kernel throughput: 45832052 rows/s
test "benchmark: kernel f64 divide" {
    try mapReal(@src(), "define result(i: i64, y: f64) { exists x { input(i, x) and y = 1.0 / x } }", 3_000, 1_000_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=1000000
//     input rows=1000000, result rows=1000000
//     input (baseline): 36.546 ms
//     input + kernel: 87.976 ms
//     kernel: 51.430 ms
//     kernel throughput: 19443889 rows/s
test "benchmark: kernel builtin pow" {
    try mapReal(@src(), "define result(i: i64, y: f64) { exists x { input(i, x) and y = std::math::pow(x, 2.5) } }", 3_000, 1_000_000);
}

fn mapInteger(comptime location: std.builtin.SourceLocation, kernel: []const u8, smoke: u64, rows: u64) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(location);
    defer bench.deinit();
    const count = bench.parameter("rows", smoke, rows);
    const definition = try std.fmt.allocPrint(gpa, "define input(i: i64) {{ i in 0..{d} }}", .{count});
    defer gpa.free(definition);
    try measure(&bench, .{ .definition = definition, .columns = "i", .rows = count }, kernel, "i, y", count);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=1000000
//     input rows=1000000, result rows=1000000
//     input (baseline): 5.206 ms
//     input + kernel: 24.805 ms
//     kernel: 19.599 ms
//     kernel throughput: 51022577 rows/s
test "benchmark: kernel i64 multiply" {
    try mapInteger(@src(), "define result(i: i64, y: i64) { input(i) and y = i * 3 }", 3_000, 1_000_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=1000000
//     input rows=1000000, result rows=1000000
//     input (baseline): 5.049 ms
//     input + kernel: 24.274 ms
//     kernel: 19.225 ms
//     kernel throughput: 52016506 rows/s
test "benchmark: kernel i64 divide" {
    try mapInteger(@src(), "define result(i: i64, y: i64) { input(i) and y = i / 7 }", 3_000, 1_000_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=1000000
//     input rows=1000000, result rows=1000000
//     input (baseline): 5.639 ms
//     input + kernel: 24.773 ms
//     kernel: 19.134 ms
//     kernel throughput: 52262875 rows/s
test "benchmark: kernel i64 remainder" {
    try mapInteger(@src(), "define result(i: i64, y: i64) { input(i) and y = i % 7 }", 3_000, 1_000_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=1000000
//     input rows=1000000, result rows=1000000
//     input (baseline): 5.049 ms
//     input + kernel: 36.942 ms
//     kernel: 31.893 ms
//     kernel throughput: 31355170 rows/s
test "benchmark: kernel conversion i64 to f64" {
    try mapInteger(@src(), "define result(i: i64, y: f64) { input(i) and y = i as f64 }", 3_000, 1_000_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=1000000
//     input rows=1000000, result rows=250000
//     input (baseline): 37.280 ms
//     input + kernel: 39.123 ms
//     kernel: 1.843 ms
//     kernel throughput: 542532073 rows/s
test "benchmark: kernel comparison filter" {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(@src());
    defer bench.deinit();
    const input = try reals(gpa, bench.parameter("rows", 3_000, 1_000_000));
    defer gpa.free(input.definition);
    // x < 0.75 holds for k in [0, 250) of every 1000 rows.
    var expected: u64 = 0;
    for (0..input.rows) |i| expected += @intFromBool(i % 1000 < 250);
    try measure(&bench, input, "define result(i: i64) { exists x { input(i, x) and x < 0.75 } }", "i", expected);
}

fn stringPredicate(comptime location: std.builtin.SourceLocation, kernel: []const u8, comptime predicate: fn ([]const u8) bool) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(location);
    defer bench.deinit();
    const input = try strings(gpa, bench.parameter("rows", 3_000, 500_000));
    defer gpa.free(input.definition);
    try measure(&bench, input, kernel, "i", countStrings(input.rows, predicate));
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=500000
//     input rows=500000, result rows=22886
//     input (baseline): 62.556 ms
//     input + kernel: 66.816 ms
//     kernel: 4.261 ms
//     kernel throughput: 117357118 rows/s
test "benchmark: kernel string contains" {
    try stringPredicate(@src(), "define result(i: i64) { exists s { input(i, s) and std::string::contains(s, \"77\") } }", struct {
        fn f(s: []const u8) bool {
            return std.mem.indexOf(u8, s, "77") != null;
        }
    }.f);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=500000
//     input rows=500000, result rows=19806
//     input (baseline): 62.186 ms
//     input + kernel: 78.455 ms
//     kernel: 16.269 ms
//     kernel throughput: 30734082 rows/s
test "benchmark: kernel string like" {
    // Some 1, then any digit, then 3, anywhere: `%` restarts on mismatch.
    try stringPredicate(@src(), "define result(i: i64) { exists s { input(i, s) and std::string::like(s, \"%1_3%\") } }", struct {
        fn f(s: []const u8) bool {
            if (s.len < 3) return false;
            for (0..s.len - 2) |at| if (s[at] == '1' and s[at + 2] == '3') return true;
            return false;
        }
    }.f);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=500000
//     input rows=500000, result rows=5556
//     input (baseline): 61.686 ms
//     input + kernel: 62.302 ms
//     kernel: 0.616 ms
//     kernel throughput: 811907105 rows/s
test "benchmark: kernel string startsWith" {
    try stringPredicate(@src(), "define result(i: i64) { exists s { input(i, s) and std::string::startsWith(s, \"12\") } }", struct {
        fn f(s: []const u8) bool {
            return std.mem.startsWith(u8, s, "12");
        }
    }.f);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=500000
//     input rows=500000, result rows=500000
//     input (baseline): 60.469 ms
//     input + kernel: 76.680 ms
//     kernel: 16.211 ms
//     kernel throughput: 30843970 rows/s
test "benchmark: kernel builtin string length" {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(@src());
    defer bench.deinit();
    const input = try strings(gpa, bench.parameter("rows", 3_000, 500_000));
    defer gpa.free(input.definition);
    try measure(&bench, input, "define result(i: i64, n: i64) { exists s { input(i, s) and n = std::string::length(s) } }", "i, n", input.rows);
}

/// `aggregate` over `groupedReals`, one result row per group.
fn reduce(comptime location: std.builtin.SourceLocation, comptime aggregate: []const u8, smoke: u64, rows: u64, groups: u64) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(location);
    defer bench.deinit();
    const count = bench.parameter("rows", smoke, rows);
    const group_count = bench.parameter("groups", 10, groups);
    assert(group_count <= count);
    const input = try groupedReals(gpa, count, group_count);
    defer gpa.free(input.definition);
    // Every group has rows; `else` is the value an empty one would take.
    const default = if (comptime std.mem.eql(u8, aggregate, "sum")) "" else " orelse 0.0";
    const kernel = try std.fmt.allocPrint(gpa, "define result(g: i64, t: f64) {{ g in 0..{d} and t = std::" ++ aggregate ++ " {{ x for i, x where input(i, g, x) }}" ++ default ++ " }}", .{group_count});
    defer gpa.free(kernel);
    try measure(&bench, input, kernel, "g, t", group_count);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=500000
//     groups=16
//     input rows=500000, result rows=16
//     input (baseline): 20.513 ms
//     input + kernel: 59.378 ms
//     kernel: 38.865 ms
//     kernel throughput: 12865059 rows/s
test "benchmark: kernel reduce f64 sum few groups" {
    // Fractional values: every group total spills to the exact slow path.
    try reduce(@src(), "sum", 3_000, 500_000, 16);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=500000
//     groups=50000
//     input rows=500000, result rows=50000
//     input (baseline): 20.799 ms
//     input + kernel: 53.395 ms
//     kernel: 32.597 ms
//     kernel throughput: 15338894 rows/s
test "benchmark: kernel reduce f64 sum many groups" {
    try reduce(@src(), "sum", 3_000, 500_000, 50_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=500000
//     groups=1000
//     input rows=500000, result rows=1000
//     input (baseline): 20.539 ms
//     input + kernel: 58.862 ms
//     kernel: 38.323 ms
//     kernel throughput: 13047080 rows/s
test "benchmark: kernel reduce f64 avg" {
    try reduce(@src(), "avg", 3_000, 500_000, 1_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=500000
//     groups=1000
//     input rows=500000, result rows=1000
//     input (baseline): 20.340 ms
//     input + kernel: 56.056 ms
//     kernel: 35.716 ms
//     kernel throughput: 13999263 rows/s
test "benchmark: kernel reduce f64 min" {
    try reduce(@src(), "min", 3_000, 500_000, 1_000);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=500000
//     groups=1000
//     input rows=500000, result rows=1000
//     input (baseline): 20.476 ms
//     input + kernel: 47.935 ms
//     kernel: 27.459 ms
//     kernel throughput: 18208912 rows/s
test "benchmark: kernel reduce count" {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(@src());
    defer bench.deinit();
    const rows = bench.parameter("rows", 3_000, 500_000);
    const groups = bench.parameter("groups", 10, 1_000);
    const input = try groupedReals(gpa, rows, groups);
    defer gpa.free(input.definition);
    const kernel = try std.fmt.allocPrint(gpa, "use std::{{count}}; define result(g: i64, n: u64) {{ g in 0..{d} and n = count {{ for i where input(i, g, _) }} }}", .{groups});
    defer gpa.free(kernel);
    try measure(&bench, input, kernel, "g, n", groups);
}

// Reference (2026-11-27, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, initial uncommitted tree):
//     rows=500000
//     groups=1000
//     input rows=500000, result rows=1000
//     input (baseline): 11.321 ms
//     input + kernel: 42.791 ms
//     kernel: 31.470 ms
//     kernel throughput: 15888211 rows/s
test "benchmark: kernel reduce i64 sum" {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(@src());
    defer bench.deinit();
    const rows = bench.parameter("rows", 3_000, 500_000);
    const groups = bench.parameter("groups", 10, 1_000);
    const definition = try std.fmt.allocPrint(gpa, "define input(i: i64, g: i64) {{ i in 0..{d} and g = i % {d} }}", .{ rows, groups });
    defer gpa.free(definition);
    const kernel = try std.fmt.allocPrint(gpa, "use std::{{sum}}; define result(g: i64, t: i64) {{ g in 0..{d} and t = sum {{ i for i where input(i, g) }} }}", .{groups});
    defer gpa.free(kernel);
    try measure(&bench, .{ .definition = definition, .columns = "i, g", .rows = rows }, kernel, "g, t", groups);
}
