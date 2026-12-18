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
        \\expect checked {{ std::count {{ for ({s}) in {s} }} = {d} }}
        \\
    , .{ model, columns, relation, expected }, 0);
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
    bench.info("kernel throughput: {d:.0} rows/s", .{@as(f64, @floatFromInt(input.rows)) / (@as(f64, @floatFromInt(@max(kernel_ns, 1))) / std.time.ns_per_s)});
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

test "benchmark: kernel math sqrt" {
    try Bench.expect(@src(), benchKernelMathSqrt,
        \\rows=1000000
        \\input rows=1000000, result rows=1000000
        \\input (baseline): 17.124 ms
        \\input + kernel: 24.143 ms
        \\kernel: 7.019 ms
    );
}

fn benchKernelMathSqrt(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try mapReal(benchmark_site, "define result(i: i64, y: f64) { exists x { (i, x) in input and y = std::math::sqrt(x) } }", 3_000, 1_000_000);
}

test "benchmark: kernel math sin" {
    try Bench.expect(@src(), benchKernelMathSin,
        \\rows=1000000
        \\input rows=1000000, result rows=1000000
        \\input (baseline): 16.796 ms
        \\input + kernel: 28.011 ms
        \\kernel: 11.216 ms
    );
}

fn benchKernelMathSin(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try mapReal(benchmark_site, "define result(i: i64, y: f64) { exists x { (i, x) in input and y = std::math::sin(x) } }", 3_000, 1_000_000);
}

test "benchmark: kernel math exp" {
    try Bench.expect(@src(), benchKernelMathExp,
        \\rows=1000000
        \\input rows=1000000, result rows=1000000
        \\input (baseline): 16.897 ms
        \\input + kernel: 30.768 ms
        \\kernel: 13.871 ms
    );
}

fn benchKernelMathExp(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try mapReal(benchmark_site, "define result(i: i64, y: f64) { exists x { (i, x) in input and y = std::math::exp(x) } }", 3_000, 1_000_000);
}

test "benchmark: kernel f64 multiply" {
    try Bench.expect(@src(), benchKernelF64Multiply,
        \\rows=100000000
        \\input rows=100000000, result rows=100000000
        \\input (baseline): 1877.120 ms
        \\input + kernel: 2785.144 ms
        \\kernel: 908.024 ms
    );
}

fn benchKernelF64Multiply(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try mapReal(benchmark_site, "define result(i: i64, y: f64) { exists x { (i, x) in input and y = x * x } }", 3_000, 100_000_000);
}

test "benchmark: kernel f64 divide" {
    try Bench.expect(@src(), benchKernelF64Divide,
        \\rows=1000000
        \\input rows=1000000, result rows=1000000
        \\input (baseline): 17.468 ms
        \\input + kernel: 25.109 ms
        \\kernel: 7.641 ms
    );
}

fn benchKernelF64Divide(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try mapReal(benchmark_site, "define result(i: i64, y: f64) { exists x { (i, x) in input and y = 1.0 / x } }", 3_000, 1_000_000);
}

test "benchmark: kernel builtin pow" {
    try Bench.expect(@src(), benchKernelBuiltinPow,
        \\rows=1000000
        \\input rows=1000000, result rows=1000000
        \\input (baseline): 17.556 ms
        \\input + kernel: 44.584 ms
        \\kernel: 27.028 ms
    );
}

fn benchKernelBuiltinPow(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try mapReal(benchmark_site, "define result(i: i64, y: f64) { exists x { (i, x) in input and y = std::math::pow(x, 2.5) } }", 3_000, 1_000_000);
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

test "benchmark: kernel i64 multiply" {
    try Bench.expect(@src(), benchKernelI64Multiply,
        \\rows=1000000
        \\input rows=1000000, result rows=1000000
        \\input (baseline): 10.053 ms
        \\input + kernel: 15.662 ms
        \\kernel: 5.609 ms
    );
}

fn benchKernelI64Multiply(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try mapInteger(benchmark_site, "define result(i: i64, y: i64) { i in input and y = i * 3 }", 3_000, 1_000_000);
}

test "benchmark: kernel i64 divide" {
    try Bench.expect(@src(), benchKernelI64Divide,
        \\rows=1000000
        \\input rows=1000000, result rows=1000000
        \\input (baseline): 9.959 ms
        \\input + kernel: 15.782 ms
        \\kernel: 5.823 ms
    );
}

fn benchKernelI64Divide(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try mapInteger(benchmark_site, "define result(i: i64, y: i64) { i in input and y = i / 7 }", 3_000, 1_000_000);
}

test "benchmark: kernel i64 remainder" {
    try Bench.expect(@src(), benchKernelI64Remainder,
        \\rows=1000000
        \\input rows=1000000, result rows=1000000
        \\input (baseline): 10.014 ms
        \\input + kernel: 15.664 ms
        \\kernel: 5.650 ms
    );
}

fn benchKernelI64Remainder(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try mapInteger(benchmark_site, "define result(i: i64, y: i64) { i in input and y = i % 7 }", 3_000, 1_000_000);
}

test "benchmark: kernel conversion i64 to f64" {
    try Bench.expect(@src(), benchKernelConversionI64ToF64,
        \\rows=1000000
        \\input rows=1000000, result rows=1000000
        \\input (baseline): 10.110 ms
        \\input + kernel: 17.741 ms
        \\kernel: 7.631 ms
    );
}

fn benchKernelConversionI64ToF64(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try mapInteger(benchmark_site, "define result(i: i64, y: f64) { i in input and y = i as f64 }", 3_000, 1_000_000);
}

test "benchmark: kernel comparison filter" {
    try Bench.expect(@src(), benchKernelComparisonFilter,
        \\rows=1000000
        \\input rows=1000000, result rows=250000
        \\input (baseline): 17.359 ms
        \\input + kernel: 14.562 ms
        \\kernel: 0.000 ms
    );
}

fn benchKernelComparisonFilter(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const input = try reals(gpa, bench.parameter("rows", 3_000, 1_000_000));
    defer gpa.free(input.definition);
    // x < 0.75 holds for k in [0, 250) of every 1000 rows.
    var expected: u64 = 0;
    for (0..input.rows) |i| expected += @intFromBool(i % 1000 < 250);
    try measure(&bench, input, "define result(i: i64) { exists x { (i, x) in input and x < 0.75 } }", "i", expected);
}

fn stringPredicate(comptime location: std.builtin.SourceLocation, kernel: []const u8, comptime predicate: fn ([]const u8) bool) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(location);
    defer bench.deinit();
    const input = try strings(gpa, bench.parameter("rows", 3_000, 500_000));
    defer gpa.free(input.definition);
    try measure(&bench, input, kernel, "i", countStrings(input.rows, predicate));
}

test "benchmark: kernel string contains" {
    try Bench.expect(@src(), benchKernelStringContains,
        \\rows=500000
        \\input rows=500000, result rows=22886
        \\input (baseline): 44.219 ms
        \\input + kernel: 46.204 ms
        \\kernel: 1.985 ms
    );
}

fn benchKernelStringContains(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try stringPredicate(benchmark_site, "define result(i: i64) { exists s { (i, s) in input and std::string::contains(s, \"77\") } }", struct {
        fn f(s: []const u8) bool {
            return std.mem.indexOf(u8, s, "77") != null;
        }
    }.f);
}

test "benchmark: kernel string like" {
    try Bench.expect(@src(), benchKernelStringLike,
        \\rows=500000
        \\input rows=500000, result rows=19806
        \\input (baseline): 44.014 ms
        \\input + kernel: 58.252 ms
        \\kernel: 14.239 ms
    );
}

fn benchKernelStringLike(comptime benchmark_site: std.builtin.SourceLocation) !void {
    // Some 1, then any digit, then 3, anywhere: `%` restarts on mismatch.
    try stringPredicate(benchmark_site, "define result(i: i64) { exists s { (i, s) in input and std::string::like(s, \"%1_3%\") } }", struct {
        fn f(s: []const u8) bool {
            if (s.len < 3) return false;
            for (0..s.len - 2) |at| if (s[at] == '1' and s[at + 2] == '3') return true;
            return false;
        }
    }.f);
}

test "benchmark: kernel string startsWith" {
    try Bench.expect(@src(), benchKernelStringStartsWith,
        \\rows=500000
        \\input rows=500000, result rows=5556
        \\input (baseline): 44.690 ms
        \\input + kernel: 43.260 ms
        \\kernel: 0.000 ms
    );
}

fn benchKernelStringStartsWith(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try stringPredicate(benchmark_site, "define result(i: i64) { exists s { (i, s) in input and std::string::startsWith(s, \"12\") } }", struct {
        fn f(s: []const u8) bool {
            return std.mem.startsWith(u8, s, "12");
        }
    }.f);
}

test "benchmark: kernel builtin string length" {
    try Bench.expect(@src(), benchKernelBuiltinStringLength,
        \\rows=500000
        \\input rows=500000, result rows=500000
        \\input (baseline): 45.262 ms
        \\input + kernel: 52.564 ms
        \\kernel: 7.303 ms
    );
}

fn benchKernelBuiltinStringLength(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const input = try strings(gpa, bench.parameter("rows", 3_000, 500_000));
    defer gpa.free(input.definition);
    try measure(&bench, input, "define result(i: i64, n: i64) { exists s { (i, s) in input and n = std::string::length(s) } }", "i, n", input.rows);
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
    const kernel = try std.fmt.allocPrint(gpa, "define result(g: i64, t: f64) {{ g in 0..{d} and t = std::" ++ aggregate ++ " {{ x for i, x where (i, g, x) in input }}" ++ default ++ " }}", .{group_count});
    defer gpa.free(kernel);
    try measure(&bench, input, kernel, "g, t", group_count);
}

test "benchmark: kernel reduce f64 sum few groups" {
    try Bench.expect(@src(), benchKernelReduceF64SumFewGroups,
        \\rows=500000
        \\groups=16
        \\input rows=500000, result rows=16
        \\input (baseline): 9.861 ms
        \\input + kernel: 12.687 ms
        \\kernel: 2.826 ms
    );
}

fn benchKernelReduceF64SumFewGroups(comptime benchmark_site: std.builtin.SourceLocation) !void {
    // Fractional values: every group total spills to the exact slow path.
    try reduce(benchmark_site, "sum", 3_000, 500_000, 16);
}

test "benchmark: kernel reduce f64 sum many groups" {
    try Bench.expect(@src(), benchKernelReduceF64SumManyGroups,
        \\rows=500000
        \\groups=50000
        \\input rows=500000, result rows=50000
        \\input (baseline): 9.671 ms
        \\input + kernel: 33.850 ms
        \\kernel: 24.179 ms
    );
}

fn benchKernelReduceF64SumManyGroups(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try reduce(benchmark_site, "sum", 3_000, 500_000, 50_000);
}

test "benchmark: kernel reduce f64 avg" {
    try Bench.expect(@src(), benchKernelReduceF64Avg,
        \\rows=500000
        \\groups=1000
        \\input rows=500000, result rows=1000
        \\input (baseline): 9.937 ms
        \\input + kernel: 16.102 ms
        \\kernel: 6.165 ms
    );
}

fn benchKernelReduceF64Avg(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try reduce(benchmark_site, "avg", 3_000, 500_000, 1_000);
}

test "benchmark: kernel reduce f64 min" {
    try Bench.expect(@src(), benchKernelReduceF64Min,
        \\rows=500000
        \\groups=1000
        \\input rows=500000, result rows=1000
        \\input (baseline): 9.675 ms
        \\input + kernel: 12.914 ms
        \\kernel: 3.239 ms
    );
}

fn benchKernelReduceF64Min(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try reduce(benchmark_site, "min", 3_000, 500_000, 1_000);
}

test "benchmark: kernel reduce count" {
    try Bench.expect(@src(), benchKernelReduceCount,
        \\rows=500000
        \\groups=1000
        \\input rows=500000, result rows=1000
        \\input (baseline): 9.750 ms
        \\input + kernel: 12.764 ms
        \\kernel: 3.014 ms
    );
}

fn benchKernelReduceCount(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const rows = bench.parameter("rows", 3_000, 500_000);
    const groups = bench.parameter("groups", 10, 1_000);
    const input = try groupedReals(gpa, rows, groups);
    defer gpa.free(input.definition);
    const kernel = try std.fmt.allocPrint(gpa, "use std::{{count}}; define result(g: i64, n: u64) {{ g in 0..{d} and n = count {{ for i where (i, g, _) in input }} }}", .{groups});
    defer gpa.free(kernel);
    try measure(&bench, input, kernel, "g, n", groups);
}

test "benchmark: kernel reduce i64 sum" {
    try Bench.expect(@src(), benchKernelReduceI64Sum,
        \\rows=500000
        \\groups=1000
        \\input rows=500000, result rows=1000
        \\input (baseline): 6.910 ms
        \\input + kernel: 10.001 ms
        \\kernel: 3.091 ms
    );
}

fn benchKernelReduceI64Sum(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const rows = bench.parameter("rows", 3_000, 500_000);
    const groups = bench.parameter("groups", 10, 1_000);
    const definition = try std.fmt.allocPrint(gpa, "define input(i: i64, g: i64) {{ i in 0..{d} and g = i % {d} }}", .{ rows, groups });
    defer gpa.free(definition);
    const kernel = try std.fmt.allocPrint(gpa, "use std::{{sum}}; define result(g: i64, t: i64) {{ g in 0..{d} and t = sum {{ i for i where (i, g) in input }} }}", .{groups});
    defer gpa.free(kernel);
    try measure(&bench, .{ .definition = definition, .columns = "i, g", .rows = rows }, kernel, "g, t", groups);
}
