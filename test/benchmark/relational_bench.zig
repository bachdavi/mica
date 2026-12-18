//! Relational workloads for the optimizer: joins written in a bad order,
//! late filters, join keys equated by a comparison, aggregates over joins,
//! recursion (closures, and paths that carry values and routes as in
//! `examples/assembly_planning`), dead definitions, arithmetic chains, and intermediate
//! definitions that inlining dissolves (a filter or a join order across
//! them). Each program computes a relation `result` that a
//! requirement checks (its row count must equal the expected one), so the
//! result stays observable (`Air.observable`) and optimizations cannot drop
//! it; the dead-definition workload checks only a small live relation.
//!
//! Timed: evaluation and the solver model build (grounding the requirement).
//! Parsing, analysis, and planning are untimed. The expected row counts are
//! computed here, outside the timer. `optimize=0` runs a benchmark without
//! optimizations (default in benchmark mode: all); smoke tests run without.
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

/// Evaluate `model` (which defines `result`) with an expectation that `result` has
/// `expected` rows, and that it holds. `columns` are the variables
/// of `result`'s head, as written in the requirement's count.
fn measure(bench: *Bench, model: []const u8, columns: []const u8, expected: u64) !void {
    const times = try evaluate(bench, model, columns, expected, bench.parameter("optimize", 0, 1) == 1);
    bench.timing("evaluation", times.evaluation);
    bench.timing("TOTAL", times.total);
    bench.report("result rows={d}", .{expected});
}

const Times = struct { evaluation: u64, total: u64 };

/// `measure`, optimized or not; returns the times instead of reporting.
fn evaluate(bench: *Bench, model: []const u8, columns: []const u8, expected: u64, optimize: bool) !Times {
    const gpa = std.testing.allocator;
    const source = try std.fmt.allocPrintSentinel(gpa,
        \\{s}
        \\expect checked {{ exists n {{ n = std::count {{ for {s} where ({s}) in result }} and n = {d} }} }}
        \\
    , .{ model, columns, columns, expected }, 0);
    defer gpa.free(source);
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = optimize });
    defer air.deinit();
    for (air.diagnostics) |diagnostic| std.debug.print("{s}\n", .{diagnostic.message});
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    const visible = try air.observable(gpa);
    defer gpa.free(visible);
    const result = for (air.relations, 0..) |relation, id| {
        if (std.mem.eql(u8, relation.name, "result")) break id;
    } else return error.MissingResult;
    try std.testing.expect(visible[result]);
    var dead: usize = 0;
    for (visible) |seen| dead += @intFromBool(!seen);
    if (dead != 0) bench.report("unobservable relations={d}", .{dead});

    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    var state = try Database.init(gpa, &plan);
    defer state.deinit(gpa);
    var grounding = try Grounding.init(gpa);
    defer grounding.deinit();
    const start = now();
    try Evaluator.execute(gpa, &plan, &state, .{ .grounding = &grounding });
    const evaluated = now();
    var model_result = try model_builder.build(gpa, &plan, &state, &grounding, .{});
    defer model_result.deinit();
    const built = now();

    // The expectation `checked` holds.
    try std.testing.expectEqual(@as(usize, 0), model_result.expect_failures.len);
    return .{ .evaluation = @intCast(evaluated - start), .total = @intCast(built - start) };
}

/// Evaluate `model` without and with optimization, and report both
/// evaluation times and their ratio.
fn measureOptimized(bench: *Bench, model: []const u8, columns: []const u8, expected: u64) !void {
    const before = try evaluate(bench, model, columns, expected, false);
    const after = try evaluate(bench, model, columns, expected, true);
    bench.timing("unoptimized", before.evaluation);
    bench.timing("optimized", after.evaluation);
    bench.info("speedup: {d:.2}x", .{@as(f64, @floatFromInt(before.evaluation)) / @as(f64, @floatFromInt(@max(after.evaluation, 1)))});
    bench.report("result rows={d}", .{expected});
}

/// Evaluate `inputs` alone, then with `result` (which defines `result`
/// from them) without optimization (hash joins) and with it (leapfrog
/// joins). The inputs' time is the baseline: the rest is the join and the
/// materialization of its result.
fn measureLeapfrog(bench: *Bench, inputs: []const u8, result: []const u8, columns: []const u8, expected: u64) !void {
    const gpa = std.testing.allocator;
    const alone = try std.fmt.allocPrint(gpa, "{s}\ndefine result(only: i64) {{ only in 0..1 }}", .{inputs});
    defer gpa.free(alone);
    const model = try std.fmt.allocPrint(gpa, "{s}\n{s}", .{ inputs, result });
    defer gpa.free(model);
    const baseline = (try evaluate(bench, alone, "only", 1, true)).evaluation;
    const hash = (try evaluate(bench, model, columns, expected, false)).evaluation -| baseline;
    const leapfrog = (try evaluate(bench, model, columns, expected, true)).evaluation -| baseline;
    bench.timing("inputs (baseline)", baseline);
    bench.timing("unoptimized (hash join)", hash);
    bench.timing("optimized (leapfrog join)", leapfrog);
    bench.info("speedup: {d:.2}x", .{@as(f64, @floatFromInt(hash)) / @as(f64, @floatFromInt(@max(leapfrog, 1)))});
    bench.report("result rows={d}", .{expected});
}

/// `x mod m`, written with the operators Mica has.
fn mod(comptime x: []const u8, comptime m: []const u8) []const u8 {
    return "(" ++ x ++ " - (" ++ x ++ " / " ++ m ++ ") * " ++ m ++ ")";
}

test "benchmark: relational star join in a bad order" {
    try Bench.expect(@src(), benchRelationalStarJoinInABadOrder,
        \\facts=8000000
        \\optimize=1
        \\unobservable relations=1
        \\evaluation: 195.562 ms
        \\TOTAL: 195.570 ms
        \\result rows=800001
    );
}

fn benchRelationalStarJoinInABadOrder(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const facts = bench.parameter("facts", 3_000, 8_000_000);
    // Dimensions first, the selective one last, the fact table at the end.
    const model = try std.fmt.allocPrint(gpa,
        \\define fact(i: i64, a: i64, b: i64, c: i64) {{ i in 0..{d} and a = {s} and b = {s} and c = {s} }}
        \\define da(a: i64, x: i64) {{ a in 0..100 and x = a + 1 }}
        \\define db(b: i64, y: i64) {{ b in 0..1000 and y = b * 2 }}
        \\define dd(c: i64, z: i64) {{ c in 0..10 and z = c * 3 }}
        \\define dc(c: i64) {{ c in 0..10 and c < 1 }}
        \\define result(i: i64, x: i64, y: i64) {{ exists a, b, c, z {{ (a, x) in da and (b, y) in db and (c, z) in dd and c in dc and (i, a, b, c) in fact }} }}
    , .{ facts, mod("i / 7", "100"), mod("i", "1000"), mod("i / 3", "10") });
    defer gpa.free(model);
    var expected: u64 = 0;
    for (0..facts) |i| expected += @intFromBool((i / 3) % 10 == 0);
    try measure(&bench, model, "i, x, y", expected);
}

test "benchmark: relational chain join in a bad order" {
    try Bench.expect(@src(), benchRelationalChainJoinInABadOrder,
        \\size=600000
        \\optimize=1
        \\evaluation: 220.975 ms
        \\TOTAL: 220.982 ms
        \\result rows=200
    );
}

fn benchRelationalChainJoinInABadOrder(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const size = bench.parameter("size", 2_000, 600_000);
    const fanout = 20;
    // e1 is tiny and selective; the chain is written from the large end.
    const model = try std.fmt.allocPrint(gpa,
        \\define e1(a: i64, b: i64) {{ a in 0..10 and b = a * 13 }}
        \\define e2(b: i64, c: i64) {{ b in 0..{d} and c = b + 1 }}
        \\define e3(c: i64, d: i64) {{ c in 0..{d} and d = c * 2 }}
        \\define e4(d: i64, e: i64) {{ e in 0..{d} and d = e / {d} }}
        \\define result(a: i64, e: i64) {{ exists b, c, d {{ (d, e) in e4 and (c, d) in e3 and (b, c) in e2 and (a, b) in e1 }} }}
    , .{ size, size, size * fanout, fanout });
    defer gpa.free(model);
    // a -> b = 13a -> c = 13a + 1 -> d = 26a + 2 -> `fanout` values of e.
    var expected: u64 = 0;
    for (0..10) |a| {
        const b = a * 13;
        const d = (b + 1) * 2;
        if (b < size and b + 1 < size and d < size) expected += fanout;
    }
    try measure(&bench, model, "a, e", expected);
}

test "benchmark: relational selective filter written after a large join" {
    try Bench.expect(@src(), benchRelationalSelectiveFilterWrittenAfterALargeJoin,
        \\size=4000000
        \\optimize=1
        \\evaluation: 81.754 ms
        \\TOTAL: 81.762 ms
        \\result rows=200
    );
}

fn benchRelationalSelectiveFilterWrittenAfterALargeJoin(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const size = bench.parameter("size", 2_000, 4_000_000);
    const model = try std.fmt.allocPrint(gpa,
        \\define left(i: i64, k: i64) {{ i in 0..{d} and k = i / 10 }}
        \\define right(k: i64, j: i64) {{ j in 0..{d} and k = j / 10 }}
        \\define result(i: i64, j: i64) {{ exists k {{ (i, k) in left and (k, j) in right and i < 20 }} }}
    , .{ size, size });
    defer gpa.free(model);
    try measure(&bench, model, "i, j", 20 * 10);
}

test "benchmark: relational group-by aggregate over a join" {
    try Bench.expect(@src(), benchRelationalGroupByAggregateOverAJoin,
        \\orders=4000000
        \\optimize=1
        \\evaluation: 146.779 ms
        \\TOTAL: 146.785 ms
        \\result rows=50
    );
}

fn benchRelationalGroupByAggregateOverAJoin(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const orders = bench.parameter("orders", 5_000, 4_000_000);
    const model = try std.fmt.allocPrint(gpa,
        \\use std::{{sum}};
        \\define order(o: i64, c: i64, amount: i64) {{ o in 0..{d} and c = o / 10 and amount = {s} }}
        \\define customer(c: i64, g: i64) {{ c in 0..{d} and g = {s} }}
        \\define result(g: i64, t: i64) {{ g in 0..{d} and t = sum {{ amount for o, c, amount where (o, c, amount) in order and (c, g) in customer }} }}
    , .{ orders, mod("o", "13"), orders / 10, mod("c", "50"), @min(50, orders / 10) });
    defer gpa.free(model);
    try measure(&bench, model, "g, t", @min(50, orders / 10));
}

test "benchmark: relational group-by sum over a many-to-many join" {
    try Bench.expect(@src(), benchRelationalGroupBySumOverAManyToManyJoin,
        \\orders=500000
        \\optimize=1
        \\evaluation: 91.981 ms
        \\TOTAL: 91.987 ms
        \\result rows=8
    );
}

fn benchRelationalGroupBySumOverAManyToManyJoin(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const orders = bench.parameter("orders", 2_000, 500_000);
    const segments = 8;
    // Every customer is in every segment, so each segment's total is the
    // exact sum of all (decimal) amounts, which `all` computes without the
    // join; a total that rounds differently fails the check.
    const model = try std.fmt.allocPrint(gpa,
        \\use std::{{sum}};
        \\define order(o: i64, c: i64, amount: f64) {{ o in 0..{d} and c = o / 10 and exists x {{ x = ({s}) as f64 and amount = x / 10.0 }} }}
        \\define segment(c: i64, g: i64) {{ c in 0..{d} and g in 0..{d} }}
        \\define total(g: i64, t: f64) {{ g in 0..{d} and t = sum {{ amount for o, c, amount where (o, c, amount) in order and (c, g) in segment }} }}
        \\define all(t: f64) {{ t = sum {{ amount for o, c, amount where (o, c, amount) in order }} }}
        \\define result(g: i64) {{ exists t {{ (g, t) in total and t in all }} }}
    , .{ orders, mod("o", "10"), orders / 10, segments, segments });
    defer gpa.free(model);
    try measure(&bench, model, "g", segments);
}

test "benchmark: relational count over a many-to-many join" {
    try Bench.expect(@src(), benchRelationalCountOverAManyToManyJoin,
        \\orders=550000
        \\optimize=1
        \\evaluation: 95.590 ms
        \\TOTAL: 95.597 ms
        \\result rows=4
    );
}

fn benchRelationalCountOverAManyToManyJoin(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const orders = bench.parameter("orders", 2_000, 550_000);
    const warehouses = 8;
    // Each order meets its customer's warehouses, two per region: a region
    // counts every order twice.
    const model = try std.fmt.allocPrint(gpa,
        \\use std::{{count}};
        \\define order(o: i64, c: i64) {{ o in 0..{d} and c = o / 10 }}
        \\define stock(c: i64, w: i64, r: i64) {{ c in 0..{d} and w in 0..{d} and r = {s} }}
        \\define total(r: i64, n: u64) {{ r in 0..4 and n = count {{ for o, c, w where (o, c) in order and (c, w, r) in stock }} }}
        \\define result(r: i64) {{ (r, {d}) in total }}
    , .{ orders, orders / 10, warehouses, mod("w", "4"), orders * warehouses / 4 });
    defer gpa.free(model);
    try measure(&bench, model, "r", 4);
}

test "benchmark: relational sum over a product" {
    try Bench.expect(@src(), benchRelationalSumOverAProduct,
        \\items=20000
        \\hours=200
        \\optimize=1
        \\evaluation: 38.229 ms
        \\TOTAL: 38.237 ms
        \\result rows=16
    );
}

fn benchRelationalSumOverAProduct(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const items = bench.parameter("items", 2_000, 20_000);
    const hours = bench.parameter("hours", 20, 200);
    // Each (item, hour) pair is a contribution, so a group's total is its
    // items' total times the hours, which `per_item` computes without the
    // product.
    const model = try std.fmt.allocPrint(gpa,
        \\use std::{{sum}};
        \\define item(i: i64, g: i64, a: i64) {{ i in 0..{d} and g = {s} and a = {s} }}
        \\define hour(h: i64) {{ h in 0..{d} }}
        \\define total(g: i64, t: i64) {{ g in 0..16 and t = sum {{ a for i, a, h where (i, g, a) in item and h in hour }} }}
        \\define perItem(g: i64, s: i64) {{ g in 0..16 and s = sum {{ a for i, a where (i, g, a) in item }} }}
        \\define result(g: i64) {{ exists t, s {{ (g, t) in total and (g, s) in perItem and t = s * {d} }} }}
    , .{ items, mod("i", "16"), mod("i", "7"), hours, hours });
    defer gpa.free(model);
    try measure(&bench, model, "g", 16);
}

test "benchmark: relational join keys equated by a comparison" {
    try Bench.expect(@src(), benchRelationalJoinKeysEquatedByAComparison,
        \\size=12000
        \\optimize=1
        \\evaluation: 2.693 ms
        \\TOTAL: 2.698 ms
        \\result rows=60000
    );
}

fn benchRelationalJoinKeysEquatedByAComparison(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const size = bench.parameter("size", 300, 12_000);
    // Written as a product filtered by `a = b`; propagation makes `a` the
    // join key of both calls.
    const model = try std.fmt.allocPrint(gpa,
        \\define left(i: i64, k: i64) {{ i in 0..{d} and k = i / 7 }}
        \\define right(j: i64, k: i64) {{ j in 0..{d} and k = j / 5 }}
        \\define result(i: i64, j: i64) {{ exists a, b {{ (i, a) in left and (j, b) in right and a = b }} }}
    , .{ size, size });
    defer gpa.free(model);
    // Key k has the i in [7k, 7k + 7) and the j in [5k, 5k + 5) below size.
    var expected: u64 = 0;
    for (0..size / 5 + 1) |k| expected += (@min(size, 7 * k + 7) -| 7 * k) * (@min(size, 5 * k + 5) -| 5 * k);
    try measure(&bench, model, "i, j", expected);
}

/// Pairs (x, y), x != y, with y reachable from x along `edges` (adjacency
/// lists over `nodes` nodes); `from` restricts x to one node.
fn reachable(gpa: std.mem.Allocator, nodes: usize, edges: []const [2]u32, from: ?u32) !u64 {
    const starts = try gpa.alloc(u32, nodes + 1);
    defer gpa.free(starts);
    @memset(starts, 0);
    for (edges) |edge| starts[edge[0] + 1] += 1;
    for (1..starts.len) |i| starts[i] += starts[i - 1];
    const targets = try gpa.alloc(u32, edges.len);
    defer gpa.free(targets);
    const fill = try gpa.dupe(u32, starts[0..nodes]);
    defer gpa.free(fill);
    for (edges) |edge| {
        targets[fill[edge[0]]] = edge[1];
        fill[edge[0]] += 1;
    }
    const seen = try gpa.alloc(u32, nodes);
    defer gpa.free(seen);
    @memset(seen, std.math.maxInt(u32));
    var stack: std.ArrayList(u32) = try .initCapacity(gpa, nodes);
    defer stack.deinit(gpa);
    var total: u64 = 0;
    for (0..nodes) |source| {
        if (from) |only| if (source != only) continue;
        const s: u32 = @intCast(source);
        stack.clearRetainingCapacity();
        stack.appendAssumeCapacity(s);
        // Paths of length >= 1: the source counts only when on a cycle.
        while (stack.pop()) |node| {
            for (targets[starts[node]..starts[node + 1]]) |next| {
                if (seen[next] == s) continue;
                seen[next] = s;
                total += 1;
                stack.appendAssumeCapacity(next);
            }
        }
    }
    return total;
}

const closure =
    \\define result(x: i64, y: i64) { (x, y) in edge or exists z { (x, z) in result and (z, y) in edge } }
;

test "benchmark: relational transitive closure of a chain" {
    try Bench.expect(@src(), benchRelationalTransitiveClosureOfAChain,
        \\nodes=350
        \\optimize=1
        \\evaluation: 37.274 ms
        \\TOTAL: 37.279 ms
        \\result rows=61425
    );
}

fn benchRelationalTransitiveClosureOfAChain(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const n = bench.parameter("nodes", 100, 350);
    const model = try std.fmt.allocPrint(gpa, "define edge(x: i64, y: i64) {{ x in 0..{d} and y = x + 1 }}\n{s}", .{ n, closure });
    defer gpa.free(model);
    try measure(&bench, model, "x, y", n * (n + 1) / 2);
}

test "benchmark: relational transitive closure of a grid" {
    try Bench.expect(@src(), benchRelationalTransitiveClosureOfAGrid,
        \\width=33
        \\optimize=1
        \\evaluation: 62.060 ms
        \\TOTAL: 62.065 ms
        \\result rows=313632
    );
}

fn benchRelationalTransitiveClosureOfAGrid(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const w = bench.parameter("width", 10, 33);
    const model = try std.fmt.allocPrint(gpa,
        \\define edge(x: i64, y: i64) {{
        \\    (exists r, c {{ r in 0..{d} and c in 0..{d} and x = r * {d} + c and y = x + 1 }}) or
        \\    (exists r, c {{ r in 0..{d} and c in 0..{d} and x = r * {d} + c and y = x + {d} }})
        \\}}
        \\{s}
    , .{ w, w - 1, w, w - 1, w, w, w, closure });
    defer gpa.free(model);
    var expected: u64 = 0;
    for (0..w) |r| for (0..w) |c| {
        expected += (w - r) * (w - c) - 1;
    };
    try measure(&bench, model, "x, y", expected);
}

/// `count` random edges over `nodes` nodes as literal rows, and the edges.
fn randomGraph(gpa: std.mem.Allocator, nodes: u32, count: usize, seed: u64) !struct { []u8, [][2]u32 } {
    var prng = std.Random.DefaultPrng.init(seed);
    const random = prng.random();
    const edges = try gpa.alloc([2]u32, count);
    errdefer gpa.free(edges);
    var text: std.Io.Writer.Allocating = .init(gpa);
    errdefer text.deinit();
    try text.writer.writeAll("define edge {");
    for (edges, 0..) |*edge, i| {
        edge.* = .{ random.uintLessThan(u32, nodes), random.uintLessThan(u32, nodes) };
        try text.writer.print("{s} ({d}, {d})", .{ if (i == 0) "" else ";", edge[0], edge[1] });
    }
    try text.writer.writeAll(" }\n");
    return .{ try text.toOwnedSlice(), edges };
}

test "benchmark: relational transitive closure of a random graph" {
    try Bench.expect(@src(), benchRelationalTransitiveClosureOfARandomGraph,
        \\nodes=3200
        \\optimize=1
        \\evaluation: 83.691 ms
        \\TOTAL: 83.696 ms
        \\result rows=276466
    );
}

fn benchRelationalTransitiveClosureOfARandomGraph(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const n = bench.parameter("nodes", 60, 3_200);
    // Average out-degree 1.1: past the giant-component threshold, so the
    // closure is dense but the graph is not one cycle.
    const facts, const edges = try randomGraph(gpa, @intCast(n), n * 11 / 10, 0x7c);
    defer gpa.free(facts);
    defer gpa.free(edges);
    const model = try std.fmt.allocPrint(gpa, "{s}{s}", .{ facts, closure });
    defer gpa.free(model);
    try measure(&bench, model, "x, y", try reachable(gpa, n, edges, null));
}

test "benchmark: relational same generation" {
    try Bench.expect(@src(), benchRelationalSameGeneration,
        \\nodes=2800
        \\optimize=1
        \\evaluation: 375.097 ms
        \\TOTAL: 375.106 ms
        \\result rows=3511719
    );
}

fn benchRelationalSameGeneration(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const n = bench.parameter("nodes", 100, 2_800);
    const arity = 3;
    const model = try std.fmt.allocPrint(gpa,
        \\define parent(x: i64, p: i64) {{ x in 1..{d} and p = (x - 1) / {d} }}
        \\define result(x: i64, y: i64) {{
        \\    (exists p {{ (x, p) in parent and (y, p) in parent }}) or
        \\    (exists a, b {{ (x, a) in parent and (a, b) in result and (y, b) in parent }})
        \\}}
    , .{ n, arity });
    defer gpa.free(model);
    // Nodes at the same depth >= 1 are of one generation.
    const depth = try gpa.alloc(u32, n);
    defer gpa.free(depth);
    depth[0] = 0;
    var width: [64]u64 = @splat(0);
    for (1..n) |x| {
        depth[x] = depth[(x - 1) / arity] + 1;
        width[depth[x]] += 1;
    }
    var expected: u64 = 0;
    for (width) |count| expected += count * count;
    try measure(&bench, model, "x, y", expected);
}

test "benchmark: relational recursion queried with a bound argument" {
    try Bench.expect(@src(), benchRelationalRecursionQueriedWithABoundArgument,
        \\nodes=350
        \\optimize=1
        \\evaluation: 37.325 ms
        \\TOTAL: 37.330 ms
        \\result rows=350
    );
}

fn benchRelationalRecursionQueriedWithABoundArgument(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const n = bench.parameter("nodes", 100, 350);
    // Only the nodes reachable from 0 are needed, not the whole closure.
    const model = try std.fmt.allocPrint(gpa,
        \\define edge(x: i64, y: i64) {{ x in 0..{d} and y = x + 1 }}
        \\define reach(x: i64, y: i64) {{ (x, y) in edge or exists z {{ (x, z) in reach and (z, y) in edge }} }}
        \\define result(y: i64) {{ (0, y) in reach }}
    , .{n});
    defer gpa.free(model);
    try measure(&bench, model, "y", n);
}

test "benchmark: relational dead definitions around one requirement" {
    try Bench.expect(@src(), benchRelationalDeadDefinitionsAroundOneRequirement,
        \\size=6000
        \\optimize=1
        \\unobservable relations=120
        \\evaluation: 0.103 ms
        \\TOTAL: 0.107 ms
        \\result rows=62
    );
}

fn benchRelationalDeadDefinitionsAroundOneRequirement(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const size = bench.parameter("size", 200, 6_000);
    const dead = 40;
    var text: std.Io.Writer.Allocating = .init(gpa);
    defer text.deinit();
    try text.writer.print("use std::{{sum}};\ndefine base(i: i64, k: i64) {{ i in 0..{d} and k = {s} }}\n", .{ size, mod("i", "97") });
    // Joins, aggregates, and a division that reaches no result, none of
    // which the requirement reads.
    for (0..dead) |d| try text.writer.print(
        \\define dead{d}(i: i64, j: i64) {{ exists k {{ (i, k) in base and (j, k) in base and i + {d} > j }} }}
        \\define deadTotal{d}(k: i64, t: i64) {{ k in 0..97 and t = sum {{ i / (k - {d}) for i where (i, k) in base }} }}
        \\
    , .{ d, d, d, d });
    try text.writer.writeAll("define result(i: i64) { exists k { (i, k) in base and k = 3 } }\n");
    var expected: u64 = 0;
    for (0..size) |i| expected += @intFromBool(i % 97 == 3);
    try measure(&bench, text.written(), "i", expected);
}

test "benchmark: relational arithmetic, filter, and projection chain" {
    try Bench.expect(@src(), benchRelationalArithmeticFilterAndProjectionChain,
        \\size=4000000
        \\optimize=1
        \\evaluation: 193.901 ms
        \\TOTAL: 193.910 ms
        \\result rows=3199998
    );
}

fn benchRelationalArithmeticFilterAndProjectionChain(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const size = bench.parameter("size", 5_000, 4_000_000);
    const model = try std.fmt.allocPrint(gpa,
        \\define s1(i: i64, a: i64) {{ i in 0..{d} and a = i * 3 + 1 }}
        \\define s2(i: i64, b: i64) {{ exists a {{ (i, a) in s1 and b = a - 7 and b > 0 }} }}
        \\define s3(i: i64, c: i64) {{ exists b {{ (i, b) in s2 and c = b / 2 }} }}
        \\define s4(i: i64, d: i64) {{ exists c {{ (i, c) in s3 and d = c * c - c and {s} != 0 }} }}
        \\define result(d: i64) {{ exists i {{ (i, d) in s4 }} }}
    , .{ size, mod("c", "5") });
    defer gpa.free(model);
    // b steps by 3, so every i gives its own c >= 1, and d = c² - c is
    // increasing in c: distinct i give distinct d.
    var expected: u64 = 0;
    for (0..size) |i| {
        const b = @as(i64, @intCast(i * 3 + 1)) - 7;
        if (b <= 0) continue;
        expected += @intFromBool(@mod(@divTrunc(b, 2), 5) != 0);
    }
    try measure(&bench, model, "d", expected);
}

test "benchmark: relational filter on a definition over a large join" {
    try Bench.expect(@src(), benchRelationalFilterOnADefinitionOverALargeJoin,
        \\size=600000
        \\optimize=1
        \\unobservable relations=1
        \\evaluation: 11.638 ms
        \\TOTAL: 11.647 ms
        \\result rows=200
    );
}

fn benchRelationalFilterOnADefinitionOverALargeJoin(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const size = bench.parameter("size", 2_000, 600_000);
    // `pairs` has 10 rows per `left` row; only 20 `left` rows pass the filter
    // its consumer applies.
    const model = try std.fmt.allocPrint(gpa,
        \\define left(i: i64, k: i64) {{ i in 0..{d} and k = i / 10 }}
        \\define right(k: i64, j: i64) {{ j in 0..{d} and k = j / 10 }}
        \\define pairs(i: i64, j: i64) {{ exists k {{ (i, k) in left and (k, j) in right }} }}
        \\define result(i: i64, j: i64) {{ (i, j) in pairs and i < 20 }}
    , .{ size, size });
    defer gpa.free(model);
    try measure(&bench, model, "i, j", 20 * 10);
}

test "benchmark: relational equality of two head variables" {
    try Bench.expect(@src(), benchRelationalEqualityOfTwoHeadVariables,
        \\size=6000
        \\optimize=1
        \\evaluation: 1.920 ms
        \\TOTAL: 1.924 ms
        \\result rows=30000
    );
}

fn benchRelationalEqualityOfTwoHeadVariables(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const size = bench.parameter("size", 300, 6_000);
    // `a` and `b` are both columns of `result`, so propagation keeps them
    // apart; the join orderer makes `a = b` the key of a hash join.
    const model = try std.fmt.allocPrint(gpa,
        \\define left(i: i64, k: i64) {{ i in 0..{d} and k = i / 7 }}
        \\define right(j: i64, k: i64) {{ j in 0..{d} and k = j / 5 }}
        \\define result(i: i64, j: i64, a: i64, b: i64) {{ (i, a) in left and (j, b) in right and a = b }}
    , .{ size, size });
    defer gpa.free(model);
    var expected: u64 = 0;
    for (0..size / 5 + 1) |k| expected += (@min(size, 7 * k + 7) -| 7 * k) * (@min(size, 5 * k + 5) -| 5 * k);
    try measure(&bench, model, "i, j, a, b", expected);
}

test "benchmark: relational join order across intermediate definitions" {
    try Bench.expect(@src(), benchRelationalJoinOrderAcrossIntermediateDefinitions,
        \\size=1000000
        \\optimize=1
        \\unobservable relations=2
        \\evaluation: 31.091 ms
        \\TOTAL: 31.100 ms
        \\result rows=12
    );
}

fn benchRelationalJoinOrderAcrossIntermediateDefinitions(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const size = bench.parameter("size", 2_000, 1_000_000);
    // `wide` joins two large relations into one four times larger; only the
    // rows matching the three `tiny` keys survive its consumer.
    const model = try std.fmt.allocPrint(gpa,
        \\define big(a: i64, b: i64) {{ a in 0..{d} and b = a / 4 }}
        \\define mid(b: i64, c: i64) {{ c in 0..{d} and b = c / 4 }}
        \\define tiny(c: i64) {{ c in 0..3 }}
        \\define wide(a: i64, c: i64) {{ exists b {{ (a, b) in big and (b, c) in mid }} }}
        \\define result(a: i64, c: i64) {{ (a, c) in wide and c in tiny }}
    , .{ size, size });
    defer gpa.free(model);
    // c < 3 has b = 0, which a < 4 have.
    try measure(&bench, model, "a, c", 4 * 3);
}

test "benchmark: relational filters over a wide stored relation" {
    try Bench.expect(@src(), benchRelationalFiltersOverAWideStoredRelation,
        \\size=2000000
        \\optimize=1
        \\evaluation: 49.521 ms
        \\TOTAL: 49.529 ms
        \\result rows=1461125
    );
}

fn benchRelationalFiltersOverAWideStoredRelation(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const size = bench.parameter("size", 5_000, 2_000_000);
    // Five filters on `wide`, each keeping most rows: unfused, every one
    // gathers all four columns.
    const model = try std.fmt.allocPrint(gpa,
        \\define wide(i: i64, a: i64, b: i64, c: i64) {{ i in 0..{d} and a = {s} and b = {s} and c = {s} }}
        \\define result(i: i64) {{ exists a, b, c {{ (i, a, b, c) in wide and a != 3 and b != 5 and c != 7 and a != b and i >= 10 }} }}
    , .{ size, mod("i", "11"), mod("i", "13"), mod("i", "17") });
    defer gpa.free(model);
    var expected: u64 = 0;
    for (10..size) |i| {
        const a = i % 11;
        const b = i % 13;
        expected += @intFromBool(a != 3 and b != 5 and i % 17 != 7 and a != b);
    }
    try measure(&bench, model, "i", expected);
}

/// An entity `Item` of `rows` rows with four fields.
const item_entity =
    \\entity Item(id: i64) {{ a: i64, b: i64, c: i64, d: i64 }}
    \\define Item(id, a, b, c, d) {{ exists n {{ n in 0..{d} and id = n as Item and a = n + 1 and b = n * 2 and c = n / 3 and d = n - 7 }} }}
    \\
;

test "benchmark: relational entity fields of its own rows" {
    try Bench.expect(@src(), benchRelationalEntityFieldsOfItsOwnRows,
        \\rows=1000000
        \\unobservable relations=1
        \\unobservable relations=1
        \\unoptimized: 205.052 ms
        \\optimized: 25.340 ms
        \\result rows=1000000
    );
}

fn benchRelationalEntityFieldsOfItsOwnRows(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const rows = bench.parameter("rows", 2_000, 1_000_000);
    // Four field reads of the row the body already scans: no join is needed.
    const model = try std.fmt.allocPrint(gpa, item_entity ++
        \\define result(i: Item, s: i64) {{ (i, _, _, _, _) in Item and s = i.a + i.b + i.c + i.d }}
    , .{rows});
    defer gpa.free(model);
    try measureOptimized(&bench, model, "i, s", rows);
}

test "benchmark: relational entity fields through a reference" {
    try Bench.expect(@src(), benchRelationalEntityFieldsThroughAReference,
        \\rows=500000
        \\references=2000000
        \\unoptimized: 525.279 ms
        \\optimized: 305.880 ms
        \\result rows=2000000
    );
}

fn benchRelationalEntityFieldsThroughAReference(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const rows = bench.parameter("rows", 2_000, 500_000);
    const references = bench.parameter("references", 3_000, 2_000_000);
    // Four fields of the referenced row: one lookup by key instead of four.
    const model = try std.fmt.allocPrint(gpa, item_entity ++
        \\define order(o: i64, i: Item) {{ o in 0..{d} and i = ((o * 7919) % {d}) as Item }}
        \\define result(o: i64, s: i64) {{ exists i {{ (o, i) in order and s = i.a + i.b + i.c + i.d }} }}
    , .{ rows, references, rows });
    defer gpa.free(model);
    try measureOptimized(&bench, model, "o, s", references);
}

test "benchmark: relational leapfrog of two relations with every key" {
    try Bench.expect(@src(), benchRelationalLeapfrogOfTwoRelationsWithEveryKey,
        \\rows=2000000
        \\inputs (baseline): 36.443 ms
        \\unoptimized (hash join): 96.939 ms
        \\optimized (leapfrog join): 54.261 ms
        \\result rows=2000000
    );
}

fn benchRelationalLeapfrogOfTwoRelationsWithEveryKey(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const rows = bench.parameter("rows", 2_000, 2_000_000);
    // Both hold every key: the join advances both cursors row by row.
    const inputs = try std.fmt.allocPrint(gpa,
        \\define weight(i: i64) -> (w: i64) {{ i in 0..{d} and w = i * 3 }}
        \\define stock(i: i64) -> (a: i64) {{ i in 0..{d} and a = i + 7 }}
    , .{ rows, rows });
    defer gpa.free(inputs);
    const result =
        \\define result(i: i64, s: i64) { exists w, a { (i, w) in weight and (i, a) in stock and s = w + a } }
    ;
    try measureLeapfrog(&bench, inputs, result, "i, s", rows);
}

test "benchmark: relational leapfrog of a small and a large relation" {
    try Bench.expect(@src(), benchRelationalLeapfrogOfASmallAndALargeRelation,
        \\rows=8000000
        \\inputs (baseline): 73.786 ms
        \\unoptimized (hash join): 85.198 ms
        \\optimized (leapfrog join): 3.395 ms
        \\result rows=8000
    );
}

fn benchRelationalLeapfrogOfASmallAndALargeRelation(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const rows = bench.parameter("rows", 4_000, 8_000_000);
    const step = 1000;
    // Every `step`th key of the large relation: seeks skip the rest.
    const inputs = try std.fmt.allocPrint(gpa,
        \\define large(i: i64) -> (w: i64) {{ i in 0..{d} and w = i * 3 }}
        \\define small(i: i64) -> (a: i64) {{ exists n {{ n in 0..{d} and i = n * {d} and a = n + 7 }} }}
    , .{ rows, rows / step, step });
    defer gpa.free(inputs);
    const result =
        \\define result(i: i64, s: i64) { exists w, a { (i, w) in large and (i, a) in small and s = w + a } }
    ;
    try measureLeapfrog(&bench, inputs, result, "i, s", rows / step);
}

test "benchmark: relational leapfrog of four relations on one key" {
    try Bench.expect(@src(), benchRelationalLeapfrogOfFourRelationsOnOneKey,
        \\rows=1000000
        \\inputs (baseline): 35.133 ms
        \\unoptimized (hash join): 119.859 ms
        \\optimized (leapfrog join): 45.745 ms
        \\result rows=1000000
    );
}

fn benchRelationalLeapfrogOfFourRelationsOnOneKey(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const rows = bench.parameter("rows", 2_000, 1_000_000);
    // One pass over four cursors instead of three hash tables.
    const inputs = try std.fmt.allocPrint(gpa,
        \\define a(i: i64) -> (x: i64) {{ i in 0..{d} and x = i + 1 }}
        \\define b(i: i64) -> (x: i64) {{ i in 0..{d} and x = i * 2 }}
        \\define c(i: i64) -> (x: i64) {{ i in 0..{d} and x = i / 3 }}
        \\define d(i: i64) -> (x: i64) {{ i in 0..{d} and x = i - 7 }}
    , .{ rows, rows, rows, rows });
    defer gpa.free(inputs);
    const result =
        \\define result(i: i64, s: i64) { exists w, x, y, z { (i, w) in a and (i, x) in b and (i, y) in c and (i, z) in d and s = w + x + y + z } }
    ;
    try measureLeapfrog(&bench, inputs, result, "i, s", rows);
}

test "benchmark: relational leapfrog on a string key" {
    try Bench.expect(@src(), benchRelationalLeapfrogOnAStringKey,
        \\rows=1000000
        \\inputs (baseline): 601.229 ms
        \\unoptimized (hash join): 114.593 ms
        \\optimized (leapfrog join): 110.818 ms
        \\result rows=1000000
    );
}

fn benchRelationalLeapfrogOnAStringKey(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const rows = bench.parameter("rows", 2_000, 1_000_000);
    // Text keys compare through two string tables at every step.
    const inputs = try std.fmt.allocPrint(gpa,
        \\define name(n: i64, k: string) {{ n in 0..{d} and k = n as string }}
        \\define weight(k: string) -> (w: i64) {{ exists n {{ (n, k) in name and w = n * 3 }} }}
        \\define stock(k: string) -> (a: i64) {{ exists n {{ (n, k) in name and a = n + 7 }} }}
    , .{rows});
    defer gpa.free(inputs);
    const result =
        \\define result(k: string, s: i64) { exists w, a { (k, w) in weight and (k, a) in stock and s = w + a } }
    ;
    try measureLeapfrog(&bench, inputs, result, "k, s", rows);
}

test "benchmark: relational leapfrog driven by a filtered relation" {
    try Bench.expect(@src(), benchRelationalLeapfrogDrivenByAFilteredRelation,
        \\rows=2000000
        \\inputs (baseline): 36.358 ms
        \\unoptimized (hash join): 100.663 ms
        \\optimized (leapfrog join): 51.076 ms
        \\result rows=1999990
    );
}

fn benchRelationalLeapfrogDrivenByAFilteredRelation(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const rows = bench.parameter("rows", 2_000, 2_000_000);
    // The filter's output is a stream in key order: it drives, `stock` seeks.
    const inputs = try std.fmt.allocPrint(gpa,
        \\define weight(i: i64) -> (w: i64) {{ i in 0..{d} and w = i * 3 }}
        \\define stock(i: i64) -> (a: i64) {{ i in 0..{d} and a = i + 7 }}
    , .{ rows, rows });
    defer gpa.free(inputs);
    const result =
        \\define result(i: i64, s: i64) { exists w, a { (i, w) in weight and w >= 30 and (i, a) in stock and s = w + a } }
    ;
    try measureLeapfrog(&bench, inputs, result, "i, s", rows - 10);
}

test "benchmark: relational leapfrog skipping a filtered large relation" {
    try Bench.expect(@src(), benchRelationalLeapfrogSkippingAFilteredLargeRelation,
        \\rows=8000000
        \\inputs (baseline): 73.368 ms
        \\unoptimized (hash join): 98.316 ms
        \\optimized (leapfrog join): 9.423 ms
        \\result rows=8000
    );
}

fn benchRelationalLeapfrogSkippingAFilteredLargeRelation(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const rows = bench.parameter("rows", 4_000, 8_000_000);
    const step = 1000;
    // The large side is filtered, so it is the driver; the small side's
    // keys make its scan skip ahead (`Operator.skipBelow`).
    const inputs = try std.fmt.allocPrint(gpa,
        \\define large(i: i64) -> (w: i64) {{ i in 0..{d} and w = i * 3 }}
        \\define small(i: i64) -> (a: i64) {{ exists n {{ n in 0..{d} and i = n * {d} and a = n + 7 }} }}
    , .{ rows, rows / step, step });
    defer gpa.free(inputs);
    const result =
        \\define result(i: i64, s: i64) { exists w, a { (i, w) in large and w >= 0 and (i, a) in small and s = w + a } }
    ;
    try measureLeapfrog(&bench, inputs, result, "i, s", rows / step);
}

test "benchmark: relational leapfrog of two filtered relations" {
    try Bench.expect(@src(), benchRelationalLeapfrogOfTwoFilteredRelations,
        \\rows=2000000
        \\inputs (baseline): 37.081 ms
        \\unoptimized (hash join): 103.004 ms
        \\optimized (leapfrog join): 64.887 ms
        \\result rows=1999990
    );
}

fn benchRelationalLeapfrogOfTwoFilteredRelations(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const rows = bench.parameter("rows", 2_000, 2_000_000);
    // Two streams in key order: one drives, the other is buffered.
    const inputs = try std.fmt.allocPrint(gpa,
        \\define weight(i: i64) -> (w: i64) {{ i in 0..{d} and w = i * 3 }}
        \\define stock(i: i64) -> (a: i64) {{ i in 0..{d} and a = i + 7 }}
    , .{ rows, rows });
    defer gpa.free(inputs);
    const result =
        \\define result(i: i64, s: i64) { exists w, a { (i, w) in weight and w >= 30 and (i, a) in stock and a >= 17 and s = w + a } }
    ;
    try measureLeapfrog(&bench, inputs, result, "i, s", rows - 10);
}

/// An edge of a bill of materials: `qty` units of `to` per `from`.
const PathEdge = struct { from: u32, to: u32, qty: f64 };

/// Row counts of the three path workloads over an acyclic graph.
const PathCounts = struct {
    /// Distinct (item, part) with a path: the closure.
    pairs: u64,
    /// Distinct (item, part, level, qty): paths without their route merge
    /// where these agree.
    keys: u64,
    /// Every path: the route tells them apart.
    paths: u64,
};

/// Enumerates every path of the acyclic graph `edges` over `nodes` nodes,
/// multiplying quantities from the start of each path, in the order the
/// recursive rule multiplies them, so equal products are bit-equal.
fn countPaths(gpa: std.mem.Allocator, nodes: u32, edges: []const PathEdge) !PathCounts {
    const starts = try gpa.alloc(u32, nodes + 1);
    defer gpa.free(starts);
    @memset(starts, 0);
    for (edges) |edge| starts[edge.from + 1] += 1;
    for (1..starts.len) |i| starts[i] += starts[i - 1];
    const sorted = try gpa.alloc(PathEdge, edges.len);
    defer gpa.free(sorted);
    const fill = try gpa.dupe(u32, starts[0..nodes]);
    defer gpa.free(fill);
    for (edges) |edge| {
        sorted[fill[edge.from]] = edge;
        fill[edge.from] += 1;
    }

    const Frame = struct { node: u32, level: u32, qty: f64 };
    const Key = struct { part: u32, level: u32, qty: u64 };
    var stack: std.ArrayList(Frame) = try .initCapacity(gpa, edges.len);
    defer stack.deinit(gpa);
    var keys: std.AutoHashMapUnmanaged(Key, void) = .empty;
    defer keys.deinit(gpa);
    const seen = try gpa.alloc(u32, nodes);
    defer gpa.free(seen);
    @memset(seen, std.math.maxInt(u32));

    var counts: PathCounts = .{ .pairs = 0, .keys = 0, .paths = 0 };
    for (0..nodes) |source| {
        const s: u32 = @intCast(source);
        keys.clearRetainingCapacity();
        stack.clearRetainingCapacity();
        stack.appendAssumeCapacity(.{ .node = s, .level = 0, .qty = 1.0 });
        while (stack.pop()) |frame| {
            if (frame.level > 0) {
                counts.paths += 1;
                if (seen[frame.node] != s) {
                    seen[frame.node] = s;
                    counts.pairs += 1;
                }
                try keys.put(gpa, .{ .part = frame.node, .level = frame.level, .qty = @bitCast(frame.qty) }, {});
            }
            for (sorted[starts[frame.node]..starts[frame.node + 1]]) |edge| {
                // The first edge of a path is its quantity, as in the base rule.
                const qty = if (frame.level == 0) edge.qty else frame.qty * edge.qty;
                try stack.append(gpa, .{ .node = edge.to, .level = frame.level + 1, .qty = qty });
            }
        }
        counts.keys += keys.count();
    }
    assert(counts.pairs <= counts.keys and counts.keys <= counts.paths);
    return counts;
}

/// The closure of `edge`: what is inside what.
const path_closure =
    \\define result(item: i64, part: i64) { (item, part, _) in edge }
    \\define result(item: i64, part: i64) { exists mid { (item, mid) in result and (mid, part, _) in edge } }
;
/// Every path with its depth and the product of its quantities, as in
/// `examples/assembly_planning`, but without the route: paths that agree on
/// these merge.
const path_quantities =
    \\define result(item: i64, part: i64, level: i64, qty: f64) { (item, part, qty) in edge and level = 1 }
    \\define result(item: i64, part: i64, level: i64, qty: f64) {
    \\    exists mid, above, qty_above, each {
    \\        (item, mid, above, qty_above) in result and (mid, part, each) in edge and
    \\        level = above + 1 and level in depth and qty = qty_above * each
    \\    }
    \\}
;
/// `path_quantities` with the route of each path, built with `concat`: one
/// row per path.
const path_routes =
    \\define result(item: i64, part: i64, level: i64, route: string, qty: f64) {
    \\    (item, part, qty) in edge and level = 1 and route = part as string
    \\}
    \\define result(item: i64, part: i64, level: i64, route: string, qty: f64) {
    \\    exists mid, above, route_above, qty_above, each {
    \\        (item, mid, above, route_above, qty_above) in result and (mid, part, each) in edge and
    \\        level = above + 1 and level in depth and
    \\        route = std::string::concat(route_above, "/", part as string) and
    \\        qty = qty_above * each
    \\    }
    \\}
;

/// Times the closure, the paths with quantities, and the paths with routes
/// over `graph` (Mica rules defining `edge(key parent, key child, qty)`),
/// whose edges are `edges`. `depth` exceeds the longest path, so no path is
/// cut off.
fn measurePaths(bench: *Bench, graph: []const u8, nodes: u32, edges: []const PathEdge, depth: u64) !void {
    const gpa = std.testing.allocator;
    const optimize = bench.parameter("optimize", 0, 1) == 1;
    const counts = try countPaths(gpa, nodes, edges);
    // The closure needs no depth; declared there, it would be dead.
    const levels = try std.fmt.allocPrint(gpa, "define depth {{ 1..{d} }}\n", .{depth});
    defer gpa.free(levels);
    const workloads = [_]struct { rules: []const u8, columns: []const u8, rows: u64, label: []const u8, depth: bool }{
        .{ .rules = path_closure, .columns = "item, part", .rows = counts.pairs, .label = "closure", .depth = false },
        .{ .rules = path_quantities, .columns = "item, part, level, qty", .rows = counts.keys, .label = "paths with quantities", .depth = true },
        .{ .rules = path_routes, .columns = "item, part, level, route, qty", .rows = counts.paths, .label = "paths with routes", .depth = true },
    };
    for (workloads) |workload| {
        const model = try std.fmt.allocPrint(gpa, "{s}\n{s}{s}", .{ graph, if (workload.depth) levels else "", workload.rules });
        defer gpa.free(model);
        const times = try evaluate(bench, model, workload.columns, workload.rows, optimize);
        bench.timing(workload.label, times.evaluation);
    }
    bench.report("edges={d} pairs={d} distinct quantities={d} paths={d}", .{ edges.len, counts.pairs, counts.keys, counts.paths });
}

test "benchmark: relational paths through a tree" {
    try Bench.expect(@src(), benchRelationalPathsThroughATree,
        \\nodes=150000
        \\optimize=1
        \\closure: 83.104 ms
        \\paths with quantities: 120.993 ms
        \\paths with routes: 476.120 ms
        \\edges=149999 pairs=1233495 distinct quantities=1233495 paths=1233495
    );
}

fn benchRelationalPathsThroughATree(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const n = bench.parameter("nodes", 200, 150_000);
    const fanout = 4;
    // Node `c`'s parent is (c - 1) / 4: one path per (ancestor, descendant).
    const graph = try std.fmt.allocPrint(gpa,
        \\define edge(parent: i64, child: i64) -> (qty: f64) {{
        \\    child in 1..{d} and parent = (child - 1) / {d} and qty = (child % 3 + 1) as f64
        \\}}
    , .{ n, fanout });
    defer gpa.free(graph);
    const edges = try gpa.alloc(PathEdge, n - 1);
    defer gpa.free(edges);
    for (edges, 1..) |*edge, child| edge.* = .{ .from = @intCast((child - 1) / fanout), .to = @intCast(child), .qty = @floatFromInt(child % 3 + 1) };
    try measurePaths(&bench, graph, @intCast(n), edges, std.math.log2_int_ceil(u64, n) + 1);
}

test "benchmark: relational paths through a layered graph" {
    try Bench.expect(@src(), benchRelationalPathsThroughALayeredGraph,
        \\width=200
        \\optimize=1
        \\closure: 7.232 ms
        \\paths with quantities: 12.422 ms
        \\paths with routes: 407.725 ms
        \\edges=4200 pairs=39200 distinct quantities=64400 paths=981600
    );
}

fn benchRelationalPathsThroughALayeredGraph(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const width = bench.parameter("width", 10, 200);
    const layers = 8;
    const fanout = 3;
    // Each node of a layer uses three of the next, shared with other nodes:
    // a node starts 3 + 9 + ... paths, one per sequence of choices.
    const graph = try std.fmt.allocPrint(gpa,
        \\define edge(parent: i64, child: i64) -> (qty: f64) {{
        \\    exists layer, i, j {{
        \\        layer in 0..{d} and i in 0..{d} and j in 0..{d} and
        \\        parent = layer * {d} + i and child = (layer + 1) * {d} + (i + j * 7) % {d} and
        \\        qty = (j + 1) as f64
        \\    }}
        \\}}
    , .{ layers - 1, width, fanout, width, width, width });
    defer gpa.free(graph);
    const edges = try gpa.alloc(PathEdge, (layers - 1) * width * fanout);
    defer gpa.free(edges);
    var next: usize = 0;
    for (0..layers - 1) |layer| for (0..width) |i| for (0..fanout) |j| {
        edges[next] = .{
            .from = @intCast(layer * width + i),
            .to = @intCast((layer + 1) * width + (i + j * 7) % width),
            .qty = @floatFromInt(j + 1),
        };
        next += 1;
    };
    assert(next == edges.len);
    try measurePaths(&bench, graph, @intCast(layers * width), edges, layers);
}

test "benchmark: relational paths along a chain" {
    try Bench.expect(@src(), benchRelationalPathsAlongAChain,
        \\nodes=500
        \\optimize=1
        \\closure: 63.622 ms
        \\paths with quantities: 114.683 ms
        \\paths with routes: 389.679 ms
        \\edges=499 pairs=124750 distinct quantities=124750 paths=124750
    );
}

fn benchRelationalPathsAlongAChain(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const n = bench.parameter("nodes", 50, 500);
    // One path per pair, as many rounds as nodes, and routes of up to n
    // names.
    const graph = try std.fmt.allocPrint(gpa,
        \\define edge(parent: i64, child: i64) -> (qty: f64) {{
        \\    parent in 0..{d} and child = parent + 1 and qty = (parent % 2 + 1) as f64
        \\}}
    , .{n - 1});
    defer gpa.free(graph);
    const edges = try gpa.alloc(PathEdge, n - 1);
    defer gpa.free(edges);
    for (edges, 0..) |*edge, parent| edge.* = .{ .from = @intCast(parent), .to = @intCast(parent + 1), .qty = @floatFromInt(parent % 2 + 1) };
    try measurePaths(&bench, graph, @intCast(n), edges, n);
}
