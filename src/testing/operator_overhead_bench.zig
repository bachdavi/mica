//! Operator overhead benchmarks: what evaluation costs per plan operator when
//! there is almost no data. The other benchmarks scale rows; these scale the
//! program (many rules, deep nesting, wide joins, many fixpoint rounds) over
//! relations of `rows` (8) tuples, so opening operators, building join
//! indexes of a few rows and committing tiny relations dominate.
//!
//! Reported per workload: plan size (rules, operators), allocator calls and
//! bytes requested during `Evaluator.execute` (through `Counting`, which
//! forwards to the testing allocator), both also per operator, and the time.
//! Allocations per operator is the number to watch: the engine means to
//! allocate when an operator opens, not per batch, so it should stay a small
//! constant as programs grow. Programs compile without optimizations, so the
//! plan has the shape the source has; results are validated by row counts.
//!
//! Workloads:
//! - chain: `depth` rules, each a join and a negation over the previous one;
//! - nested: one rule with `depth` nested `not exists`, each over a join;
//! - wide: one rule joining `depth` relations along a path;
//! - rounds: a transitive closure over a path of `depth` nodes, so the
//!   recursive stage runs about `depth` rounds of a few new rows each.
const std = @import("std");
const assert = std.debug.assert;
const Ast = @import("../language/Ast.zig");
const Air = @import("../language/Air.zig");
const Plan = @import("../planning/Plan.zig");
const Database = @import("../evaluation/Database.zig");
const Evaluator = @import("../evaluation/evaluator.zig");
const Bench = @import("Bench.zig");
const Allocator = std.mem.Allocator;
const Alignment = std.mem.Alignment;

/// Tuples per base relation: a ring `edge(k, (k + 1) % rows)`.
const rows = 8;

/// Counts the calls and bytes a backing allocator serves. A grown or moved
/// allocation counts as a call and by its added bytes.
const Counting = struct {
    backing: Allocator,
    calls: u64 = 0,
    bytes: u64 = 0,

    fn allocator(counting: *Counting) Allocator {
        return .{ .ptr = counting, .vtable = &.{ .alloc = alloc, .resize = resize, .remap = remap, .free = free } };
    }

    fn alloc(context: *anyopaque, len: usize, alignment: Alignment, ret_addr: usize) ?[*]u8 {
        const counting: *Counting = @ptrCast(@alignCast(context));
        counting.calls += 1;
        counting.bytes += len;
        return counting.backing.rawAlloc(len, alignment, ret_addr);
    }

    fn resize(context: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) bool {
        const counting: *Counting = @ptrCast(@alignCast(context));
        if (!counting.backing.rawResize(memory, alignment, new_len, ret_addr)) return false;
        counting.grew(memory.len, new_len);
        return true;
    }

    fn remap(context: *anyopaque, memory: []u8, alignment: Alignment, new_len: usize, ret_addr: usize) ?[*]u8 {
        const counting: *Counting = @ptrCast(@alignCast(context));
        const result = counting.backing.rawRemap(memory, alignment, new_len, ret_addr) orelse return null;
        counting.grew(memory.len, new_len);
        return result;
    }

    fn free(context: *anyopaque, memory: []u8, alignment: Alignment, ret_addr: usize) void {
        const counting: *Counting = @ptrCast(@alignCast(context));
        counting.backing.rawFree(memory, alignment, ret_addr);
    }

    fn grew(counting: *Counting, old_len: usize, new_len: usize) void {
        if (new_len <= old_len) return;
        counting.calls += 1;
        counting.bytes += new_len - old_len;
    }
};

const Workload = enum { chain, nested, wide, rounds };

/// The program of `workload` at `depth`, defining `result`, and the rows
/// `result` must have. Owned by the caller.
fn program(gpa: Allocator, workload: Workload, depth: usize) !struct { source: [:0]const u8, expected: usize } {
    assert(depth >= 1);
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    const w = &out.writer;
    try w.print("def node {{ 0..{d} }}\n", .{rows});
    try w.print("def edge(a: i64, b: i64) {{ node(a) and b = (a + 1) % {d} }}\n", .{rows});
    try w.writeAll("def gone { 0 }\n");
    var expected: usize = undefined;
    switch (workload) {
        .chain => {
            // Every rule keeps the nodes that are not `gone`.
            try w.writeAll("def r0(k: i64) { node(k) }\n");
            for (1..depth + 1) |i| try w.print("def r{d}(k: i64) {{ r{d}(k) and edge(k, _) and not gone(k) }}\n", .{ i, i - 1 });
            try w.print("def result(k: i64) {{ r{d}(k) }}\n", .{depth});
            expected = rows - 1;
        },
        .nested => {
            // `not exists a1 { edge(k, a1) and not exists a2 { ... } }`: the
            // innermost holds for every node, so the levels alternate.
            try w.writeAll("def result(k: i64) { node(k)");
            for (1..depth + 1) |i| {
                try w.print(" and not exists a{d} {{ edge(", .{i});
                if (i == 1) try w.writeAll("k") else try w.print("a{d}", .{i - 1});
                try w.print(", a{d})", .{i});
            }
            for (0..depth) |_| try w.writeAll(" }");
            try w.writeAll(" }\n");
            expected = if (depth % 2 == 0) rows else 0;
        },
        .wide => {
            try w.writeAll("def result(k: i64) { exists ");
            for (1..depth + 1) |i| try w.print("{s}a{d}", .{ if (i == 1) "" else ", ", i });
            try w.writeAll(" { node(k)");
            for (1..depth + 1) |i| {
                try w.writeAll(" and edge(");
                if (i == 1) try w.writeAll("k") else try w.print("a{d}", .{i - 1});
                try w.print(", a{d})", .{i});
            }
            try w.writeAll(" } }\n");
            expected = rows;
        },
        .rounds => {
            // A path, not a ring: one new distance per round.
            try w.print("def step(a: i64, b: i64) {{ a in 0..{d} and b = a + 1 }}\n", .{depth});
            try w.writeAll("def reach(b: i64) { b = 0 }\n");
            try w.writeAll("def reach(b: i64) { exists a { reach(a) and step(a, b) } }\n");
            try w.writeAll("def result(k: i64) { reach(k) }\n");
            expected = depth + 1;
        },
    }
    return .{ .source = try gpa.dupeSentinel(u8, out.written(), 0), .expected = expected };
}

fn run(comptime workload: Workload, comptime location: std.builtin.SourceLocation, depth_smoke: u64, depth_benchmark: u64) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(location);
    defer bench.deinit();
    const depth: usize = @intCast(bench.parameter("depth", depth_smoke, depth_benchmark));
    const repetitions: usize = @intCast(bench.parameter("repetitions", 1, 20));
    // The engine's batch size; a smaller one (`batch=16`) shows how much of
    // the cost is buffers sized for a full batch.
    const batch: usize = @intCast(bench.parameter("batch", 64, 1024));
    const built = try program(gpa, workload, depth);
    defer gpa.free(built.source);

    var tree = try Ast.parse(gpa, built.source);
    defer tree.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = false });
    defer air.deinit();
    for (air.diagnostics) |diagnostic| std.debug.print("{s}\n", .{diagnostic.message});
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    const result = for (plan.relations, 0..) |relation, id| {
        if (std.mem.eql(u8, relation.name, "result")) break id;
    } else return error.MissingResult;

    var counting: Counting = .{ .backing = gpa };
    const counted = counting.allocator();
    var state = try Database.init(counted, &plan);
    defer state.deinit(counted);
    // The database itself is not evaluation.
    counting.calls = 0;
    counting.bytes = 0;
    bench.start();
    for (0..repetitions) |_| try Evaluator.execute(counted, &plan, &state, .{ .batch_size = batch });
    const elapsed = bench.stop();
    try std.testing.expectEqual(built.expected, state.relations[result].row_count);

    const operators = plan.graph.operators.len;
    const evaluated = operators * repetitions;
    bench.report("rules={d} operators={d} result rows={d}", .{ plan.rules.len, operators, built.expected });
    bench.report("allocations: {d} per run, {d:.1} per operator", .{ counting.calls / repetitions, @as(f64, @floatFromInt(counting.calls)) / @as(f64, @floatFromInt(evaluated)) });
    bench.report("bytes: {d} per run, {d:.0} per operator", .{ counting.bytes / repetitions, @as(f64, @floatFromInt(counting.bytes)) / @as(f64, @floatFromInt(evaluated)) });
    bench.timing("evaluation", elapsed);
    bench.report("time per operator: {d:.0} ns", .{@as(f64, @floatFromInt(elapsed)) / @as(f64, @floatFromInt(evaluated))});
}

// Reference (2026-11-28, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, uncommitted changes):
//     depth=400 repetitions=20 batch=1024
//     rules=405 operators=3212 result rows=7
//     allocations: 10575 per run, 3.3 per operator
//     bytes: 95218558 per run, 29645 per operator
//     evaluation: 171.608 ms
//     time per operator: 2671 ns
//     (batch=16: 1979 bytes and 1160 ns per operator)
test "benchmark: operator overhead, a chain of rules" {
    try run(.chain, @src(), 3, 400);
}

// Reference (2026-11-28, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, uncommitted changes):
//     depth=24 repetitions=20 batch=1024
//     rules=4 operators=129 result rows=8
//     allocations: 788 per run, 6.1 per operator
//     bytes: 47956341 per run, 371755 per operator
//     evaluation: 50.023 ms
//     time per operator: 19389 ns
//     (batch=16: 18105 bytes and 3436 ns per operator)
test "benchmark: operator overhead, nested negations in one rule" {
    try run(.nested, @src(), 3, 24);
}

// Reference (2026-11-28, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, uncommitted changes):
//     depth=24 repetitions=20 batch=1024
//     rules=4 operators=59 result rows=8
//     allocations: 130 per run, 2.2 per operator
//     bytes: 5407875 per run, 91659 per operator
//     evaluation: 5.544 ms
//     time per operator: 4698 ns
//     (batch=16: 3750 bytes and 1004 ns per operator)
test "benchmark: operator overhead, a wide join in one rule" {
    try run(.wide, @src(), 3, 24);
}

// Reference (2026-11-28, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, uncommitted changes):
//     depth=400 repetitions=20 batch=1024
//     rules=8 operators=23 result rows=401
//     allocations: 16923 per run, 735.8 per operator
//     bytes: 78929259 per run, 3431707 per operator
//     evaluation: 273.145 ms
//     time per operator: 593793 ns
//     (batch=16: 383784 bytes and 306524 ns per operator. Per round: 42
//     allocations and 34 us; at batch=16, 58 and 18 us)
test "benchmark: operator overhead, many fixpoint rounds" {
    try run(.rounds, @src(), 4, 400);
}
