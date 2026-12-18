//! Independent frontend phases over the same relational workload. Fixture
//! generation (and parsing for the analysis benchmark) is outside the timer.
//! Each phase runs once on a large program, including result teardown. Reports
//! source MiB/s and a consumed checksum. Fixed source-byte targets keep each
//! phase near 500 ms; ordinary tests use a small source instead. Analysis
//! and planning compile with every optimization as `run` does (in benchmark
//! mode; `optimize=0` compiles without, as do ordinary tests).
const std = @import("std");
const mica = @import("mica");
const Bench = mica.Bench;
const Tokenizer = mica.Tokenizer;
const Ast = mica.Ast;
const Air = mica.Air;
const Plan = mica.Plan;
const Format = mica.format;
const profile = mica.profile;
const test_options = @import("test_options");

const Phase = enum { tokenize, parse, analyze, format, plan };

test "benchmark: explain wide objective" {
    try Bench.expect(@src(), benchExplainWideObjective,
        \\rounds=180, terms=736062, checksum=9283624
        \\select top ten: 178.321 ms
    );
}

fn benchExplainWideObjective(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const terms = 736_062;
    const rounds: usize = if (test_options.benchmark) 180 else 1;
    var checksum: usize = 0;
    bench.start();
    for (0..rounds) |round| {
        var top: mica.cli.explain.Top = .{ .limit = 10 };
        for (0..terms) |col| top.offer(col, @floatFromInt((col * 31 + round) % 100003));
        checksum +%= top.items[0].index;
    }
    const elapsed = bench.stop();
    bench.report("rounds={d}, terms={d}, checksum={d}", .{ rounds, terms, checksum });
    bench.timing("select top ten", elapsed);
}

test "benchmark: compiler decision dependency chain" {
    try Bench.expect(@src(), benchCompilerDecisionDependencyChain,
        \\rounds=200, links=256
        \\analyze: 107.006 ms
    );
}

fn benchCompilerDecisionDependencyChain(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const gpa = std.testing.allocator;
    var source: std.Io.Writer.Allocating = .init(gpa);
    defer source.deinit();
    // Alternate membership and scalar reads. The last declaration in source
    // order supplies the only decision dependency.
    try source.writer.writeAll("minimize cost { r0 }\n");
    for (0..256) |i| {
        if (i % 2 == 0)
            try source.writer.print("define r{d} -> f64 {{ r{d} + 1.0 }}\n", .{ i, i + 1 })
        else
            try source.writer.print("define r{d} -> (v: f64) {{ v in r{d} }}\n", .{ i, i + 1 });
    }
    try source.writer.writeAll("choose r256 -> (v: continuous);");
    const text = try gpa.dupeSentinel(u8, source.written(), 0);
    defer gpa.free(text);
    var tree = try Ast.parse(gpa, text);
    defer tree.deinit(gpa);
    try std.testing.expectEqual(0, tree.errors.items.len);
    const rounds: usize = if (test_options.benchmark) 200 else 1;
    bench.start();
    for (0..rounds) |_| {
        var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = false });
        defer air.deinit();
        try std.testing.expectEqual(0, air.diagnostics.len);
        for (air.relations) |relation| try std.testing.expect(relation.metadata.properties.symbolic[0]);
    }
    const elapsed = bench.stop();
    bench.report("rounds={d}, links=256", .{rounds});
    bench.timing("analyze", elapsed);
}

test "benchmark: compiler nested Boolean guards" {
    try Bench.expect(@src(), benchCompilerNestedBooleanGuards,
        \\rounds=1600, checksum=224000
        \\analyze and plan: 442.240 ms
    );
}

fn benchCompilerNestedBooleanGuards(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const gpa = std.testing.allocator;
    var source: std.Io.Writer.Allocating = .init(gpa);
    defer source.deinit();
    try source.writer.writeAll("define item { 1; 2 } define ok(i in item) -> bool { ");
    for (0..16) |_| try source.writer.writeAll("if (");
    try source.writer.writeAll("i = 1");
    for (0..16) |_| try source.writer.writeAll(") = false { true } else { false }");
    try source.writer.writeAll(" }");
    const text = try gpa.dupeSentinel(u8, source.written(), 0);
    defer gpa.free(text);
    var tree = try Ast.parse(gpa, text);
    defer tree.deinit(gpa);
    try std.testing.expectEqual(0, tree.errors.items.len);
    const rounds: usize = if (test_options.benchmark) 1600 else 1;
    var checksum: u64 = 0;
    bench.start();
    for (0..rounds) |_| {
        var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = true });
        defer air.deinit();
        try std.testing.expectEqual(0, air.diagnostics.len);
        checksum +%= try measure(.plan, text, &tree, &air, true);
    }
    const elapsed = bench.stop();
    bench.report("rounds={d}, checksum={d}", .{ rounds, checksum });
    bench.timing("analyze and plan", elapsed);
}

test "benchmark: compiler shared function calls" {
    try Bench.expect(@src(), benchCompilerSharedFunctionCalls,
        \\rounds=1600, checksum=1294400
        \\analyze: 309.413 ms
    );
}

fn benchCompilerSharedFunctionCalls(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const gpa = std.testing.allocator;
    var source: std.Io.Writer.Allocating = .init(gpa);
    defer source.deinit();
    try source.writer.writeAll("function f0(x: i64) -> i64 { x }\n");
    for (1..31) |i| try source.writer.print("function f{d}(x: i64) -> i64 {{ f{d}(x) + f{d}(x) }}\n", .{ i, i - 1, i - 1 });
    try source.writer.writeAll("define total -> i64 { f30(1) }");
    const text = try gpa.dupeSentinel(u8, source.written(), 0);
    defer gpa.free(text);
    var tree = try Ast.parse(gpa, text);
    defer tree.deinit(gpa);
    try std.testing.expectEqual(0, tree.errors.items.len);
    const rounds: usize = if (test_options.benchmark) 1600 else 1;
    var checksum: u64 = 0;
    bench.start();
    for (0..rounds) |_| checksum +%= try measure(.analyze, text, &tree, null, false);
    const elapsed = bench.stop();
    bench.report("rounds={d}, checksum={d}", .{ rounds, checksum });
    bench.timing("analyze", elapsed);
}

fn fixture(gpa: std.mem.Allocator, target_bytes: usize) ![:0]u8 {
    var source: std.Io.Writer.Allocating = .init(gpa);
    defer source.deinit();
    var i: usize = 0;
    while (source.written().len < target_bytes) : (i += 1) {
        try source.writer.print("module model{d} {{\n", .{i});
        try source.writer.writeAll(
            \\use std::{sum};
            \\define items(id: i64, cost: i64) { (id = 1 and cost =  10) or (id = 2 and cost =  20) or (id = 3 and cost =  20) }
            \\define blocked(id: i64) { id = 2 }
            \\define eligible(id: i64, cost: i64) { (id, cost) in items and not id in blocked }
            \\function adjust(cost: i64) -> i64 { cost * 2 + 1 }
            \\define adjusted(id: i64, cost: i64) {
            \\    exists raw { (id, raw) in eligible and cost = adjust(raw) }
            \\}
            \\define total(value: i64) {
            \\    value = sum { cost for id, cost where (id, cost) in adjusted }
            \\}
            \\define worker(w: i64) { @"duckdb://workers"(w, _) }
            \\choose assignment(w: i64) -> (selected: binary, hours: integer) { w in worker }
            \\choose budget -> (value: integer);
            \\require capacity { forall w where
            \\    w in worker { exists selected, hours, value {
            \\        (w, selected, hours) in assignment and value in budget and hours <= value
            \\    }
            \\} }
            \\minimize limit { budget }
            \\}
            \\
        );
    }
    return gpa.dupeSentinel(u8, source.written(), 0);
}

fn measure(comptime phase: Phase, source: [:0]const u8, tree: ?*const Ast, air: ?*const Air, optimize: bool) !u64 {
    const gpa = std.testing.allocator;
    switch (phase) {
        .tokenize => {
            var lexer = Tokenizer.init(source);
            var checksum: u64 = 0;
            while (true) {
                const token = lexer.next();
                if (token.tag == .invalid) return error.InvalidBenchmarkSource;
                checksum +%= token.loc.end + @backingInt(token.tag);
                if (token.tag == .eof) break;
            }
            return checksum;
        },
        .parse => {
            var parsed = try Ast.parse(gpa, source);
            defer parsed.deinit(gpa);
            try std.testing.expectEqual(@as(usize, 0), parsed.errors.items.len);
            return parsed.nodes.len + parsed.tokens.items.len;
        },
        .analyze => {
            var analyzed = try Air.analyzeWithOptions(gpa, tree.?, .{ .optimize = optimize });
            defer analyzed.deinit();
            try std.testing.expectEqual(@as(usize, 0), analyzed.diagnostics.len);
            return analyzed.instructions.len + analyzed.relations.len + analyzed.definitions.len;
        },
        .plan => {
            var planned = try Plan.init(gpa, air.?);
            defer planned.deinit();
            return planned.graph.operators.len + planned.rules.len + planned.stages.len;
        },
        .format => {
            var diagnostics: std.Io.Writer.Allocating = .init(gpa);
            defer diagnostics.deinit();
            const formatted = try Format.format(gpa, source, "benchmark", &diagnostics.writer);
            defer gpa.free(formatted);
            return std.hash.Wyhash.hash(0, formatted);
        },
    }
}

fn run(comptime phase: Phase, comptime location: std.builtin.SourceLocation) !void {
    var bench = Bench.init(location);
    defer bench.deinit();
    const target_bytes: usize = if (test_options.benchmark) switch (phase) {
        .tokenize => 250 * 1024 * 1024,
        .parse => 45 * 1024 * 1024,
        .analyze => 18 * 1024 * 1024,
        .format => 34 * 1024 * 1024,
        .plan => 27 * 1024 * 1024,
    } else 1024;
    const source = try fixture(std.testing.allocator, target_bytes);
    defer std.testing.allocator.free(source);
    // Only analysis needs a prebuilt AST. In particular, tokenization must not
    // allocate an AST for its much larger source fixture.
    var tree: ?Ast = null;
    defer if (tree) |*parsed| parsed.deinit(std.testing.allocator);
    if (phase == .analyze or phase == .plan) {
        tree = try Ast.parse(std.testing.allocator, source);
        try std.testing.expectEqual(@as(usize, 0), tree.?.errors.items.len);
    }
    const optimize = (phase == .analyze or phase == .plan) and bench.parameter("optimize", 0, 1) == 1;
    var air: ?Air = null;
    defer if (air) |*analyzed| analyzed.deinit();
    if (phase == .plan) {
        air = try Air.analyzeWithOptions(std.testing.allocator, &tree.?, .{ .optimize = optimize });
        try std.testing.expectEqual(@as(usize, 0), air.?.diagnostics.len);
    }
    profile.clearProfile();
    bench.start();
    const checksum = measure(phase, source, if (tree) |*parsed| parsed else null, if (air) |*analyzed| analyzed else null, optimize) catch |err| {
        _ = bench.stop();
        return err;
    };
    const elapsed = bench.stop();
    bench.report("bytes={d}, checksum={d}", .{ source.len, checksum });
    bench.timing(@tagName(phase), elapsed);
    const mib = @as(f64, @floatFromInt(source.len)) / (1024.0 * 1024.0);
    const seconds = @as(f64, @floatFromInt(@max(elapsed, 1))) / std.time.ns_per_s;
    bench.info("throughput: {d:.2} MiB/s (source bytes)", .{mib / seconds});
    if (test_options.benchmark) profile.report();
}

test "benchmark: compiler tokenize" {
    try Bench.expect(@src(), benchCompilerTokenize,
        \\bytes=262144048, checksum=9757747752795630
        \\tokenize: 559.584 ms
    );
}

fn benchCompilerTokenize(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try run(.tokenize, benchmark_site);
}

test "benchmark: compiler parse" {
    try Bench.expect(@src(), benchCompilerParse,
        \\bytes=47186480, checksum=24977603
        \\parse: 472.345 ms
    );
}

fn benchCompilerParse(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try run(.parse, benchmark_site);
}

test "benchmark: compiler analyze" {
    try Bench.expect(@src(), benchCompilerAnalyze,
        \\optimize=1
        \\bytes=18874690, checksum=976120
        \\analyze: 1205.875 ms
    );
}

fn benchCompilerAnalyze(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try run(.analyze, benchmark_site);
}

test "benchmark: compiler definition index" {
    try Bench.expect(@src(), benchCompilerDefinitionIndex,
        \\relations=16384
        \\iterations=6500
        \\checksum=3489554432000
        \\build and traverse: 568.035 ms
    );
}

fn benchCompilerDefinitionIndex(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const gpa = std.testing.allocator;
    const relations = bench.parameter("relations", 16, 16384);
    const iterations = bench.parameter("iterations", 1, 6500);
    // Interleave two definitions per relation so each lookup gathers
    // nonadjacent definitions, as when separate files extend a relation.
    const definitions = try gpa.alloc(Air.Definition, 2 * relations);
    defer gpa.free(definitions);
    for (definitions, 0..) |*d, i| d.* = .{
        .relation = @intCast(i % relations),
        .parameters = &.{},
        .start = @intCast(i),
        .end = @intCast(i + 1),
        .body = @intCast(i),
    };
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var checksum: u64 = 0;
    bench.start();
    for (0..iterations) |_| {
        _ = scratch.reset(.retain_capacity);
        const index = try Air.DefinitionIndex.init(scratch.allocator(), relations, definitions);
        for (0..relations) |id| {
            for (index.get(@intCast(id))) |i| checksum +%= definitions[i].body;
        }
    }
    const elapsed = bench.stop();
    bench.report("checksum={d}", .{checksum});
    bench.timing("build and traverse", elapsed);
}

test "benchmark: compiler analyze entity choices" {
    try Bench.expect(@src(), benchCompilerAnalyzeEntityChoices,
        \\choices=256
        \\iterations=150
        \\checksum=1348500
        \\analyze: 438.098 ms
    );
}

fn benchCompilerAnalyzeEntityChoices(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench = Bench.init(benchmark_site);
    defer bench.deinit();
    const gpa = std.testing.allocator;
    var source: std.Io.Writer.Allocating = .init(gpa);
    defer source.deinit();
    try source.writer.writeAll(
        \\entity Job(id: i64);
        \\define Job { 1; 2 }
        \\entity Slot(day: i64, hour: i64);
        \\define Slot { (1, 1); (2, 1) }
        \\
    );
    const count = bench.parameter("choices", 2, 256);
    for (0..count) |i| try source.writer.print("choose plan{d}(j in Job) -> (s: Slot) {{ j.id <= s.day }}\n", .{i});
    const text = try gpa.dupeSentinel(u8, source.written(), 0);
    defer gpa.free(text);
    var tree = try Ast.parse(gpa, text);
    defer tree.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    const iterations = bench.parameter("iterations", 1, 150);
    var checksum: u64 = 0;
    bench.start();
    for (0..iterations) |_| checksum +%= measure(.analyze, text, &tree, null, true) catch |err| {
        _ = bench.stop();
        return err;
    };
    const elapsed = bench.stop();
    bench.report("checksum={d}", .{checksum});
    bench.timing("analyze", elapsed);
}

test "benchmark: compiler format" {
    try Bench.expect(@src(), benchCompilerFormat,
        \\bytes=35652080, checksum=13430811286759895924
        \\format: 1035.144 ms
    );
}

fn benchCompilerFormat(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try run(.format, benchmark_site);
}

test "benchmark: compiler plan" {
    try Bench.expect(@src(), benchCompilerPlan,
        \\optimize=1
        \\bytes=28312250, checksum=1272960
        \\plan: 407.325 ms
    );
}

fn benchCompilerPlan(comptime benchmark_site: std.builtin.SourceLocation) !void {
    try run(.plan, benchmark_site);
}
