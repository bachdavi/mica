//! Bounded raw-byte and grammar-directed frontend fuzzing. Each invocation owns
//! and frees its source/AST/AIR. Diagnostics are outcomes, not fuzz failures.
//! Run regressions: zig build test-fuzz
//! Bounded campaign: zig build test-fuzz --fuzz=100K -Dprofiling_enabled=false
//! Select a target with -Dtest-filter='fuzz mica grammar-directed' (or 'raw'
//! / 'seeded mutations'). Raw inputs are capped at 4096 bytes; generated scalar
//! and formula depth and declaration count are bounded independently.
//! Syntax reference: mica.ebnf. The generator exercises a valid subset; seeds
//! and byte mutation cover the remaining productions and invalid programs.
const std = @import("std");
const mica = @import("mica");
const Ast = mica.Ast;
const Air = mica.Air;
const Smith = std.testing.Smith;

const seeds = [_][]const u8{
    "define p(x: i64) { x = - 1 or x in - 3..- 2 }",
    "define p(x: i64) { 1 }",
    "define p(x: i64) { 1; 2 }",
    "define p(x: i64) { x in q=1 }",
    "define p(x: i64) { 1 and x in q }",
    "define p(x: i64, y: i64) { (1, 2,); (3, 4) }",
    "choose p(x -> y): binary { x=1 }",
    "choose p(x: i64) -> (y) { x=1 }",
    "",
    "\xef\xbb\xbf// comment",
    "define",
    "define p(x: i64) { (",
    "\x00\xff",
    "define d(x: i64) { x = -1 or x =  0 or x =  1_000 } define p(x: i64) { x in d and not x=0 }",
    "define d(x: i64,y: i64) { (x = 1 and y = 2) or (x = 2 and y = 3) } define p(x: i64,z: i64) { exists y { (x,y) in d and (y,z) in d } }",
    "module a { define d(x: i64) { x in 0..4 } } use a::{d}; define p(x: i64) { x in d }",
    "define label(x: string) { x = \"\\uD83D\\uDE00\" }",
    "choose v(k: i64) -> (x: integer,y: continuous) { k in 0..3 } require r { forall k where k in 0..3 { exists x,y { (k,x,y) in v and x>=0 and y>=0.0 } } }",
    "define d { 0..3 } choose v(k: i64) -> (x: continuous) { k in d } require r { forall k in d { exists x { (k,x) in v and x>=0.0 } } }",
    "define d { (0, 1.0); (1, 2.0) } choose v(k: i64) -> (x: continuous) { (k,_) in d } require r { forall k, c where (k,c) in d and c > 1.0 { exists x { (k,x) in v and x<=c } } }",
    "define d { 0..3 } define e { (0, 1.0) } choose v(k: i64) -> (x: continuous) { k in d } require r { forall k where (k,_) in v { forall j where (k,j) in e { exists x { (k,x) in v and x>=j } } } }",
    "use std::{sum}; choose v(k: i64) -> (x: continuous) { k in 0..3 } require r { exists t { t = sum { x for k, x where (k,x) in v } and t<=9.0 } } require s { exists x { (0,x) in v and x>=1.0 } }",
    "choose v(k: i64) -> (x: continuous) { k in 0..3 } require bad(k: i64) { exists x { (k,x) in v and x>=0.0 } }",
    "choose v(k: i64) -> (x: continuous) { k in 0..3 } require r { forall k where (k,_) in v { k > 1 implies exists x { (k,x) in v and x>=0.0 } } }",
    "define d { 0..3 } choose v(k: i64) -> (x: continuous) { k in d } require bad { forall k in d { exists x { (k,x) in v and x>=0.0 } } and forall k in d { exists x { (k,x) in v and x<=1.0 } } }",
    "choose x -> (v: continuous); minimize cost { x[] } maximize other { x[]*2.0 }",
    "define p(x: string) { @\"duckdb://schema.table\"(x, _) }",
    "define d(x: i64) { x in 0..3 } define all -> bool { forall x in d {x in d} }",
    "define d { 0; 1 } function flip(b: bool) -> bool { not b } define ok(i in d) -> bool { flip(i = 0) }",
    "define price(i: i64) -> i64 { (1, 2) } output o { for i in 0..3 { let has: bool = i in price; i, has, high: (price[i] > 1) = true } }",
    "define d { (1, 2) } define ready -> bool { let ok = (1, _) in d; ok and not (2, _) in d }",
    "define bad(x: i64) { x in missing }",
    "define bad(x: i64) { x=\"\\uD800\" }",
    "define bad(x: f64) { x = 18446744073709551616 }",
    "define bad(x: i64) { x = 1e9999 }",
    "define bad(x: i64) { x < 2 < 3 }",
    "define bad(x: i64) { exists y,z in 0..3 { x=y } }",
    // Every scalar type: typed rows, limits, conversions, aggregates.
    "define t { (255, 1.5, true); (0, -0.5, false) } define p(x: u8, y: f32, b: bool) { (x, y, b) in t and b = true }",
    "define p(x: u128, y: u64) { x = 340282366920938463463374607431768211455 and y = x as u64 }",
    "define p(x: i32, y: u32) { x in -2..3 and y = x as u32 and x * 2147483647 > -2147483648 }",
    "define p(x: f32, y: f64, z: f32) { x = 0.1 and y = x as f64 and z = y as f32 and z + 3.4028234663852886e38 > x }",
    "use std::{sum, count, avg}; define t { (1, 200); (2, 100) } define s(z: u8, n: u64, m: f64) { z = sum { v for k, v where (k, v) in t } and n = count { for k, v where (k, v) in t } and m = avg { v for k, v where (k, v) in t } orelse 0.0 }",
    "define d(x: u8) { x in 0..4 } define f(x: u8, b: bool) { x in d and (b = true or b = false) and x * 64 >= 128 }",
    "define bad(x: u8) { x = 256 }",
    "define bad(x: u8) { x = -1 }",
    "define bad(x: f32) { x = 1e39 }",
    "define bad(x: f32) { x = 16777217 }",
    "define bad(x: bool) { x = true and x < false }",
    "define bad(x: u16) { x = 1 }",
    "define bad(x: u128) { x = 340282366920938463463374607431768211456 }",
    "define bad(x: i32, y: i64) { x in 0..2 and y = x }",
};

/// Key types of generated programs (ranges need an integer type).
const integer_types = [_][]const u8{ "u8", "u32", "u64", "u128", "i32", "i64" };
/// Numeric types of generated rows, with literals each represents (its
/// limits among them).
const typed_literals = [_]struct { name: []const u8, literals: []const []const u8 }{
    .{ .name = "u8", .literals = &.{ "0", "128", "255" } },
    .{ .name = "u32", .literals = &.{ "0", "4294967295" } },
    .{ .name = "u64", .literals = &.{ "1", "18446744073709551615" } },
    .{ .name = "u128", .literals = &.{ "0", "340282366920938463463374607431768211455" } },
    .{ .name = "i32", .literals = &.{ "-2147483648", "2147483647" } },
    .{ .name = "i64", .literals = &.{ "-9223372036854775808", "9223372036854775807" } },
    .{ .name = "f32", .literals = &.{ "0.1", "-3.4028234663852886e38", "1e-45" } },
    .{ .name = "f64", .literals = &.{ "1e300", "-0.0", "0.5" } },
};

fn check(bytes: []const u8, valid: bool) !void {
    const a = std.testing.allocator;
    const source = try a.dupeSentinel(u8, bytes, 0);
    defer a.free(source);
    var tree = try Ast.parse(a, source);
    defer tree.deinit(a);
    try std.testing.expect(tree.tokens.items.len > 0);
    var previous: usize = 0;
    for (tree.tokens.items) |token| {
        try std.testing.expect(token.loc.start >= previous);
        try std.testing.expect(token.loc.start <= token.loc.end and token.loc.end <= source.len);
        previous = token.loc.end;
    }
    try std.testing.expectEqual(Ast.Token.Tag.eof, tree.tokens.items[tree.tokens.items.len - 1].tag);
    for (tree.errors.items) |diagnostic| try std.testing.expect(diagnostic.token < tree.tokens.items.len);
    if (valid) try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    if (tree.errors.items.len == 0) {
        try std.testing.expectEqual(Ast.Node.Tag.root, tree.nodeTag(0));
        for (tree.nodes.items(.main_token)) |token| try std.testing.expect(token < tree.tokens.items.len);
        for (tree.extra_data.items) |node| try std.testing.expect(node < tree.nodes.len);
        for (tree.nodes.items(.data)) |data| switch (data) {
            .node => |node| try std.testing.expect(node < tree.nodes.len),
            .node_and_node => |nodes| for (nodes) |node| try std.testing.expect(node < tree.nodes.len),
            .extra_range => |range| try std.testing.expect(range.start <= range.end and range.end <= tree.extra_data.items.len),
            else => {},
        };
    }
    // Analyze malformed trees too: its public API promises syntax diagnostics.
    var air = try Air.analyze(a, &tree);
    defer air.deinit();
    for (air.diagnostics) |diagnostic| {
        try std.testing.expect(diagnostic.location.start <= diagnostic.location.end);
        try std.testing.expect(diagnostic.location.end <= source.len);
        try std.testing.expect(diagnostic.message.len > 0);
    }
    if (valid and air.diagnostics.len != 0) {
        std.debug.print("Generated program:\n{s}\n", .{source});
        for (air.diagnostics) |d| std.debug.print("{s}\n", .{d.message});
        return error.GeneratedProgramRejected;
    }
    if (tree.errors.items.len > 0) try std.testing.expect(air.diagnostics.len > 0);
    if (air.diagnostics.len != 0) return;
    for (air.definitions) |definition| {
        try std.testing.expect(definition.relation < air.relations.len);
        try std.testing.expect(definition.start <= definition.end and definition.end <= air.instructions.len);
        try std.testing.expect(definition.body < air.instructions.len);
        for (definition.parameters) |ref| try std.testing.expect(ref < air.instructions.len);
    }
    for (air.instructions) |instruction| switch (instruction.data) {
        .call => |call| {
            try std.testing.expect(call.relation < air.relations.len);
            try std.testing.expectEqual(air.relations[call.relation].columns.len, call.arguments.len);
            for (call.arguments) |ref| try std.testing.expect(ref < air.instructions.len);
        },
        else => {},
    };
    const rendered = try air.renderAlloc(a);
    defer a.free(rendered);
}

fn raw(_: void, smith: *Smith) !void {
    var bytes: [4096]u8 = undefined;
    const len = smith.slice(&bytes);
    try check(bytes[0..len], false);
}

fn mutateSeed(_: void, smith: *Smith) !void {
    const seed = seeds[smith.index(seeds.len)];
    var payload: [128]u8 = undefined;
    const size = smith.slice(&payload);
    const start = smith.valueRangeAtMost(u16, 0, @intCast(seed.len));
    const end = smith.valueRangeAtMost(u16, start, @intCast(seed.len));
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try out.writer.writeAll(seed[0..start]);
    try out.writer.writeAll(payload[0..size]);
    try out.writer.writeAll(seed[end..]);
    try check(out.written(), false);
}

/// An arithmetic term over `variable` and integer literals (which adapt to the
/// variable's type).
fn scalar(smith: *Smith, out: *std.Io.Writer, variable: []const u8, depth: u8) anyerror!void {
    if (depth == 0 or smith.value(bool)) {
        if (smith.value(bool)) try out.writeAll(variable) else try out.print("{d}", .{smith.valueRangeAtMost(u8, 0, 20)});
        return;
    }
    try out.writeByte('(');
    try scalar(smith, out, variable, depth - 1);
    try out.writeAll(switch (smith.valueRangeAtMost(u8, 0, 2)) {
        0 => " + ",
        1 => " - ",
        else => " * ",
    });
    try scalar(smith, out, variable, depth - 1);
    try out.writeByte(')');
}

fn formula(smith: *Smith, out: *std.Io.Writer, depth: u8) anyerror!void {
    const choice = if (depth == 0) 0 else smith.valueRangeAtMost(u8, 0, 5);
    switch (choice) {
        0 => {
            try scalar(smith, out, "x", 2);
            try out.writeAll(switch (smith.valueRangeAtMost(u8, 0, 5)) {
                0 => " = ",
                1 => " != ",
                2 => " < ",
                3 => " <= ",
                4 => " > ",
                else => " >= ",
            });
            try scalar(smith, out, "x", 2);
        },
        1, 2 => {
            try out.writeByte('(');
            try formula(smith, out, depth - 1);
            try out.writeAll(if (choice == 1) " and " else " or ");
            try formula(smith, out, depth - 1);
            try out.writeByte(')');
        },
        3 => {
            try out.writeAll("not (");
            try formula(smith, out, depth - 1);
            try out.writeByte(')');
        },
        4 => try out.writeAll("exists y in d { y in d and x>=0 }"),
        else => try out.writeAll("forall y in d { y>=0 or x<5 }"),
    }
}

fn generated(_: void, smith: *Smith) !void {
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try out.writer.writeAll("use std::{sum, min, max};\n");
    const count = smith.valueRangeAtMost(u8, 1, 4);
    for (0..count) |i| {
        // The keys' integer type; literals in `formula` (0 to 20) fit each.
        const key = integer_types[smith.index(integer_types.len)];
        try out.writer.print("module n{d} {{ define d(x: {s}) {{ x in 0..{d} }} define selected(x: {s}) {{ x in d and (", .{ i, key, smith.valueRangeAtMost(u8, 1, 20), key });
        try formula(smith, &out.writer, 3);
        // Decisions are floats: integer data meets them through `as f64`.
        try out.writer.print(") }} choose amount(x: {s}) -> (v: integer) {{ x in d }} ", .{key});
        // A requirement states its instances with `forall`s (over a
        // relation, a filter, an antecedent, or nested), or not at all (one
        // instance).
        const form = smith.valueRangeAtMost(u8, 0, 4);
        switch (form) {
            0 => try out.writer.writeAll("require bound { forall x in d { x in selected implies "),
            1 => try out.writer.writeAll("require bound { forall x in d { "),
            2 => try out.writer.writeAll("require bound { forall x where x in selected and (x,_) in amount { "),
            3 => try out.writer.writeAll("require bound { forall x where x in selected { forall y in d { "),
            else => try out.writer.writeAll("require bound { exists x { x = 0 and "),
        }
        try out.writer.writeAll("exists v, f { (x,v) in amount and f = x as f64 and v>=");
        try scalar(smith, &out.writer, "f", 2);
        try out.writer.writeAll(if (form == 3) " } } } }" else " } } }");
        try out.writer.writeAll(" minimize cost { sum { v for x, v where (x,v) in amount } }");
        // Typed rows of another type with a bool column, a conversion, and
        // an aggregate in the value's type.
        const value = typed_literals[smith.index(typed_literals.len)];
        const target = typed_literals[smith.index(typed_literals.len)];
        try out.writer.print(" define t(x: {s}, v: {s}, b: bool) {{", .{ key, value.name });
        for (0..smith.valueRangeAtMost(u8, 1, 4)) |row| {
            try out.writer.print("{s} ({d}, {s}, {s})", .{ if (row == 0) "" else ";", row, value.literals[smith.index(value.literals.len)], if (smith.value(bool)) "true" else "false" });
        }
        try out.writer.print(" }} define typed(x: {s}, v: {s}, b: bool) {{ x in d and (x, v, b) in t }}", .{ key, value.name });
        try out.writer.print(" define conv(x: {s}, y: {s}) {{ exists v {{ (x, v, _) in typed and y = v as {s} }} }}", .{ key, target.name, target.name });
        const aggregate = smith.valueRangeAtMost(u8, 0, 2);
        try out.writer.print(" define total(s: {s}) {{ s = {s} {{ v for x, v, b where (x, v, b) in typed and b {s} true }}{s} }} }}\n", .{ value.name, switch (aggregate) {
            0 => "sum",
            1 => "min",
            else => "max",
        }, if (smith.value(bool)) "=" else "!=", if (aggregate == 0) "" else " orelse 0" });
    }
    try check(out.written(), true);
}

test "fuzz mica raw parser and analyzer" {
    try std.testing.fuzz({}, raw, .{});
}
test "fuzz mica grammar-directed parser and analyzer" {
    try std.testing.fuzz({}, generated, .{});
}
test "fuzz mica seeded mutations parser and analyzer" {
    try std.testing.fuzz({}, mutateSeed, .{});
}
test "fuzz mica corpus truncations and deterministic generated smoke" {
    for (seeds) |seed| {
        try check(seed, false);
        for (0..seed.len) |length| try check(seed[0..length], false);
    }
    var random = std.Random.DefaultPrng.init(0x707269736d);
    var bytes: [256]u8 = undefined;
    for (0..64) |_| {
        random.random().bytes(&bytes);
        var smith: Smith = .{ .in = &bytes };
        try generated({}, &smith);
        smith = .{ .in = &bytes };
        try mutateSeed({}, &smith);
        try check(&bytes, false);
    }
}
