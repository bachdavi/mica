//! Differential fuzzing of the evaluator against the Lean oracle. A
//! grammar-directed generator writes valid Mica programs over small literal
//! tables: joins, filters, negation, unions, arithmetic, conversions, math
//! functions, string tests and ordering, equalities to propagate, constant
//! comparisons and contradictions, grouped/anchored/global aggregates,
//! recursion, partial operations on data and decisions, decisions, data and
//! decision requirements (each stating its instances with a chain:
//! `implies`, `forall ... where`, `forall ... in`, nested chains, or none;
//! selected by data or by the keys of a decision; with data the constraint
//! only asserts), objectives, helpers called once (inlinable),
//! equated head variables, multi-way joins, aggregates over joins (many to
//! many, products, arguments from both sides, anchored groups, float and
//! overflowing integer totals, decision contributions), requirements
//! whose instances are a derived relation's rows (what optimized programs
//! are checked on), `insert`/`remove` changes of data, derived and recursive
//! relations, and every scalar type: keys of a drawn integer type
//! (`Key`), arithmetic, comparisons, aggregates and conversions between every
//! pair of numeric types at each type's edge values (`Scalar`), and `bool`
//! columns.
//! `differential.compare` evaluates each with the evaluator and the oracle
//! (`oracle.zig`); any disagreement fails with the program printed.
//!
//! Metamorphic checks: every program is also evaluated as a variant that must
//! give the same results: the generator's semantic rewrite of it (reordered
//! conjuncts, swapped comparison sides, `_` and `forall` desugared,
//! reassociated affine expressions), with declarations in reverse order,
//! literal rows reversed with a duplicate row (set semantics), and generated
//! relations renamed.
//!
//! Regression smoke run (fixed seeds): zig build test-fuzz-differential
//! Coverage-guided campaign:          zig build test-fuzz-differential --fuzz=10K
//! Triage a crash: NATIVE_REPLAY=.zig-cache/f/crash FUZZ_SHOW=1 zig build test-fuzz-differential -Dtest-filter='fuzz native replays'
const std = @import("std");
const mica = @import("mica");
const differential = @import("../integration/differential.zig");
const snaptest = mica.snaptest;
const Smith = std.testing.Smith;

const strings = [_][]const u8{ "a", "b", "ab", "ba", "c a", "" };
const grouped = [_][]const u8{ "sum", "count", "min", "max", "avg" };
const global = [_][]const u8{ "sum", "min", "max", "avg" };
/// The `orelse` an aggregate needs for a group without contributions:
/// none for `sum` and `count` (0), else `default` (`avg`'s is a float).
fn emptyGroup(aggregate: []const u8, default: []const u8) []const u8 {
    if (std.mem.eql(u8, aggregate, "sum") or std.mem.eql(u8, aggregate, "count")) return "";
    if (std.mem.eql(u8, aggregate, "avg")) return " orelse -1.0";
    return default;
}
const kinds = [_][]const u8{ "continuous", "integer", "binary" };
/// Types the typed templates draw: every numeric type, the narrow ones and
/// `f32` (whose types the keys never take) more often.
const numerics = [_]Scalar{ .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64, .u8, .i32, .f32, .f32 };

/// A numeric type of generated data with edge values: the type's limits,
/// values just inside them, and for floats rounding ties and values the
/// narrower type cannot represent.
const Scalar = enum {
    u8,
    u32,
    u64,
    u128,
    i32,
    i64,
    f32,
    f64,

    fn isFloat(s: Scalar) bool {
        return s == .f32 or s == .f64;
    }

    /// Values as written in rows (negative ones bare).
    fn values(s: Scalar) []const []const u8 {
        return switch (s) {
            .u8 => &.{ "0", "1", "2", "127", "128", "200", "254", "255" },
            .u32 => &.{ "0", "1", "65536", "2147483648", "16777217", "4294967294", "4294967295" },
            .u64 => &.{ "0", "1", "4294967296", "9007199254740993", "9223372036854775808", "18446744073709551614", "18446744073709551615" },
            .u128 => &.{ "0", "1", "18446744073709551615", "18446744073709551616", "170141183460469231731687303715884105728", "340282366920938463463374607431768211454", "340282366920938463463374607431768211455" },
            .i32 => &.{ "0", "1", "-1", "46341", "-46341", "2147483647", "-2147483647", "-2147483648" },
            .i64 => &.{ "0", "1", "-1", "3037000500", "9007199254740993", "9223372036854775807", "-9223372036854775807", "-9223372036854775808" },
            .f32 => &.{ "0.0", "0.1", "-0.5", "2.5", "16777216.0", "16777217.0", "1.0000000596046448", "3.4028234663852886e38", "-3.4028234663852886e38", "1e-45" },
            .f64 => &.{ "0.0", "0.1", "-0.5", "2.5", "16777217.0", "9007199254740993.0", "3.4028235677973366e38", "1e300", "-1e300", "1e-300" },
        };
    }

    /// Operands in expressions, including zero (division) and values that
    /// overflow when combined with `values`.
    fn operands(s: Scalar) []const []const u8 {
        return switch (s) {
            .u8 => &.{ "0", "1", "2", "16", "128", "255" },
            .u32 => &.{ "0", "1", "2", "65536", "4294967295" },
            .u64 => &.{ "0", "1", "2", "4294967296", "18446744073709551615" },
            .u128 => &.{ "0", "1", "2", "18446744073709551616", "340282366920938463463374607431768211455" },
            .i32 => &.{ "0", "1", "2", "(-1)", "46341", "2147483647" },
            .i64 => &.{ "0", "1", "2", "(-1)", "3037000500", "9223372036854775807" },
            .f32 => &.{ "0.0", "0.1", "0.5", "2.0", "1e38", "3.4028234663852886e38" },
            .f64 => &.{ "0.0", "0.1", "0.5", "2.0", "1e300", "1.7976931348623157e308" },
        };
    }
};

/// The integer type of the generated keys (`node`, `edge` and the keys of
/// `weight` and `label`): most programs use `i64`, the others a narrower or
/// wider type, so joins, recursion, aggregates and partial arithmetic run on
/// it too. Large constants of the templates scale with the type's range.
const Key = enum {
    i64,
    i32,
    u8,
    u32,
    u64,
    u128,

    fn max(k: Key) u128 {
        return switch (k) {
            .i64 => std.math.maxInt(i64),
            .i32 => std.math.maxInt(i32),
            .u8 => std.math.maxInt(u8),
            .u32 => std.math.maxInt(u32),
            .u64 => std.math.maxInt(u64),
            .u128 => std.math.maxInt(u128),
        };
    }

    /// Half the range: `x * half` overflows for `x >= 2`.
    fn half(k: Key) u128 {
        return k.max() / 2 + 1;
    }

    /// A quarter of the range plus one: not an `f64` for 64-bit types and
    /// wider, so `to_f64(x * quarter)` is inexact there.
    fn quarter(k: Key) u128 {
        return k.max() / 4 + 2;
    }

    /// A sixth of the range: a few values overflow only once a join
    /// repeats them.
    fn sixth(k: Key) u128 {
        return k.max() / 6;
    }
};

/// One generated program, written twice: `out` gets the program and `alt` a
/// rewrite that must mean the same under `mica.md` (conjuncts reordered,
/// comparison sides swapped, `_` and `forall` desugared into `exists` and
/// `not`, affine expressions reassociated). Relation names are fixed per
/// template so later templates can reference earlier ones; `defined` tracks
/// what exists.
const Generator = struct {
    smith: *Smith,
    out: *std.Io.Writer,
    alt: *std.Io.Writer,
    next: usize = 0,
    /// Generated unary integer relations (names `r<i>`), usable as domains.
    unary: std.ArrayList(usize) = .empty,
    /// Generated binary integer relations.
    binary: std.ArrayList(usize) = .empty,
    /// Generated aggregates over joins, `r<i>(g, t)`: observable by `seen`.
    aggregated: std.ArrayList(usize) = .empty,
    /// The type of the generated keys, drawn by `data`.
    key: Key = .i64,
    a: std.mem.Allocator,

    /// Every choice draws a full u64 and reduces it, so any input bytes are
    /// meaningful (Smith maps out-of-range draws to the range minimum, which
    /// would collapse fixed-seed replays onto one program).
    fn draw(g: *Generator, n: u64) u64 {
        return g.smith.value(u64) % n;
    }

    fn pick(g: *Generator, comptime n: u8) u8 {
        return @intCast(g.draw(n));
    }

    fn int(g: *Generator, max: u8) u8 {
        return @intCast(g.draw(@as(u64, max) + 1));
    }

    fn coin(g: *Generator) bool {
        return g.draw(2) == 1;
    }

    fn range(g: *Generator, low: u8, high: u8) u8 {
        return low + g.int(high - low);
    }

    /// A finite f64 literal in steps of 0.5, possibly negative.
    fn real(g: *Generator) f64 {
        const steps: f64 = @floatFromInt(g.range(0, 24));
        return steps / 2 - 4;
    }

    /// The same text in both programs.
    fn both(g: *Generator, comptime fmt: []const u8, args: anytype) !void {
        try g.out.print(fmt, args);
        try g.alt.print(fmt, args);
    }

    /// The program's text and its rewrite.
    fn split(g: *Generator, comptime original: []const u8, args: anytype, comptime rewritten: []const u8, alt_args: anytype) !void {
        try g.out.print(original, args);
        try g.alt.print(rewritten, alt_args);
    }

    fn comparison(g: *Generator) []const u8 {
        return switch (g.pick(6)) {
            0 => "=",
            1 => "!=",
            2 => "<",
            3 => "<=",
            4 => ">",
            else => ">=",
        };
    }

    fn data(g: *Generator) !void {
        g.key = if (g.coin()) .i64 else switch (g.pick(5)) {
            0 => .i32,
            1 => .u8,
            2 => .u32,
            3 => .u64,
            else => .u128,
        };
        // `keyType` types `node`, and so every key joined with it.
        try g.both("define node {{ 0..6 }}\n", .{});
        if (g.key != .i64) try g.both("define keyType(x: {t}) {{ x in node }}\n", .{g.key});
        try g.both("define edge {{", .{});
        const edges = g.range(1, 10);
        for (0..edges) |i| try g.both("{s} ({d}, {d})", .{ if (i == 0) "" else ";", g.int(5), g.int(5) });
        try g.both(" }}\ndefine weight {{", .{});
        const weights = g.range(1, 8);
        for (0..weights) |i| try g.both("{s} ({d}, {d:.1})", .{ if (i == 0) "" else ";", g.int(6), g.real() });
        try g.both(" }}\ndefine label {{", .{});
        const labels = g.range(1, 6);
        for (0..labels) |i| try g.both("{s} ({d}, \"{s}\")", .{ if (i == 0) "" else ";", g.int(5), strings[g.pick(strings.len)] });
        // Keyed by item: one price per item (`update` changes it).
        try g.both(" }}\ndefine price(item: {t}) -> (amount: f64) {{", .{g.key});
        const prices = g.range(1, 6);
        for (0..prices) |i| try g.both("{s} ({d}, {d:.1})", .{ if (i == 0) "" else ";", i, g.real() });
        try g.both(" }}\n", .{});
    }

    fn name(g: *Generator) usize {
        defer g.next += 1;
        return g.next;
    }

    fn anyUnary(g: *Generator) []const u8 {
        if (g.unary.items.len == 0 or g.coin()) return "node";
        return std.fmt.allocPrint(g.a, "r{d}", .{g.unary.items[@as(usize, @intCast(g.draw(g.unary.items.len)))]}) catch "node";
    }

    fn anyBinary(g: *Generator) []const u8 {
        if (g.binary.items.len == 0 or g.coin()) return "edge";
        return std.fmt.allocPrint(g.a, "r{d}", .{g.binary.items[@as(usize, @intCast(g.draw(g.binary.items.len)))]}) catch "edge";
    }

    /// An i64 expression over x and y; divisors are positive. Allocated in
    /// the generator's scratch allocator.
    fn intExpr(g: *Generator, depth: u8) ![]const u8 {
        if (depth == 0 or g.coin()) return switch (g.pick(3)) {
            0 => "x",
            1 => "y",
            else => try std.fmt.allocPrint(g.a, "{d}", .{g.int(7)}),
        };
        const lhs = try g.intExpr(depth - 1);
        return switch (g.pick(5)) {
            0 => try std.fmt.allocPrint(g.a, "({s} + {s})", .{ lhs, try g.intExpr(depth - 1) }),
            1 => try std.fmt.allocPrint(g.a, "({s} - {s})", .{ lhs, try g.intExpr(depth - 1) }),
            2 => try std.fmt.allocPrint(g.a, "({s} * {s})", .{ lhs, try g.intExpr(depth - 1) }),
            3 => try std.fmt.allocPrint(g.a, "({s} % (y + 1))", .{lhs}),
            else => try std.fmt.allocPrint(g.a, "({s} / (y + 1))", .{lhs}),
        };
    }

    fn derived(g: *Generator) !void {
        const id = g.name();
        switch (g.pick(35)) {
            0 => {
                const source = g.anyBinary();
                const op = g.comparison();
                const rhs = if (g.coin()) "y" else try std.fmt.allocPrint(g.a, "{d}", .{g.int(5)});
                try g.split("define r{d}(x, y) {{ (x, y) in {s} and x {s} {s} }}\n", .{ id, source, op, rhs }, "define r{d}(x, y) {{ {s} {s} x and (x, y) in {s} }}\n", .{ id, rhs, flipped(op), source });
                try g.binary.append(g.a, id);
            },
            1 => {
                const first = g.anyBinary();
                const second = g.anyBinary();
                try g.split("define r{d}(x, z) {{ exists y {{ (x, y) in {s} and (y, z) in {s} }} }}\n", .{ id, first, second }, "define r{d}(x, z) {{ exists y {{ (y, z) in {s} and (x, y) in {s} }} }}\n", .{ id, second, first });
                try g.binary.append(g.a, id);
            },
            2 => {
                const domain = g.anyUnary();
                const source = g.anyBinary();
                try g.split("define r{d}(x) {{ x in {s} and not (x, _) in {s} }}\n", .{ id, domain, source }, "define r{d}(x) {{ not (exists w {{ (x, w) in {s} }}) and x in {s} }}\n", .{ id, source, domain });
                try g.unary.append(g.a, id);
            },
            3 => {
                const source = g.anyBinary();
                const expr = try g.intExpr(3);
                try g.split("define r{d}(x, v) {{ exists y {{ (x, y) in {s} and v = {s} }} }}\n", .{ id, source, expr }, "define r{d}(x, v) {{ exists y {{ {s} = v and (x, y) in {s} }} }}\n", .{ id, expr, source });
                try g.binary.append(g.a, id);
            },
            4 => {
                const op = switch (g.pick(4)) {
                    0 => "+",
                    1 => "-",
                    2 => "*",
                    else => "/",
                };
                const constant = g.real() + 0.25;
                try g.split("define r{d}(k, v) {{ exists w {{ (k, w) in weight and v = w {s} {d:.1} }} }}\n", .{ id, op, constant }, "define r{d}(k, v) {{ exists w {{ w {s} {d:.1} = v and (k, w) in weight }} }}\n", .{ id, op, constant });
            },
            5 => {
                const aggregate = grouped[g.pick(5)];
                const source = g.anyBinary();
                // The groups are the keys of `node`; empty ones count 0 or
                // take the default.
                if (std.mem.eql(u8, aggregate, "count")) {
                    try g.split("define r{d}(k, t) {{ k in node and t = count {{ for y where (k, y) in {s} }} }}\n", .{ id, source }, "define r{d}(k, t) {{ count {{ for y where (k, y) in {s} }} = t and k in node }}\n", .{ id, source });
                } else {
                    const default = emptyGroup(aggregate, " orelse -1.0");
                    try g.split("define r{d}(k, t) {{ k in node and t = {s} {{ w for y, w where (k, y) in {s} and (y, w) in weight }}{s} }}\n", .{ id, aggregate, source, default }, "define r{d}(k, t) {{ {s} {{ w for w, y where (y, w) in weight and (k, y) in {s} }}{s} = t and k in node }}\n", .{ id, aggregate, source, default });
                }
            },
            6 => {
                const op = g.comparison();
                const constant = g.real();
                const aggregate = global[g.pick(4)];
                const default = emptyGroup(aggregate, " orelse -1.0");
                try g.split("define r{d}(t) {{ t = {s} {{ w for k, w where (k, w) in weight and w {s} {d:.1} }}{s} }}\n", .{ id, aggregate, op, constant, default }, "define r{d}(t) {{ {s} {{ w for w, k where {d:.1} {s} w and (k, w) in weight }}{s} = t }}\n", .{ id, aggregate, constant, flipped(op), default });
            },
            7 => {
                const base = g.anyBinary();
                const step = g.anyBinary();
                try g.split("define r{d}(x, y) {{ (x, y) in {s} }}\ndefine r{d}(x, z) {{ exists y {{ (x, y) in r{d} and (y, z) in {s} }} }}\n", .{ id, base, id, id, step }, "define r{d}(x, z) {{ exists y {{ (y, z) in {s} and (x, y) in r{d} }} }}\ndefine r{d}(x, y) {{ (x, y) in {s} }}\n", .{ id, step, id, id, base });
                try g.binary.append(g.a, id);
            },
            8 => {
                const functions = [_][]const u8{ "contains", "startsWith", "endsWith" };
                const function = functions[g.pick(functions.len)];
                const pattern = strings[g.pick(strings.len)];
                try g.split("define r{d}(k, s) {{ (k, s) in label and std::string::{s}(s, \"{s}\") }}\n", .{ id, function, pattern }, "define r{d}(k, s) {{ std::string::{s}(s, \"{s}\") and (k, s) in label }}\n", .{ id, function, pattern });
            },
            9 => {
                const source = g.anyBinary();
                const domain = g.anyUnary();
                try g.split("define r{d}(x) {{ (x, _) in {s} or x in {s} }}\n", .{ id, source, domain }, "define r{d}(x) {{ x in {s} or exists w {{ (x, w) in {s} }} }}\n", .{ id, domain, source });
                try g.unary.append(g.a, id);
            },
            10 => {
                const domain = g.anyUnary();
                try g.split("define r{d}(x, f, i) {{ x in {s} and f = x as f64 and i = f as i64 }}\n", .{ id, domain }, "define r{d}(x, f, i) {{ i = f as i64 and f = x as f64 and x in {s} }}\n", .{ id, domain });
            },
            // Partial operations: divisors may be zero, guarded in either
            // order, by a disjunct, or under negation.
            12 => {
                const source = g.anyBinary();
                switch (g.pick(4)) {
                    0 => {
                        try g.split("define r{d}(x, v) {{ exists y {{ (x, y) in {s} and v = x / y }} }}\n", .{ id, source }, "define r{d}(x, v) {{ exists y {{ v = x / y and (x, y) in {s} }} }}\n", .{ id, source });
                        try g.binary.append(g.a, id);
                    },
                    1 => {
                        try g.split("define r{d}(x, v) {{ exists y {{ (x, y) in {s} and y != 0 and v = x / y }} }}\n", .{ id, source }, "define r{d}(x, v) {{ exists y {{ v = x / y and (x, y) in {s} and 0 != y }} }}\n", .{ id, source });
                        try g.binary.append(g.a, id);
                    },
                    2 => {
                        try g.split("define r{d}(x) {{ exists y {{ (x, y) in {s} and (y = 0 or x / y > 1) }} }}\n", .{ id, source }, "define r{d}(x) {{ exists y {{ (1 < x / y or 0 = y) and (x, y) in {s} }} }}\n", .{ id, source });
                        try g.unary.append(g.a, id);
                    },
                    else => {
                        try g.split("define r{d}(x) {{ exists y {{ (x, y) in {s} and not (x / y > 1) }} }}\n", .{ id, source }, "define r{d}(x) {{ exists y {{ not (1 < x / y) and (x, y) in {s} }} }}\n", .{ id, source });
                        try g.unary.append(g.a, id);
                    },
                }
            },
            // Overflow and inexact conversions.
            13 => if (g.coin()) {
                const domain = g.anyUnary();
                const half = g.key.half();
                try g.split("define r{d}(x, v) {{ x in {s} and v = x * {d} }}\n", .{ id, domain, half }, "define r{d}(x, v) {{ v = x * {d} and x in {s} }}\n", .{ id, half, domain });
            } else {
                try g.split("define r{d}(k, i) {{ exists w {{ (k, w) in weight and i = w as i64 }} }}\n", .{id}, "define r{d}(k, i) {{ exists w {{ i = w as i64 and (k, w) in weight }} }}\n", .{id});
            },
            // Recursion: arithmetic counting within a range, non-linear
            // closure through `or`, and reachability avoiding a lower stratum.
            14 => {
                const k = g.range(1, 3);
                try g.split("define r{d}(x: {t}) {{ x = 0 }}\ndefine r{d}(y: {t}) {{ exists x {{ x in r{d} and y = x + {d} and y in node }} }}\n", .{ id, g.key, id, g.key, id, k }, "define r{d}(y: {t}) {{ exists x {{ y in node and y = x + {d} and x in r{d} }} }}\ndefine r{d}(x: {t}) {{ x = 0 }}\n", .{ id, g.key, k, id, id, g.key });
                try g.unary.append(g.a, id);
            },
            15 => if (g.coin()) {
                const source = g.anyBinary();
                try g.split("define r{d}(x, y) {{ (x, y) in {s} or exists z {{ (x, z) in r{d} and (z, y) in r{d} }} }}\n", .{ id, source, id, id }, "define r{d}(x, y) {{ (exists z {{ (z, y) in r{d} and (x, z) in r{d} }}) or (x, y) in {s} }}\n", .{ id, id, id, source });
                try g.binary.append(g.a, id);
            } else {
                const start = g.anyUnary();
                const avoid = g.anyUnary();
                const step = g.anyBinary();
                try g.split("define r{d}(x) {{ x in {s} }}\ndefine r{d}(y) {{ exists x {{ x in r{d} and (x, y) in {s} and not y in {s} }} }}\n", .{ id, start, id, id, step, avoid }, "define r{d}(y) {{ exists x {{ not y in {s} and (x, y) in {s} and x in r{d} }} }}\ndefine r{d}(x) {{ x in {s} }}\n", .{ id, avoid, step, id, id, start });
                try g.unary.append(g.a, id);
            },
            // Integer aggregates with tied and negative values; contributions
            // distinguished by `y`, or only by the value (`z`).
            16 => {
                const aggregate = global[g.pick(4)];
                const source = g.anyBinary();
                const value = switch (g.pick(3)) {
                    0 => "y / 2",
                    1 => "y - 3",
                    else => "3 - y * y",
                };
                const domain = g.anyUnary();
                const default = emptyGroup(aggregate, " orelse 0");
                if (g.coin()) {
                    try g.split("define r{d}(k, t) {{ k in {s} and t = {s} {{ {s} for y where (k, y) in {s} }}{s} }}\n", .{ id, domain, aggregate, value, source, default }, "define r{d}(k, t) {{ {s} {{ {s} for y where (k, y) in {s} }}{s} = t and k in {s} }}\n", .{ id, aggregate, value, source, default, domain });
                } else {
                    try g.split("define r{d}(k, t) {{ k in {s} and t = {s} {{ z for z where exists y {{ (k, y) in {s} and z = {s} }} }}{s} }}\n", .{ id, domain, aggregate, source, value, default }, "define r{d}(k, t) {{ {s} {{ z for z where exists y {{ {s} = z and (k, y) in {s} }} }}{s} = t and k in {s} }}\n", .{ id, aggregate, value, source, default, domain });
                }
            },
            // Overflowing contributions and totals; global counts.
            17 => {
                const source = g.anyBinary();
                if (g.coin()) {
                    const half = g.key.half();
                    try g.split("define r{d}(t) {{ t = sum {{ x * {d} for x, y where (x, y) in {s} }} }}\n", .{ id, half, source }, "define r{d}(t) {{ sum {{ x * {d} for y, x where (x, y) in {s} }} = t }}\n", .{ id, half, source });
                } else {
                    try g.split("define r{d}(t) {{ t = count {{ for x, y where (x, y) in {s} }} }}\n", .{ id, source }, "define r{d}(t) {{ count {{ for y, x where (x, y) in {s} }} = t }}\n", .{ id, source });
                }
            },
            // Strings: LIKE, ordering, negated tests, and constant keys.
            18 => switch (g.pick(4)) {
                0 => {
                    const patterns = [_][]const u8{ "%a", "a%", "_", "%", "_a%", "" };
                    const pattern = patterns[g.pick(patterns.len)];
                    try g.split("define r{d}(k, s) {{ (k, s) in label and std::string::like(s, \"{s}\") }}\n", .{ id, pattern }, "define r{d}(k, s) {{ std::string::like(s, \"{s}\") and (k, s) in label }}\n", .{ id, pattern });
                },
                1 => {
                    const op = g.comparison();
                    try g.split("define r{d}(k, j) {{ exists s, t {{ (k, s) in label and (j, t) in label and s {s} t }} }}\n", .{ id, op }, "define r{d}(k, j) {{ exists t, s {{ t {s} s and (j, t) in label and (k, s) in label }} }}\n", .{ id, flipped(op) });
                    try g.binary.append(g.a, id);
                },
                2 => {
                    const pattern = strings[g.pick(strings.len)];
                    try g.split("define r{d}(k) {{ exists s {{ (k, s) in label and not std::string::contains(s, \"{s}\") }} }}\n", .{ id, pattern }, "define r{d}(k) {{ exists s {{ not std::string::contains(s, \"{s}\") and (k, s) in label }} }}\n", .{ id, pattern });
                    try g.unary.append(g.a, id);
                },
                else => {
                    const domain = g.anyUnary();
                    const pattern = strings[g.pick(strings.len)];
                    try g.split("define r{d}(k) {{ k in {s} and not (k, \"{s}\") in label }}\n", .{ id, domain, pattern }, "define r{d}(k) {{ not (k, \"{s}\") in label and k in {s} }}\n", .{ id, pattern, domain });
                    try g.unary.append(g.a, id);
                },
            },
            // Math functions, partial outside their domain, possibly guarded.
            19 => {
                const functions = [_][]const u8{ "sqrt", "asin", "floor", "sin", "cos", "degreesToRadians", "radiansToDegrees", "tan", "acos", "atan", "exp", "ln", "log10", "ceil", "round", "trunc" };
                const function = functions[g.pick(functions.len)];
                if (g.coin()) {
                    const guard = switch (g.pick(3)) {
                        0 => "",
                        1 => "w >= 0.0 and ",
                        else => "w >= -1.0 and w <= 1.0 and ",
                    };
                    try g.split("define r{d}(k, r) {{ exists w {{ (k, w) in weight and {s}r = std::math::{s}(w) }} }}\n", .{ id, guard, function }, "define r{d}(k, r) {{ exists w {{ r = std::math::{s}(w) and {s}(k, w) in weight }} }}\n", .{ id, function, guard });
                } else {
                    const domain = g.anyUnary();
                    try g.split("define r{d}(x, r) {{ x in {s} and r = std::math::{s}(x - 2) }}\n", .{ id, domain, function }, "define r{d}(x, r) {{ r = std::math::{s}(x - 2) and x in {s} }}\n", .{ id, function, domain });
                }
            },
            // Conversions that fail for negative or unrepresentable values.
            20 => if (g.coin()) {
                const source = g.anyBinary();
                try g.split("define r{d}(x, u) {{ exists y {{ (x, y) in {s} and u = (x - y) as u64 }} }}\n", .{ id, source }, "define r{d}(x, u) {{ exists y {{ u = (x - y) as u64 and (x, y) in {s} }} }}\n", .{ id, source });
            } else {
                const domain = g.anyUnary();
                const quarter = g.key.quarter();
                try g.split("define r{d}(x, f) {{ x in {s} and f = (x * {d}) as f64 }}\n", .{ id, domain, quarter }, "define r{d}(x, f) {{ f = (x * {d}) as f64 and x in {s} }}\n", .{ id, quarter, domain });
            },
            // Equalities that propagate: join keys, constants, copies, and
            // a constant defining an arithmetic operand.
            21 => switch (g.pick(4)) {
                0 => {
                    const first = g.anyBinary();
                    const second = g.anyBinary();
                    try g.split("define r{d}(x, y) {{ exists a, b {{ (x, a) in {s} and (y, b) in {s} and a = b }} }}\n", .{ id, first, second }, "define r{d}(x, y) {{ exists b, a {{ b = a and (y, b) in {s} and (x, a) in {s} }} }}\n", .{ id, second, first });
                    try g.binary.append(g.a, id);
                },
                1 => {
                    const source = g.anyBinary();
                    const value = g.int(5);
                    try g.split("define r{d}(x) {{ exists y {{ (x, y) in {s} and y = {d} }} }}\n", .{ id, source, value }, "define r{d}(x) {{ exists y {{ {d} = y and (x, y) in {s} }} }}\n", .{ id, value, source });
                    try g.unary.append(g.a, id);
                },
                2 => {
                    const source = g.anyBinary();
                    const op = g.comparison();
                    const value = g.int(5);
                    try g.split("define r{d}(x, z) {{ exists y {{ (x, y) in {s} and z = y and z {s} {d} }} }}\n", .{ id, source, op, value }, "define r{d}(x, z) {{ exists y {{ {d} {s} z and y = z and (x, y) in {s} }} }}\n", .{ id, value, flipped(op), source });
                    try g.binary.append(g.a, id);
                },
                else => {
                    const domain = g.anyUnary();
                    const value = g.int(5);
                    try g.split("define r{d}(x, v) {{ exists c {{ x in {s} and c = {d} and v = x - c }} }}\n", .{ id, domain, value }, "define r{d}(x, v) {{ exists c {{ v = x - c and {d} = c and x in {s} }} }}\n", .{ id, value, domain });
                    try g.binary.append(g.a, id);
                },
            },
            // Constant comparisons, contradictions, repeated conjuncts, and a
            // constant truth beside a partial operation.
            22 => switch (g.pick(5)) {
                0 => {
                    const source = g.anyBinary();
                    const op = g.comparison();
                    const other = g.comparison();
                    const lhs = g.int(5);
                    const rhs = g.int(5);
                    try g.split("define r{d}(x, y) {{ (x, y) in {s} and ({d} {s} {d} or x {s} y) }}\n", .{ id, source, lhs, op, rhs, other }, "define r{d}(x, y) {{ (y {s} x or {d} {s} {d}) and (x, y) in {s} }}\n", .{ id, flipped(other), rhs, flipped(op), lhs, source });
                    try g.binary.append(g.a, id);
                },
                1 => {
                    const domain = g.anyUnary();
                    const first = g.int(5);
                    const second = g.int(5);
                    try g.split("define r{d}(x) {{ x in {s} and x = {d} and x = {d} }}\n", .{ id, domain, first, second }, "define r{d}(x) {{ {d} = x and x in {s} and {d} = x }}\n", .{ id, second, domain, first });
                    try g.unary.append(g.a, id);
                },
                2 => {
                    const source = g.anyBinary();
                    try g.split("define r{d}(x, y) {{ (x, y) in {s} and x <= x and (x, y) in {s} and y = y }}\n", .{ id, source, source }, "define r{d}(x, y) {{ y = y and (x, y) in {s} and x >= x }}\n", .{ id, source });
                    try g.binary.append(g.a, id);
                },
                3 => {
                    const domain = g.anyUnary();
                    const value = g.int(5);
                    const op = g.comparison();
                    const limit = g.real();
                    try g.split("define r{d}(k, f) {{ k in {s} and f = {d} as f64 and f {s} {d:.1} }}\n", .{ id, domain, value, op, limit }, "define r{d}(k, f) {{ {d:.1} {s} f and f = {d} as f64 and k in {s} }}\n", .{ id, limit, flipped(op), value, domain });
                },
                else => {
                    const source = g.anyBinary();
                    const op = g.comparison();
                    try g.split("define r{d}(x) {{ exists y {{ (x, y) in {s} and (0 {s} 1 or x / y > 1) }} }}\n", .{ id, source, op }, "define r{d}(x) {{ exists y {{ (1 < x / y or 1 {s} 0) and (x, y) in {s} }} }}\n", .{ id, flipped(op), source });
                    try g.unary.append(g.a, id);
                },
            },
            // A helper called once (inlinable unless it has a partial
            // operation) and a consumer filtering it.
            23 => {
                const helper = g.name();
                const first = g.anyBinary();
                const second = g.anyBinary();
                const op = g.comparison();
                const value = g.int(5);
                if (g.coin()) {
                    try g.split("define r{d}(x, y) {{ exists z {{ (x, z) in {s} and (z, y) in {s} }} }}\n", .{ helper, first, second }, "define r{d}(x, y) {{ exists z {{ (z, y) in {s} and (x, z) in {s} }} }}\n", .{ helper, second, first });
                } else {
                    try g.split("define r{d}(x, y) {{ exists z {{ (x, z) in {s} and y = x / z }} }}\n", .{ helper, first }, "define r{d}(x, y) {{ exists z {{ y = x / z and (x, z) in {s} }} }}\n", .{ helper, first });
                }
                try g.split("define r{d}(x, y) {{ (x, y) in r{d} and x {s} {d} }}\n", .{ id, helper, op, value }, "define r{d}(x, y) {{ {d} {s} x and (x, y) in r{d} }}\n", .{ id, value, flipped(op), helper });
                try g.binary.append(g.a, id);
            },
            // Two head variables equated: a join key only for planning.
            24 => {
                const first = g.anyBinary();
                const second = g.anyBinary();
                if (g.coin()) {
                    try g.split("define r{d}(x, y) {{ (x, _) in {s} and (_, y) in {s} and x = y }}\n", .{ id, first, second }, "define r{d}(x, y) {{ y = x and (exists b {{ (b, y) in {s} }}) and exists a {{ (x, a) in {s} }} }}\n", .{ id, second, first });
                } else {
                    try g.split("define r{d}(x, y) {{ (exists z {{ (x, z) in {s} and (y, z) in {s} }}) and x = y }}\n", .{ id, first, second }, "define r{d}(x, y) {{ y = x and exists z {{ (y, z) in {s} and (x, z) in {s} }} }}\n", .{ id, second, first });
                }
                try g.binary.append(g.a, id);
            },
            // A multi-way join with a filter across its ends.
            25 => {
                const first = g.anyBinary();
                const second = g.anyBinary();
                const third = g.anyBinary();
                const op = g.comparison();
                try g.split("define r{d}(x, w) {{ exists y, z {{ (x, y) in {s} and (y, z) in {s} and (z, w) in {s} and x {s} w }} }}\n", .{ id, first, second, third, op }, "define r{d}(x, w) {{ exists z, y {{ w {s} x and (z, w) in {s} and (y, z) in {s} and (x, y) in {s} }} }}\n", .{ id, flipped(op), third, second, first });
                try g.binary.append(g.a, id);
            },
            // Aggregates over joins: many-to-many with groups on the other
            // side, arguments from both sides (each distinct tuple counts
            // once), products, anchored groups, decimal floats and integer
            // totals that overflow only after the join.
            26 => try g.joinedAggregate(id),
            // Every numeric type and `bool`: arithmetic and comparisons at
            // the type's limits, conversions between every pair of types,
            // aggregates, and `bool` columns.
            27 => try g.typedArithmetic(id),
            28 => try g.typedConversion(id),
            29 => try g.typedAggregate(id),
            30 => try g.booleans(id),
            // Changes of data, derived and recursive relations, which apply
            // after the changed relation's fixed point; later templates read
            // the changed relation.
            31 => {
                if (g.coin()) {
                    // `update price`: one item, or every item relative to
                    // its unchanged price.
                    if (g.coin()) {
                        try g.both("update price(i, a) {{ i = {d} and a = {d:.1} }}\n", .{ g.int(6), g.real() });
                    } else {
                        const factor = g.real();
                        try g.split("update price(i, a) {{ exists old {{ (i, old) in price and a = old * {d:.1} }} }}\n", .{factor}, "update price(i, a) {{ exists old {{ a = old * {d:.1} and (i, old) in price }} }}\n", .{factor});
                    }
                    return;
                }
                const unary = g.coin();
                const changed = if (unary) g.anyUnary() else g.anyBinary();
                const rest = if (unary) "" else ", _";
                if (g.coin()) {
                    const op = g.comparison();
                    const c = g.int(5);
                    try g.split("remove {s}(x{s}) {{ x {s} {d} }}\n", .{ changed, rest, op, c }, "remove {s}(x{s}) {{ {d} {s} x }}\n", .{ changed, rest, c, flipped(op) });
                } else if (unary) {
                    try g.both("insert {s} {{ {d} }}\n", .{ changed, g.int(7) });
                } else {
                    try g.both("insert {s} {{ ({d}, {d}) }}\n", .{ changed, g.int(5), g.int(5) });
                }
            },
            // Definitions computed from candidates: only clauses that read
            // the defined variable supply the variables its value reads, so
            // their calls are enumerated first (`guardOf` in
            // `semantics/Mica/Syntax.lean`). The value may have no result.
            32 => {
                const first = g.anyUnary();
                const second = g.anyUnary();
                const op = g.comparison();
                const c = g.int(5);
                const value = switch (g.pick(4)) {
                    0 => try std.fmt.allocPrint(g.a, "x + {d}", .{g.int(3)}),
                    1 => try std.fmt.allocPrint(g.a, "{d} / (x - {d})", .{ g.int(7), g.int(4) }),
                    2 => try std.fmt.allocPrint(g.a, "(x + {d}) % x", .{g.int(7)}),
                    else => try std.fmt.allocPrint(g.a, "x - {d}", .{g.int(4)}),
                };
                switch (g.pick(4)) {
                    0 => try g.split("define r{d}(x) {{ exists z {{ ((x in {s} and z {s} {d}) or x in {s}) and z = {s} }} }}\n", .{ id, first, op, c, second, value }, "define r{d}(x) {{ exists z {{ {s} = z and (x in {s} or ({d} {s} z and x in {s})) }} }}\n", .{ id, value, second, c, flipped(op), first }),
                    1 => {
                        const third = g.anyUnary();
                        const fourth = g.anyUnary();
                        try g.split("define r{d}(x) {{ exists z {{ ((x in {s} and z {s} {d}) or x in {s}) and z = {s} and ((x in {s} and z != {d}) or x in {s}) }} }}\n", .{ id, first, op, c, second, value, third, c, fourth }, "define r{d}(x) {{ exists z {{ ((x in {s} and z != {d}) or x in {s}) and ((x in {s} and z {s} {d}) or x in {s}) and z = {s} }} }}\n", .{ id, third, c, fourth, first, op, c, second, value });
                    },
                    2 => {
                        const source = g.anyBinary();
                        try g.split("define r{d}(x) {{ exists y, t {{ t = sum {{ v for v where (y, v) in {s} }} and ((x in {s} and t {s} {d}) or x in {s}) and y = {s} }} }}\n", .{ id, source, first, op, c, second, value }, "define r{d}(x) {{ exists y, t {{ y = {s} and (x in {s} or (x in {s} and {d} {s} t)) and t = sum {{ v for v where (y, v) in {s} }} }} }}\n", .{ id, value, second, first, c, flipped(op), source });
                    },
                    else => try g.split("define r{d}(x) {{ exists z {{ ((x in {s} and exists w {{ w = {s} and z {s} w }}) or x in {s}) and z = x + {d} }} }}\n", .{ id, first, value, op, second, c }, "define r{d}(x) {{ exists z {{ z = x + {d} and (x in {s} or (exists w {{ z {s} w and {s} = w }} and x in {s})) }} }}\n", .{ id, c, second, op, value, first }),
                }
                try g.unary.append(g.a, id);
            },
            // A read under `not` is scoped inside it, so `not` is classical
            // also for keys without a `price` row (prices cover only some
            // nodes): the rewrite states the missing row and complements the
            // comparison. `implies` is `not a or b`, and De Morgan holds.
            33 => {
                const domain = g.anyUnary();
                const op = g.comparison();
                const c = g.real();
                switch (g.pick(3)) {
                    0 => try g.split("define r{d}(x) {{ x in {s} and not price[x] {s} {d:.1} }}\n", .{ id, domain, op, c }, "define r{d}(x) {{ (not (x, _) in price or price[x] {s} {d:.1}) and x in {s} }}\n", .{ id, complement(op), c, domain }),
                    1 => try g.split("define r{d}(x) {{ x in {s} and (price[x] {s} {d:.1} implies (x, _) in edge) }}\n", .{ id, domain, op, c }, "define r{d}(x) {{ x in {s} and ((x, _) in edge or not (x, _) in price or price[x] {s} {d:.1}) }}\n", .{ id, domain, complement(op), c }),
                    else => try g.split("define r{d}(x) {{ x in {s} and not (price[x] {s} {d:.1} and (x, _) in edge) }}\n", .{ id, domain, op, c }, "define r{d}(x) {{ x in {s} and (not (x, _) in edge or not (exists a {{ (x, a) in price and a {s} {d:.1} }})) }}\n", .{ id, domain, op, c }),
                }
                try g.unary.append(g.a, id);
            },
            else => {
                const domain = g.anyUnary();
                const all = g.anyUnary();
                const op = g.comparison();
                try g.split("define r{d}(x) {{ x in {s} and forall y in {s} {{ y {s} x }} }}\n", .{ id, domain, all, op }, "define r{d}(x) {{ not (exists y {{ y in {s} and not x {s} y }}) and x in {s} }}\n", .{ id, all, flipped(op), domain });
                try g.unary.append(g.a, id);
            },
        }
    }

    /// `define r<h> { v; ... }`: a fresh table of `s` values (duplicates
    /// allowed); its type comes from the typed heads reading it.
    fn values(g: *Generator, s: Scalar) !usize {
        const h = g.name();
        const all = s.values();
        try g.both("define r{d} {{", .{h});
        const rows = g.range(1, 5);
        for (0..rows) |i| try g.both("{s} {s}", .{ if (i == 0) "" else ";", all[@intCast(g.draw(all.len))] });
        try g.both(" }}\n", .{});
        return h;
    }

    fn operand(g: *Generator, s: Scalar) []const u8 {
        const all = s.operands();
        return all[@intCast(g.draw(all.len))];
    }

    /// Arithmetic in one numeric type (checked overflow at the type's range,
    /// division by zero, non-finite floats, the remainder of integers) and
    /// comparisons.
    fn typedArithmetic(g: *Generator, id: usize) !void {
        const s = numerics[g.pick(numerics.len)];
        const h = try g.values(s);
        const op = switch (if (s.isFloat()) g.pick(4) else g.pick(5)) {
            0 => "+",
            1 => "-",
            2 => "*",
            3 => "/",
            else => "%",
        };
        switch (g.pick(3)) {
            0 => {
                const c = g.operand(s);
                try g.split("define r{d}(x: {t}, y: {t}) {{ x in r{d} and y = x {s} {s} }}\n", .{ id, s, s, h, op, c }, "define r{d}(x: {t}, y: {t}) {{ x {s} {s} = y and x in r{d} }}\n", .{ id, s, s, op, c, h });
            },
            // Both operands from data: `i32` min divided by -1, `u8` 255 + 255.
            1 => try g.split("define r{d}(x: {t}, y: {t}, z: {t}) {{ x in r{d} and y in r{d} and z = x {s} y }}\n", .{ id, s, s, s, h, h, op }, "define r{d}(x: {t}, y: {t}, z: {t}) {{ x {s} y = z and y in r{d} and x in r{d} }}\n", .{ id, s, s, s, op, h, h }),
            else => {
                const cmp = g.comparison();
                const c = g.operand(s);
                try g.split("define r{d}(x: {t}, y: {t}) {{ x in r{d} and y in r{d} and x {s} y + {s} }}\n", .{ id, s, s, h, h, cmp, c }, "define r{d}(x: {t}, y: {t}) {{ y + {s} {s} x and y in r{d} and x in r{d} }}\n", .{ id, s, s, c, flipped(cmp), h, h });
            },
        }
    }

    /// `x as <type>` between any two numeric types: out of
    /// range, fractional, or inexact (`f64` to `f32`, large integers to
    /// floats) has no result; a round trip must give the value back.
    fn typedConversion(g: *Generator, id: usize) !void {
        const from = numerics[g.pick(numerics.len)];
        const to = numerics[g.pick(numerics.len)];
        const h = try g.values(from);
        if (g.coin()) {
            try g.split("define r{d}(x: {t}, y: {t}) {{ x in r{d} and y = x as {t} }}\n", .{ id, from, to, h, to }, "define r{d}(x: {t}, y: {t}) {{ y = x as {t} and x in r{d} }}\n", .{ id, from, to, to, h });
        } else {
            // Not `=`: an equality between variables binds one from the
            // other in the written order in the oracle's translation.
            const cmp = switch (g.pick(5)) {
                0 => "!=",
                1 => "<",
                2 => "<=",
                3 => ">",
                else => ">=",
            };
            try g.split("define r{d}(x: {t}, z: {t}) {{ exists y {{ x in r{d} and y = x as {t} and z = y as {t} and z {s} x }} }}\n", .{ id, from, from, h, to, from, cmp }, "define r{d}(x: {t}, z: {t}) {{ exists y {{ x {s} z and z = y as {t} and y = x as {t} and x in r{d} }} }}\n", .{ id, from, from, flipped(cmp), from, to, h });
        }
    }

    /// Aggregates over values of one numeric type: totals exact over the
    /// rationals, out of the type's range (`u8` 200 + 100), `f32` sums and
    /// means; grouped by a key or global.
    fn typedAggregate(g: *Generator, id: usize) !void {
        const s = numerics[g.pick(numerics.len)];
        const h = g.name();
        const all = s.values();
        try g.both("define r{d} {{", .{h});
        const rows = g.range(1, 6);
        for (0..rows) |i| try g.both("{s} ({d}, {s})", .{ if (i == 0) "" else ";", g.int(3), all[@intCast(g.draw(all.len))] });
        try g.both(" }}\n", .{});
        const aggregate = grouped[g.pick(5)];
        const untyped = std.mem.eql(u8, aggregate, "count") or std.mem.eql(u8, aggregate, "avg");
        const result: []const u8 = if (std.mem.eql(u8, aggregate, "count")) "u64" else if (std.mem.eql(u8, aggregate, "avg")) "f64" else @tagName(s);
        // `count` and `avg` do not type their values: a typed view does.
        const source = if (untyped) blk: {
            const view = g.name();
            try g.both("define r{d}(k, v: {t}) {{ (k, v) in r{d} }}\n", .{ view, s, h });
            break :blk view;
        } else h;
        // `count { for` takes no value; the others reduce `v`.
        const head = if (std.mem.eql(u8, aggregate, "count")) "count { for" else try std.fmt.allocPrint(g.a, "{s} {{ v for", .{aggregate});
        const default = emptyGroup(aggregate, try std.fmt.allocPrint(g.a, " orelse {s}", .{all[0]}));
        if (g.coin()) {
            // The groups are the rows' keys, 0, 1 and 2 (`g.int(3)`).
            const groups = g.name();
            try g.both("define r{d} {{ 0; 1; 2 }}\n", .{groups});
            try g.split("define r{d}(g, t: {s}) {{ g in r{d} and t = {s} v where (g, v) in r{d} }}{s} }}\n", .{ id, result, groups, head, source, default }, "define r{d}(g, t: {s}) {{ {s} v where (g, v) in r{d} }}{s} = t and g in r{d} }}\n", .{ id, result, head, source, default, groups });
            try g.aggregated.append(g.a, id);
        } else {
            try g.split("define r{d}(t: {s}) {{ t = {s} k, v where (k, v) in r{d} }}{s} }}\n", .{ id, result, head, source, default }, "define r{d}(t: {s}) {{ {s} v, k where (k, v) in r{d} }}{s} = t }}\n", .{ id, result, head, source, default });
        }
    }

    /// `bool` columns: equality with literals and between values, negated
    /// calls with a `bool` constant, and counts of the true rows.
    fn booleans(g: *Generator, id: usize) !void {
        const h = g.name();
        try g.both("define r{d} {{", .{h});
        const rows = g.range(1, 6);
        for (0..rows) |i| try g.both("{s} ({d}, {s})", .{ if (i == 0) "" else ";", g.int(5), if (g.coin()) "true" else "false" });
        try g.both(" }}\n", .{});
        const literal = if (g.coin()) "true" else "false";
        switch (g.pick(4)) {
            0 => {
                const op = if (g.coin()) "=" else "!=";
                try g.split("define r{d}(k) {{ exists b {{ (k, b) in r{d} and b {s} {s} }} }}\n", .{ id, h, op, literal }, "define r{d}(k) {{ exists b {{ {s} {s} b and (k, b) in r{d} }} }}\n", .{ id, literal, op, h });
                try g.unary.append(g.a, id);
            },
            1 => {
                const op = if (g.coin()) "=" else "!=";
                try g.split("define r{d}(k, j) {{ exists b, c {{ (k, b) in r{d} and (j, c) in r{d} and b {s} c }} }}\n", .{ id, h, h, op }, "define r{d}(k, j) {{ exists c, b {{ c {s} b and (j, c) in r{d} and (k, b) in r{d} }} }}\n", .{ id, op, h, h });
                try g.binary.append(g.a, id);
            },
            2 => {
                const domain = g.anyUnary();
                try g.split("define r{d}(k) {{ k in {s} and not (k, {s}) in r{d} }}\n", .{ id, domain, literal, h }, "define r{d}(k) {{ not (exists b {{ (k, b) in r{d} and b = {s} }}) and k in {s} }}\n", .{ id, h, literal, domain });
                try g.unary.append(g.a, id);
            },
            else => try g.split("define r{d}(t) {{ t = count {{ for k, b where (k, b) in r{d} and b = {s} }} }}\n", .{ id, h, literal }, "define r{d}(t) {{ count {{ for b, k where {s} = b and (k, b) in r{d} }} = t }}\n", .{ id, literal, h }),
        }
    }

    fn joinedAggregate(g: *Generator, id: usize) !void {
        const left = g.anyBinary();
        const right = g.anyBinary();
        const aggregate = grouped[g.pick(5)];
        const default = emptyGroup(aggregate, " orelse -1.0");
        switch (g.pick(6)) {
            // Value on one side, group on the other.
            0 => if (std.mem.eql(u8, aggregate, "count")) {
                try g.split("define r{d}(g, t) {{ g in node and t = count {{ for k, y where (k, g) in {s} and (k, y) in {s} }} }}\n", .{ id, left, right }, "define r{d}(g, t) {{ count {{ for y, k where (k, y) in {s} and (k, g) in {s} }} = t and g in node }}\n", .{ id, right, left });
            } else {
                try g.split("define r{d}(g, t) {{ g in node and t = {s} {{ w for k, w where (k, g) in {s} and (k, w) in weight }}{s} }}\n", .{ id, aggregate, left, default }, "define r{d}(g, t) {{ {s} {{ w for w, k where (k, w) in weight and (k, g) in {s} }}{s} = t and g in node }}\n", .{ id, aggregate, left, default });
            },
            // Arguments from both sides: each value counts once per distinct
            // other-side tuple; decimals sum exactly.
            1 => if (std.mem.eql(u8, aggregate, "count")) {
                try g.split("define r{d}(g, t) {{ g = 0 and t = count {{ for k, y, z where (k, y) in {s} and (k, z) in {s} }} }}\n", .{ id, left, right }, "define r{d}(g, t) {{ count {{ for z, y, k where (k, z) in {s} and (k, y) in {s} }} = t and 0 = g }}\n", .{ id, right, left });
            } else {
                try g.split("define r{d}(g, t) {{ g = 0 and t = {s} {{ v for k, y, w, v where (k, y) in {s} and (k, w) in weight and v = w / 10.0 }}{s} }}\n", .{ id, aggregate, left, default }, "define r{d}(g, t) {{ {s} {{ w / 10.0 for v, w, y, k where w / 10.0 = v and (k, w) in weight and (k, y) in {s} }}{s} = t and 0 = g }}\n", .{ id, aggregate, left, default });
            },
            // A product grouped by both sides, or totalled.
            2 => {
                const domain = g.anyUnary();
                // `count` takes no value: it sums the weights instead.
                const valued = if (std.mem.eql(u8, aggregate, "count")) "sum" else aggregate;
                if (g.coin()) {
                    try g.split("define r{d}(g, t) {{ g in {s} and t = {s} {{ w for k, w where (k, w) in weight }}{s} }}\n", .{ id, domain, valued, default }, "define r{d}(g, t) {{ {s} {{ w for w, k where (k, w) in weight }}{s} = t and g in {s} }}\n", .{ id, valued, default, domain });
                } else {
                    try g.split("define r{d}(g, t) {{ g = 0 and t = {s} {{ w for k, w, h where (k, w) in weight and h in {s} }}{s} }}\n", .{ id, valued, domain, default }, "define r{d}(g, t) {{ {s} {{ w for h, w, k where h in {s} and (k, w) in weight }}{s} = t and 0 = g }}\n", .{ id, valued, domain, default });
                }
            },
            // Anchored groups: keys without joined rows count zero.
            3 => {
                const domain = g.anyUnary();
                try g.split("define r{d}(g, t) {{ g in {s} and t = count {{ for y, z where (g, y) in {s} and (g, z) in {s} }} }}\n", .{ id, domain, left, right }, "define r{d}(g, t) {{ count {{ for z, y where (g, z) in {s} and (g, y) in {s} }} = t and g in {s} }}\n", .{ id, right, left, domain });
            },
            // Integer values near the top of the key type: totals overflow
            // only once the join repeats them.
            4 => {
                const sixth = g.key.sixth();
                try g.split("define r{d}(g, t) {{ g = 0 and t = sum {{ v for k, y, z, v where (k, y) in {s} and v = y * {d} and (k, z) in {s} }} }}\n", .{ id, left, sixth, right }, "define r{d}(g, t) {{ sum {{ v for v, z, y, k where (k, z) in {s} and y * {d} = v and (k, y) in {s} }} = t and 0 = g }}\n", .{ id, right, sixth, left });
            },
            // Integer values grouped on the other side.
            else => {
                const valued = if (std.mem.eql(u8, aggregate, "count")) "sum" else aggregate;
                const integer = emptyGroup(valued, " orelse 0");
                try g.split("define r{d}(g, t) {{ g in node and t = {s} {{ y - 2 for k, y where (k, y) in {s} and (k, g) in {s} }}{s} }}\n", .{ id, valued, left, right, integer }, "define r{d}(g, t) {{ {s} {{ y - 2 for y, k where (k, g) in {s} and (k, y) in {s} }}{s} = t and g in node }}\n", .{ id, valued, right, left, integer });
            },
        }
        try g.aggregated.append(g.a, id);
    }

    /// A statistic of data per group; the rewrite lists the reducer's
    /// variables and conjuncts in the other order, which no statistic
    /// depends on.
    fn statistic(g: *Generator) !void {
        switch (g.pick(6)) {
            0 => try g.split("define stat(g, t) {{ g in node and t = median {{ w for k, w where (k, w) in weight and (k, g) in edge }} orelse -1.0 }}\n", .{}, "define stat(g, t) {{ median {{ w for w, k where (k, g) in edge and (k, w) in weight }} orelse -1.0 = t and g in node }}\n", .{}),
            1 => {
                const p = ([_][]const u8{ "0.0", "0.25", "0.9", "1.0" })[g.pick(4)];
                try g.split("define stat(g, t) {{ g in node and t = quantile {{ w, {s} for k, w where (k, w) in weight and (k, g) in edge }} orelse -1.0 }}\n", .{p}, "define stat(g, t) {{ quantile {{ w, {s} for w, k where (k, g) in edge and (k, w) in weight }} orelse -1.0 = t and g in node }}\n", .{p});
            },
            2 => try g.split("define stat(g, t) {{ g in node and t = stddev {{ w for k, w where (k, w) in weight and (k, g) in edge }} orelse -1.0 }}\n", .{}, "define stat(g, t) {{ stddev {{ w for w, k where (k, g) in edge and (k, w) in weight }} orelse -1.0 = t and g in node }}\n", .{}),
            3 => try g.split("define stat(g, t) {{ g in node and t = argmin {{ k, w for k, w where (k, w) in weight and (k, g) in edge }} orelse 0 }}\n", .{}, "define stat(g, t) {{ argmin {{ k, w for w, k where (k, g) in edge and (k, w) in weight }} orelse 0 = t and g in node }}\n", .{}),
            4 => try g.split("define stat(g, t) {{ g in node and t = argmax {{ k, w for k, w where (k, w) in weight and (k, g) in edge }} orelse 0 }}\n", .{}, "define stat(g, t) {{ argmax {{ k, w for w, k where (k, g) in edge and (k, w) in weight }} orelse 0 = t and g in node }}\n", .{}),
            else => try g.split("define stat(g, t) {{ g in node and t = stringAgg {{ s, \"|\" for k, s where (k, s) in label and (k, g) in edge }} orelse \"\" }}\n", .{}, "define stat(g, t) {{ stringAgg {{ s, \"|\" for s, k where (k, g) in edge and (k, s) in label }} orelse \"\" = t and g in node }}\n", .{}),
        }
    }

    /// An expectation that fails for every row of a derived relation, so optimized
    /// programs (whose intermediate rows are internal) are compared on it
    /// through the failures.
    fn observe(g: *Generator) !void {
        if (g.aggregated.items.len != 0 and g.coin()) {
            const source = g.aggregated.items[@as(usize, @intCast(g.draw(g.aggregated.items.len)))];
            try g.both("expect seen {{ forall g, t where (g, t) in r{d} {{ 1 = 2 }} }}\n", .{source});
        } else if (g.binary.items.len != 0 and g.coin()) {
            const source = g.binary.items[@as(usize, @intCast(g.draw(g.binary.items.len)))];
            try g.both("expect seen {{ forall x, y where (x, y) in r{d} {{ 1 = 2 }} }}\n", .{source});
        } else if (g.unary.items.len != 0) {
            const source = g.unary.items[@as(usize, @intCast(g.draw(g.unary.items.len)))];
            try g.both("expect seen {{ forall x where x in r{d} {{ 1 = 2 }} }}\n", .{source});
        }
    }

    /// An expectation: its false instances are reported before solving. The two
    /// programs state it differently: with `forall`, and either with a head
    /// and `implies` or as a relation of its violations (`domain and not
    /// condition`) that an expectation reports row by row, which does not go
    /// through the lowering of an expectation's chain.
    fn dataRequirement(g: *Generator) !void {
        const violations = g.coin();
        switch (g.pick(3)) {
            0 => {
                const op = g.comparison();
                const constant = g.real();
                try g.out.print("expect positive {{ forall k, w where (k, w) in weight {{ w {s} {d:.1} }} }}\n", .{ op, constant });
                if (violations)
                    try g.alt.print("define positiveViolation(k, w) {{ (k, w) in weight and not {d:.1} {s} w }}\nexpect positive {{ forall k, w where (k, w) in positiveViolation {{ 1 = 2 }} }}\n", .{ constant, flipped(op) })
                else
                    try g.alt.print("expect positive {{ forall k, w where (k, w) in weight {{ {d:.1} {s} w }} }}\n", .{ constant, flipped(op) });
            },
            1 => {
                const domain = g.anyUnary();
                try g.out.print("expect leaves {{ forall k in {s} {{ exists y {{ (k, y) in edge and y != k }} }} }}\n", .{domain});
                if (violations)
                    try g.alt.print("define leavesViolation(k) {{ k in {s} and not exists y {{ k != y and (k, y) in edge }} }}\nexpect leaves {{ forall k where k in leavesViolation {{ 1 = 2 }} }}\n", .{domain})
                else
                    try g.alt.print("expect leaves {{ forall k where k in {s} {{ exists y {{ k != y and (k, y) in edge }} }} }}\n", .{domain});
            },
            else => {
                const domain = g.anyUnary();
                const limit = g.real();
                try g.out.print("expect filled {{ forall k in {s} {{ sum {{ w for y, w where (k, y) in edge and (y, w) in weight }} >= {d:.1} }} }}\n", .{ domain, limit });
                if (violations)
                    try g.alt.print("define filledViolation(k) {{ k in {s} and exists t {{ t = sum {{ w for w, y where (y, w) in weight and (k, y) in edge }} and t < {d:.1} }} }}\nexpect filled {{ forall k where k in filledViolation {{ 1 = 2 }} }}\n", .{ domain, limit })
                else
                    try g.alt.print("expect filled {{ forall k where k in {s} {{ {d:.1} <= sum {{ w for w, y where (y, w) in weight and (k, y) in edge }} }} }}\n", .{ domain, limit });
            },
        }
    }

    /// A requirement over `q` (and `p` with `flows`). One chain states its
    /// instances, then the constraint holds for each: `implies`,
    /// `forall keys where filter`, `forall key in relation`, a nested chain,
    /// or no chain (one instance). The selecting part is data (calls, joins,
    /// comparisons, `not`, `or`, an aggregate, `exists`, an equality copying
    /// a key) or the keys of a decision (`(k, _) in q`); data the constraint
    /// reads is asserted, so an instance without such a row is false. The
    /// rewrite states the same instances, with the same key columns, in
    /// another form.
    fn requirement(g: *Generator, i: usize, flows: bool) !void {
        switch (g.pick(12)) {
            // Alternatives over decision values (big-M): `or`, a negated
            // conjunction, an `implies` whose antecedent reads `q`; every
            // complement is a non-strict comparison of the bounded `q`.
            10 => {
                const low = g.real();
                const high = low + g.real() + 4.5;
                switch (g.pick(3)) {
                    0 => try g.split("require alt{d} {{ forall k where (k, _) in q {{ q[k] <= {d:.1} or q[k] >= {d:.1} }} }}\n", .{ i, low, high }, "require alt{d} {{ forall k where (k, _) in q {{ exists v {{ (k, v) in q and ({d:.1} <= v or v <= {d:.1}) }} }} }}\n", .{ i, high, low }),
                    1 => try g.split("require alt{d} {{ forall k where (k, _) in q {{ not (q[k] > {d:.1} and q[k] < {d:.1}) }} }}\n", .{ i, low, high }, "require alt{d} {{ forall k where (k, _) in q {{ q[k] >= {d:.1} or q[k] <= {d:.1} }} }}\n", .{ i, high, low }),
                    else => try g.split("require alt{d} {{ forall j, k where (j, _) in q and (k, _) in q and j < k {{ q[j] > {d:.1} implies q[k] <= {d:.1} }} }}\n", .{ i, low, high }, "require alt{d} {{ forall j, k where j < k and (k, _) in q and (j, _) in q {{ q[k] <= {d:.1} or not (q[j] > {d:.1}) }} }}\n", .{ i, high, low }),
                }
            },
            // A sum per key, or one total without a chain.
            0 => if (flows) {
                const limit = g.real() + 4;
                try g.split("require cap{d} {{ forall k where k in node {{ sum {{ u for y, u where (k, y, u) in p }} <= {d:.1} }} }}\n", .{ i, limit }, "require cap{d} {{ forall k in node {{ exists t {{ {d:.1} >= t and t = sum {{ u for u, y where (k, y, u) in p }} }} }} }}\n", .{ i, limit });
            } else {
                const limit = g.real() + 8;
                try g.split("require cap{d} {{ sum {{ v for k, v where (k, v) in q }} <= {d:.1} }}\n", .{ i, limit }, "require cap{d} {{ exists t {{ {d:.1} >= t and sum {{ v for v, k where (k, v) in q }} = t }} }}\n", .{ i, limit });
            },
            1 => {
                const op: []const u8 = if (g.coin()) ">=" else "<=";
                const scale = g.real();
                const offset = g.real();
                switch (g.pick(3)) {
                    // The keys that have a weight.
                    0 => try g.split("require low{d} {{ forall k where (k, _) in weight {{ exists v, w {{ (k, v) in q and (k, w) in weight and v {s} {d:.1} * w + {d:.1} }} }} }}\n", .{ i, op, scale, offset }, "require low{d} {{ forall k where (exists w {{ (k, w) in weight }}) {{ exists w, v {{ (k, w) in weight and {d:.1} + w * {d:.1} {s} v and (k, v) in q }} }} }}\n", .{ i, offset, scale, flipped(op) }),
                    // The keys of the decision: one without a weight is a
                    // false instance.
                    1 => try g.split("require low{d} {{ forall k where (k, _) in q {{ exists v, w {{ (k, v) in q and (k, w) in weight and v {s} {d:.1} * w + {d:.1} }} }} }}\n", .{ i, op, scale, offset }, "require low{d} {{ forall k where (k, _) in q {{ exists w, v {{ (k, w) in weight and {d:.1} + w * {d:.1} {s} v and (k, v) in q }} }} }}\n", .{ i, offset, scale, flipped(op) }),
                    // The weight is a key too.
                    else => try g.split("require low{d} {{ forall k, w where (k, w) in weight {{ exists v {{ (k, v) in q and v {s} {d:.1} * w + {d:.1} }} }} }}\n", .{ i, op, scale, offset }, "require low{d} {{ forall k, w where (k, w) in weight {{ exists v {{ {d:.1} + w * {d:.1} {s} v and (k, v) in q }} }} }}\n", .{ i, offset, scale, flipped(op) }),
                }
            },
            2 => if (flows) {
                // The keys of a decision.
                const scale = g.real() + 4;
                const offset = g.real() + 4;
                try g.split("require link{d} {{ forall x, y where (x, y, _) in p {{ exists u, v {{ (x, y, u) in p and (y, v) in q and u <= {d:.1} * v + {d:.1} }} }} }}\n", .{ i, scale, offset }, "require link{d} {{ forall x, y where (x, y, _) in p {{ exists v, u {{ u - {d:.1} * v <= {d:.1} and (y, v) in q and (x, y, u) in p }} }} }}\n", .{ i, scale, offset });
            } else {
                const source = g.anyBinary();
                const limit = g.real() + 4;
                if (g.coin()) {
                    try g.split("require pair{d} {{ forall x, y where (x, y) in {s} {{ exists a, b {{ (x, a) in q and (y, b) in q and a - b <= {d:.1} }} }} }}\n", .{ i, source, limit }, "require pair{d} {{ forall x, y where (x, y) in {s} {{ exists b, a {{ b + {d:.1} >= a and (y, b) in q and (x, a) in q }} }} }}\n", .{ i, source, limit });
                } else {
                    // A nested chain: the head's key, then the `forall`'s.
                    try g.split("require pair{d} {{ forall x where x in node {{ forall y where (x, y) in {s} {{ exists a, b {{ (x, a) in q and (y, b) in q and a - b <= {d:.1} }} }} }} }}\n", .{ i, source, limit }, "require pair{d} {{ forall x, y where (x, y) in {s} and x in node {{ exists b, a {{ b + {d:.1} >= a and (y, b) in q and (x, a) in q }} }} }}\n", .{ i, source, limit });
                }
            },
            3 => {
                const op = g.comparison();
                const key = g.int(6);
                const value = g.real() + 4;
                try g.split("require fixed{d} {{ forall k where k in node and k {s} {d} {{ exists v {{ (k, v) in q and v = {d:.1} }} }} }}\n", .{ i, op, key, value }, "require fixed{d} {{ forall k where {d} {s} k and k in node {{ exists v {{ {d:.1} = v and (k, v) in q }} }} }}\n", .{ i, key, flipped(op), value });
            },
            // One instance: always, when an antecedent holds, or with data
            // asserted beside the constraint.
            4 => {
                const limit = g.real();
                const source = g.anyBinary();
                const x = g.int(5);
                const y = g.int(5);
                switch (g.pick(4)) {
                    0 => try g.split("require mean{d} {{ avg {{ v for k, v where (k, v) in q }} orelse 0.0 >= {d:.1} }}\n", .{ i, limit }, "require mean{d} {{ {d:.1} <= avg {{ v for k, v where (k, v) in q }} orelse 0.0 }}\n", .{ i, limit }),
                    1 => try g.split("require mean{d} {{ ({d}, {d}) in {s} implies avg {{ v for k, v where (k, v) in q }} orelse 0.0 >= {d:.1} }}\n", .{ i, x, y, source, limit }, "require mean{d} {{ (exists a {{ a = {d} and (a, {d}) in {s} }}) implies {d:.1} <= avg {{ v for k, v where (k, v) in q }} orelse 0.0 }}\n", .{ i, x, y, source, limit }),
                    2 => try g.split("require mean{d} {{ not ({d}, _) in {s} implies avg {{ v for k, v where (k, v) in q }} orelse 0.0 >= {d:.1} }}\n", .{ i, x, source, limit }, "require mean{d} {{ not (exists w {{ ({d}, w) in {s} }}) implies {d:.1} <= avg {{ v for k, v where (k, v) in q }} orelse 0.0 }}\n", .{ i, x, source, limit }),
                    else => try g.split("require mean{d} {{ ({d}, {d}) in {s} and avg {{ v for k, v where (k, v) in q }} orelse 0.0 >= {d:.1} }}\n", .{ i, x, y, source, limit }, "require mean{d} {{ {d:.1} <= avg {{ v for k, v where (k, v) in q }} orelse 0.0 and exists a {{ a = {d} and (a, {d}) in {s} }} }}\n", .{ i, limit, x, y, source }),
                }
            },
            // A key copied by equality in the selecting part; a copy in the
            // constraint after a decision comparison extends a guarded stream.
            5 => {
                const domain = g.anyUnary();
                const op: []const u8 = if (g.coin()) ">=" else "<=";
                const limit = g.real() + 4;
                switch (g.pick(3)) {
                    0 => try g.split("require copy{d} {{ forall k, j where k in {s} and j = k {{ exists v {{ (k, v) in q and v {s} {d:.1} }} }} }}\n", .{ i, domain, op, limit }, "require copy{d} {{ forall k, j where k = j and k in {s} {{ exists v {{ {d:.1} {s} v and (k, v) in q }} }} }}\n", .{ i, domain, limit, flipped(op) }),
                    1 => {
                        const other = g.anyUnary();
                        try g.split("require copy{d} {{ forall k where k in {s} and exists j {{ j = k and j in {s} }} {{ exists j {{ (exists v {{ (k, v) in q and v {s} {d:.1} }}) and j = k and j in {s} }} }} }}\n", .{ i, domain, other, op, limit, other }, "require copy{d} {{ forall k where (exists j {{ j in {s} and k = j }}) and k in {s} {{ exists j {{ j in {s} and k = j and (exists v {{ {d:.1} {s} v and (k, v) in q }}) }} }} }}\n", .{ i, other, domain, other, limit, flipped(op) });
                    },
                    // The copy's relation is asserted: keys it lacks are
                    // false instances.
                    else => {
                        const other = g.anyUnary();
                        try g.split("require copy{d} {{ forall k where k in {s} {{ exists j {{ (exists v {{ (k, v) in q and v {s} {d:.1} }}) and j = k and j in {s} }} }} }}\n", .{ i, domain, op, limit, other }, "require copy{d} {{ forall k in {s} {{ exists j {{ j in {s} and k = j and (exists v {{ {d:.1} {s} v and (k, v) in q }}) }} }} }}\n", .{ i, domain, other, limit, flipped(op) });
                    },
                }
            },
            // A decision divided by data that may be zero.
            6 => {
                const limit = g.real() + 4;
                if (g.coin()) {
                    try g.split("require ratio{d} {{ forall k where (k, _) in weight {{ exists v, w {{ (k, v) in q and (k, w) in weight and v / w <= {d:.1} }} }} }}\n", .{ i, limit }, "require ratio{d} {{ forall k where (exists w {{ (k, w) in weight }}) {{ exists w, v {{ {d:.1} >= v / w and (k, w) in weight and (k, v) in q }} }} }}\n", .{ i, limit });
                } else {
                    try g.split("require ratio{d} {{ forall k, w where (k, w) in weight {{ exists v {{ (k, v) in q and v / w <= {d:.1} }} }} }}\n", .{ i, limit }, "require ratio{d} {{ forall k, w where (k, w) in weight {{ exists v {{ {d:.1} >= v / w and (k, v) in q }} }} }}\n", .{ i, limit });
                }
            },
            // Selected outside, joined with data inside: empty groups count 0.
            7 => {
                const domain = g.anyUnary();
                const source = g.anyBinary();
                const op: []const u8 = if (g.coin()) ">=" else "<=";
                const limit = g.real();
                try g.split("require anchored{d} {{ forall k where k in {s} {{ sum {{ v for y, v where (k, y) in {s} and (y, v) in q }} {s} {d:.1} }} }}\n", .{ i, domain, source, op, limit }, "require anchored{d} {{ forall k in {s} {{ {d:.1} {s} sum {{ v for v, y where (y, v) in q and (k, y) in {s} }} }} }}\n", .{ i, domain, limit, flipped(op), source });
            },
            // Selecting parts as a rule's body would state them: negation,
            // union, an aggregate, a comparison under `exists`, a join. A
            // selected key `q` lacks is a false instance.
            8 => {
                const domain = g.anyUnary();
                const source = g.anyBinary();
                const op: []const u8 = if (g.coin()) ">=" else "<=";
                const limit = g.real() + 4;
                const cmp = g.comparison();
                const c = g.real();
                switch (g.pick(5)) {
                    0 => try g.split("require sel{d} {{ forall k where k in {s} and not (k, _) in {s} {{ exists v {{ (k, v) in q and v {s} {d:.1} }} }} }}\n", .{ i, domain, source, op, limit }, "require sel{d} {{ forall k where not (exists w {{ (k, w) in {s} }}) and k in {s} {{ exists v {{ {d:.1} {s} v and (k, v) in q }} }} }}\n", .{ i, source, domain, limit, flipped(op) }),
                    1 => try g.split("require sel{d} {{ forall k where ((k, _) in {s} or k in {s}) {{ exists v {{ (k, v) in q and v {s} {d:.1} }} }} }}\n", .{ i, source, domain, op, limit }, "require sel{d} {{ forall k where (k in {s} or exists w {{ (k, w) in {s} }}) {{ exists v {{ {d:.1} {s} v and (k, v) in q }} }} }}\n", .{ i, domain, source, limit, flipped(op) }),
                    2 => {
                        const least = g.int(2);
                        try g.split("require sel{d} {{ forall k where k in {s} and count {{ for y where (k, y) in {s} }} >= {d} {{ exists v {{ (k, v) in q and v {s} {d:.1} }} }} }}\n", .{ i, domain, source, least, op, limit }, "require sel{d} {{ forall k where (exists n {{ n = count {{ for y where (k, y) in {s} }} and {d} <= n }}) and k in {s} {{ exists v {{ {d:.1} {s} v and (k, v) in q }} }} }}\n", .{ i, source, least, domain, limit, flipped(op) });
                    },
                    3 => try g.split("require sel{d} {{ forall k where exists w {{ (k, w) in weight and w {s} {d:.1} }} {{ exists v {{ (k, v) in q and v {s} {d:.1} }} }} }}\n", .{ i, cmp, c, op, limit }, "require sel{d} {{ forall k where (exists w {{ {d:.1} {s} w and (k, w) in weight }}) {{ exists v {{ {d:.1} {s} v and (k, v) in q }} }} }}\n", .{ i, c, flipped(cmp), limit, flipped(op) }),
                    else => try g.split("require sel{d} {{ forall k where exists y, w {{ (k, y) in {s} and (y, w) in weight and w {s} {d:.1} }} {{ exists v {{ (k, v) in q and v {s} {d:.1} }} }} }}\n", .{ i, source, cmp, c, op, limit }, "require sel{d} {{ forall k where (exists w, y {{ {d:.1} {s} w and (y, w) in weight and (k, y) in {s} }}) {{ exists v {{ {d:.1} {s} v and (k, v) in q }} }} }}\n", .{ i, c, flipped(cmp), source, limit, flipped(op) }),
                }
            },
            // The keys of a decision, with data only the constraint reads
            // (asserted), or selected by a nested `forall` (a key).
            9 => {
                const limit = g.real() + 4;
                if (flows) {
                    try g.split("require along{d} {{ forall x, y where (x, y, _) in p {{ exists u, w {{ (x, y, u) in p and (y, w) in weight and u <= w + {d:.1} }} }} }}\n", .{ i, limit }, "require along{d} {{ forall x, y where (x, y, _) in p {{ exists w, u {{ w + {d:.1} >= u and (y, w) in weight and (x, y, u) in p }} }} }}\n", .{ i, limit });
                } else {
                    try g.split("require along{d} {{ forall k where (k, _) in q {{ forall w where (k, w) in weight {{ exists v {{ (k, v) in q and v <= w + {d:.1} }} }} }} }}\n", .{ i, limit }, "require along{d} {{ forall k, w where (k, w) in weight and (k, _) in q {{ exists v {{ w + {d:.1} >= v and (k, v) in q }} }} }}\n", .{ i, limit });
                }
            },
            // Chains of `forall`s: a guard under a `forall`, or two of them.
            else => {
                const domain = g.anyUnary();
                const limit = g.real();
                if (g.coin()) {
                    const source = g.anyBinary();
                    const op: []const u8 = if (g.coin()) ">=" else "<=";
                    try g.split("require each{d} {{ forall k in {s} {{ (k, _) in {s} implies exists v {{ (k, v) in q and v {s} {d:.1} }} }} }}\n", .{ i, domain, source, op, limit + 4 }, "require each{d} {{ forall k where (exists y {{ (k, y) in {s} }}) and k in {s} {{ exists v {{ {d:.1} {s} v and (k, v) in q }} }} }}\n", .{ i, source, domain, limit + 4, flipped(op) });
                } else {
                    const other = g.anyUnary();
                    try g.split("require each{d} {{ forall k in {s} {{ forall j in {s} {{ exists a, b {{ (k, a) in q and (j, b) in q and a + b >= {d:.1} }} }} }} }}\n", .{ i, domain, other, limit }, "require each{d} {{ forall k, j where j in {s} and k in {s} {{ exists b, a {{ {d:.1} <= b + a and (j, b) in q and (k, a) in q }} }} }}\n", .{ i, other, domain, limit });
                }
            },
        }
    }

    fn model(g: *Generator) !void {
        const kind = kinds[g.pick(3)];
        const domain = g.anyUnary();
        if (g.coin()) {
            try g.both("choose q(k in {s}) -> (v: {s}) {{ k in {s}", .{ domain, kind, if (g.coin()) domain else g.anyUnary() });
        } else {
            try g.both("choose q(k: {t}) -> (v: {s}) {{ k in {s}", .{ g.key, kind, domain });
        }
        if (g.coin()) try g.both(" and v >= {d:.1}", .{g.real()});
        if (g.coin()) try g.both(" and v <= {d:.1}", .{g.real() + 6});
        try g.both(" }}\n", .{});
        const flows = g.coin();
        if (flows) try g.both("choose p((x, y) in {s}) -> (u: continuous) {{ u >= 0.0 }}\n", .{g.anyBinary()});
        const count = g.range(1, 3);
        for (0..count) |i| try g.requirement(i, flows);
        switch (g.pick(5)) {
            // Decision contributions over a join: one per distinct edge, with
            // a decimal coefficient summed exactly.
            3 => try g.split("minimize joined {{ sum {{ 0.1 * v for k, v, y where (k, v) in q and (k, y) in edge }} }}\n", .{}, "minimize joined {{ sum {{ v * 0.1 for y, v, k where (k, y) in edge and (k, v) in q }} }}\n", .{}),
            2 => try g.split("minimize spread {{ sum {{ v / w for k, v, w where (k, v) in q and (k, w) in weight }} }}\n", .{}, "minimize spread {{ sum {{ v / w for w, v, k where (k, w) in weight and (k, v) in q }} }}\n", .{}),
            0 => try g.split("minimize cost {{ sum {{ w * v + 1.0 for k, v, w where (k, v) in q and (k, w) in weight }} }}\n", .{}, "minimize cost {{ sum {{ 1.0 + v * w for w, v, k where (k, w) in weight and (k, v) in q }} }}\n", .{}),
            1 => try g.split("maximize total {{ sum {{ v for k, v where (k, v) in q }} }}\n", .{}, "maximize total {{ sum {{ v for v, k where (k, v) in q }} }}\n", .{}),
            else => {},
        }
    }
};

/// `a op b` holds exactly when `b flipped(op) a` does.
/// The comparison that holds exactly where `op` does not (over finite
/// values).
fn complement(op: []const u8) []const u8 {
    const pairs = [_][2][]const u8{ .{ "=", "!=" }, .{ "!=", "=" }, .{ "<", ">=" }, .{ "<=", ">" }, .{ ">", "<=" }, .{ ">=", "<" } };
    for (pairs) |pair| if (std.mem.eql(u8, op, pair[0])) return pair[1];
    unreachable;
}

pub fn flipped(op: []const u8) []const u8 {
    const pairs = [_][2][]const u8{ .{ "<", ">" }, .{ "<=", ">=" }, .{ ">", "<" }, .{ ">=", "<=" } };
    for (pairs) |pair| if (std.mem.eql(u8, op, pair[0])) return pair[1];
    return op;
}

const aggregates_import = "use std::{sum, count, min, max, avg, argmin, argmax, median, quantile, stddev, stringAgg};\n";

/// Writes one program to `out` and an equivalent rewrite of it to `alt`;
/// `a` is scratch for the generator.
pub fn generate(a: std.mem.Allocator, smith: *Smith, out: *std.Io.Writer, alt: *std.Io.Writer) !void {
    var raw: std.Io.Writer.Allocating = .init(a);
    var raw_alt: std.Io.Writer.Allocating = .init(a);
    var g: Generator = .{ .smith = smith, .out = &raw.writer, .alt = &raw_alt.writer, .a = a };
    // Every aggregate the templates use, imported once.
    try raw.writer.writeAll(aggregates_import);
    try raw_alt.writer.writeAll(aggregates_import);
    try g.data();
    const count = g.range(1, 6);
    for (0..count) |_| try g.derived();
    if (g.coin()) try g.statistic();
    if (g.coin()) try g.observe();
    if (g.coin()) try g.dataRequirement();
    if (g.coin()) try g.model();
    // The sparse price table is keyed; node includes unpriced keys. Check
    // projection, guarded reads and distinctness against relational forms.
    switch (g.pick(4)) {
        0 => try g.split(
            "define quote(k: {t}) -> (v: f64) {{ let p = price[k]; k in node and v = if k in price {{ p }} else {{ 0.0 }} }}\n",
            .{g.key},
            "define quote(k: {t}) -> (v: f64) {{ k in node and v = price[k] orelse 0.0 }}\n",
            .{g.key},
        ),
        1 => try g.split(
            "define distinctQuotes -> u64 {{ let prices = {{ price[k] for k in node }}; count {{ for p in prices }} }}\n",
            .{},
            "define distinctQuotes -> u64 {{ count {{ for p where exists k {{ k in node and (k, p) in price }} }} }}\n",
            .{},
        ),
        2 => try g.split(
            "define positivePrice(k: {t}) {{ let ok = price[k] > 0.0; k in node and ok }}\n",
            .{g.key},
            "define positivePrice(k: {t}) {{ exists p {{ (k, p) in price and p > 0.0 }} and k in node }}\n",
            .{g.key},
        ),
        else => {},
    }
    try out.writeAll(try typed(a, raw.written()));
    try alt.writeAll(try typed(a, raw_alt.written()));
}

/// Templates leave most head types to inference: a relation's column types
/// depend on which relations a template drew. Fill in the types before
/// sending the generated source through normal analysis and the oracle.
fn typed(a: std.mem.Allocator, text: []const u8) ![]const u8 {
    const source = try a.dupeSentinel(u8, text, 0);
    var tree = try mica.Ast.parse(a, source);
    defer tree.deinit(a);
    if (tree.errors.items.len != 0) return text;
    var air = try mica.Air.analyzeWithOptions(a, &tree, .{ .require_types = false });
    defer air.deinit();
    if (air.diagnostics.len != 0) return text;

    // Only bare parameters of ordinary definitions need annotations.
    var params: std.AutoHashMapUnmanaged(usize, usize) = .empty;
    defer params.deinit(a);
    for (tree.nodes.items(.tag), 0..) |tag, i| {
        if (tag != .definition) continue;
        const def = tree.fullDefinition(@intCast(i)).?;
        for (def.parameters) |param| {
            if (tree.nodeTag(param) != .identifier or tree.nodeData(param) == .binding) continue;
            const loc = tree.tokens.items[tree.nodeMainToken(param)].loc;
            try params.put(a, loc.start, loc.end);
        }
    }
    var types: std.AutoHashMapUnmanaged(usize, []const u8) = .empty;
    defer types.deinit(a);
    for (air.definitions) |def| {
        const columns = air.relations[def.relation].columns;
        for (def.parameters, columns[0..def.parameters.len]) |ref, ty| {
            const inst = air.instructions[ref];
            if (inst.data != .arg) continue;
            if (params.get(inst.location.start)) |end| try types.put(a, end, @tagName(ty));
        }
    }
    var out: std.Io.Writer.Allocating = .init(a);
    var start: usize = 0;
    for (tree.tokens.items) |token| {
        const end = token.loc.end;
        const ty = types.get(end) orelse continue;
        try out.writer.print("{s}: {s}", .{ text[start..end], ty });
        start = end;
    }
    try out.writer.writeAll(text[start..]);
    return out.written();
}

const Counts = struct { matched: usize = 0, unsupported: usize = 0, rejected: usize = 0, skipped: usize = 0 };

/// Generated relations `r<n>` are renamed `renamedR<n>`.
const rename_prefix = "renamedR";

/// The same program, rewritten so that it must mean the same: declarations
/// reversed, rows of literal tables reversed with the first row repeated, and
/// generated relations `r<n>` renamed. Generated programs have one
/// declaration per line.
pub fn variant(a: std.mem.Allocator, source: []const u8) ![:0]const u8 {
    var lines: std.ArrayList([]const u8) = .empty;
    var it = std.mem.splitScalar(u8, source, '\n');
    while (it.next()) |line| if (line.len != 0) try lines.append(a, line);
    std.mem.reverse([]const u8, lines.items);
    var out: std.Io.Writer.Allocating = .init(a);
    for (lines.items) |line| {
        try renamed(&out.writer, try reorderRows(a, line));
        try out.writer.writeByte('\n');
    }
    return out.toOwnedSliceSentinel(0);
}

/// `define t { r1; r2; r3 }` becomes `define t { r3; r2; r1; r3 }`; other lines are
/// unchanged. Ranges (`0..6`) are a single row.
fn reorderRows(a: std.mem.Allocator, line: []const u8) ![]const u8 {
    const open = std.mem.indexOf(u8, line, " { ") orelse return line;
    if (std.mem.indexOfScalar(u8, line[0..open], '(') != null or std.mem.indexOf(u8, line[0..open], "->") != null or !std.mem.startsWith(u8, line, "define ")) return line;
    const body = std.mem.trimEnd(u8, line[open + 3 ..], " }");
    var rows: std.ArrayList([]const u8) = .empty;
    var parts = std.mem.splitSequence(u8, body, "; ");
    while (parts.next()) |row| try rows.append(a, std.mem.trim(u8, row, " "));
    std.mem.reverse([]const u8, rows.items);
    try rows.append(a, rows.items[0]);
    return std.fmt.allocPrint(a, "{s} {{ {s} }}", .{ line[0..open], try std.mem.join(a, "; ", rows.items) });
}

/// Rename standalone `r<digits>` names to `renamedR<digits>`.
fn renamed(out: *std.Io.Writer, line: []const u8) !void {
    var i: usize = 0;
    while (i < line.len) : (i += 1) {
        const starts = line[i] == 'r' and i + 1 < line.len and std.ascii.isDigit(line[i + 1]) and (i == 0 or !(std.ascii.isAlphanumeric(line[i - 1]) or line[i - 1] == '_'));
        if (starts) {
            try out.writeAll(rename_prefix);
        } else {
            try out.writeByte(line[i]);
        }
    }
}

/// Rendered results as an order-independent text: sections sorted, renamed
/// relations mapped back to their original names, and tables without their
/// headings (a variant may name a relation's columns differently) or padding.
pub fn normalized(a: std.mem.Allocator, text: []const u8) ![]const u8 {
    const restored = try std.mem.replaceOwned(u8, a, text, rename_prefix, "r");
    var sections: std.ArrayList([]const u8) = .empty;
    var it = std.mem.splitSequence(u8, restored, "\n\n");
    while (it.next()) |section| {
        const trimmed = std.mem.trim(u8, section, "\n");
        if (trimmed.len == 0 or isChange(trimmed)) continue;
        try sections.append(a, try withoutHeadings(a, trimmed));
    }
    std.mem.sort([]const u8, sections.items, {}, struct {
        fn lessThan(_: void, x: []const u8, y: []const u8) bool {
            return std.mem.order(u8, x, y) == .lt;
        }
    }.lessThan);
    return std.mem.join(a, "\n\n", sections.items);
}

/// A section the programs need not share: a hidden relation (a change's
/// rows `insert$<n>:`, numbered in declaration order, which a variant
/// reverses; an expectation's or requirement's instances `c$domain:`, which depend on
/// how its chain is stated), or the violations relation only a variant declares. The
/// changed relation and the expectation's failures show their effect.
fn isChange(section: []const u8) bool {
    const title = section[0 .. std.mem.indexOfScalar(u8, section, '\n') orelse section.len];
    return std.mem.indexOfScalar(u8, title, '$') != null or std.mem.endsWith(u8, title, "Violation:");
}

/// A `text_table` section as its title, unpadded cells, and row count;
/// other sections unchanged.
fn withoutHeadings(a: std.mem.Allocator, section: []const u8) ![]const u8 {
    var lines = std.mem.splitScalar(u8, section, '\n');
    const title = lines.first();
    if (!std.mem.endsWith(u8, title, ":")) return section;
    var out: std.Io.Writer.Allocating = .init(a);
    try out.writer.print("{s}\n", .{title});
    const header = lines.next() orelse return section;
    // A table without columns has no heading: its row count follows the title.
    if (std.mem.startsWith(u8, header, "(")) {
        try out.writer.writeAll(header);
        return out.written();
    }
    _ = lines.next(); // the rule under the heading
    while (lines.next()) |line| {
        var cells = std.mem.splitSequence(u8, line, " | ");
        var first = true;
        while (cells.next()) |cell| {
            if (!first) try out.writer.writeByte(',');
            first = false;
            try out.writer.writeAll(std.mem.trimEnd(u8, cell, " "));
        }
        try out.writer.writeByte('\n');
    }
    return out.written();
}

fn one(counts: *Counts, smith: *Smith) !void {
    const gpa = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var out: std.Io.Writer.Allocating = .init(a);
    var alt: std.Io.Writer.Allocating = .init(a);
    try generate(a, smith, &out.writer, &alt.writer);
    const source = try a.dupeSentinel(u8, out.written(), 0);
    if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_SHOW")) std.debug.print("--- program\n{s}\n", .{source});
    const options: differential.Options = .{ .render_alternatives = true };
    const original = try differential.compare(gpa, source, options);
    defer if (original == .matched) gpa.free(original.matched);
    switch (original) {
        .matched => counts.matched += 1,
        .unsupported => counts.unsupported += 1,
        .rejected => counts.rejected += 1,
        .skipped => |reason| {
            counts.skipped += 1;
            if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_VERBOSE")) std.debug.print("skipped ({s}):\n{s}\n", .{ reason, source });
            return;
        },
    }
    // The variant applies the syntactic rewrites on top of the semantic ones.
    const rewritten = try variant(a, alt.written());
    const other = try differential.compare(gpa, rewritten, options);
    defer if (other == .matched) gpa.free(other.matched);
    const same = std.meta.activeTag(original) == std.meta.activeTag(other) and
        (original != .matched or std.mem.eql(u8, try normalized(a, original.matched), try normalized(a, other.matched)));
    if (!same) {
        std.debug.print("metamorphic variant disagrees ({t} vs {t})\noriginal:\n{s}\nvariant:\n{s}\n", .{ original, other, source, rewritten });
        if (other == .skipped) std.debug.print("variant skipped: {s}\n", .{other.skipped});
        if (original == .matched and other == .matched) try std.testing.expectEqualStrings(try normalized(a, original.matched), try normalized(a, other.matched));
        return error.MetamorphicMismatch;
    }
}

fn target(_: void, smith: *Smith) !void {
    var counts: Counts = .{};
    try one(&counts, smith);
}

test "fuzz native differential" {
    try std.testing.fuzz({}, target, .{});
}

// Triage: `NATIVE_REPLAY=<file>` reruns the program of a saved fuzz input
// (such as `.zig-cache/f/crash`); add `FUZZ_SHOW=1` to print it.
test "fuzz native replays a saved input" {
    const path = std.process.Environ.getAlloc(std.testing.environ, std.testing.allocator, "NATIVE_REPLAY") catch return;
    defer std.testing.allocator.free(path);
    const bytes = try std.Io.Dir.cwd().readFileAlloc(std.testing.io, path, std.testing.allocator, .unlimited);
    defer std.testing.allocator.free(bytes);
    var smith: Smith = .{ .in = bytes };
    var counts: Counts = .{};
    try one(&counts, &smith);
}

test "fuzz native deterministic programs" {
    var random = std.Random.DefaultPrng.init(0x6e6174697665);
    var bytes: [4096]u8 = undefined;
    var counts: Counts = .{};
    const programs: usize = 50;
    for (0..programs) |_| {
        random.random().bytes(&bytes);
        var smith: Smith = .{ .in = &bytes };
        try one(&counts, &smith);
    }
    if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_VERBOSE")) std.debug.print("native fuzz: {d} matched, {d} unsupported, {d} rejected, {d} skipped of {d}\n", .{ counts.matched, counts.unsupported, counts.rejected, counts.skipped, programs });
    // Fixed seeds should always produce well-formed inputs. A grounding
    // rejection is a tested outcome, a syntax or analysis skip is not.
    try std.testing.expectEqual(0, counts.skipped);
    try std.testing.expect(counts.matched * 2 >= programs);
}

test "metamorphic variants reorder, duplicate rows, and rename" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const source =
        \\define edge { (1, 2); (2, 3) }
        \\define r0(x: i64, y: i64) { (x, y) in edge and x != 2 }
        \\define r1(x: i64) { (x, _) in r0 or x in node }
        \\
    ;
    try snaptest.snap(@src(),
        \\define renamedR1(x: i64) { (x, _) in renamedR0 or x in node }
        \\define renamedR0(x: i64, y: i64) { (x, y) in edge and x != 2 }
        \\define edge { (2, 3); (1, 2); (2, 3) }
        \\
    ).diff(try variant(arena.allocator(), source));
    try std.testing.expectEqualStrings("a\n1,2\n\nr0\n1,2", try normalized(arena.allocator(), "renamedR0\n1,2\n\na\n1,2\n"));
}
