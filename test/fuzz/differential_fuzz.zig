//! Differential fuzzing of the evaluator against the Lean oracle. A
//! grammar-directed generator writes valid Mica programs over small literal
//! tables: joins, filters, negation, unions, arithmetic, conversions, math
//! functions, string tests and ordering, equalities to propagate, constant
//! comparisons and contradictions, grouped/anchored/global aggregates,
//! recursion, partial operations on data and decisions, decisions, data and
//! decision requirements (each stating its instances with a chain: a head
//! and `implies`, `forall ... where`, `forall ... in`, nested chains, or none;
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
const format = mica.format;
const Smith = std.testing.Smith;

const strings = [_][]const u8{ "a", "b", "ab", "ba", "c a", "" };
const grouped = [_][]const u8{ "sum", "count", "min", "max", "avg" };
const global = [_][]const u8{ "sum", "min", "max", "avg" };
/// The `else` an aggregate needs for a group without contributions:
/// none for `sum` and `count` (0), else `default` (`avg`'s is a float).
fn emptyGroup(aggregate: []const u8, default: []const u8) []const u8 {
    if (std.mem.eql(u8, aggregate, "sum") or std.mem.eql(u8, aggregate, "count")) return "";
    if (std.mem.eql(u8, aggregate, "avg")) return " else -1.0";
    return default;
}
const kinds = [_][]const u8{ "real", "integer", "binary" };
/// `std::numeric::to<Type>` for `ty`, e.g. `toF64`, written into `buffer`.
fn conversionName(buffer: *[8]u8, ty: Scalar) []const u8 {
    const name = @tagName(ty);
    buffer[0..2].* = "to".*;
    buffer[2] = std.ascii.toUpper(name[0]);
    @memcpy(buffer[3..][0 .. name.len - 1], name[1..]);
    return buffer[0 .. name.len + 2];
}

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
        try g.out.writeAll(try unhead(g.a, try std.fmt.allocPrint(g.a, original, args)));
        try g.alt.writeAll(try unhead(g.a, try std.fmt.allocPrint(g.a, rewritten, alt_args)));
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
        try g.both("def node {{ 0..6 }}\n", .{});
        if (g.key != .i64) try g.both("def keyType(x: {t}) {{ node(x) }}\n", .{g.key});
        try g.both("def edge {{", .{});
        const edges = g.range(1, 10);
        for (0..edges) |i| try g.both("{s} ({d}, {d})", .{ if (i == 0) "" else ";", g.int(5), g.int(5) });
        try g.both(" }}\ndef weight {{", .{});
        const weights = g.range(1, 8);
        for (0..weights) |i| try g.both("{s} ({d}, {d:.1})", .{ if (i == 0) "" else ";", g.int(6), g.real() });
        try g.both(" }}\ndef label {{", .{});
        const labels = g.range(1, 6);
        for (0..labels) |i| try g.both("{s} ({d}, \"{s}\")", .{ if (i == 0) "" else ";", g.int(5), strings[g.pick(strings.len)] });
        // Keyed by item: one price per item (`update` changes it).
        try g.both(" }}\ndef price(key item, amount) {{", .{});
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
                try g.split("def r{d}(x, y) {{ {s}(x, y) and x {s} {s} }}\n", .{ id, source, op, rhs }, "def r{d}(x, y) {{ {s} {s} x and {s}(x, y) }}\n", .{ id, rhs, flipped(op), source });
                try g.binary.append(g.a, id);
            },
            1 => {
                const first = g.anyBinary();
                const second = g.anyBinary();
                try g.split("def r{d}(x, z) {{ exists y {{ {s}(x, y) and {s}(y, z) }} }}\n", .{ id, first, second }, "def r{d}(x, z) {{ exists y {{ {s}(y, z) and {s}(x, y) }} }}\n", .{ id, second, first });
                try g.binary.append(g.a, id);
            },
            2 => {
                const domain = g.anyUnary();
                const source = g.anyBinary();
                try g.split("def r{d}(x) {{ {s}(x) and not {s}(x, _) }}\n", .{ id, domain, source }, "def r{d}(x) {{ not (exists w {{ {s}(x, w) }}) and {s}(x) }}\n", .{ id, source, domain });
                try g.unary.append(g.a, id);
            },
            3 => {
                const source = g.anyBinary();
                const expr = try g.intExpr(3);
                try g.split("def r{d}(x, v) {{ exists y {{ {s}(x, y) and v = {s} }} }}\n", .{ id, source, expr }, "def r{d}(x, v) {{ exists y {{ {s} = v and {s}(x, y) }} }}\n", .{ id, expr, source });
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
                try g.split("def r{d}(k, v) {{ exists w {{ weight(k, w) and v = w {s} {d:.1} }} }}\n", .{ id, op, constant }, "def r{d}(k, v) {{ exists w {{ w {s} {d:.1} = v and weight(k, w) }} }}\n", .{ id, op, constant });
            },
            5 => {
                const aggregate = grouped[g.pick(5)];
                const source = g.anyBinary();
                // The groups are the keys of `node`; empty ones count 0 or
                // take the default.
                if (std.mem.eql(u8, aggregate, "count")) {
                    try g.split("def r{d}(k, t) {{ node(k) and t = count {{ for y where {s}(k, y) }} }}\n", .{ id, source }, "def r{d}(k, t) {{ count {{ for y where {s}(k, y) }} = t and node(k) }}\n", .{ id, source });
                } else {
                    const default = emptyGroup(aggregate, " else -1.0");
                    try g.split("def r{d}(k, t) {{ node(k) and t = {s} {{ w for y, w where {s}(k, y) and weight(y, w) }}{s} }}\n", .{ id, aggregate, source, default }, "def r{d}(k, t) {{ {s} {{ w for w, y where weight(y, w) and {s}(k, y) }}{s} = t and node(k) }}\n", .{ id, aggregate, source, default });
                }
            },
            6 => {
                const op = g.comparison();
                const constant = g.real();
                const aggregate = global[g.pick(4)];
                try g.split("def r{d}(t) {{ t = {s} {{ w for k, w where weight(k, w) and w {s} {d:.1} }} }}\n", .{ id, aggregate, op, constant }, "def r{d}(t) {{ {s} {{ w for w, k where {d:.1} {s} w and weight(k, w) }} = t }}\n", .{ id, aggregate, constant, flipped(op) });
            },
            7 => {
                const base = g.anyBinary();
                const step = g.anyBinary();
                try g.split("def r{d}(x, y) {{ {s}(x, y) }}\ndef r{d}(x, z) {{ exists y {{ r{d}(x, y) and {s}(y, z) }} }}\n", .{ id, base, id, id, step }, "def r{d}(x, z) {{ exists y {{ {s}(y, z) and r{d}(x, y) }} }}\ndef r{d}(x, y) {{ {s}(x, y) }}\n", .{ id, step, id, id, base });
                try g.binary.append(g.a, id);
            },
            8 => {
                const functions = [_][]const u8{ "contains", "startsWith", "endsWith" };
                const function = functions[g.pick(functions.len)];
                const pattern = strings[g.pick(strings.len)];
                try g.split("def r{d}(k, s) {{ label(k, s) and std::string::{s}(s, \"{s}\") }}\n", .{ id, function, pattern }, "def r{d}(k, s) {{ std::string::{s}(s, \"{s}\") and label(k, s) }}\n", .{ id, function, pattern });
            },
            9 => {
                const source = g.anyBinary();
                const domain = g.anyUnary();
                try g.split("def r{d}(x) {{ {s}(x, _) or {s}(x) }}\n", .{ id, source, domain }, "def r{d}(x) {{ {s}(x) or exists w {{ {s}(x, w) }} }}\n", .{ id, domain, source });
                try g.unary.append(g.a, id);
            },
            10 => {
                const domain = g.anyUnary();
                try g.split("def r{d}(x, f, i) {{ {s}(x) and std::numeric::toF64(x, f) and std::numeric::toI64(f, i) }}\n", .{ id, domain }, "def r{d}(x, f, i) {{ std::numeric::toI64(f, i) and std::numeric::toF64(x, f) and {s}(x) }}\n", .{ id, domain });
            },
            // Partial operations: divisors may be zero, guarded in either
            // order, by a disjunct, or under negation.
            12 => {
                const source = g.anyBinary();
                switch (g.pick(4)) {
                    0 => {
                        try g.split("def r{d}(x, v) {{ exists y {{ {s}(x, y) and v = x / y }} }}\n", .{ id, source }, "def r{d}(x, v) {{ exists y {{ v = x / y and {s}(x, y) }} }}\n", .{ id, source });
                        try g.binary.append(g.a, id);
                    },
                    1 => {
                        try g.split("def r{d}(x, v) {{ exists y {{ {s}(x, y) and y != 0 and v = x / y }} }}\n", .{ id, source }, "def r{d}(x, v) {{ exists y {{ v = x / y and {s}(x, y) and 0 != y }} }}\n", .{ id, source });
                        try g.binary.append(g.a, id);
                    },
                    2 => {
                        try g.split("def r{d}(x) {{ exists y {{ {s}(x, y) and (y = 0 or x / y > 1) }} }}\n", .{ id, source }, "def r{d}(x) {{ exists y {{ (1 < x / y or 0 = y) and {s}(x, y) }} }}\n", .{ id, source });
                        try g.unary.append(g.a, id);
                    },
                    else => {
                        try g.split("def r{d}(x) {{ exists y {{ {s}(x, y) and not (x / y > 1) }} }}\n", .{ id, source }, "def r{d}(x) {{ exists y {{ not (1 < x / y) and {s}(x, y) }} }}\n", .{ id, source });
                        try g.unary.append(g.a, id);
                    },
                }
            },
            // Overflow and inexact conversions.
            13 => if (g.coin()) {
                const domain = g.anyUnary();
                const half = g.key.half();
                try g.split("def r{d}(x, v) {{ {s}(x) and v = x * {d} }}\n", .{ id, domain, half }, "def r{d}(x, v) {{ v = x * {d} and {s}(x) }}\n", .{ id, half, domain });
            } else {
                try g.split("def r{d}(k, i) {{ exists w {{ weight(k, w) and std::numeric::toI64(w, i) }} }}\n", .{id}, "def r{d}(k, i) {{ exists w {{ std::numeric::toI64(w, i) and weight(k, w) }} }}\n", .{id});
            },
            // Recursion: arithmetic counting within a range, non-linear
            // closure through `or`, and reachability avoiding a lower stratum.
            14 => {
                const k = g.range(1, 3);
                try g.split("def r{d}(x: {t}) {{ x = 0 }}\ndef r{d}(y: {t}) {{ exists x {{ r{d}(x) and y = x + {d} and node(y) }} }}\n", .{ id, g.key, id, g.key, id, k }, "def r{d}(y: {t}) {{ exists x {{ node(y) and y = x + {d} and r{d}(x) }} }}\ndef r{d}(x: {t}) {{ x = 0 }}\n", .{ id, g.key, k, id, id, g.key });
                try g.unary.append(g.a, id);
            },
            15 => if (g.coin()) {
                const source = g.anyBinary();
                try g.split("def r{d}(x, y) {{ {s}(x, y) or exists z {{ r{d}(x, z) and r{d}(z, y) }} }}\n", .{ id, source, id, id }, "def r{d}(x, y) {{ (exists z {{ r{d}(z, y) and r{d}(x, z) }}) or {s}(x, y) }}\n", .{ id, id, id, source });
                try g.binary.append(g.a, id);
            } else {
                const start = g.anyUnary();
                const avoid = g.anyUnary();
                const step = g.anyBinary();
                try g.split("def r{d}(x) {{ {s}(x) }}\ndef r{d}(y) {{ exists x {{ r{d}(x) and {s}(x, y) and not {s}(y) }} }}\n", .{ id, start, id, id, step, avoid }, "def r{d}(y) {{ exists x {{ not {s}(y) and {s}(x, y) and r{d}(x) }} }}\ndef r{d}(x) {{ {s}(x) }}\n", .{ id, avoid, step, id, id, start });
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
                const default = emptyGroup(aggregate, " else 0");
                if (g.coin()) {
                    try g.split("def r{d}(k, t) {{ {s}(k) and t = {s} {{ {s} for y where {s}(k, y) }}{s} }}\n", .{ id, domain, aggregate, value, source, default }, "def r{d}(k, t) {{ {s} {{ {s} for y where {s}(k, y) }}{s} = t and {s}(k) }}\n", .{ id, aggregate, value, source, default, domain });
                } else {
                    try g.split("def r{d}(k, t) {{ {s}(k) and t = {s} {{ z for z where exists y {{ {s}(k, y) and z = {s} }} }}{s} }}\n", .{ id, domain, aggregate, source, value, default }, "def r{d}(k, t) {{ {s} {{ z for z where exists y {{ {s} = z and {s}(k, y) }} }}{s} = t and {s}(k) }}\n", .{ id, aggregate, value, source, default, domain });
                }
            },
            // Overflowing contributions and totals; global counts.
            17 => {
                const source = g.anyBinary();
                if (g.coin()) {
                    const half = g.key.half();
                    try g.split("def r{d}(t) {{ t = sum {{ x * {d} for x, y where {s}(x, y) }} }}\n", .{ id, half, source }, "def r{d}(t) {{ sum {{ x * {d} for y, x where {s}(x, y) }} = t }}\n", .{ id, half, source });
                } else {
                    try g.split("def r{d}(t) {{ t = count {{ for x, y where {s}(x, y) }} }}\n", .{ id, source }, "def r{d}(t) {{ count {{ for y, x where {s}(x, y) }} = t }}\n", .{ id, source });
                }
            },
            // Strings: LIKE, ordering, negated tests, and constant keys.
            18 => switch (g.pick(4)) {
                0 => {
                    const patterns = [_][]const u8{ "%a", "a%", "_", "%", "_a%", "" };
                    const pattern = patterns[g.pick(patterns.len)];
                    try g.split("def r{d}(k, s) {{ label(k, s) and std::string::like(s, \"{s}\") }}\n", .{ id, pattern }, "def r{d}(k, s) {{ std::string::like(s, \"{s}\") and label(k, s) }}\n", .{ id, pattern });
                },
                1 => {
                    const op = g.comparison();
                    try g.split("def r{d}(k, j) {{ exists s, t {{ label(k, s) and label(j, t) and s {s} t }} }}\n", .{ id, op }, "def r{d}(k, j) {{ exists t, s {{ t {s} s and label(j, t) and label(k, s) }} }}\n", .{ id, flipped(op) });
                    try g.binary.append(g.a, id);
                },
                2 => {
                    const pattern = strings[g.pick(strings.len)];
                    try g.split("def r{d}(k) {{ exists s {{ label(k, s) and not std::string::contains(s, \"{s}\") }} }}\n", .{ id, pattern }, "def r{d}(k) {{ exists s {{ not std::string::contains(s, \"{s}\") and label(k, s) }} }}\n", .{ id, pattern });
                    try g.unary.append(g.a, id);
                },
                else => {
                    const domain = g.anyUnary();
                    const pattern = strings[g.pick(strings.len)];
                    try g.split("def r{d}(k) {{ {s}(k) and not label(k, \"{s}\") }}\n", .{ id, domain, pattern }, "def r{d}(k) {{ not label(k, \"{s}\") and {s}(k) }}\n", .{ id, pattern, domain });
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
                    try g.split("def r{d}(k, r) {{ exists w {{ weight(k, w) and {s}std::math::{s}(w, r) }} }}\n", .{ id, guard, function }, "def r{d}(k, r) {{ exists w {{ std::math::{s}(w, r) and {s}weight(k, w) }} }}\n", .{ id, function, guard });
                } else {
                    const domain = g.anyUnary();
                    try g.split("def r{d}(x, r) {{ {s}(x) and std::math::{s}(x - 2, r) }}\n", .{ id, domain, function }, "def r{d}(x, r) {{ std::math::{s}(x - 2, r) and {s}(x) }}\n", .{ id, function, domain });
                }
            },
            // Conversions that fail for negative or unrepresentable values.
            20 => if (g.coin()) {
                const source = g.anyBinary();
                try g.split("def r{d}(x, u) {{ exists y {{ {s}(x, y) and std::numeric::toU64(x - y, u) }} }}\n", .{ id, source }, "def r{d}(x, u) {{ exists y {{ std::numeric::toU64(x - y, u) and {s}(x, y) }} }}\n", .{ id, source });
            } else {
                const domain = g.anyUnary();
                const quarter = g.key.quarter();
                try g.split("def r{d}(x, f) {{ {s}(x) and std::numeric::toF64(x * {d}, f) }}\n", .{ id, domain, quarter }, "def r{d}(x, f) {{ std::numeric::toF64(x * {d}, f) and {s}(x) }}\n", .{ id, quarter, domain });
            },
            // Equalities that propagate: join keys, constants, copies, and
            // a constant defining an arithmetic operand.
            21 => switch (g.pick(4)) {
                0 => {
                    const first = g.anyBinary();
                    const second = g.anyBinary();
                    try g.split("def r{d}(x, y) {{ exists a, b {{ {s}(x, a) and {s}(y, b) and a = b }} }}\n", .{ id, first, second }, "def r{d}(x, y) {{ exists b, a {{ b = a and {s}(y, b) and {s}(x, a) }} }}\n", .{ id, second, first });
                    try g.binary.append(g.a, id);
                },
                1 => {
                    const source = g.anyBinary();
                    const value = g.int(5);
                    try g.split("def r{d}(x) {{ exists y {{ {s}(x, y) and y = {d} }} }}\n", .{ id, source, value }, "def r{d}(x) {{ exists y {{ {d} = y and {s}(x, y) }} }}\n", .{ id, value, source });
                    try g.unary.append(g.a, id);
                },
                2 => {
                    const source = g.anyBinary();
                    const op = g.comparison();
                    const value = g.int(5);
                    try g.split("def r{d}(x, z) {{ exists y {{ {s}(x, y) and z = y and z {s} {d} }} }}\n", .{ id, source, op, value }, "def r{d}(x, z) {{ exists y {{ {d} {s} z and y = z and {s}(x, y) }} }}\n", .{ id, value, flipped(op), source });
                    try g.binary.append(g.a, id);
                },
                else => {
                    const domain = g.anyUnary();
                    const value = g.int(5);
                    try g.split("def r{d}(x, v) {{ exists c {{ {s}(x) and c = {d} and v = x - c }} }}\n", .{ id, domain, value }, "def r{d}(x, v) {{ exists c {{ v = x - c and {d} = c and {s}(x) }} }}\n", .{ id, value, domain });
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
                    try g.split("def r{d}(x, y) {{ {s}(x, y) and ({d} {s} {d} or x {s} y) }}\n", .{ id, source, lhs, op, rhs, other }, "def r{d}(x, y) {{ (y {s} x or {d} {s} {d}) and {s}(x, y) }}\n", .{ id, flipped(other), rhs, flipped(op), lhs, source });
                    try g.binary.append(g.a, id);
                },
                1 => {
                    const domain = g.anyUnary();
                    const first = g.int(5);
                    const second = g.int(5);
                    try g.split("def r{d}(x) {{ {s}(x) and x = {d} and x = {d} }}\n", .{ id, domain, first, second }, "def r{d}(x) {{ {d} = x and {s}(x) and {d} = x }}\n", .{ id, second, domain, first });
                    try g.unary.append(g.a, id);
                },
                2 => {
                    const source = g.anyBinary();
                    try g.split("def r{d}(x, y) {{ {s}(x, y) and x <= x and {s}(x, y) and y = y }}\n", .{ id, source, source }, "def r{d}(x, y) {{ y = y and {s}(x, y) and x >= x }}\n", .{ id, source });
                    try g.binary.append(g.a, id);
                },
                3 => {
                    const domain = g.anyUnary();
                    const value = g.int(5);
                    const op = g.comparison();
                    const limit = g.real();
                    try g.split("def r{d}(k, f) {{ {s}(k) and std::numeric::toF64({d}, f) and f {s} {d:.1} }}\n", .{ id, domain, value, op, limit }, "def r{d}(k, f) {{ {d:.1} {s} f and std::numeric::toF64({d}, f) and {s}(k) }}\n", .{ id, limit, flipped(op), value, domain });
                },
                else => {
                    const source = g.anyBinary();
                    const op = g.comparison();
                    try g.split("def r{d}(x) {{ exists y {{ {s}(x, y) and (0 {s} 1 or x / y > 1) }} }}\n", .{ id, source, op }, "def r{d}(x) {{ exists y {{ (1 < x / y or 1 {s} 0) and {s}(x, y) }} }}\n", .{ id, flipped(op), source });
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
                    try g.split("def r{d}(x, y) {{ exists z {{ {s}(x, z) and {s}(z, y) }} }}\n", .{ helper, first, second }, "def r{d}(x, y) {{ exists z {{ {s}(z, y) and {s}(x, z) }} }}\n", .{ helper, second, first });
                } else {
                    try g.split("def r{d}(x, y) {{ exists z {{ {s}(x, z) and y = x / z }} }}\n", .{ helper, first }, "def r{d}(x, y) {{ exists z {{ y = x / z and {s}(x, z) }} }}\n", .{ helper, first });
                }
                try g.split("def r{d}(x, y) {{ r{d}(x, y) and x {s} {d} }}\n", .{ id, helper, op, value }, "def r{d}(x, y) {{ {d} {s} x and r{d}(x, y) }}\n", .{ id, value, flipped(op), helper });
                try g.binary.append(g.a, id);
            },
            // Two head variables equated: a join key only for planning.
            24 => {
                const first = g.anyBinary();
                const second = g.anyBinary();
                if (g.coin()) {
                    try g.split("def r{d}(x, y) {{ {s}(x, _) and {s}(_, y) and x = y }}\n", .{ id, first, second }, "def r{d}(x, y) {{ y = x and (exists b {{ {s}(b, y) }}) and exists a {{ {s}(x, a) }} }}\n", .{ id, second, first });
                } else {
                    try g.split("def r{d}(x, y) {{ (exists z {{ {s}(x, z) and {s}(y, z) }}) and x = y }}\n", .{ id, first, second }, "def r{d}(x, y) {{ y = x and exists z {{ {s}(y, z) and {s}(x, z) }} }}\n", .{ id, second, first });
                }
                try g.binary.append(g.a, id);
            },
            // A multi-way join with a filter across its ends.
            25 => {
                const first = g.anyBinary();
                const second = g.anyBinary();
                const third = g.anyBinary();
                const op = g.comparison();
                try g.split("def r{d}(x, w) {{ exists y, z {{ {s}(x, y) and {s}(y, z) and {s}(z, w) and x {s} w }} }}\n", .{ id, first, second, third, op }, "def r{d}(x, w) {{ exists z, y {{ w {s} x and {s}(z, w) and {s}(y, z) and {s}(x, y) }} }}\n", .{ id, flipped(op), third, second, first });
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
                        try g.split("update price(i, a) {{ exists old {{ price(i, old) and a = old * {d:.1} }} }}\n", .{factor}, "update price(i, a) {{ exists old {{ a = old * {d:.1} and price(i, old) }} }}\n", .{factor});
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
                    0 => try g.split("def r{d}(x) {{ exists z {{ (({s}(x) and z {s} {d}) or {s}(x)) and z = {s} }} }}\n", .{ id, first, op, c, second, value }, "def r{d}(x) {{ exists z {{ {s} = z and ({s}(x) or ({d} {s} z and {s}(x))) }} }}\n", .{ id, value, second, c, flipped(op), first }),
                    1 => {
                        const third = g.anyUnary();
                        const fourth = g.anyUnary();
                        try g.split("def r{d}(x) {{ exists z {{ (({s}(x) and z {s} {d}) or {s}(x)) and z = {s} and (({s}(x) and z != {d}) or {s}(x)) }} }}\n", .{ id, first, op, c, second, value, third, c, fourth }, "def r{d}(x) {{ exists z {{ (({s}(x) and z != {d}) or {s}(x)) and (({s}(x) and z {s} {d}) or {s}(x)) and z = {s} }} }}\n", .{ id, third, c, fourth, first, op, c, second, value });
                    },
                    2 => {
                        const source = g.anyBinary();
                        try g.split("def r{d}(x) {{ exists y, t {{ t = sum {{ v for v where {s}(y, v) }} and (({s}(x) and t {s} {d}) or {s}(x)) and y = {s} }} }}\n", .{ id, source, first, op, c, second, value }, "def r{d}(x) {{ exists y, t {{ y = {s} and ({s}(x) or ({s}(x) and {d} {s} t)) and t = sum {{ v for v where {s}(y, v) }} }} }}\n", .{ id, value, second, first, c, flipped(op), source });
                    },
                    else => try g.split("def r{d}(x) {{ exists z {{ (({s}(x) and exists w {{ w = {s} and z {s} w }}) or {s}(x)) and z = x + {d} }} }}\n", .{ id, first, value, op, second, c }, "def r{d}(x) {{ exists z {{ z = x + {d} and ({s}(x) or (exists w {{ z {s} w and {s} = w }} and {s}(x))) }} }}\n", .{ id, c, second, op, value, first }),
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
                    0 => try g.split("def r{d}(x) {{ {s}(x) and not price[x] {s} {d:.1} }}\n", .{ id, domain, op, c }, "def r{d}(x) {{ (not price(x, _) or price[x] {s} {d:.1}) and {s}(x) }}\n", .{ id, complement(op), c, domain }),
                    1 => try g.split("def r{d}(x) {{ {s}(x) and (price[x] {s} {d:.1} implies edge(x, _)) }}\n", .{ id, domain, op, c }, "def r{d}(x) {{ {s}(x) and (edge(x, _) or not price(x, _) or price[x] {s} {d:.1}) }}\n", .{ id, domain, complement(op), c }),
                    else => try g.split("def r{d}(x) {{ {s}(x) and not (price[x] {s} {d:.1} and edge(x, _)) }}\n", .{ id, domain, op, c }, "def r{d}(x) {{ {s}(x) and (not edge(x, _) or not (exists a {{ price(x, a) and a {s} {d:.1} }})) }}\n", .{ id, domain, op, c }),
                }
                try g.unary.append(g.a, id);
            },
            else => {
                const domain = g.anyUnary();
                const all = g.anyUnary();
                const op = g.comparison();
                try g.split("def r{d}(x) {{ {s}(x) and forall y in {s} {{ y {s} x }} }}\n", .{ id, domain, all, op }, "def r{d}(x) {{ not (exists y {{ {s}(y) and not x {s} y }}) and {s}(x) }}\n", .{ id, all, flipped(op), domain });
                try g.unary.append(g.a, id);
            },
        }
    }

    /// `def r<h> { v; ... }`: a fresh table of `s` values (duplicates
    /// allowed); its type comes from the typed heads reading it.
    fn values(g: *Generator, s: Scalar) !usize {
        const h = g.name();
        const all = s.values();
        try g.both("def r{d} {{", .{h});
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
                try g.split("def r{d}(x: {t}, y: {t}) {{ r{d}(x) and y = x {s} {s} }}\n", .{ id, s, s, h, op, c }, "def r{d}(x: {t}, y: {t}) {{ x {s} {s} = y and r{d}(x) }}\n", .{ id, s, s, op, c, h });
            },
            // Both operands from data: `i32` min divided by -1, `u8` 255 + 255.
            1 => try g.split("def r{d}(x: {t}, y: {t}, z: {t}) {{ r{d}(x) and r{d}(y) and z = x {s} y }}\n", .{ id, s, s, s, h, h, op }, "def r{d}(x: {t}, y: {t}, z: {t}) {{ x {s} y = z and r{d}(y) and r{d}(x) }}\n", .{ id, s, s, s, op, h, h }),
            else => {
                const cmp = g.comparison();
                const c = g.operand(s);
                try g.split("def r{d}(x: {t}, y: {t}) {{ r{d}(x) and r{d}(y) and x {s} y + {s} }}\n", .{ id, s, s, h, h, cmp, c }, "def r{d}(x: {t}, y: {t}) {{ y + {s} {s} x and r{d}(y) and r{d}(x) }}\n", .{ id, s, s, c, flipped(cmp), h, h });
            },
        }
    }

    /// `std::numeric::to<Type>` between any two numeric types: out of
    /// range, fractional, or inexact (`f64` to `f32`, large integers to
    /// floats) has no result; a round trip must give the value back.
    fn typedConversion(g: *Generator, id: usize) !void {
        const from = numerics[g.pick(numerics.len)];
        const to = numerics[g.pick(numerics.len)];
        const h = try g.values(from);
        var to_buffer: [8]u8 = undefined;
        var from_buffer: [8]u8 = undefined;
        const to_name = conversionName(&to_buffer, to);
        const from_name = conversionName(&from_buffer, from);
        if (g.coin()) {
            try g.split("def r{d}(x: {t}, y: {t}) {{ r{d}(x) and std::numeric::{s}(x, y) }}\n", .{ id, from, to, h, to_name }, "def r{d}(x: {t}, y: {t}) {{ std::numeric::{s}(x, y) and r{d}(x) }}\n", .{ id, from, to, to_name, h });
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
            try g.split("def r{d}(x: {t}, z: {t}) {{ exists y {{ r{d}(x) and std::numeric::{s}(x, y) and std::numeric::{s}(y, z) and z {s} x }} }}\n", .{ id, from, from, h, to_name, from_name, cmp }, "def r{d}(x: {t}, z: {t}) {{ exists y {{ x {s} z and std::numeric::{s}(y, z) and std::numeric::{s}(x, y) and r{d}(x) }} }}\n", .{ id, from, from, flipped(cmp), from_name, to_name, h });
        }
    }

    /// Aggregates over values of one numeric type: totals exact over the
    /// rationals, out of the type's range (`u8` 200 + 100), `f32` sums and
    /// means; grouped by a key or global.
    fn typedAggregate(g: *Generator, id: usize) !void {
        const s = numerics[g.pick(numerics.len)];
        const h = g.name();
        const all = s.values();
        try g.both("def r{d} {{", .{h});
        const rows = g.range(1, 6);
        for (0..rows) |i| try g.both("{s} ({d}, {s})", .{ if (i == 0) "" else ";", g.int(3), all[@intCast(g.draw(all.len))] });
        try g.both(" }}\n", .{});
        const aggregate = grouped[g.pick(5)];
        const untyped = std.mem.eql(u8, aggregate, "count") or std.mem.eql(u8, aggregate, "avg");
        const result: []const u8 = if (std.mem.eql(u8, aggregate, "count")) "u64" else if (std.mem.eql(u8, aggregate, "avg")) "f64" else @tagName(s);
        // `count` and `avg` do not type their values: a typed view does.
        const source = if (untyped) blk: {
            const view = g.name();
            try g.both("def r{d}(k, v: {t}) {{ r{d}(k, v) }}\n", .{ view, s, h });
            break :blk view;
        } else h;
        // `count { for` takes no value; the others reduce `v`.
        const head = if (std.mem.eql(u8, aggregate, "count")) "count { for" else try std.fmt.allocPrint(g.a, "{s} {{ v for", .{aggregate});
        const default = emptyGroup(aggregate, try std.fmt.allocPrint(g.a, " else {s}", .{all[0]}));
        if (g.coin()) {
            // The groups are the rows' keys, 0, 1 and 2 (`g.int(3)`).
            const groups = g.name();
            try g.both("def r{d} {{ 0; 1; 2 }}\n", .{groups});
            try g.split("def r{d}(g, t: {s}) {{ r{d}(g) and t = {s} v where r{d}(g, v) }}{s} }}\n", .{ id, result, groups, head, source, default }, "def r{d}(g, t: {s}) {{ {s} v where r{d}(g, v) }}{s} = t and r{d}(g) }}\n", .{ id, result, head, source, default, groups });
            try g.aggregated.append(g.a, id);
        } else {
            try g.split("def r{d}(t: {s}) {{ t = {s} k, v where r{d}(k, v) }}{s} }}\n", .{ id, result, head, source, default }, "def r{d}(t: {s}) {{ {s} v, k where r{d}(k, v) }}{s} = t }}\n", .{ id, result, head, source, default });
        }
    }

    /// `bool` columns: equality with literals and between values, negated
    /// calls with a `bool` constant, and counts of the true rows.
    fn booleans(g: *Generator, id: usize) !void {
        const h = g.name();
        try g.both("def r{d} {{", .{h});
        const rows = g.range(1, 6);
        for (0..rows) |i| try g.both("{s} ({d}, {s})", .{ if (i == 0) "" else ";", g.int(5), if (g.coin()) "true" else "false" });
        try g.both(" }}\n", .{});
        const literal = if (g.coin()) "true" else "false";
        switch (g.pick(4)) {
            0 => {
                const op = if (g.coin()) "=" else "!=";
                try g.split("def r{d}(k) {{ exists b {{ r{d}(k, b) and b {s} {s} }} }}\n", .{ id, h, op, literal }, "def r{d}(k) {{ exists b {{ {s} {s} b and r{d}(k, b) }} }}\n", .{ id, literal, op, h });
                try g.unary.append(g.a, id);
            },
            1 => {
                const op = if (g.coin()) "=" else "!=";
                try g.split("def r{d}(k, j) {{ exists b, c {{ r{d}(k, b) and r{d}(j, c) and b {s} c }} }}\n", .{ id, h, h, op }, "def r{d}(k, j) {{ exists c, b {{ c {s} b and r{d}(j, c) and r{d}(k, b) }} }}\n", .{ id, op, h, h });
                try g.binary.append(g.a, id);
            },
            2 => {
                const domain = g.anyUnary();
                try g.split("def r{d}(k) {{ {s}(k) and not r{d}(k, {s}) }}\n", .{ id, domain, h, literal }, "def r{d}(k) {{ not (exists b {{ r{d}(k, b) and b = {s} }}) and {s}(k) }}\n", .{ id, h, literal, domain });
                try g.unary.append(g.a, id);
            },
            else => try g.split("def r{d}(t) {{ t = count {{ for k, b where r{d}(k, b) and b = {s} }} }}\n", .{ id, h, literal }, "def r{d}(t) {{ count {{ for b, k where {s} = b and r{d}(k, b) }} = t }}\n", .{ id, literal, h }),
        }
    }

    fn joinedAggregate(g: *Generator, id: usize) !void {
        const left = g.anyBinary();
        const right = g.anyBinary();
        const aggregate = grouped[g.pick(5)];
        const default = emptyGroup(aggregate, " else -1.0");
        switch (g.pick(6)) {
            // Value on one side, group on the other.
            0 => if (std.mem.eql(u8, aggregate, "count")) {
                try g.split("def r{d}(g, t) {{ node(g) and t = count {{ for k, y where {s}(k, g) and {s}(k, y) }} }}\n", .{ id, left, right }, "def r{d}(g, t) {{ count {{ for y, k where {s}(k, y) and {s}(k, g) }} = t and node(g) }}\n", .{ id, right, left });
            } else {
                try g.split("def r{d}(g, t) {{ node(g) and t = {s} {{ w for k, w where {s}(k, g) and weight(k, w) }}{s} }}\n", .{ id, aggregate, left, default }, "def r{d}(g, t) {{ {s} {{ w for w, k where weight(k, w) and {s}(k, g) }}{s} = t and node(g) }}\n", .{ id, aggregate, left, default });
            },
            // Arguments from both sides: each value counts once per distinct
            // other-side tuple; decimals sum exactly.
            1 => if (std.mem.eql(u8, aggregate, "count")) {
                try g.split("def r{d}(g, t) {{ g = 0 and t = count {{ for k, y, z where {s}(k, y) and {s}(k, z) }} }}\n", .{ id, left, right }, "def r{d}(g, t) {{ count {{ for z, y, k where {s}(k, z) and {s}(k, y) }} = t and 0 = g }}\n", .{ id, right, left });
            } else {
                try g.split("def r{d}(g, t) {{ g = 0 and t = {s} {{ v for k, y, w, v where {s}(k, y) and weight(k, w) and v = w / 10.0 }}{s} }}\n", .{ id, aggregate, left, default }, "def r{d}(g, t) {{ {s} {{ w / 10.0 for v, w, y, k where w / 10.0 = v and weight(k, w) and {s}(k, y) }}{s} = t and 0 = g }}\n", .{ id, aggregate, left, default });
            },
            // A product grouped by both sides, or totalled.
            2 => {
                const domain = g.anyUnary();
                // `count` takes no value: it sums the weights instead.
                const valued = if (std.mem.eql(u8, aggregate, "count")) "sum" else aggregate;
                if (g.coin()) {
                    try g.split("def r{d}(g, t) {{ {s}(g) and t = {s} {{ w for k, w where weight(k, w) }}{s} }}\n", .{ id, domain, valued, default }, "def r{d}(g, t) {{ {s} {{ w for w, k where weight(k, w) }}{s} = t and {s}(g) }}\n", .{ id, valued, default, domain });
                } else {
                    try g.split("def r{d}(g, t) {{ g = 0 and t = {s} {{ w for k, w, h where weight(k, w) and {s}(h) }}{s} }}\n", .{ id, valued, domain, default }, "def r{d}(g, t) {{ {s} {{ w for h, w, k where {s}(h) and weight(k, w) }}{s} = t and 0 = g }}\n", .{ id, valued, domain, default });
                }
            },
            // Anchored groups: keys without joined rows count zero.
            3 => {
                const domain = g.anyUnary();
                try g.split("def r{d}(g, t) {{ {s}(g) and t = count {{ for y, z where {s}(g, y) and {s}(g, z) }} }}\n", .{ id, domain, left, right }, "def r{d}(g, t) {{ count {{ for z, y where {s}(g, z) and {s}(g, y) }} = t and {s}(g) }}\n", .{ id, right, left, domain });
            },
            // Integer values near the top of the key type: totals overflow
            // only once the join repeats them.
            4 => {
                const sixth = g.key.sixth();
                try g.split("def r{d}(g, t) {{ g = 0 and t = sum {{ v for k, y, z, v where {s}(k, y) and v = y * {d} and {s}(k, z) }} }}\n", .{ id, left, sixth, right }, "def r{d}(g, t) {{ sum {{ v for v, z, y, k where {s}(k, z) and y * {d} = v and {s}(k, y) }} = t and 0 = g }}\n", .{ id, right, sixth, left });
            },
            // Integer values grouped on the other side.
            else => {
                const valued = if (std.mem.eql(u8, aggregate, "count")) "sum" else aggregate;
                const integer = emptyGroup(valued, " else 0");
                try g.split("def r{d}(g, t) {{ node(g) and t = {s} {{ y - 2 for k, y where {s}(k, y) and {s}(k, g) }}{s} }}\n", .{ id, valued, left, right, integer }, "def r{d}(g, t) {{ {s} {{ y - 2 for y, k where {s}(k, g) and {s}(k, y) }}{s} = t and node(g) }}\n", .{ id, valued, right, left, integer });
            },
        }
        try g.aggregated.append(g.a, id);
    }

    /// A statistic of data per group; the rewrite lists the reducer's
    /// variables and conjuncts in the other order, which no statistic
    /// depends on.
    fn statistic(g: *Generator) !void {
        switch (g.pick(6)) {
            0 => try g.split("def stat(g, t) {{ node(g) and t = median {{ w for k, w where weight(k, w) and edge(k, g) }} else -1.0 }}\n", .{}, "def stat(g, t) {{ median {{ w for w, k where edge(k, g) and weight(k, w) }} else -1.0 = t and node(g) }}\n", .{}),
            1 => {
                const p = ([_][]const u8{ "0.0", "0.25", "0.9", "1.0" })[g.pick(4)];
                try g.split("def stat(g, t) {{ node(g) and t = quantile {{ w, {s} for k, w where weight(k, w) and edge(k, g) }} else -1.0 }}\n", .{p}, "def stat(g, t) {{ quantile {{ w, {s} for w, k where edge(k, g) and weight(k, w) }} else -1.0 = t and node(g) }}\n", .{p});
            },
            2 => try g.split("def stat(g, t) {{ node(g) and t = stddev {{ w for k, w where weight(k, w) and edge(k, g) }} else -1.0 }}\n", .{}, "def stat(g, t) {{ stddev {{ w for w, k where edge(k, g) and weight(k, w) }} else -1.0 = t and node(g) }}\n", .{}),
            3 => try g.split("def stat(g, t) {{ node(g) and t = argmin {{ k, w for k, w where weight(k, w) and edge(k, g) }} else 0 }}\n", .{}, "def stat(g, t) {{ argmin {{ k, w for w, k where edge(k, g) and weight(k, w) }} else 0 = t and node(g) }}\n", .{}),
            4 => try g.split("def stat(g, t) {{ node(g) and t = argmax {{ k, w for k, w where weight(k, w) and edge(k, g) }} else 0 }}\n", .{}, "def stat(g, t) {{ argmax {{ k, w for w, k where edge(k, g) and weight(k, w) }} else 0 = t and node(g) }}\n", .{}),
            else => try g.split("def stat(g, t) {{ node(g) and t = stringAgg {{ s, \"|\" for k, s where label(k, s) and edge(k, g) }} else \"\" }}\n", .{}, "def stat(g, t) {{ stringAgg {{ s, \"|\" for s, k where edge(k, g) and label(k, s) }} else \"\" = t and node(g) }}\n", .{}),
        }
    }

    /// An expectation that fails for every row of a derived relation, so optimized
    /// programs (whose intermediate rows are internal) are compared on it
    /// through the failures.
    fn observe(g: *Generator) !void {
        if (g.aggregated.items.len != 0 and g.coin()) {
            const source = g.aggregated.items[@as(usize, @intCast(g.draw(g.aggregated.items.len)))];
            try g.both("expect seen {{ forall g, t where r{d}(g, t) {{ 1 = 2 }} }}\n", .{source});
        } else if (g.binary.items.len != 0 and g.coin()) {
            const source = g.binary.items[@as(usize, @intCast(g.draw(g.binary.items.len)))];
            try g.both("expect seen {{ forall x, y where r{d}(x, y) {{ 1 = 2 }} }}\n", .{source});
        } else if (g.unary.items.len != 0) {
            const source = g.unary.items[@as(usize, @intCast(g.draw(g.unary.items.len)))];
            try g.both("expect seen {{ forall x where r{d}(x) {{ 1 = 2 }} }}\n", .{source});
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
                try g.out.print("expect positive {{ forall k, w where weight(k, w) {{ w {s} {d:.1} }} }}\n", .{ op, constant });
                if (violations)
                    try g.alt.print("def positiveViolation(k, w) {{ weight(k, w) and not {d:.1} {s} w }}\nexpect positive {{ forall k, w where positiveViolation(k, w) {{ 1 = 2 }} }}\n", .{ constant, flipped(op) })
                else
                    try g.alt.print("expect positive {{ forall k, w where weight(k, w) {{ {d:.1} {s} w }} }}\n", .{ constant, flipped(op) });
            },
            1 => {
                const domain = g.anyUnary();
                try g.out.print("expect leaves {{ forall k in {s} {{ exists y {{ edge(k, y) and y != k }} }} }}\n", .{domain});
                if (violations)
                    try g.alt.print("def leavesViolation(k) {{ {s}(k) and not exists y {{ k != y and edge(k, y) }} }}\nexpect leaves {{ forall k where leavesViolation(k) {{ 1 = 2 }} }}\n", .{domain})
                else
                    try g.alt.print("expect leaves {{ forall k where {s}(k) {{ exists y {{ k != y and edge(k, y) }} }} }}\n", .{domain});
            },
            else => {
                const domain = g.anyUnary();
                const limit = g.real();
                try g.out.print("expect filled {{ forall k in {s} {{ sum {{ w for y, w where edge(k, y) and weight(y, w) }} >= {d:.1} }} }}\n", .{ domain, limit });
                if (violations)
                    try g.alt.print("def filledViolation(k) {{ {s}(k) and exists t {{ t = sum {{ w for w, y where weight(y, w) and edge(k, y) }} and t < {d:.1} }} }}\nexpect filled {{ forall k where filledViolation(k) {{ 1 = 2 }} }}\n", .{ domain, limit })
                else
                    try g.alt.print("expect filled {{ forall k where {s}(k) {{ {d:.1} <= sum {{ w for w, y where weight(y, w) and edge(k, y) }} }} }}\n", .{ domain, limit });
            },
        }
    }

    /// A requirement over `q` (and `p` with `flows`). One chain states its
    /// instances, then the constraint holds for each: a head and `implies`,
    /// `forall keys where filter`, `forall key in relation`, a nested chain,
    /// or no chain (one instance). The selecting part is data (calls, joins,
    /// comparisons, `not`, `or`, an aggregate, `exists`, an equality copying
    /// a key) or the keys of a decision (`q(k, _)`); data the constraint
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
                    0 => try g.split("require alt{d} {{ forall k where q(k, _) {{ q[k] <= {d:.1} or q[k] >= {d:.1} }} }}\n", .{ i, low, high }, "require alt{d} {{ forall k where q(k, _) {{ exists v {{ q(k, v) and ({d:.1} <= v or v <= {d:.1}) }} }} }}\n", .{ i, high, low }),
                    1 => try g.split("require alt{d} {{ forall k where q(k, _) {{ not (q[k] > {d:.1} and q[k] < {d:.1}) }} }}\n", .{ i, low, high }, "require alt{d} {{ forall k where q(k, _) {{ q[k] >= {d:.1} or q[k] <= {d:.1} }} }}\n", .{ i, high, low }),
                    else => try g.split("require alt{d} {{ forall j, k where q(j, _) and q(k, _) and j < k {{ q[j] > {d:.1} implies q[k] <= {d:.1} }} }}\n", .{ i, low, high }, "require alt{d} {{ forall j, k where j < k and q(k, _) and q(j, _) {{ q[k] <= {d:.1} or not (q[j] > {d:.1}) }} }}\n", .{ i, high, low }),
                }
            },
            // A sum per key, or one total without a chain.
            0 => if (flows) {
                const limit = g.real() + 4;
                try g.split("require cap{d}(k) {{ node(k) implies sum {{ u for y, u where p(k, y, u) }} <= {d:.1} }}\n", .{ i, limit }, "require cap{d} {{ forall k in node {{ exists t {{ {d:.1} >= t and t = sum {{ u for u, y where p(k, y, u) }} }} }} }}\n", .{ i, limit });
            } else {
                const limit = g.real() + 8;
                try g.split("require cap{d} {{ sum {{ v for k, v where q(k, v) }} <= {d:.1} }}\n", .{ i, limit }, "require cap{d}() {{ exists t {{ {d:.1} >= t and sum {{ v for v, k where q(k, v) }} = t }} }}\n", .{ i, limit });
            },
            1 => {
                const op: []const u8 = if (g.coin()) ">=" else "<=";
                const scale = g.real();
                const offset = g.real();
                switch (g.pick(3)) {
                    // The keys that have a weight.
                    0 => try g.split("require low{d}(k) {{ weight(k, _) implies exists v, w {{ q(k, v) and weight(k, w) and v {s} {d:.1} * w + {d:.1} }} }}\n", .{ i, op, scale, offset }, "require low{d}(k) {{ (exists w {{ weight(k, w) }}) implies exists w, v {{ weight(k, w) and {d:.1} + w * {d:.1} {s} v and q(k, v) }} }}\n", .{ i, offset, scale, flipped(op) }),
                    // The keys of the decision: one without a weight is a
                    // false instance.
                    1 => try g.split("require low{d}(k) {{ q(k, _) implies exists v, w {{ q(k, v) and weight(k, w) and v {s} {d:.1} * w + {d:.1} }} }}\n", .{ i, op, scale, offset }, "require low{d} {{ forall k where q(k, _) {{ exists w, v {{ weight(k, w) and {d:.1} + w * {d:.1} {s} v and q(k, v) }} }} }}\n", .{ i, offset, scale, flipped(op) }),
                    // The weight is a key too.
                    else => try g.split("require low{d} {{ forall k, w where weight(k, w) {{ exists v {{ q(k, v) and v {s} {d:.1} * w + {d:.1} }} }} }}\n", .{ i, op, scale, offset }, "require low{d}(k, w) {{ weight(k, w) implies exists v {{ {d:.1} + w * {d:.1} {s} v and q(k, v) }} }}\n", .{ i, offset, scale, flipped(op) }),
                }
            },
            2 => if (flows) {
                // The keys of a decision.
                const scale = g.real() + 4;
                const offset = g.real() + 4;
                try g.split("require link{d}(x, y) {{ p(x, y, _) implies exists u, v {{ p(x, y, u) and q(y, v) and u <= {d:.1} * v + {d:.1} }} }}\n", .{ i, scale, offset }, "require link{d} {{ forall x, y where p(x, y, _) {{ exists v, u {{ u - {d:.1} * v <= {d:.1} and q(y, v) and p(x, y, u) }} }} }}\n", .{ i, scale, offset });
            } else {
                const source = g.anyBinary();
                const limit = g.real() + 4;
                if (g.coin()) {
                    try g.split("require pair{d}(x, y) {{ {s}(x, y) implies exists a, b {{ q(x, a) and q(y, b) and a - b <= {d:.1} }} }}\n", .{ i, source, limit }, "require pair{d} {{ forall x, y where {s}(x, y) {{ exists b, a {{ b + {d:.1} >= a and q(y, b) and q(x, a) }} }} }}\n", .{ i, source, limit });
                } else {
                    // A nested chain: the head's key, then the `forall`'s.
                    try g.split("require pair{d}(x) {{ node(x) implies forall y where {s}(x, y) {{ exists a, b {{ q(x, a) and q(y, b) and a - b <= {d:.1} }} }} }}\n", .{ i, source, limit }, "require pair{d}(x, y) {{ {s}(x, y) and node(x) implies exists b, a {{ b + {d:.1} >= a and q(y, b) and q(x, a) }} }}\n", .{ i, source, limit });
                }
            },
            3 => {
                const op = g.comparison();
                const key = g.int(6);
                const value = g.real() + 4;
                try g.split("require fixed{d}(k) {{ node(k) and k {s} {d} implies exists v {{ q(k, v) and v = {d:.1} }} }}\n", .{ i, op, key, value }, "require fixed{d} {{ forall k where {d} {s} k and node(k) {{ exists v {{ {d:.1} = v and q(k, v) }} }} }}\n", .{ i, key, flipped(op), value });
            },
            // One instance: always, when an antecedent holds, or with data
            // asserted beside the constraint.
            4 => {
                const limit = g.real();
                const source = g.anyBinary();
                const x = g.int(5);
                const y = g.int(5);
                switch (g.pick(4)) {
                    0 => try g.split("require mean{d} {{ avg {{ v for k, v where q(k, v) }} else 0.0 >= {d:.1} }}\n", .{ i, limit }, "require mean{d}() {{ {d:.1} <= avg {{ v for k, v where q(k, v) }} else 0.0 }}\n", .{ i, limit }),
                    1 => try g.split("require mean{d} {{ {s}({d}, {d}) implies avg {{ v for k, v where q(k, v) }} else 0.0 >= {d:.1} }}\n", .{ i, source, x, y, limit }, "require mean{d}() {{ (exists a {{ a = {d} and {s}(a, {d}) }}) implies {d:.1} <= avg {{ v for k, v where q(k, v) }} else 0.0 }}\n", .{ i, x, source, y, limit }),
                    2 => try g.split("require mean{d}() {{ not {s}({d}, _) implies avg {{ v for k, v where q(k, v) }} else 0.0 >= {d:.1} }}\n", .{ i, source, x, limit }, "require mean{d} {{ not (exists w {{ {s}({d}, w) }}) implies {d:.1} <= avg {{ v for k, v where q(k, v) }} else 0.0 }}\n", .{ i, source, x, limit }),
                    else => try g.split("require mean{d} {{ {s}({d}, {d}) and avg {{ v for k, v where q(k, v) }} else 0.0 >= {d:.1} }}\n", .{ i, source, x, y, limit }, "require mean{d}() {{ {d:.1} <= avg {{ v for k, v where q(k, v) }} else 0.0 and exists a {{ a = {d} and {s}(a, {d}) }} }}\n", .{ i, limit, x, source, y }),
                }
            },
            // A key copied by equality in the selecting part; a copy in the
            // constraint after a decision comparison extends a guarded stream.
            5 => {
                const domain = g.anyUnary();
                const op: []const u8 = if (g.coin()) ">=" else "<=";
                const limit = g.real() + 4;
                switch (g.pick(3)) {
                    0 => try g.split("require copy{d}(k, j) {{ {s}(k) and j = k implies exists v {{ q(k, v) and v {s} {d:.1} }} }}\n", .{ i, domain, op, limit }, "require copy{d}(k, j) {{ k = j and {s}(k) implies exists v {{ {d:.1} {s} v and q(k, v) }} }}\n", .{ i, domain, limit, flipped(op) }),
                    1 => {
                        const other = g.anyUnary();
                        try g.split("require copy{d}(k) {{ {s}(k) and exists j {{ j = k and {s}(j) }} implies exists j {{ (exists v {{ q(k, v) and v {s} {d:.1} }}) and j = k and {s}(j) }} }}\n", .{ i, domain, other, op, limit, other }, "require copy{d}(k) {{ (exists j {{ {s}(j) and k = j }}) and {s}(k) implies exists j {{ {s}(j) and k = j and (exists v {{ {d:.1} {s} v and q(k, v) }}) }} }}\n", .{ i, other, domain, other, limit, flipped(op) });
                    },
                    // The copy's relation is asserted: keys it lacks are
                    // false instances.
                    else => {
                        const other = g.anyUnary();
                        try g.split("require copy{d}(k) {{ {s}(k) implies exists j {{ (exists v {{ q(k, v) and v {s} {d:.1} }}) and j = k and {s}(j) }} }}\n", .{ i, domain, op, limit, other }, "require copy{d} {{ forall k in {s} {{ exists j {{ {s}(j) and k = j and (exists v {{ {d:.1} {s} v and q(k, v) }}) }} }} }}\n", .{ i, domain, other, limit, flipped(op) });
                    },
                }
            },
            // A decision divided by data that may be zero.
            6 => {
                const limit = g.real() + 4;
                if (g.coin()) {
                    try g.split("require ratio{d}(k) {{ weight(k, _) implies exists v, w {{ q(k, v) and weight(k, w) and v / w <= {d:.1} }} }}\n", .{ i, limit }, "require ratio{d}(k) {{ (exists w {{ weight(k, w) }}) implies exists w, v {{ {d:.1} >= v / w and weight(k, w) and q(k, v) }} }}\n", .{ i, limit });
                } else {
                    try g.split("require ratio{d} {{ forall k, w where weight(k, w) {{ exists v {{ q(k, v) and v / w <= {d:.1} }} }} }}\n", .{ i, limit }, "require ratio{d}(k, w) {{ weight(k, w) implies exists v {{ {d:.1} >= v / w and q(k, v) }} }}\n", .{ i, limit });
                }
            },
            // Selected outside, joined with data inside: empty groups count 0.
            7 => {
                const domain = g.anyUnary();
                const source = g.anyBinary();
                const op: []const u8 = if (g.coin()) ">=" else "<=";
                const limit = g.real();
                try g.split("require anchored{d}(k) {{ {s}(k) implies sum {{ v for y, v where {s}(k, y) and q(y, v) }} {s} {d:.1} }}\n", .{ i, domain, source, op, limit }, "require anchored{d} {{ forall k in {s} {{ {d:.1} {s} sum {{ v for v, y where q(y, v) and {s}(k, y) }} }} }}\n", .{ i, domain, limit, flipped(op), source });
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
                    0 => try g.split("require sel{d}(k) {{ {s}(k) and not {s}(k, _) implies exists v {{ q(k, v) and v {s} {d:.1} }} }}\n", .{ i, domain, source, op, limit }, "require sel{d} {{ forall k where not (exists w {{ {s}(k, w) }}) and {s}(k) {{ exists v {{ {d:.1} {s} v and q(k, v) }} }} }}\n", .{ i, source, domain, limit, flipped(op) }),
                    1 => try g.split("require sel{d}(k) {{ ({s}(k, _) or {s}(k)) implies exists v {{ q(k, v) and v {s} {d:.1} }} }}\n", .{ i, source, domain, op, limit }, "require sel{d}(k) {{ ({s}(k) or exists w {{ {s}(k, w) }}) implies exists v {{ {d:.1} {s} v and q(k, v) }} }}\n", .{ i, domain, source, limit, flipped(op) }),
                    2 => {
                        const least = g.int(2);
                        try g.split("require sel{d}(k) {{ {s}(k) and count {{ for y where {s}(k, y) }} >= {d} implies exists v {{ q(k, v) and v {s} {d:.1} }} }}\n", .{ i, domain, source, least, op, limit }, "require sel{d} {{ forall k where (exists n {{ n = count {{ for y where {s}(k, y) }} and {d} <= n }}) and {s}(k) {{ exists v {{ {d:.1} {s} v and q(k, v) }} }} }}\n", .{ i, source, least, domain, limit, flipped(op) });
                    },
                    3 => try g.split("require sel{d}(k) {{ exists w {{ weight(k, w) and w {s} {d:.1} }} implies exists v {{ q(k, v) and v {s} {d:.1} }} }}\n", .{ i, cmp, c, op, limit }, "require sel{d} {{ forall k where (exists w {{ {d:.1} {s} w and weight(k, w) }}) {{ exists v {{ {d:.1} {s} v and q(k, v) }} }} }}\n", .{ i, c, flipped(cmp), limit, flipped(op) }),
                    else => try g.split("require sel{d}(k) {{ exists y, w {{ {s}(k, y) and weight(y, w) and w {s} {d:.1} }} implies exists v {{ q(k, v) and v {s} {d:.1} }} }}\n", .{ i, source, cmp, c, op, limit }, "require sel{d}(k) {{ (exists w, y {{ {d:.1} {s} w and weight(y, w) and {s}(k, y) }}) implies exists v {{ {d:.1} {s} v and q(k, v) }} }}\n", .{ i, c, flipped(cmp), source, limit, flipped(op) }),
                }
            },
            // The keys of a decision, with data only the constraint reads
            // (asserted), or selected by a nested `forall` (a key).
            9 => {
                const limit = g.real() + 4;
                if (flows) {
                    try g.split("require along{d} {{ forall x, y where p(x, y, _) {{ exists u, w {{ p(x, y, u) and weight(y, w) and u <= w + {d:.1} }} }} }}\n", .{ i, limit }, "require along{d}(x, y) {{ p(x, y, _) implies exists w, u {{ w + {d:.1} >= u and weight(y, w) and p(x, y, u) }} }}\n", .{ i, limit });
                } else {
                    try g.split("require along{d}(k) {{ q(k, _) implies forall w where weight(k, w) {{ exists v {{ q(k, v) and v <= w + {d:.1} }} }} }}\n", .{ i, limit }, "require along{d} {{ forall k, w where weight(k, w) and q(k, _) {{ exists v {{ w + {d:.1} >= v and q(k, v) }} }} }}\n", .{ i, limit });
                }
            },
            // Chains of `forall`s: a guard under a `forall`, or two of them.
            else => {
                const domain = g.anyUnary();
                const limit = g.real();
                if (g.coin()) {
                    const source = g.anyBinary();
                    const op: []const u8 = if (g.coin()) ">=" else "<=";
                    try g.split("require each{d} {{ forall k in {s} {{ {s}(k, _) implies exists v {{ q(k, v) and v {s} {d:.1} }} }} }}\n", .{ i, domain, source, op, limit + 4 }, "require each{d}(k) {{ (exists y {{ {s}(k, y) }}) and {s}(k) implies exists v {{ {d:.1} {s} v and q(k, v) }} }}\n", .{ i, source, domain, limit + 4, flipped(op) });
                } else {
                    const other = g.anyUnary();
                    try g.split("require each{d} {{ forall k in {s} {{ forall j in {s} {{ exists a, b {{ q(k, a) and q(j, b) and a + b >= {d:.1} }} }} }} }}\n", .{ i, domain, other, limit }, "require each{d}(k, j) {{ {s}(j) and {s}(k) implies exists b, a {{ {d:.1} <= b + a and q(j, b) and q(k, a) }} }}\n", .{ i, other, domain, limit });
                }
            },
        }
    }

    fn model(g: *Generator) !void {
        try g.both("var q(k) -> (v: {s}) {{ {s}(k)", .{ kinds[g.pick(3)], g.anyUnary() });
        if (g.coin()) try g.both(" and v >= {d:.1}", .{g.real()});
        if (g.coin()) try g.both(" and v <= {d:.1}", .{g.real() + 6});
        try g.both(" }}\n", .{});
        const flows = g.coin();
        if (flows) try g.both("var p(x, y) -> (u: real) {{ {s}(x, y) and u >= 0.0 }}\n", .{g.anyBinary()});
        const count = g.range(1, 3);
        for (0..count) |i| try g.requirement(i, flows);
        switch (g.pick(5)) {
            // Decision contributions over a join: one per distinct edge, with
            // a decimal coefficient summed exactly.
            3 => try g.split("minimize joined {{ sum {{ 0.1 * v for k, v, y where q(k, v) and edge(k, y) }} }}\n", .{}, "minimize joined {{ sum {{ v * 0.1 for y, v, k where edge(k, y) and q(k, v) }} }}\n", .{}),
            2 => try g.split("minimize spread {{ sum {{ v / w for k, v, w where q(k, v) and weight(k, w) }} }}\n", .{}, "minimize spread {{ sum {{ v / w for w, v, k where weight(k, w) and q(k, v) }} }}\n", .{}),
            0 => try g.split("minimize cost {{ sum {{ w * v + 1.0 for k, v, w where q(k, v) and weight(k, w) }} }}\n", .{}, "minimize cost {{ sum {{ 1.0 + v * w for w, v, k where weight(k, w) and q(k, v) }} }}\n", .{}),
            1 => try g.split("maximize total {{ sum {{ v for k, v where q(k, v) }} }}\n", .{}, "maximize total {{ sum {{ v for v, k where q(k, v) }} }}\n", .{}),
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

/// Writes one program to `out` and an equivalent rewrite of it to `alt`;
/// `a` is scratch for the generator.
const aggregates_import = "use std::{sum, count, min, max, avg, argmin, argmax, median, quantile, stddev, stringAgg};\n";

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
    try out.writeAll(try typed(a, raw.written()));
    try alt.writeAll(try typed(a, raw_alt.written()));
}

/// Templates leave most head types to inference: a relation's column types
/// depend on which relations a template drew. `format.addTypes` writes the
/// inferred ones. A program analysis rejects stays as written (and is
/// rejected for its missing types instead).
fn typed(a: std.mem.Allocator, text: []const u8) ![]const u8 {
    const source = try a.dupeSentinel(u8, text, 0);
    var diagnostics: std.Io.Writer.Discarding = .init(&.{});
    return format.addTypes(a, source, "generated", &diagnostics.writer) catch |err| switch (err) {
        error.InvalidSource => text,
        else => |e| return e,
    };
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

/// `def t { r1; r2; r3 }` becomes `def t { r3; r2; r1; r3 }`; other lines are
/// unchanged. Ranges (`0..6`) are a single row.
fn reorderRows(a: std.mem.Allocator, line: []const u8) ![]const u8 {
    const open = std.mem.indexOf(u8, line, " { ") orelse return line;
    if (std.mem.indexOfScalar(u8, line[0..open], '(') != null or !std.mem.startsWith(u8, line, "def ")) return line;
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

/// A requirement written with a head, `require r(k, j) { a implies b }`, as
/// requirements state their instances: `require r { forall k, j where a { b
/// } }` (`require r { b }` without head variables). Other lines unchanged.
fn unhead(a: std.mem.Allocator, line: []const u8) ![]const u8 {
    if (!std.mem.startsWith(u8, line, "require ")) return line;
    const open = std.mem.indexOf(u8, line, " { ") orelse return line;
    const paren = std.mem.indexOfScalar(u8, line[0..open], '(') orelse return line;
    const name = line["require ".len..paren];
    const variables = line[paren + 1 .. open - 1];
    const close = std.mem.lastIndexOf(u8, line, " }") orelse return line;
    const body = line[open + 3 .. close];
    if (variables.len == 0) return std.fmt.allocPrint(a, "require {s} {{ {s} }}{s}", .{ name, body, line[close + 2 ..] });
    // The first `implies` outside parentheses and braces.
    var depth: usize = 0;
    var i: usize = 0;
    const split = while (i < body.len) : (i += 1) switch (body[i]) {
        '(', '{' => depth += 1,
        ')', '}' => depth -= 1,
        else => if (depth == 0 and std.mem.startsWith(u8, body[i..], " implies ")) break i,
    } else return line;
    return std.fmt.allocPrint(a, "require {s} {{ forall {s} where {s} {{ {s} }} }}{s}", .{ name, variables, body[0..split], body[split + " implies ".len ..], line[close + 2 ..] });
}

test "head-form requirements become forall chains" {
    const a = std.testing.allocator;
    const chain = try unhead(a, "require low1(k, w) { weight(k, w) implies exists v { q(k, v) and v <= 1.0 } }\n");
    defer a.free(chain);
    try std.testing.expectEqualStrings("require low1 { forall k, w where weight(k, w) { exists v { q(k, v) and v <= 1.0 } } }\n", chain);
    const keyless = try unhead(a, "require mean2() { not r1(1, _) implies avg { v for k, v where q(k, v) } >= 1.0 }\n");
    defer a.free(keyless);
    try std.testing.expectEqualStrings("require mean2 { not r1(1, _) implies avg { v for k, v where q(k, v) } >= 1.0 }\n", keyless);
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
    const original = try differential.compare(gpa, source, .{});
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
    const other = try differential.compare(gpa, rewritten, .{});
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
    // Most programs must reach a real comparison, or the generator has drifted.
    try std.testing.expect(counts.matched * 2 >= programs);
}

test "metamorphic variants reorder, duplicate rows, and rename" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const source =
        \\def edge { (1, 2); (2, 3) }
        \\def r0(x: i64, y: i64) { edge(x, y) and x != 2 }
        \\def r1(x: i64) { r0(x, _) or node(x) }
        \\
    ;
    try snaptest.snap(@src(),
        \\def renamedR1(x: i64) { renamedR0(x, _) or node(x) }
        \\def renamedR0(x: i64, y: i64) { edge(x, y) and x != 2 }
        \\def edge { (2, 3); (1, 2); (2, 3) }
        \\
    ).diff(try variant(arena.allocator(), source));
    try std.testing.expectEqualStrings("a\n1,2\n\nr0\n1,2", try normalized(arena.allocator(), "renamedR0\n1,2\n\na\n1,2\n"));
}
