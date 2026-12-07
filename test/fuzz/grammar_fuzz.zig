//! Grammar-driven differential fuzzing of the evaluator against the Lean
//! oracle. Unlike the templates of `differential_fuzz.zig`, programs are
//! composed recursively from the language's productions while tracking scope
//! and types, so they are valid, typed and range-restricted by construction
//! (every variable is bound by a positive call, a definition, or an aggregate
//! before any test reads it), which is the fragment the oracle verifies:
//!
//! - literal tables over every scalar type (`u8`, `u32`, `u64`, `u128`,
//!   `i32`, `i64`, `f32`, `f64`, `string`, `bool`) with edge values (each
//!   type's limits and values just inside them, rounding ties, huge and tiny
//!   floats, `-0.0`, duplicate rows) and sizes around vector widths; a table
//!   of a type literals do not infer is typed by a wrapper definition;
//! - rules: joins with constants, `_` and repeated variables; definitions by
//!   arithmetic in each numeric type (division by zero, overflow at the
//!   type's range, non-finite floats, integer remainders), conversions between every pair of
//!   numeric types (out of range, inexact) and `std::math`; grouped, anchored
//!   and unanchored reducers (`sum`, `count`, `min`, `max`, `avg`, with
//!   and without `else`) over each numeric type, identified by all or some of
//!   their variables; filters built from
//!   comparisons, string tests, negated calls, `not`, `or`, nested `exists`
//!   and `forall`; positive recursion (values only from calls, so it ends);
//! - a model: `var` declarations over generated domains with constant and
//!   data-dependent bounds, symbolic definitions over them (aliases of
//!   decision values, sums grouped by data keys, sums over earlier symbolic
//!   definitions, unions with a constant branch), requirements, and an
//!   objective. A requirement states its instances with one chain, then the
//!   constraint: a head and `implies`, `forall keys where filter { }`,
//!   `forall key in relation { }`, a head, `implies` and a nested `forall`,
//!   or no chain at all (one instance, with or without an antecedent). The
//!   selecting part is data like a rule's body (joins, comparisons, `not`,
//!   `or`, aggregates, `exists`) or the keys of a decision (`q(k, _)`); the
//!   constraint is a pointwise row with data coefficients or a sum over
//!   decisions and symbolic definitions, and may read more data, whose
//!   missing rows make false instances.
//!
//! The generator knows which head columns depend on decisions, and analysis
//! must infer exactly those (`checkDependencies`): analysis skips never hide
//! an inference bug.
//!
//! Every program runs through `differential.compare` (relations, report,
//! false instances, model, solution) and again as a variant that must mean the
//! same: conjuncts and disjuncts reversed, comparison sides swapped,
//! declarations reversed, rows reordered and duplicated, relations renamed.
//!
//! Generated programs avoid shapes where the engine and the spec are known
//! to disagree or the engine refuses the model (see `Mode`): at most one
//! partial conjunct per conjunction, no `or` in a `var`'s instance-domain
//! scope or in a requirement's constraint, no negation in a requirement's
//! constraint, no definitions in `var` domains, requirement keys bound by
//! calls of the selecting part.
//!
//! Smoke run (fixed seeds): zig build test-fuzz-differential -Dtest-filter='grammar fuzz deterministic'
//! Campaign: zig build test-fuzz-differential --release=fast --fuzz=1M -Dtest-filter='fuzz grammar differential'
//! Triage a crash: GRAMMAR_REPLAY=.zig-cache/f/crash zig build test-fuzz-differential -Dtest-filter='grammar fuzz replays'
//! Check programs: GRAMMAR_PROGRAMS=<file> zig build test-fuzz-differential -Dtest-filter='grammar fuzz checks'
//! (Zig caches test runs: vary the filter, e.g. drop a letter, to rerun.)
//!
//! Lifetimes: a program's nodes, names and text live in the arena of `one`.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const differential = @import("../integration/differential.zig");
const differential_fuzz = @import("differential_fuzz.zig");
const snaptest = mica.snaptest;
const Ast = mica.Ast;
const Air = mica.Air;
const Smith = std.testing.Smith;
const Allocator = std.mem.Allocator;

/// Scalar types of generated data, one per Mica scalar type.
const Ty = enum {
    u8,
    u32,
    u64,
    u128,
    i32,
    i64,
    f32,
    f64,
    string,
    bool,

    const all = [_]Ty{ .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64, .string, .bool };
    const numerics = [_]Ty{ .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 };

    /// The Mica type name, for head annotations and `to<Type>`.
    fn name(ty: Ty) []const u8 {
        return @tagName(ty);
    }

    fn isFloat(ty: Ty) bool {
        return ty == .f32 or ty == .f64;
    }

    fn isNumeric(ty: Ty) bool {
        return ty != .string and ty != .bool;
    }

    /// Whether `<`, `<=`, `>` and `>=` apply (every type but `bool`).
    fn ordered(ty: Ty) bool {
        return ty != .bool;
    }

    /// The type literal rows of this type infer without an annotation.
    fn inferred(ty: Ty) bool {
        return switch (ty) {
            .i64, .f64, .string, .bool => true,
            else => false,
        };
    }

    /// Literals of a numeric or bool type: small values first (`small` of
    /// them), then edge values: the type's limits, values just inside them,
    /// products that overflow, and for floats values that round (ties) or
    /// are not representable in the narrower type. Negative values are
    /// written bare; `Generator.literal` parenthesizes them in expressions.
    fn literals(ty: Ty) struct { all: []const []const u8, small: usize } {
        return switch (ty) {
            .u8 => .{ .small = 8, .all = &.{ "0", "1", "2", "3", "5", "7", "8", "9", "127", "128", "200", "16", "254", "255" } },
            .u32 => .{ .small = 8, .all = &.{ "0", "1", "2", "3", "5", "7", "8", "9", "65535", "65536", "2147483648", "16777217", "4294967294", "4294967295" } },
            .u64 => .{ .small = 8, .all = &.{ "0", "1", "2", "3", "5", "7", "8", "9", "4294967296", "9007199254740993", "9223372036854775807", "9223372036854775808", "18446744073709551614", "18446744073709551615" } },
            .u128 => .{ .small = 8, .all = &.{ "0", "1", "2", "3", "5", "7", "8", "9", "18446744073709551615", "18446744073709551616", "85070591730234615865843651857942052864", "170141183460469231731687303715884105728", "340282366920938463463374607431768211454", "340282366920938463463374607431768211455" } },
            .i32 => .{ .small = 8, .all = &.{ "0", "1", "2", "3", "5", "7", "-1", "-3", "46341", "-46341", "1073741824", "2147483647", "-2147483647", "-2147483648" } },
            .i64 => .{ .small = 8, .all = &.{ "0", "1", "2", "3", "5", "7", "8", "9", "-1", "-3", "9223372036854775807", "-9223372036854775807", "-9223372036854775808", "4611686018427387904", "3037000500", "9007199254740993" } },
            .f32 => .{ .small = 8, .all = &.{ "0.0", "0.5", "1.5", "2.5", "-0.5", "-2.5", "3.0", "8.0", "0.1", "-0.0", "16777216.0", "16777217.0", "1.0000000596046448", "1e38", "3.4028234663852886e38", "-3.4028234663852886e38", "1e-45" } },
            .f64 => .{ .small = 8, .all = &.{ "0.0", "0.5", "1.5", "2.5", "-0.5", "-2.5", "3.0", "8.0", "0.1", "0.2", "-0.0", "1e300", "1e-300", "4503599627370497.0", "9007199254740993.0", "3.4028235677973366e38" } },
            .bool => .{ .small = 2, .all = &.{ "true", "false" } },
            .string => unreachable,
        };
    }
};

const string_literals = [_][]const u8{ "a", "b", "ab", "ba", "", "c a", "%_" };
const patterns = [_][]const u8{ "a", "%a", "a%", "_", "%", "", "_a%" };
const table_sizes = [_]u8{ 1, 2, 3, 3, 4, 7, 8, 9 };

/// A generated formula, rendered twice: as written, and reversed (conjuncts
/// and disjuncts reversed, comparison sides swapped), which must mean the same.
const Node = union(enum) {
    leaf: []const u8,
    cmp: struct { lhs: []const u8, op: []const u8, rhs: []const u8 },
    conj: []const Node,
    disj: [2]*const Node,
    not: *const Node,
    exists: struct { vars: []const []const u8, body: *const Node },
    forall: struct { variable: []const u8, relation: []const u8, body: *const Node },
    /// `forall vars where filter { body }`. The variables keep their order
    /// reversed too: they are a requirement's key columns.
    forall_where: struct { vars: []const []const u8, filter: *const Node, body: *const Node },
    /// `a implies b`, at the top of a `forall`'s body.
    implies: [2]*const Node,
    /// `result = @kind { value for vars where body by groups } else default`;
    /// `value` is null for `count`, `groups` lists the groups only the body
    /// binds (never with `default`). Reversed, the reducer is on the left of
    /// `=` and its body is reversed.
    reducer: struct { result: []const u8, kind: []const u8, value: ?[]const u8, vars: []const []const u8, body: *const Node, groups: []const []const u8 = &.{}, default: ?[]const u8 = null },

    fn render(n: Node, w: *std.Io.Writer, reversed: bool) !void {
        switch (n) {
            .leaf => |text| try w.writeAll(text),
            .cmp => |c| if (reversed)
                try w.print("{s} {s} {s}", .{ c.rhs, differential_fuzz.flipped(c.op), c.lhs })
            else
                try w.print("{s} {s} {s}", .{ c.lhs, c.op, c.rhs }),
            .conj => |items| {
                assert(items.len > 0);
                for (0..items.len) |i| {
                    if (i != 0) try w.writeAll(" and ");
                    const item = items[if (reversed) items.len - 1 - i else i];
                    try item.render(w, reversed);
                }
            },
            .disj => |pair| {
                try w.writeByte('(');
                try pair[if (reversed) 1 else 0].render(w, reversed);
                try w.writeAll(" or ");
                try pair[if (reversed) 0 else 1].render(w, reversed);
                try w.writeByte(')');
            },
            .not => |inner| {
                try w.writeAll("not (");
                try inner.render(w, reversed);
                try w.writeByte(')');
            },
            .exists => |q| {
                try w.writeAll("(exists ");
                for (0..q.vars.len) |i| try w.print("{s}{s}", .{ if (i == 0) "" else ", ", q.vars[if (reversed) q.vars.len - 1 - i else i] });
                try w.writeAll(" { ");
                try q.body.render(w, reversed);
                try w.writeAll(" })");
            },
            .forall => |q| {
                try w.print("forall {s} in {s} {{ ", .{ q.variable, q.relation });
                try q.body.render(w, reversed);
                try w.writeAll(" }");
            },
            .forall_where => |q| {
                try w.writeAll("forall ");
                for (q.vars, 0..) |v, i| try w.print("{s}{s}", .{ if (i == 0) "" else ", ", v });
                try w.writeAll(" where ");
                try q.filter.render(w, reversed);
                try w.writeAll(" { ");
                try q.body.render(w, reversed);
                try w.writeAll(" }");
            },
            .implies => |pair| {
                try pair[0].render(w, reversed);
                try w.writeAll(" implies ");
                try pair[1].render(w, reversed);
            },
            .reducer => |r| {
                if (!reversed) try w.print("{s} = ", .{r.result});
                try w.print("{s} {{ ", .{r.kind});
                if (r.value) |value| try w.print("{s} ", .{value});
                try w.writeAll("for ");
                // The variables keep their order: the oracle enumerates a
                // reducer's locals in it (`w` after those it is computed from).
                for (r.vars, 0..) |v, i| try w.print("{s}{s}", .{ if (i == 0) "" else ", ", v });
                try w.writeAll(" where ");
                try r.body.render(w, reversed);
                for (r.groups, 0..) |group, i| try w.print("{s}{s}", .{ if (i == 0) " by " else ", ", group });
                try w.writeAll(" }");
                if (r.default) |default| try w.print(" else {s}", .{default});
                if (reversed) try w.print(" = {s}", .{r.result});
            },
        }
    }
};

const Relation = struct {
    name: []const u8,
    columns: []const Ty,
    /// Leading key columns of a decision relation; its other columns are
    /// decisions or symbolic (`float`).
    keys: usize,
    /// A `var`, or a `def` whose value columns depend on decisions: data rules
    /// never read it.
    decision: bool = false,
};

/// An `f64` head column, by its parameter's name (which occurs in one head
/// only, or in the heads of one union), and whether it depends on a decision.
pub const Column = struct { name: []const u8, symbolic: bool };

/// `called`: bound by a positive call of this scope (not by a definition or
/// an aggregate), so it can be a key of a decision or of a requirement.
const Var = struct { name: []const u8, ty: Ty, called: bool = false };

const Scope = std.ArrayList(Var);

/// What a conjunction may contain.
const Mode = struct {
    depth: u8,
    /// Definitions by arithmetic, conversions and aggregates: off in recursive
    /// rules (values must come from calls for recursion to end).
    values: bool = true,
    /// Aggregates need conjunctive scopes (not under `not`, `or`, `forall`).
    aggregates: bool = true,
    /// A relation that may not be called (the recursive one, in negation).
    excluded: ?[]const u8 = null,
    /// `or` is allowed. Off in the instance-domain scope of a `var` body
    /// (positive `and`/`exists`): the oracle has no domain for `or`
    /// (`Formula.dom`); and in a requirement's constraint. A requirement's
    /// selecting part states its instances like a rule's body, `or` included.
    disjunction: bool = true,
    /// Filters (comparisons, negation, nested quantifiers).
    tests: bool = true,
    /// `not` and `forall`. Off in a requirement's constraint: with an outer guard
    /// (a failed assertion or a decision constraint) planned before them, the
    /// engine's affine check reads an aggregate or negation lowered on that
    /// stream as filtered by decisions, depending on the written order.
    negation: bool = true,
    /// Arithmetic in comparisons (in a requirement's selecting part, a
    /// comparison of values computed from keys selects instances; in its
    /// constraint, it is an assertion).
    arithmetic: bool = true,

    /// A nested scope: one level shallower; `positive` keeps it in the
    /// instance-domain scope (`exists`), otherwise `or` is fine there.
    fn nested(mode: Mode, values: bool, aggregates: bool, positive: bool) Mode {
        return .{
            .depth = mode.depth - 1,
            .values = values,
            .aggregates = aggregates,
            .excluded = mode.excluded,
            .disjunction = mode.disjunction or !positive,
            .negation = mode.negation,
            .arithmetic = mode.arithmetic or !positive,
        };
    }
};

const Generator = struct {
    smith: *Smith,
    a: Allocator,
    /// Relations generated bodies may call; decision relations last.
    relations: std.ArrayList(Relation) = .empty,
    /// The `f64` head columns of materialized relations, for
    /// `checkDependencies`.
    head_columns: std.ArrayList(Column) = .empty,
    next_var: usize = 0,
    next_relation: usize = 0,

    /// Every choice draws a full u64 and reduces it, so all input bytes are
    /// meaningful (see `differential_fuzz.Generator.draw`).
    fn draw(g: *Generator, n: u64) u64 {
        assert(n > 0);
        return g.smith.value(u64) % n;
    }

    fn chance(g: *Generator, percent: u64) bool {
        return g.draw(100) < percent;
    }

    fn pickOf(g: *Generator, comptime T: type, items: []const T) T {
        return items[@intCast(g.draw(items.len))];
    }

    fn fresh(g: *Generator) ![]const u8 {
        defer g.next_var += 1;
        return std.fmt.allocPrint(g.a, "x{d}", .{g.next_var});
    }

    fn print(g: *Generator, comptime fmt: []const u8, args: anytype) ![]const u8 {
        return std.fmt.allocPrint(g.a, fmt, args);
    }

    fn node(g: *Generator, n: Node) !*const Node {
        const p = try g.a.create(Node);
        p.* = n;
        return p;
    }

    /// A literal of `ty`, in an expression (negative values parenthesized).
    fn literal(g: *Generator, ty: Ty, small: bool) ![]const u8 {
        const text = try g.rowLiteral(ty, small);
        return if (text[0] == '-') g.print("({s})", .{text}) else text;
    }

    /// A literal of `ty` as written in a row (negative values bare).
    fn rowLiteral(g: *Generator, ty: Ty, small: bool) ![]const u8 {
        if (ty == .string) return g.print("\"{s}\"", .{g.pickOf([]const u8, &string_literals)});
        const list = ty.literals();
        return list.all[@intCast(g.draw(if (small) list.small else list.all.len))];
    }

    fn varOf(g: *Generator, scope: []const Var, ty: Ty) ?[]const u8 {
        var count: usize = 0;
        for (scope) |v| count += @intFromBool(v.ty == ty);
        if (count == 0) return null;
        var index = g.draw(count);
        for (scope) |v| if (v.ty == ty) {
            if (index == 0) return v.name;
            index -= 1;
        };
        unreachable;
    }

    /// A variable of `scope` of some numeric type, if any.
    fn numericVar(g: *Generator, scope: []const Var) ?[]const u8 {
        var count: usize = 0;
        for (scope) |v| count += @intFromBool(v.ty.isNumeric());
        if (count == 0) return null;
        var index = g.draw(count);
        for (scope) |v| if (v.ty.isNumeric()) {
            if (index == 0) return v.name;
            index -= 1;
        };
        unreachable;
    }

    /// A type some variable in `scope` has, if any.
    fn typeIn(g: *Generator, scope: []const Var) ?Ty {
        if (scope.len == 0) return null;
        return scope[@intCast(g.draw(scope.len))].ty;
    }

    /// An expression of `ty` over `scope`.
    fn expr(g: *Generator, scope: []const Var, ty: Ty, depth: u8) ![]const u8 {
        if (!ty.isNumeric() or depth == 0 or g.chance(45)) {
            if (g.chance(70)) if (g.varOf(scope, ty)) |v| return v;
            return g.literal(ty, g.chance(80));
        }
        const op = if (ty.isFloat()) g.pickOf([]const u8, &.{ "+", "-", "*", "/" }) else g.pickOf([]const u8, &.{ "+", "-", "*", "/", "%" });
        return g.print("({s} {s} {s})", .{ try g.expr(scope, ty, depth - 1), op, try g.expr(scope, ty, depth - 1) });
    }

    /// A comparison applying to `ty` (only `=` and `!=` for `bool`).
    fn comparison(g: *Generator, ty: Ty) []const u8 {
        if (!ty.ordered()) return g.pickOf([]const u8, &.{ "=", "!=" });
        return g.pickOf([]const u8, &.{ "=", "!=", "<", "<=", ">", ">=" });
    }

    fn pickRelation(g: *Generator, mode: Mode, unary: bool) ?Relation {
        var count: usize = 0;
        for (g.relations.items) |r| count += @intFromBool(eligible(r, mode, unary));
        if (count == 0) return null;
        var index = g.draw(count);
        for (g.relations.items) |r| if (eligible(r, mode, unary)) {
            if (index == 0) return r;
            index -= 1;
        };
        unreachable;
    }

    fn eligible(r: Relation, mode: Mode, unary: bool) bool {
        if (r.decision) return false;
        if (unary and r.columns.len != 1) return false;
        if (mode.excluded) |name| if (std.mem.eql(u8, name, r.name)) return false;
        return true;
    }

    /// A positive call of `r`: arguments join variables in scope, bind fresh
    /// ones (added to `scope`), or are constants or `_`.
    fn call(g: *Generator, scope: *Scope, r: Relation) !Node {
        var text: std.Io.Writer.Allocating = .init(g.a);
        try text.writer.print("{s}(", .{r.name});
        for (r.columns, 0..) |ty, i| {
            if (i != 0) try text.writer.writeAll(", ");
            const roll = g.draw(100);
            if (roll < 35) if (g.varOf(scope.items, ty)) |v| {
                try text.writer.writeAll(v);
                continue;
            };
            if (roll < 50) {
                try text.writer.writeAll(try g.literal(ty, true));
            } else if (roll < 58) {
                try text.writer.writeAll("_");
            } else {
                const name = try g.fresh();
                try scope.append(g.a, .{ .name = name, .ty = ty, .called = true });
                try text.writer.writeAll(name);
            }
        }
        try text.writer.writeByte(')');
        return .{ .leaf = text.written() };
    }

    /// A conjunction over `scope`: calls binding variables, definitions,
    /// reducers, then filters. Variables it binds are appended to `scope`.
    fn conjunction(g: *Generator, scope: *Scope, mode: Mode) anyerror!Node {
        var items: std.ArrayList(Node) = .empty;
        const calls = 1 + g.draw(if (mode.depth > 0) 3 else 2);
        for (0..calls) |_| {
            const r = g.pickRelation(mode, false) orelse break;
            if (mode.disjunction and g.chance(12) and mode.depth > 0) {
                // A union binding the same fresh variables in both branches.
                const other = g.sameColumns(r, mode);
                if (other) |o| {
                    var names: std.ArrayList([]const u8) = .empty;
                    for (r.columns) |ty| {
                        const name = try g.fresh();
                        try names.append(g.a, name);
                        try scope.append(g.a, .{ .name = name, .ty = ty, .called = true });
                    }
                    const args = try std.mem.join(g.a, ", ", names.items);
                    try items.append(g.a, .{ .disj = .{
                        try g.node(.{ .leaf = try g.print("{s}({s})", .{ r.name, args }) }),
                        try g.node(.{ .leaf = try g.print("{s}({s})", .{ o.name, args }) }),
                    } });
                    continue;
                }
            }
            try items.append(g.a, try g.call(scope, r));
        }
        // At most one conjunct with a partial operation: the engine reports an
        // undefined row of one partial conjunct even where another partial
        // conjunct is false for that row, which the spec reads as a guard
        // (a known gap; other conjuncts guard correctly).
        var partial = false;
        if (mode.values) {
            const definitions = g.draw(3);
            for (0..definitions) |_| {
                const mark = scope.items.len;
                const d = try g.definition(scope) orelse continue;
                if (!try g.admit(d, &partial)) {
                    scope.shrinkRetainingCapacity(mark);
                    continue;
                }
                try items.append(g.a, d);
            }
            if (mode.aggregates and mode.depth > 0 and g.chance(30)) {
                const mark = scope.items.len;
                if (try g.aggregate(scope, mode)) |agg| {
                    if (try g.admit(agg, &partial)) try items.append(g.a, agg) else scope.shrinkRetainingCapacity(mark);
                }
            }
        }
        const filters = if (mode.tests) g.draw(4) else 0;
        for (0..filters) |_| if (try g.filter(scope.items, mode)) |f| {
            if (try g.admit(f, &partial)) try items.append(g.a, f);
        };
        if (items.items.len == 0) try items.append(g.a, .{ .leaf = "1 = 1" });
        return .{ .conj = items.items };
    }

    /// Whether `n` may join a conjunction that has a partial conjunct when
    /// `partial` is set; records it if `n` is partial.
    fn admit(g: *Generator, n: Node, partial: *bool) !bool {
        if (!try g.isPartial(n)) return true;
        if (partial.*) return false;
        partial.* = true;
        return true;
    }

    /// Whether `n` contains an operation that may have no result.
    fn isPartial(g: *Generator, n: Node) !bool {
        var text: std.Io.Writer.Allocating = .init(g.a);
        try n.render(&text.writer, false);
        const markers = [_][]const u8{ " + ", " - ", " * ", " / ", " % ", "std::math::", "std::numeric::", "sum { ", "avg { " };
        for (markers) |m| if (std.mem.indexOf(u8, text.written(), m) != null) return true;
        return false;
    }

    /// Whether `n` mentions the variable `name`.
    fn reads(g: *Generator, n: Node, name: []const u8) !bool {
        var text: std.Io.Writer.Allocating = .init(g.a);
        try n.render(&text.writer, false);
        const written = text.written();
        var from: usize = 0;
        while (std.mem.indexOfPos(u8, written, from, name)) |at| {
            const end = at + name.len;
            const before = at > 0 and (std.ascii.isAlphanumeric(written[at - 1]) or written[at - 1] == '_');
            const after = end < written.len and (std.ascii.isAlphanumeric(written[end]) or written[end] == '_');
            if (!before and !after) return true;
            from = end;
        }
        return false;
    }

    /// Another callable relation with `r`'s column types.
    fn sameColumns(g: *Generator, r: Relation, mode: Mode) ?Relation {
        var count: usize = 0;
        for (g.relations.items) |o| count += @intFromBool(eligible(o, mode, false) and std.mem.eql(Ty, o.columns, r.columns) and r.columns.len > 0);
        if (count == 0) return null;
        var index = g.draw(count);
        for (g.relations.items) |o| if (eligible(o, mode, false) and std.mem.eql(Ty, o.columns, r.columns) and r.columns.len > 0) {
            if (index == 0) return o;
            index -= 1;
        };
        unreachable;
    }

    /// `x = e`, a conversion, or a `std::math` call defining a fresh variable.
    fn definition(g: *Generator, scope: *Scope) !?Node {
        const ty = g.typeIn(scope.items) orelse return null;
        if (!ty.isNumeric()) return null;
        const name = try g.fresh();
        const result: struct { node: Node, ty: Ty } = switch (g.draw(5)) {
            0, 1 => blk: {
                // A bare variable would make a variable-to-variable equality,
                // whose binding direction the oracle's translation reads from
                // the written order (`core_export`).
                var value = try g.expr(scope.items, ty, 2);
                if (value[0] == 'x') value = try g.print("({s} + {s})", .{ value, if (ty.isFloat()) "0.0" else "0" });
                break :blk .{ .node = .{ .cmp = .{ .lhs = name, .op = "=", .rhs = value } }, .ty = ty };
            },
            // Conversions between every pair of numeric types: out of range,
            // fractional, or inexact in the target have no result.
            2, 3 => blk: {
                const to = g.pickOf(Ty, &Ty.numerics);
                break :blk .{ .node = .{ .leaf = try g.print("std::numeric::to{c}{s}({s}, {s})", .{ std.ascii.toUpper(to.name()[0]), to.name()[1..], try g.expr(scope.items, ty, 1), name }) }, .ty = to };
            },
            else => blk: {
                const function = g.pickOf([]const u8, &.{ "sqrt", "floor", "sin", "cos", "asin", "degreesToRadians", "radiansToDegrees", "tan", "acos", "atan", "exp", "ln", "log10", "ceil", "round", "trunc" });
                break :blk .{ .node = .{ .leaf = try g.print("std::math::{s}({s}, {s})", .{ function, try g.expr(scope.items, ty, 1), name }) }, .ty = .f64 };
            },
        };
        try scope.append(g.a, .{ .name = name, .ty = result.ty });
        return result.node;
    }

    /// `t = @kind(value for identity where [exists others {] body [}])`
    /// defining a fresh `t`. Of the variables the body binds, `identity`
    /// tells contributions apart; `others` are quantified in the body, and
    /// the value they compute becomes a variable of `identity` (`w = e`), so
    /// contributions collapse on equal identities. Variables the body binds
    /// that are neither are groups the reducer binds itself (`by`,
    /// declared by the enclosing quantifier): fresh, so nothing outside binds
    /// them. Variables of `scope` it reads are bound outside (calls,
    /// definitions, quantifiers): groups from the enclosing bindings. `else`
    /// only without `by`, outside instance domains (it is an `or` with
    /// a `not`).
    fn aggregate(g: *Generator, scope: *Scope, mode: Mode) !?Node {
        var inner: Scope = .empty;
        try inner.appendSlice(g.a, scope.items);
        const body = try g.conjunction(&inner, mode.nested(true, false, false));
        // (Reducer bodies are outside instance domains: `or` is fine.)
        const added = inner.items[scope.items.len..];
        if (added.len == 0) return null;
        var locals: std.ArrayList([]const u8) = .empty;
        var groups: std.ArrayList(Var) = .empty;
        // Some variables become groups the reducer binds itself (`by`):
        // no call of this scope binds them, so they are never keys.
        // Only variables a call binds: a group that a definition of the
        // body computes is outside the oracle's verified fragment.
        for (added) |v| if (!v.called or g.chance(75)) try locals.append(g.a, v.name) else try groups.append(g.a, .{ .name = v.name, .ty = v.ty });
        if (locals.items.len == 0) {
            try locals.append(g.a, groups.items[groups.items.len - 1].name);
            _ = groups.pop();
        }
        const kind = g.pickOf([]const u8, &.{ "sum", "sum", "count", "min", "max", "avg" });
        var identity: std.ArrayList([]const u8) = .empty;
        var others: std.ArrayList([]const u8) = .empty;
        for (locals.items) |l| if (g.chance(60)) try identity.append(g.a, l) else try others.append(g.a, l);
        const result = try g.fresh();
        var ty: Ty = .u64;
        var value: ?[]const u8 = null;
        var conjuncts: std.ArrayList(Node) = .empty;
        try conjuncts.appendSlice(g.a, body.conj);
        if (std.mem.eql(u8, kind, "count")) {
            if (identity.items.len == 0) try identity.append(g.a, others.pop().?);
        } else {
            var numeric: Scope = .empty;
            for (inner.items) |v| if (v.ty.isNumeric()) try numeric.append(g.a, v);
            const value_ty = (g.typeIn(numeric.items) orelse return null);
            const expression = try g.expr(inner.items, value_ty, 1);
            if (others.items.len == 0) {
                value = expression;
            } else {
                // A bare variable would make a variable-to-variable equality,
                // whose binding direction the oracle reads from the written
                // order (`core_export`).
                const defined = if (expression[0] == 'x') try g.print("({s} + {s})", .{ expression, if (value_ty.isFloat()) "0.0" else "0" }) else expression;
                const w = try g.fresh();
                const defining: Node = .{ .cmp = .{ .lhs = w, .op = "=", .rhs = defined } };
                // The body's conjunction may already have its one partial
                // conjunct (`conjunction`).
                if (try g.isPartial(defining) and try g.isPartial(body)) return null;
                try conjuncts.append(g.a, defining);
                try identity.append(g.a, w);
                value = w;
            }
            ty = if (std.mem.eql(u8, kind, "avg")) .f64 else value_ty;
        }
        const body_node: Node = .{ .conj = conjuncts.items };
        const where: Node = if (others.items.len > 0) .{ .exists = .{ .vars = others.items, .body = try g.node(body_node) } } else body_node;
        // No `else` and no `by` where the body reads a variable of the
        // enclosing scope that a definition or an aggregate binds: the
        // oracle's check of that definition's guards is outside its verified
        // fragment.
        const reads_defined = for (scope.items) |v| {
            if (!v.called and try g.reads(where, v.name)) break true;
        } else false;
        if (reads_defined and groups.items.len > 0) return null;
        const default = if (groups.items.len == 0 and mode.disjunction and mode.negation and g.chance(25) and !reads_defined) try g.literal(ty, true) else null;
        try scope.appendSlice(g.a, groups.items);
        try scope.append(g.a, .{ .name = result, .ty = ty });
        const by = try g.a.alloc([]const u8, groups.items.len);
        for (by, groups.items) |*name, v| name.* = v.name;
        return .{ .reducer = .{ .result = result, .kind = kind, .value = value, .vars = identity.items, .body = try g.node(where), .groups = by, .default = default } };
    }

    /// A test over variables of `scope` that binds nothing visible.
    fn filter(g: *Generator, scope: []const Var, mode: Mode) anyerror!?Node {
        const roll = g.draw(if (mode.depth > 0) 9 else 4);
        switch (roll) {
            0, 1 => {
                const ty = g.typeIn(scope) orelse return null;
                const depth: u8 = if (!ty.isNumeric() or !mode.arithmetic) 0 else 1;
                return .{ .cmp = .{ .lhs = try g.expr(scope, ty, depth), .op = g.comparison(ty), .rhs = try g.expr(scope, ty, depth) } };
            },
            2 => {
                const text = g.varOf(scope, .string) orelse return null;
                const test_name = g.pickOf([]const u8, &.{ "contains", "startsWith", "endsWith", "like" });
                const pattern = if (std.mem.eql(u8, test_name, "like")) g.pickOf([]const u8, &patterns) else g.pickOf([]const u8, &string_literals);
                const leaf: Node = .{ .leaf = try g.print("std::string::{s}({s}, \"{s}\")", .{ test_name, text, pattern }) };
                return if (mode.negation and g.chance(30)) .{ .not = try g.node(leaf) } else leaf;
            },
            3 => {
                // A negated call: its variables come from scope, constants or `_`.
                if (!mode.negation) return null;
                const r = g.pickRelation(mode, false) orelse return null;
                var text: std.Io.Writer.Allocating = .init(g.a);
                try text.writer.print("not {s}(", .{r.name});
                for (r.columns, 0..) |ty, i| {
                    if (i != 0) try text.writer.writeAll(", ");
                    const roll2 = g.draw(10);
                    if (roll2 < 6) if (g.varOf(scope, ty)) |v| {
                        try text.writer.writeAll(v);
                        continue;
                    };
                    if (roll2 < 8) try text.writer.writeAll(try g.literal(ty, true)) else try text.writer.writeAll("_");
                }
                try text.writer.writeByte(')');
                return .{ .leaf = text.written() };
            },
            4 => {
                if (!mode.negation) return null;
                const inner = try g.filter(scope, mode.nested(false, false, false)) orelse return null;
                return .{ .not = try g.node(inner) };
            },
            5 => {
                if (!mode.disjunction) return null;
                const sub = mode.nested(false, false, false);
                const left = try g.filter(scope, sub) orelse return null;
                const right = try g.filter(scope, sub) orelse return null;
                return .{ .disj = .{ try g.node(left), try g.node(right) } };
            },
            6, 7 => {
                // Nested `exists`: everything it binds is local.
                var inner: Scope = .empty;
                try inner.appendSlice(g.a, scope);
                const body = try g.conjunction(&inner, mode.nested(mode.values, mode.aggregates, true));
                const added = inner.items[scope.len..];
                if (added.len == 0) return body;
                const names = try g.a.alloc([]const u8, added.len);
                for (names, added) |*n, v| n.* = v.name;
                return .{ .exists = .{ .vars = names, .body = try g.node(body) } };
            },
            else => {
                if (!mode.negation) return null;
                const r = g.pickRelation(mode, true) orelse return null;
                const variable = try g.fresh();
                var inner: Scope = .empty;
                try inner.appendSlice(g.a, scope);
                try inner.append(g.a, .{ .name = variable, .ty = r.columns[0] });
                const body = try g.forallBody(inner.items, variable, r.columns[0], mode);
                return .{ .forall = .{ .variable = variable, .relation = r.name, .body = try g.node(body) } };
            },
        }
    }

    /// A test reading `variable` (so the `forall` is not vacuous in it).
    fn forallBody(g: *Generator, scope: []const Var, variable: []const u8, ty: Ty, mode: Mode) !Node {
        const sub = mode.nested(false, false, false);
        if (g.chance(40)) if (try g.filter(scope, sub)) |f| return f;
        const other = if (ty.isNumeric()) try g.expr(scope, ty, 1) else try g.literal(ty, true);
        return .{ .cmp = .{ .lhs = variable, .op = g.comparison(ty), .rhs = other } };
    }

    /// `[exists others {] body [}]`, with the head variables free.
    fn quantified(g: *Generator, scope: []const Var, free: []const []const u8, body: Node) !Node {
        var others: std.ArrayList([]const u8) = .empty;
        for (scope) |v| {
            var head = false;
            for (free) |h| head = head or std.mem.eql(u8, h, v.name);
            if (!head) try others.append(g.a, v.name);
        }
        if (others.items.len == 0) return body;
        return .{ .exists = .{ .vars = others.items, .body = try g.node(body) } };
    }

    /// `a: i64, b: f64`: head parameters with their types.
    fn typedHead(g: *Generator, names: []const []const u8, tys: []const Ty) ![]const u8 {
        assert(names.len == tys.len);
        var text: std.Io.Writer.Allocating = .init(g.a);
        for (names, tys, 0..) |n, ty, i| try text.writer.print("{s}{s}: {s}", .{ if (i == 0) "" else ", ", n, ty.name() });
        return text.written();
    }

    fn typedVars(g: *Generator, vars: []const Var) ![]const u8 {
        var text: std.Io.Writer.Allocating = .init(g.a);
        for (vars, 0..) |v, i| try text.writer.print("{s}{s}: {s}", .{ if (i == 0) "" else ", ", v.name, v.ty.name() });
        return text.written();
    }

    /// Up to `max` distinct variables of `scope`, satisfying `allowed`.
    fn heads(g: *Generator, scope: []const Var, max: usize, allowed: []const Ty) ![]Var {
        return g.headsOf(scope, max, allowed, false);
    }

    /// Instance-domain keys: variables bound by calls.
    fn domainKeys(g: *Generator, scope: []const Var, max: usize) ![]Var {
        return g.headsOf(scope, max, &.{ .u8, .u32, .u64, .u128, .i32, .i64, .string, .bool }, true);
    }

    fn headsOf(g: *Generator, scope: []const Var, max: usize, allowed: []const Ty, called: bool) ![]Var {
        var chosen: std.ArrayList(Var) = .empty;
        const want = g.draw(max + 1);
        var attempts: usize = 0;
        while (chosen.items.len < want and attempts < 8) : (attempts += 1) {
            if (scope.len == 0) break;
            const v = scope[@intCast(g.draw(scope.len))];
            if (std.mem.indexOfScalar(Ty, allowed, v.ty) == null or (called and !v.called)) continue;
            var seen = false;
            for (chosen.items) |c| seen = seen or std.mem.eql(u8, c.name, v.name);
            if (!seen) try chosen.append(g.a, v);
        }
        return chosen.items;
    }

    fn relationName(g: *Generator) ![]const u8 {
        defer g.next_relation += 1;
        return g.print("r{d}", .{g.next_relation});
    }

    /// A literal table. Rows of a type literals do not infer (such as
    /// `u8` or `f32`) are `def t<n> { rows }`, typed by
    /// `def r<n>(c0: u8, ...) { t<n>(c0, ...) }`.
    fn table(g: *Generator, out: Program) !void {
        const name = try g.relationName();
        const arity = 1 + g.draw(3);
        const columns = try g.a.alloc(Ty, arity);
        for (columns, 0..) |*c, i| c.* = if (i == 0 and g.chance(60)) .i64 else g.pickOf(Ty, &.{ .i64, .i64, .f64, .f64, .string, .u8, .u32, .u64, .u128, .i32, .f32, .bool });
        var wrapped = false;
        for (columns) |c| wrapped = wrapped or !c.inferred();
        const rows = g.pickOf(u8, &table_sizes);
        var text: std.Io.Writer.Allocating = .init(g.a);
        try text.writer.print("def {s}{s} {{ ", .{ if (wrapped) "t" else "", if (wrapped) name[1..] else name });
        var written: std.ArrayList([]const u8) = .empty;
        for (0..rows) |i| {
            if (i != 0) try text.writer.writeAll("; ");
            if (written.items.len > 0 and g.chance(15)) {
                try text.writer.writeAll(g.pickOf([]const u8, written.items));
                continue;
            }
            var row: std.Io.Writer.Allocating = .init(g.a);
            if (arity > 1) try row.writer.writeByte('(');
            for (columns, 0..) |ty, c| {
                if (c != 0) try row.writer.writeAll(", ");
                try row.writer.writeAll(try g.rowLiteral(ty, g.chance(if (ty.isFloat()) 80 else 85)));
            }
            if (arity > 1) try row.writer.writeByte(')');
            try written.append(g.a, row.written());
            try text.writer.writeAll(row.written());
        }
        try text.writer.writeAll(" }");
        try out.declaration(text.written(), text.written());
        if (wrapped) {
            const names = try g.a.alloc([]const u8, arity);
            for (names, 0..) |*n, i| n.* = try g.print("c{d}", .{i});
            const args = try std.mem.join(g.a, ", ", names);
            const typing = try g.print("def {s}({s}) {{ t{s}({s}) }}", .{ name, try g.typedHead(names, columns), name[1..], args });
            try out.declaration(typing, typing);
        }
        try g.relations.append(g.a, .{ .name = name, .columns = columns, .keys = arity });
    }

    /// `def r(heads) { exists others { body } }`.
    fn rule(g: *Generator, out: Program) !void {
        var scope: Scope = .empty;
        const body = try g.conjunction(&scope, .{ .depth = 2 });
        const chosen = try g.heads(scope.items, 3, &Ty.all);
        try g.define(out, try g.relationName(), chosen, scope.items, body);
    }

    fn define(g: *Generator, out: Program, name: []const u8, chosen: []const Var, scope: []const Var, body: Node) !void {
        const names = try g.a.alloc([]const u8, chosen.len);
        const columns = try g.a.alloc(Ty, chosen.len);
        for (chosen, names, columns) |v, *n, *c| {
            n.* = v.name;
            c.* = v.ty;
        }
        const full = try g.quantified(scope, names, body);
        try out.formula(try g.print("def {s}({s}) {{ ", .{ name, try g.typedHead(names, columns) }), full, " }");
        try g.relations.append(g.a, .{ .name = name, .columns = columns, .keys = columns.len });
        for (names, columns) |n, ty| if (ty == .f64) try g.head_columns.append(g.a, .{ .name = n, .symbolic = false });
    }

    /// A base rule and a step reading the relation positively; values come
    /// only from calls, so the fixpoint is finite.
    fn recursive(g: *Generator, out: Program) !void {
        const name = try g.relationName();
        var scope: Scope = .empty;
        const base = try g.conjunction(&scope, .{ .depth = 1, .values = false });
        const chosen = try g.heads(scope.items, 2, &Ty.all);
        if (chosen.len == 0) return;
        try g.define(out, name, chosen, scope.items, base);
        const self = g.relations.items[g.relations.items.len - 1];
        var step_scope: Scope = .empty;
        const first = try g.call(&step_scope, self);
        const rest = try g.conjunction(&step_scope, .{ .depth = 1, .values = false, .excluded = name });
        var items: std.ArrayList(Node) = .empty;
        try items.append(g.a, first);
        try items.appendSlice(g.a, rest.conj);
        // The step's head: one variable per column, of the column's type.
        const step_heads = try g.a.alloc([]const u8, self.columns.len);
        for (step_heads, self.columns) |*h, ty| h.* = g.varOf(step_scope.items, ty) orelse return;
        for (step_heads, 0..) |h, i| for (step_heads[0..i]) |p| if (std.mem.eql(u8, h, p)) return;
        const full = try g.quantified(step_scope.items, step_heads, .{ .conj = items.items });
        try out.formula(try g.print("def {s}({s}) {{ ", .{ name, try g.typedHead(step_heads, self.columns) }), full, " }");
    }

    /// An expectation: false instances are reported before solving. With keys it
    /// is `domain implies condition`, the condition a conjunction that may
    /// read the keys; without, a formula that holds or does not.
    fn dataRequirement(g: *Generator, out: Program, index: usize) !void {
        var scope: Scope = .empty;
        const body = try g.conjunction(&scope, .{ .depth = 2, .disjunction = false, .negation = false });
        const keys = try g.domainKeys(scope.items, 2);
        const names = try g.a.alloc([]const u8, keys.len);
        for (keys, names) |k, *n| n.* = k.name;
        const full = try g.quantified(scope.items, names, body);
        if (keys.len == 0) return out.formula(try g.print("expect d{d} {{ ", .{index}), full, " }");
        var then_scope: Scope = .empty;
        try then_scope.appendSlice(g.a, keys);
        const then = try g.conjunction(&then_scope, .{ .depth = 2, .disjunction = false, .negation = false });
        try out.implication(try g.print("expect d{d}({s}) {{ ", .{ index, try g.typedVars(keys) }), full, try g.quantified(then_scope.items, names, then), " }");
    }

    /// `var q(keys) -> (v: kind, ...) { domain and bounds }`.
    fn decision(g: *Generator, out: Program, index: usize) !?Relation {
        var scope: Scope = .empty;
        // Tests on data select the decision's keys, as in a `def` (engine
        // and spec agree).
        const domain = try g.conjunction(&scope, .{ .depth = 1, .values = false, .aggregates = false, .disjunction = false });
        const keys = try g.domainKeys(scope.items, 2);
        const values = 1 + g.draw(2);
        const name = try g.print("q{d}", .{index});
        var items: std.ArrayList(Node) = .empty;
        try items.appendSlice(g.a, domain.conj);
        var declared: std.ArrayList([]const u8) = .empty;
        var value_names: std.ArrayList([]const u8) = .empty;
        for (0..values) |i| {
            const v = try g.print("v{d}", .{i});
            const kind = g.pickOf([]const u8, &.{ "real", "integer", "binary" });
            try declared.append(g.a, try g.print("{s}: {s}", .{ v, kind }));
            try value_names.append(g.a, v);
            if (g.chance(60)) try items.append(g.a, .{ .cmp = .{ .lhs = v, .op = ">=", .rhs = try g.literal(.f64, true) } });
            if (g.chance(50)) {
                // A bound's data side may have any numeric type.
                const limit = if (g.chance(50)) g.numericVar(scope.items) orelse try g.literal(.f64, true) else try g.literal(.f64, true);
                try items.append(g.a, .{ .cmp = .{ .lhs = v, .op = "<=", .rhs = limit } });
            }
        }
        const key_names = try g.a.alloc([]const u8, keys.len);
        for (keys, key_names) |k, *n| n.* = k.name;
        const body = try g.quantified(scope.items, key_names, .{ .conj = items.items });
        // A decision without keys has no parentheses: `var q -> (v: real)`.
        const head = if (keys.len == 0) name else try g.print("{s}({s})", .{ name, try g.typedVars(keys) });
        try out.formula(try g.print("var {s} -> ({s}) {{ ", .{ head, try std.mem.join(g.a, ", ", declared.items) }), body, " }");
        const columns = try g.a.alloc(Ty, keys.len + values);
        for (columns, 0..) |*c, i| c.* = if (i < keys.len) keys[i].ty else .f64;
        const r: Relation = .{ .name = name, .columns = columns, .keys = keys.len, .decision = true };
        try g.relations.append(g.a, r);
        return r;
    }

    /// A call of decision relation `q`: keys join `scope` or bind fresh
    /// variables (keys bound by a decision call); one decision value is
    /// returned, the others are `_`.
    fn decisionCall(g: *Generator, scope: *Scope, q: Relation) !struct { node: Node, value: []const u8 } {
        var args: std.ArrayList([]const u8) = .empty;
        for (q.columns[0..q.keys]) |ty| {
            if (g.chance(75)) if (g.varOf(scope.items, ty)) |v| {
                try args.append(g.a, v);
                continue;
            };
            const name = try g.fresh();
            try scope.append(g.a, .{ .name = name, .ty = ty, .called = true });
            try args.append(g.a, name);
        }
        const chosen = q.keys + @as(usize, @intCast(g.draw(q.columns.len - q.keys)));
        var value: []const u8 = undefined;
        for (q.keys..q.columns.len) |i| {
            if (i == chosen) {
                value = try g.fresh();
                try args.append(g.a, value);
            } else try args.append(g.a, "_");
        }
        return .{ .node = .{ .leaf = try g.print("{s}({s})", .{ q.name, try std.mem.join(g.a, ", ", args.items) }) }, .value = value };
    }

    /// A `def` whose value column depends on decisions:
    /// an alias of a value of `sources` (decisions or earlier symbolic
    /// definitions), or a sum of their values grouped by data keys, possibly
    /// united with a branch of constants for the same keys. Requirements and
    /// the objective read it like a decision.
    fn symbolicDef(g: *Generator, out: Program, sources: []const Relation, index: usize) !Relation {
        const name = try g.print("s{d}", .{index});
        const q = g.pickOf(Relation, sources);
        var keys: []const Var = undefined;
        var value: []const u8 = undefined;
        if (g.chance(30)) {
            // `def s(keys, v: f64) { q(keys, v, _) }`.
            var scope: Scope = .empty;
            const c = try g.decisionCall(&scope, q);
            keys = scope.items;
            value = c.value;
            try out.formula(try g.print("def {s}({s}{s}{s}: f64) {{ ", .{ name, try g.typedVars(keys), if (keys.len == 0) "" else ", ", value }), c.node, " }");
        } else {
            // `def s(keys, t: f64) { domain and t = sum { term for locals, v where q(..., v) } }`.
            var scope: Scope = .empty;
            var domain: ?Node = null;
            if (g.chance(75)) domain = try g.conjunction(&scope, .{ .depth = 1, .disjunction = false, .negation = false });
            keys = try g.domainKeys(scope.items, 2);
            const names = try g.a.alloc([]const u8, keys.len);
            for (keys, names) |k, *n| n.* = k.name;
            var inner: Scope = .empty;
            try inner.appendSlice(g.a, keys);
            var parts: std.ArrayList(Node) = .empty;
            if (g.chance(30)) {
                const extra = try g.conjunction(&inner, .{ .depth = 0, .values = false, .aggregates = false, .disjunction = false, .negation = false });
                try parts.appendSlice(g.a, extra.conj);
            }
            const c = try g.decisionCall(&inner, q);
            try parts.append(g.a, c.node);
            const locals = try g.a.alloc([]const u8, inner.items.len - keys.len + 1);
            for (inner.items[keys.len..], 0..) |v, i| locals[i] = v.name;
            locals[locals.len - 1] = c.value;
            value = try g.fresh();
            // The decision value `v` is a variable of the sum, but not part
            // of a contribution's identity (it is the value of its keys).
            const sum: Node = .{ .reducer = .{ .result = value, .kind = "sum", .value = try g.term(inner.items, c.value), .vars = locals, .body = try g.node(.{ .conj = parts.items }) } };
            var conj: std.ArrayList(Node) = .empty;
            const keyed = if (domain) |d| try g.quantified(scope.items, names, d) else null;
            if (keyed) |d| try conj.append(g.a, d);
            try conj.append(g.a, sum);
            const head = try g.print("def {s}({s}{s}", .{ name, try g.typedVars(keys), if (keys.len == 0) "" else ", " });
            try out.formula(try g.print("{s}{s}: f64) {{ ", .{ head, value }), .{ .conj = conj.items }, " }");
            if (keyed != null and keys.len > 0 and g.chance(20)) {
                // A branch of data: the union's column stays symbolic.
                const constant = try g.fresh();
                const branch: Node = .{ .conj = try g.a.dupe(Node, &.{ keyed.?, .{ .cmp = .{ .lhs = constant, .op = "=", .rhs = try g.literal(.f64, true) } } }) };
                try out.formula(try g.print("{s}{s}: f64) {{ ", .{ head, constant }), branch, " }");
                try g.head_columns.append(g.a, .{ .name = constant, .symbolic = true });
            }
        }
        try g.head_columns.append(g.a, .{ .name = value, .symbolic = true });
        const columns = try g.a.alloc(Ty, keys.len + 1);
        for (keys, columns[0..keys.len]) |k, *c| c.* = k.ty;
        columns[keys.len] = .f64;
        const r: Relation = .{ .name = name, .columns = columns, .keys = keys.len, .decision = true };
        try g.relations.append(g.a, r);
        return r;
    }

    /// `coefficient * v` with a float coefficient from `scope` or a literal,
    /// possibly dividing by data that may be zero.
    fn term(g: *Generator, scope: []const Var, value: []const u8) ![]const u8 {
        const coefficient = if (g.chance(50)) g.varOf(scope, .f64) orelse try g.literal(.f64, true) else try g.literal(.f64, true);
        return switch (g.draw(4)) {
            0 => value,
            1 => g.print("{s} * {s}", .{ coefficient, value }),
            2 => g.print("{s} / {s}", .{ value, coefficient }),
            else => g.print("{s} * {s} + {s}", .{ value, coefficient, try g.expr(scope, .f64, 1) }),
        };
    }

    /// `q(k, ..., _)`: the keys of decision relation `q`, no decision value
    /// read. Keys join `scope` or bind fresh variables.
    fn keysCall(g: *Generator, scope: *Scope, q: Relation) !Node {
        assert(q.decision and q.keys > 0);
        var args: std.ArrayList([]const u8) = .empty;
        try args.ensureTotalCapacity(g.a, q.columns.len);
        for (q.columns[0..q.keys]) |ty| {
            if (g.chance(40)) if (g.varOf(scope.items, ty)) |v| {
                args.appendAssumeCapacity(v);
                continue;
            };
            const name = try g.fresh();
            try scope.append(g.a, .{ .name = name, .ty = ty, .called = true });
            args.appendAssumeCapacity(name);
        }
        for (q.keys..q.columns.len) |_| args.appendAssumeCapacity("_");
        return .{ .leaf = try g.print("{s}({s})", .{ q.name, try std.mem.join(g.a, ", ", args.items) }) };
    }

    fn namesOf(g: *Generator, vars: []const Var) ![]const []const u8 {
        const names = try g.a.alloc([]const u8, vars.len);
        for (vars, names) |v, *n| n.* = v.name;
        return names;
    }

    /// A requirement's constraint for one instance, `keys` in scope: a
    /// pointwise row or a sum over values of `q`. Data it reads beside the
    /// decision is asserted, not selected: an instance without such a row is
    /// false. Everything it binds is quantified (fresh names, so nothing
    /// shadows a key).
    fn constraint(g: *Generator, keys: []const Var, q: Relation) !Node {
        var scope: Scope = .empty;
        try scope.appendSlice(g.a, keys);
        const names = try g.namesOf(keys);
        if (g.chance(55)) {
            // A pointwise row; its coefficients come from keys or from data
            // read here (shallow: the selecting part has the depth).
            var items: std.ArrayList(Node) = .empty;
            if (g.chance(50)) {
                const data = try g.conjunction(&scope, .{ .depth = 0, .disjunction = false, .negation = false });
                try items.appendSlice(g.a, data.conj);
            }
            var partial = false;
            for (items.items) |item| partial = partial or try g.isPartial(item);
            const c = try g.decisionCall(&scope, q);
            try items.append(g.a, c.node);
            // Decision arithmetic is total except division (by zero data);
            // the right side is data.
            const rhs = if (partial) try g.literal(.f64, true) else try g.expr(scope.items, .f64, 1);
            const lhs = if (partial) try g.print("{s} * {s}", .{ try g.literal(.f64, true), c.value }) else try g.term(scope.items, c.value);
            try items.append(g.a, .{ .cmp = .{ .lhs = lhs, .op = g.pickOf([]const u8, &.{ "<=", ">=", "=" }), .rhs = rhs } });
            try scope.append(g.a, .{ .name = c.value, .ty = .f64 });
            return g.quantified(scope.items, names, .{ .conj = items.items });
        }
        // A sum over decisions, grouped by the requirement's keys.
        var parts: std.ArrayList(Node) = .empty;
        if (g.chance(50)) {
            const extra = try g.conjunction(&scope, .{ .depth = 0, .values = false, .aggregates = false, .disjunction = false, .negation = false });
            try parts.appendSlice(g.a, extra.conj);
        }
        const c = try g.decisionCall(&scope, q);
        try parts.append(g.a, c.node);
        const locals = try g.a.alloc([]const u8, scope.items.len - keys.len + 1);
        for (scope.items[keys.len..], 0..) |v, i| locals[i] = v.name;
        locals[locals.len - 1] = c.value;
        const total = try g.fresh();
        const sum: Node = .{ .reducer = .{ .result = total, .kind = "sum", .value = try g.term(scope.items, c.value), .vars = locals, .body = try g.node(.{ .conj = parts.items }) } };
        const bound: Node = .{ .cmp = .{ .lhs = total, .op = g.pickOf([]const u8, &.{ "<=", ">=" }), .rhs = try g.literal(.f64, true) } };
        return .{ .exists = .{ .vars = try g.a.dupe([]const u8, &.{total}), .body = try g.node(.{ .conj = try g.a.dupe(Node, &.{ sum, bound }) }) } };
    }

    /// A requirement: one chain states its instances, then the constraint
    /// (`constraint`) holds for each. The chain's selecting parts read data
    /// like a rule's body, or the keys of a decision; they bind every key.
    ///
    /// - no chain: one instance;
    /// - `forall k in r { [guard implies] constraint }`;
    /// - `selecting implies constraint`, keys in the head (none: one instance
    ///   if the antecedent holds);
    /// - `forall keys where selecting { constraint }` (keys of any type);
    /// - either of the last two with a nested `forall` binding more keys.
    fn requirement(g: *Generator, out: Program, decisions: []const Relation, index: usize) !void {
        const q = g.pickOf(Relation, decisions);
        const name = try g.print("c{d}", .{index});
        if (g.chance(12)) return out.formula(try g.print("require {s}{s} {{ ", .{ name, if (g.chance(50)) "()" else "" }), try g.constraint(&.{}, q), " }");
        if (g.chance(15)) if (g.pickRelation(.{ .depth = 0 }, true)) |r| {
            const key: Var = .{ .name = try g.fresh(), .ty = r.columns[0] };
            var body = try g.constraint(&.{key}, q);
            if (g.chance(30)) {
                // A guard on the key: instances it fails are not instances.
                var guard_scope: Scope = .empty;
                try guard_scope.append(g.a, key);
                const guard = try g.conjunction(&guard_scope, .{ .depth = 0 });
                const guarded = try g.node(body);
                body = .{ .implies = .{ try g.node(try g.quantified(guard_scope.items, &.{key.name}, guard)), guarded } };
            }
            return out.formula(try g.print("require {s} {{ ", .{name}), .{ .forall = .{ .variable = key.name, .relation = r.name, .body = try g.node(body) } }, " }");
        };

        // The selecting part: data, the keys of the decision, or both.
        var scope: Scope = .empty;
        var items: std.ArrayList(Node) = .empty;
        if (g.chance(75)) {
            const data = try g.conjunction(&scope, .{ .depth = 1 });
            try items.appendSlice(g.a, data.conj);
        }
        if (q.keys > 0 and (items.items.len == 0 or g.chance(35))) try items.append(g.a, try g.keysCall(&scope, q));
        if (items.items.len == 0) return out.formula(try g.print("require {s} {{ ", .{name}), try g.constraint(&.{}, q), " }");
        const headed = g.chance(60);
        const keys = if (headed) try g.domainKeys(scope.items, 2) else try g.headsOf(scope.items, 2, &Ty.all, true);
        const names = try g.namesOf(keys);
        const selecting = try g.quantified(scope.items, names, .{ .conj = items.items });
        if (keys.len == 0) {
            // One instance if the antecedent holds, none otherwise.
            return out.implication(try g.print("require {s}{s} {{ ", .{ name, if (g.chance(50)) "()" else "" }), selecting, try g.constraint(&.{}, q), " }");
        }

        // A nested `forall` binds more keys, after the outer ones.
        var all: std.ArrayList(Var) = .empty;
        try all.appendSlice(g.a, keys);
        var link: ?Node = null;
        if (g.chance(25)) {
            const unary = if (g.chance(40)) g.pickRelation(.{ .depth = 0 }, true) else null;
            if (unary) |r| {
                const key: Var = .{ .name = try g.fresh(), .ty = r.columns[0] };
                try all.append(g.a, key);
                link = .{ .forall = .{ .variable = key.name, .relation = r.name, .body = undefined } };
            } else {
                var inner: Scope = .empty;
                try inner.appendSlice(g.a, keys);
                const narrowing = try g.conjunction(&inner, .{ .depth = 0 });
                var more: std.ArrayList(Var) = .empty;
                for (inner.items[keys.len..]) |v| if (v.called and more.items.len < 2 and (more.items.len == 0 or g.chance(50))) try more.append(g.a, v);
                // The selecting parts of a chain are one conjunction: at
                // most one of them is partial (`conjunction`).
                const both_partial = try g.isPartial(selecting) and try g.isPartial(narrowing);
                if (more.items.len > 0 and !both_partial) {
                    try all.appendSlice(g.a, more.items);
                    link = .{ .forall_where = .{ .vars = try g.namesOf(more.items), .filter = try g.node(try g.quantified(inner.items, try g.namesOf(all.items), narrowing)), .body = undefined } };
                }
            }
        }
        const row = try g.node(try g.constraint(all.items, q));
        const body: Node = if (link) |l| switch (l) {
            .forall => |f| .{ .forall = .{ .variable = f.variable, .relation = f.relation, .body = row } },
            .forall_where => |f| .{ .forall_where = .{ .vars = f.vars, .filter = f.filter, .body = row } },
            else => unreachable,
        } else row.*;
        if (headed) return out.implication(try g.print("require {s}({s}) {{ ", .{ name, try g.typedVars(keys) }), selecting, body, " }");
        try out.formula(try g.print("require {s} {{ ", .{name}), .{ .forall_where = .{ .vars = names, .filter = try g.node(selecting), .body = try g.node(body) } }, " }");
    }

    fn objective(g: *Generator, out: Program, decisions: []const Relation) !void {
        var scope: Scope = .empty;
        var parts: std.ArrayList(Node) = .empty;
        if (g.chance(50)) {
            const domain = try g.conjunction(&scope, .{ .depth = 0, .values = false, .aggregates = false, .disjunction = false });
            try parts.appendSlice(g.a, domain.conj);
        }
        const c = try g.decisionCall(&scope, g.pickOf(Relation, decisions));
        try parts.append(g.a, c.node);
        const locals = try g.a.alloc([]const u8, scope.items.len + 1);
        for (scope.items, 0..) |v, i| locals[i] = v.name;
        locals[locals.len - 1] = c.value;
        const body: Node = .{ .reducer = .{ .result = "t", .kind = "sum", .value = try g.term(scope.items, c.value), .vars = locals, .body = try g.node(.{ .conj = parts.items }) } };
        // An objective is a term: it reads the value a relation computes.
        try out.formula("def oValue(t: f64) { ", body, if (g.chance(50)) " } minimize o { oValue[] }" else " } maximize o { oValue[] }");
    }
};

/// The program's text and its variant (reversed rendering), one declaration
/// per line.
const Program = struct {
    out: *std.Io.Writer,
    alt: *std.Io.Writer,

    fn declaration(p: Program, text: []const u8, alt: []const u8) !void {
        try p.out.print("{s}\n", .{text});
        try p.alt.print("{s}\n", .{alt});
    }

    /// `head a implies b tail`, on one line: declarations are reordered by line.
    fn implication(p: Program, head: []const u8, a: Node, b: Node, tail: []const u8) !void {
        for ([_]*std.Io.Writer{ p.out, p.alt }, [_]bool{ false, true }) |w, alt| {
            try w.writeAll(head);
            try a.render(w, alt);
            try w.writeAll(" implies ");
            try b.render(w, alt);
            try w.print("{s}\n", .{tail});
        }
    }

    fn formula(p: Program, head: []const u8, body: Node, tail: []const u8) !void {
        try p.out.writeAll(head);
        try body.render(p.out, false);
        try p.out.print("{s}\n", .{tail});
        try p.alt.writeAll(head);
        try body.render(p.alt, true);
        try p.alt.print("{s}\n", .{tail});
    }
};

/// Writes one program to `out` and an equivalent rendering to `alt`.
/// Returns the program's `f64` head columns (owned by `a`).
pub fn generate(a: Allocator, smith: *Smith, out: *std.Io.Writer, alt: *std.Io.Writer) ![]const Column {
    var g: Generator = .{ .smith = smith, .a = a };
    const program: Program = .{ .out = out, .alt = alt };
    // Every aggregate the templates use, imported once.
    try out.writeAll("use std::{sum, count, min, max, avg, argmin, argmax, median, quantile, stddev, stringAgg};\n");
    try alt.writeAll("use std::{sum, count, min, max, avg, argmin, argmax, median, quantile, stddev, stringAgg};\n");
    const tables = 2 + g.draw(3);
    for (0..tables) |_| try g.table(program);
    const rules = 1 + g.draw(5);
    for (0..rules) |_| if (g.chance(20)) try g.recursive(program) else try g.rule(program);
    if (g.chance(40)) try g.dataRequirement(program, 0);
    if (g.chance(55)) {
        var decisions: std.ArrayList(Relation) = .empty;
        const count = 1 + g.draw(2);
        for (0..count) |i| if (try g.decision(program, i)) |q| try decisions.append(a, q);
        if (decisions.items.len == 0) return g.head_columns.items;
        const symbolic = g.draw(3);
        for (0..symbolic) |i| {
            const r = try g.symbolicDef(program, decisions.items, i);
            try decisions.append(a, r);
        }
        const requirements = 1 + g.draw(3);
        for (0..requirements) |i| try g.requirement(program, decisions.items, i);
        if (g.chance(60)) try g.objective(program, decisions.items);
    }
    return g.head_columns.items;
}

/// Analysis infers that exactly the `symbolic` columns of `columns` depend
/// on decisions; otherwise a description of the disagreement (owned by `a`).
/// Programs analysis rejects are left to `differential.compare` (skipped
/// there).
fn checkDependencies(a: Allocator, source: [:0]const u8, columns: []const Column) !?[]const u8 {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    if (tree.errors.items.len != 0) return null;
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    if (air.diagnostics.len != 0) return null;
    for (air.definitions) |definition| {
        const relation = air.relations[definition.relation];
        // A relation inlined at its calls has no columns of its own.
        if (relation.symbolic.len != definition.parameters.len) continue;
        for (definition.parameters, relation.symbolic) |parameter, inferred| {
            const name = switch (air.instructions[parameter].data) {
                .arg => |text| text,
                else => continue,
            };
            for (columns) |column| {
                if (!std.mem.eql(u8, column.name, name) or column.symbolic == inferred) continue;
                return try std.fmt.allocPrint(a, "'{s}' of '{s}' is generated {s} a decision but inferred {s} one\n{s}", .{ name, relation.name, if (column.symbolic) "from" else "without", if (inferred) "to depend on" else "not to depend on", source });
            }
        }
    }
    return null;
}

pub const Counts = struct {
    matched: usize = 0,
    unsupported: usize = 0,
    rejected: usize = 0,
    skipped: usize = 0,
    timeouts: usize = 0,
};

const default_options: differential.Options = .{ .oracle_timeout_ms = 10_000 };

fn verbose() bool {
    return std.process.Environ.containsConstant(std.testing.environ, "FUZZ_VERBOSE");
}

pub fn one(counts: *Counts, smith: *Smith) !void {
    const gpa = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var out: std.Io.Writer.Allocating = .init(a);
    var alt: std.Io.Writer.Allocating = .init(a);
    const columns = try generate(a, smith, &out.writer, &alt.writer);
    const source = try a.dupeSentinel(u8, out.written(), 0);
    if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_SHOW")) std.debug.print("--- program\n{s}\n", .{source});
    const options = default_options;
    if (try checkDependencies(a, source, columns)) |problem| {
        std.debug.print("{s}\n", .{problem});
        return error.DependencyMismatch;
    }
    const original = try differential.compare(gpa, source, options);
    defer if (original == .matched) gpa.free(original.matched);
    switch (original) {
        .matched => counts.matched += 1,
        .unsupported => counts.unsupported += 1,
        .rejected => counts.rejected += 1,
        .skipped => |reason| {
            if (std.mem.eql(u8, reason, "oracle timeout")) counts.timeouts += 1 else counts.skipped += 1;
            if (verbose()) std.debug.print("skipped ({s}):\n{s}\n", .{ reason, source });
            return;
        },
    }
    const rewritten = try differential_fuzz.variant(a, alt.written());
    const other = try differential.compare(gpa, rewritten, options);
    defer if (other == .matched) gpa.free(other.matched);
    if (other == .skipped and std.mem.eql(u8, other.skipped, "oracle timeout")) return;
    // Rejections compare by class: which check rejects a model the engine
    // cannot ground may depend on the plan, and so on the written order.
    const same = class(original) == class(other) and
        (original != .matched or std.mem.eql(u8, try differential_fuzz.normalized(a, original.matched), try differential_fuzz.normalized(a, other.matched)));
    if (!same) {
        std.debug.print("metamorphic variant disagrees ({s} vs {s})\noriginal:\n{s}\nvariant:\n{s}\n", .{ describe(original), describe(other), source, rewritten });
        if (original == .matched and other == .matched) try std.testing.expectEqualStrings(try differential_fuzz.normalized(a, original.matched), try differential_fuzz.normalized(a, other.matched));
        return error.MetamorphicMismatch;
    }
}

fn class(outcome: differential.Outcome) enum { matched, rejected, skipped } {
    return switch (outcome) {
        .matched => .matched,
        .unsupported, .rejected => .rejected,
        .skipped => .skipped,
    };
}

fn describe(outcome: differential.Outcome) []const u8 {
    return switch (outcome) {
        .matched => "matched",
        .unsupported => "unsupported",
        .rejected, .skipped => |reason| reason,
    };
}

fn target(_: void, smith: *Smith) !void {
    var counts: Counts = .{};
    try one(&counts, smith);
}

test "fuzz grammar differential" {
    try std.testing.fuzz({}, target, .{});
}

test "grammar fuzz deterministic programs" {
    var random = std.Random.DefaultPrng.init(0x6772616d6d6172);
    var bytes: [8192]u8 = undefined;
    var counts: Counts = .{};
    const programs: usize = 10;
    for (0..programs) |_| {
        random.random().bytes(&bytes);
        var smith: Smith = .{ .in = &bytes };
        try one(&counts, &smith);
    }
    if (verbose()) std.debug.print("grammar fuzz: {d} matched, {d} unsupported, {d} rejected, {d} skipped, {d} oracle timeouts of {d}\n", .{ counts.matched, counts.unsupported, counts.rejected, counts.skipped, counts.timeouts, programs });
    // Most programs must reach a real comparison, or the generator has drifted.
    try std.testing.expect(counts.matched * 2 >= programs);
}

test "grammar dependency check compares generated and inferred decision dependencies" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const source =
        \\use std::{sum};
        \\def r0 { 1; 2 }
        \\def r1(x0: i64, x1: f64) { r0(x0) and x1 = 0.5 }
        \\var q0(x2: i64) -> (v0: real) { r0(x2) and v0 >= 0.0 }
        \\def s0(x3: i64, x4: f64) { r0(x3) and x4 = sum { 2.0 * x5 for x5 where q0(x3, x5) } }
        \\require c0 { forall x6 where s0(x6, _) { exists x7 { s0(x6, x7) and x7 <= 4.0 } } }
        \\minimize o { sum { x9 for x8, x9 where s0(x8, x9) } }
        \\
    ;
    try std.testing.expectEqual(null, try checkDependencies(a, source, &.{ .{ .name = "x4", .symbolic = true }, .{ .name = "x1", .symbolic = false } }));
    const missed = (try checkDependencies(a, source, &.{.{ .name = "x4", .symbolic = false }})).?;
    try std.testing.expect(std.mem.startsWith(u8, missed, "'x4' of 's0' is generated without a decision but inferred to depend on one"));
}

test "grammar programs render a reversed variant" {
    const a = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    const body: Node = .{ .conj = &.{
        .{ .leaf = "r0(x0)" },
        .{ .cmp = .{ .lhs = "x0", .op = "<", .rhs = "3" } },
        .{ .disj = .{ &.{ .leaf = "r1(x0)" }, &.{ .not = &.{ .leaf = "r2(x0)" } } } },
    } };
    var out: std.Io.Writer.Allocating = .init(arena.allocator());
    try body.render(&out.writer, false);
    try out.writer.writeByte('\n');
    try body.render(&out.writer, true);
    try snaptest.snap(@src(),
        \\r0(x0) and x0 < 3 and (r1(x0) or not (r2(x0)))
        \\(not (r2(x0)) or r1(x0)) and 3 > x0 and r0(x0)
    ).diff(out.written());
}

// Triage: `GRAMMAR_PROGRAMS=<file>` checks each program of the file
// (separated by lines `=====`) and prints its outcome.
test "grammar fuzz checks programs from a file" {
    const path = std.process.Environ.getAlloc(std.testing.environ, std.testing.allocator, "GRAMMAR_PROGRAMS") catch return;
    defer std.testing.allocator.free(path);
    const io = std.testing.io;
    const text = try std.Io.Dir.cwd().readFileAlloc(io, path, std.testing.allocator, .unlimited);
    defer std.testing.allocator.free(text);
    var it = std.mem.splitSequence(u8, text, "\n=====\n");
    while (it.next()) |program| {
        const source = try std.testing.allocator.dupeSentinel(u8, std.mem.trim(u8, program, "\n"), 0);
        defer std.testing.allocator.free(source);
        const outcome = differential.compare(std.testing.allocator, source, default_options) catch |e| {
            std.debug.print("outcome: error {t}\n", .{e});
            continue;
        };
        switch (outcome) {
            .matched => |m| {
                std.debug.print("outcome: matched\n", .{});
                std.testing.allocator.free(m);
            },
            .unsupported => std.debug.print("outcome: unsupported\n", .{}),
            .rejected => |r| std.debug.print("outcome: rejected {s}\n", .{r}),
            .skipped => |r| std.debug.print("outcome: skipped {s}\n", .{r}),
        }
    }
}

// Triage: `GRAMMAR_REPLAY=<file>` regenerates the program of a saved fuzz
// input (such as `.zig-cache/f/crash`), prints it, and checks it.
test "grammar fuzz replays a saved input" {
    const path = std.process.Environ.getAlloc(std.testing.environ, std.testing.allocator, "GRAMMAR_REPLAY") catch return;
    defer std.testing.allocator.free(path);
    const io = std.testing.io;
    const bytes = try std.Io.Dir.cwd().readFileAlloc(io, path, std.testing.allocator, .unlimited);
    defer std.testing.allocator.free(bytes);
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var smith: Smith = .{ .in = bytes };
    var out: std.Io.Writer.Allocating = .init(arena.allocator());
    var alt: std.Io.Writer.Allocating = .init(arena.allocator());
    _ = try generate(arena.allocator(), &smith, &out.writer, &alt.writer);
    std.debug.print("replayed program:\n{s}\n", .{out.written()});
    var again: Smith = .{ .in = bytes };
    var counts: Counts = .{};
    try one(&counts, &again);
}
