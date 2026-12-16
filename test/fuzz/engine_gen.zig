//! Program generator for `engine_fuzz.zig`: random, well-typed Mica programs
//! built to stress the engine rather than to cover the Lean semantics.
//!
//! A program has data tables, derived relations and sometimes a model:
//! - tables of 1 to 90 columns and up to 400 rows of every scalar type, read
//!   either from literal rows (`define raw_t { ... }` and a typed reader) or
//!   from a CSV file (`@"csv://t"`);
//! - derived relations of random joins (sometimes 10 to 80 atoms over a few
//!   shared variables), comparisons, arithmetic, negation, disjunction,
//!   aggregates (anchored or global), `forall`, nested `exists`/`not exists`
//!   up to depth 8, heads as wide as the body, unions of several rules,
//!   recursion, long chains of relations, and modules;
//! - `insert` and `remove` changes of tables, derived and recursive
//!   relations (applied after the changed relation's fixed point), and
//!   `update`s of tables keyed on their first column;
//! - decisions with requirements, decision-dependent defs (aggregates,
//!   wrappers, unions tagged by data, sums of aggregates) and an objective of
//!   up to 90 summands. A requirement states its instances with a chain (a
//!   scalar `implies`, `forall keys where`, `forall key in`, nested
//!   `forall`s, or none for a single instance), selected by data or by the
//!   keys of a decision; data its constraint reads is asserted.
//! Variables carry their types (`Ty`), so heads are written typed.
//!
//! Every program comes with a variant that must mean the same: declarations
//! in reverse order, every conjunction reversed, comparisons flipped,
//! commutative operands swapped, requirement chains stated in another form
//! with the same keys, and each table read from the other
//! representation (literal rows or the CSV file). The variant's `raw_`
//! relations are internal and not compared.
//!
//! Memory: everything lives in the caller's arena.
const std = @import("std");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Smith = std.testing.Smith;

pub const Ty = enum {
    i64,
    i32,
    u8,
    u32,
    u64,
    u128,
    f32,
    f64,
    string,
    bool,
    /// A decision-dependent value: neither compared, joined, nor written.
    symbolic,

    fn numeric(t: Ty) bool {
        return switch (t) {
            .i64, .i32, .u8, .u32, .u64, .u128, .f32, .f64 => true,
            else => false,
        };
    }

    fn float(t: Ty) bool {
        return t == .f32 or t == .f64;
    }

    fn ordered(t: Ty) bool {
        return t.numeric() or t == .string;
    }
};

/// Every scalar type, `i64`, `f64` and `string` more often.
const data_types = [_]Ty{ .i64, .i64, .i64, .i32, .u8, .u32, .u64, .u128, .f32, .f64, .f64, .string, .string, .bool };
const numeric_types = [_]Ty{ .i64, .i32, .u8, .u32, .u64, .u128, .f32, .f64 };

pub const CsvFile = struct { name: []const u8, text: []const u8 };

pub const Program = struct {
    source: [:0]const u8,
    variant: [:0]const u8,
    /// Every table as a CSV file (`csv://<name>`); each version reads some.
    files: []const CsvFile,
};

/// Text of the program and of its variant.
const Item = struct { o: []const u8, v: []const u8 };

const Rel = struct {
    name: []const u8,
    cols: []const Ty,
    /// Estimated rows, to keep joins from exploding.
    rows: f64,
    /// Column 0 is a `key` with distinct values.
    keyed: bool = false,
};

const Var = struct {
    name: []const u8,
    ty: Ty,
    /// A full positive call supplies a domain for an outer aggregate key.
    group_key: bool = false,
};

const Gen = struct {
    smith: *Smith,
    a: Allocator,
    rels: std.ArrayList(Rel) = .empty,
    /// Relations of decision-dependent values, `name(t: f64)`.
    symbolic: std.ArrayList([]const u8) = .empty,
    decls: std.ArrayList(Item) = .empty,
    files: std.ArrayList(CsvFile) = .empty,
    next_rel: usize = 0,
    next_var: usize = 0,

    fn below(g: *Gen, n: u64) u64 {
        assert(n > 0);
        return g.smith.value(u64) % n;
    }

    fn coin(g: *Gen) bool {
        return g.below(2) == 1;
    }

    /// True about once in `n` draws.
    fn rarely(g: *Gen, n: u64) bool {
        return g.below(n) == 0;
    }

    fn range(g: *Gen, low: u64, high: u64) u64 {
        return low + g.below(high - low + 1);
    }

    fn print(g: *Gen, comptime f: []const u8, args: anytype) ![]const u8 {
        return std.fmt.allocPrint(g.a, f, args);
    }

    fn same(g: *Gen, comptime f: []const u8, args: anytype) !Item {
        const text = try g.print(f, args);
        return .{ .o = text, .v = text };
    }

    fn freshVar(g: *Gen, ty: Ty) !Var {
        g.next_var += 1;
        return .{ .name = try g.print("v{d}", .{g.next_var}), .ty = ty };
    }

    fn relName(g: *Gen, prefix: []const u8) ![]const u8 {
        g.next_rel += 1;
        return g.print("{s}{d}", .{ prefix, g.next_rel });
    }

    /// A value of `ty`: its Mica literal and its CSV cell.
    /// A value as a Mica literal and as a CSV cell.
    const Literal = struct { lit: []const u8, cell: []const u8 };

    fn value(g: *Gen, ty: Ty) !Literal {
        const text: []const u8 = switch (ty) {
            .i64 => if (g.rarely(12)) (if (g.coin()) "9223372036854775807" else "-9223372036854775808") else try g.print("{d}", .{@as(i64, @intCast(g.below(8))) - 2}),
            .i32 => if (g.rarely(12)) (if (g.coin()) "2147483647" else "-2147483648") else try g.print("{d}", .{@as(i64, @intCast(g.below(8))) - 2}),
            .u8 => if (g.rarely(12)) "255" else try g.print("{d}", .{g.below(6)}),
            .u32 => if (g.rarely(12)) "4294967295" else try g.print("{d}", .{g.below(6)}),
            .u64 => if (g.rarely(12)) "18446744073709551615" else try g.print("{d}", .{g.below(6)}),
            .u128 => if (g.rarely(12)) "340282366920938463463374607431768211455" else try g.print("{d}", .{g.below(6)}),
            .f32 => ([_][]const u8{ "0.0", "1.5", "-2.5", "0.1", "3.0", "3.4028234663852886e38", "-0.0", "16777217.0" })[g.below(8)],
            .f64 => ([_][]const u8{ "0.0", "1.5", "-2.5", "0.1", "3.0", "1e300", "-0.0", "2.0" })[g.below(8)],
            .bool => if (g.coin()) "true" else "false",
            .string => {
                const s = ([_][]const u8{ "a", "b", "", "a b", "é", "ab", "Z", "b" })[g.below(8)];
                return .{ .lit = try g.print("\"{s}\"", .{s}), .cell = try g.print("\"{s}\"", .{s}) };
            },
            .symbolic => unreachable,
        };
        return .{ .lit = text, .cell = text };
    }

    fn literal(g: *Gen, ty: Ty) ![]const u8 {
        return (try g.value(ty)).lit;
    }

    fn pickRel(g: *Gen) ?Rel {
        if (g.rels.items.len == 0) return null;
        // Recent relations more often: chains of relations nest deeply.
        const n = g.rels.items.len;
        const i = if (g.coin()) n - 1 - g.below(@min(n, 3)) else g.below(n);
        return g.rels.items[i];
    }

    fn table(g: *Gen) !void {
        const name = try g.relName("t");
        const wide = g.rarely(8);
        const width: usize = if (wide) g.range(20, 90) else g.range(1, 5);
        const rows: usize = if (g.rarely(10)) g.range(50, 400) else g.range(1, 8);
        const cols = try g.a.alloc(Ty, width);
        for (cols) |*c| c.* = data_types[g.below(data_types.len)];
        // A keyed table: distinct values in column 0, an integer or string.
        const keyed = width > 1 and (cols[0] == .i64 or cols[0] == .u32 or cols[0] == .string) and g.rarely(3);
        var raw: std.Io.Writer.Allocating = .init(g.a);
        var csv: std.Io.Writer.Allocating = .init(g.a);
        for (0..width) |c| try csv.writer.print("{s}c{d}", .{ if (c == 0) "" else ",", c });
        try raw.writer.print("define raw_{s} {{ ", .{name});
        // A CSV file may not repeat a line (the connector rejects it), so a
        // row drawn twice is written once, in both forms.
        var seen: std.StringHashMapUnmanaged(void) = .empty;
        try seen.ensureTotalCapacity(g.a, @intCast(rows));
        var line: std.Io.Writer.Allocating = .init(g.a);
        var tuple: std.Io.Writer.Allocating = .init(g.a);
        var written: usize = 0;
        for (0..rows) |r| {
            line.clearRetainingCapacity();
            tuple.clearRetainingCapacity();
            for (cols, 0..) |ty, c| {
                const v = if (keyed and c == 0) try g.distinct(ty, r) else try g.value(ty);
                if (c != 0) {
                    try tuple.writer.writeAll(", ");
                    try line.writer.writeByte(',');
                }
                try tuple.writer.writeAll(v.lit);
                try line.writer.writeAll(v.cell);
            }
            if (seen.contains(line.written())) continue;
            seen.putAssumeCapacity(try g.a.dupe(u8, line.written()), {});
            try csv.writer.writeByte('\n');
            try csv.writer.writeAll(line.written());
            if (written != 0) try raw.writer.writeAll("; ");
            if (width > 1) try raw.writer.writeByte('(');
            try raw.writer.writeAll(tuple.written());
            if (width > 1) try raw.writer.writeByte(')');
            written += 1;
        }
        try raw.writer.writeAll(" }");
        if (g.coin()) try csv.writer.writeByte('\n');
        try g.files.append(g.a, .{ .name = name, .text = csv.written() });

        var head: std.Io.Writer.Allocating = .init(g.a);
        var args: std.Io.Writer.Allocating = .init(g.a);
        for (cols, 0..) |ty, c| {
            try head.writer.print("{s}c{d}: {t}", .{ if (c == 0) "" else if (keyed and c == 1) ") -> (" else ", ", c, ty });
            try args.writer.print("{s}c{d}", .{ if (c == 0) "" else ", ", c });
        }
        const literal_reader = try g.print("{s}\ndefine {s}({s}) {{ ({s}) in raw_{s} }}", .{ raw.written(), name, head.written(), args.written(), name });
        const csv_reader = try g.print("define {s}({s}) {{ @\"csv://{s}\"({s}) }}", .{ name, head.written(), name, args.written() });
        try g.decls.append(g.a, if (g.coin()) .{ .o = literal_reader, .v = csv_reader } else .{ .o = csv_reader, .v = literal_reader });
        try g.rels.append(g.a, .{ .name = name, .cols = cols, .rows = @floatFromInt(rows), .keyed = keyed });
    }

    /// The `r`th of distinct values of `ty` (an integer or string type).
    fn distinct(g: *Gen, ty: Ty, r: usize) !Literal {
        const text = switch (ty) {
            .string => try g.print("\"k{d}\"", .{r}),
            else => try g.print("{d}", .{r}),
        };
        return .{ .lit = text, .cell = text };
    }

    fn domain(g: *Gen) !void {
        const name = try g.relName("d");
        const n = g.range(1, 12);
        try g.decls.append(g.a, try g.same("define {s} {{ 0..{d} }}", .{ name, n }));
        const cols = try g.a.alloc(Ty, 1);
        cols[0] = .i64;
        try g.rels.append(g.a, .{ .name = name, .cols = cols, .rows = @floatFromInt(n) });
    }
};

const comparisons = [_][]const u8{ "=", "!=", "<", "<=", ">", ">=" };

fn flipped(op: []const u8) []const u8 {
    const pairs = [_][2][]const u8{ .{ "<", ">" }, .{ "<=", ">=" }, .{ ">", "<" }, .{ ">=", "<=" } };
    for (pairs) |pair| if (std.mem.eql(u8, op, pair[0])) return pair[1];
    return op;
}

/// The body of one rule under construction: its conjuncts and the
/// variables bound so far (positively, visible to later conjuncts).
const Body = struct {
    g: *Gen,
    vars: std.ArrayList(Var) = .empty,
    /// Variables of the top-level conjunction (quantified unless in the head).
    locals: std.ArrayList(Var) = .empty,
    items: std.ArrayList(Item) = .empty,
    estimate: f64 = 1,
    /// Join many atoms over the variables already bound.
    wide: bool = false,

    fn pick(b: *Body, ty: Ty) ?Var {
        var count: usize = 0;
        for (b.vars.items) |v| count += @intFromBool(v.ty == ty);
        if (count == 0) return null;
        var i = b.g.below(count);
        for (b.vars.items) |v| if (v.ty == ty) {
            if (i == 0) return v;
            i -= 1;
        };
        unreachable;
    }

    fn pickOrdered(b: *Body) ?Var {
        var count: usize = 0;
        for (b.vars.items) |v| count += @intFromBool(v.ty != .symbolic);
        if (count == 0) return null;
        var i = b.g.below(count);
        for (b.vars.items) |v| if (v.ty != .symbolic) {
            if (i == 0) return v;
            i -= 1;
        };
        unreachable;
    }

    fn bind(b: *Body, v: Var, top: bool) !void {
        try b.vars.append(b.g.a, v);
        if (top) try b.locals.append(b.g.a, v);
    }

    /// An atom over `rel`; new variables are bound (top-level locals when
    /// `top`). `force_reuse` binds no new variables.
    fn atom(b: *Body, rel: Rel, top: bool, force_reuse: bool) ![]const u8 {
        const g = b.g;
        var out: std.Io.Writer.Allocating = .init(g.a);
        try out.writer.writeByte('(');
        var binds_new = false;
        const start = b.vars.items.len;
        var complete = true;
        const explode = b.estimate * rel.rows > 50_000;
        for (rel.cols, 0..) |ty, i| {
            if (i != 0) try out.writer.writeAll(", ");
            const reuse = force_reuse or explode or b.wide or g.below(10) < 4;
            if (reuse) if (b.pick(ty)) |v| {
                try out.writer.writeAll(v.name);
                continue;
            };
            if (force_reuse or explode or g.rarely(8)) {
                if (g.coin() or ty == .symbolic) {
                    complete = false;
                    try out.writer.writeByte('_');
                } else try out.writer.writeAll(try g.literal(ty));
                continue;
            }
            if (g.rarely(10) and ty != .symbolic) {
                try out.writer.writeAll(try g.literal(ty));
                continue;
            }
            const v = try g.freshVar(ty);
            try b.bind(v, top);
            try out.writer.writeAll(v.name);
            binds_new = true;
        }
        try out.writer.print(") in {s}", .{rel.name});
        if (complete) for (b.vars.items[start..]) |*v| {
            v.group_key = true;
        };
        if (binds_new) b.estimate *= @max(rel.rows, 1);
        return out.written();
    }

    fn comparison(b: *Body) !?Item {
        const g = b.g;
        const lhs = b.pickOrdered() orelse return null;
        const op = if (lhs.ty.ordered()) comparisons[g.below(comparisons.len)] else comparisons[g.below(2)];
        const rhs = if (g.coin()) (b.pick(lhs.ty) orelse lhs).name else try g.literal(lhs.ty);
        return .{ .o = try g.print("{s} {s} {s}", .{ lhs.name, op, rhs }), .v = try g.print("{s} {s} {s}", .{ rhs, flipped(op), lhs.name }) };
    }

    fn arithmetic(b: *Body, top: bool) !?Item {
        const g = b.g;
        var count: usize = 0;
        for (b.vars.items) |v| count += @intFromBool(v.ty.numeric());
        if (count == 0) return null;
        var lhs: Var = undefined;
        var i = g.below(count);
        for (b.vars.items) |v| if (v.ty.numeric()) {
            if (i == 0) {
                lhs = v;
                break;
            }
            i -= 1;
        };
        const ops = if (lhs.ty.float()) "+-*/" else "+-*/%";
        const op = ops[g.below(ops.len)];
        const rhs = if (g.coin()) b.pick(lhs.ty).?.name else try g.literal(lhs.ty);
        const result = try g.freshVar(lhs.ty);
        try b.bind(result, top);
        const commutes = op == '+' or op == '*';
        return .{
            .o = try g.print("{s} = {s} {c} {s}", .{ result.name, lhs.name, op, rhs }),
            .v = if (commutes) try g.print("{s} {c} {s} = {s}", .{ rhs, op, lhs.name, result.name }) else try g.print("{s} {c} {s} = {s}", .{ lhs.name, op, rhs, result.name }),
        };
    }

    /// `t = kind { value for ... where (...) in r [and (...) in q] } [orelse default]`
    /// binding `t`: anchored on a bound variable sometimes, and sometimes over
    /// a join of two calls. `min`, `max` and `avg` need a default.
    fn aggregate(b: *Body, top: bool) !?Item {
        const g = b.g;
        var inner: std.ArrayList(Var) = .empty;
        var atoms: std.ArrayList([]const u8) = .empty;
        const calls: usize = if (g.rarely(3)) 2 else 1;
        for (0..calls) |call| {
            const rel = g.pickRel() orelse return null;
            var args: std.Io.Writer.Allocating = .init(g.a);
            var joined = call == 0;
            for (rel.cols, 0..) |ty, i| {
                if (i != 0) try args.writer.writeAll(", ");
                // The second call joins the first on a shared variable.
                if (!joined) {
                    var match: ?Var = null;
                    for (inner.items) |v| if (v.ty == ty and (match == null or g.coin())) {
                        match = v;
                    };
                    if (match) |v| {
                        try args.writer.writeAll(v.name);
                        joined = true;
                        continue;
                    }
                }
                if (ty != .symbolic and g.rarely(4)) if (b.pick(ty)) |v| {
                    if (v.group_key) {
                        try args.writer.writeAll(v.name);
                        continue;
                    }
                };
                const v = try g.freshVar(ty);
                try inner.append(g.a, v);
                try args.writer.writeAll(v.name);
            }
            try atoms.append(g.a, try g.print("({s}) in {s}", .{ args.written(), rel.name }));
        }
        if (inner.items.len == 0) return null;
        var value: ?Var = null;
        for (inner.items) |v| if (v.ty.numeric() and (value == null or g.coin())) {
            value = v;
        };
        const kinds = [_][]const u8{ "sum", "count", "min", "max", "avg" };
        const kind = if (value == null) "count" else kinds[g.below(kinds.len)];
        const counting = std.mem.eql(u8, kind, "count");
        const zero = counting or std.mem.eql(u8, kind, "sum");
        const result_ty: Ty = if (counting) .u64 else if (std.mem.eql(u8, kind, "avg")) .f64 else value.?.ty;
        const t = try g.freshVar(result_ty);
        try b.bind(t, top);
        var names: std.Io.Writer.Allocating = .init(g.a);
        var reversed: std.Io.Writer.Allocating = .init(g.a);
        for (inner.items, 0..) |v, i| {
            try names.writer.print("{s}{s}", .{ if (i == 0) "" else ", ", v.name });
            try reversed.writer.print("{s}{s}", .{ if (i == 0) "" else ", ", inner.items[inner.items.len - 1 - i].name });
        }
        const head = if (counting) try g.print("count {{ for", .{}) else try g.print("{s} {{ {s} for", .{ kind, value.?.name });
        // `min`, `max` and `avg` give an empty group its value after the braces.
        const default = if (zero) "" else try g.print(" orelse {s}", .{if (result_ty.float()) "0.0" else "0"});
        const body = try std.mem.join(g.a, " and ", atoms.items);
        std.mem.reverse([]const u8, atoms.items);
        const body_reversed = try std.mem.join(g.a, " and ", atoms.items);
        return .{
            .o = try g.print("{s} = {s} {s} where {s} }}{s}", .{ t.name, head, names.written(), body, default }),
            .v = try g.print("{s} {s} where {s} }}{s} = {s}", .{ head, reversed.written(), body_reversed, default, t.name }),
        };
    }

    fn pickNumeric(b: *Body) ?Var {
        var count: usize = 0;
        for (b.vars.items) |v| count += @intFromBool(v.ty.numeric());
        if (count == 0) return null;
        var i = b.g.below(count);
        for (b.vars.items) |v| if (v.ty.numeric()) {
            if (i == 0) return v;
            i -= 1;
        };
        unreachable;
    }

    /// `y = x as <type>`: binds `y`; no value when `x` has no
    /// exact representation in the type.
    fn conversion(b: *Body, top: bool) !?Item {
        const g = b.g;
        const x = b.pickNumeric() orelse return null;
        const y = try g.freshVar(numeric_types[g.below(numeric_types.len)]);
        try b.bind(y, top);
        return try g.same("{s} = {s} as {t}", .{ y.name, x.name, y.ty });
    }

    /// `y = std::math::<function>(x)` (or `y = pi()`).
    fn math(b: *Body, top: bool) !?Item {
        const g = b.g;
        const functions = [_][]const u8{ "sin", "cos", "asin", "sqrt", "floor", "degreesToRadians", "radiansToDegrees", "tan", "acos", "atan", "exp", "ln", "log10", "ceil", "round", "trunc" };
        const y = try g.freshVar(.f64);
        if (g.rarely(8)) {
            try b.bind(y, top);
            return try g.same("{s} = std::math::pi()", .{y.name});
        }
        const x = b.pickNumeric() orelse return null;
        try b.bind(y, top);
        return try g.same("{s} = std::math::{s}({s})", .{ y.name, functions[g.below(functions.len)], x.name });
    }

    /// A `std::` function of several inputs or with a non-`f64` output
    /// (`types.Builtin`): binds its output.
    fn builtin(b: *Body, top: bool) !?Item {
        const g = b.g;
        if (g.coin()) {
            const text = b.pick(.string) orelse return null;
            const other = (b.pick(.string) orelse text).name;
            const Form = struct { []const u8, Ty };
            const forms = [_]Form{
                .{ "{[out]s} = std::string::lower({[text]s})", .string }, .{ "{[out]s} = std::string::upper({[text]s})", .string },
                .{ "{[out]s} = std::string::trim({[text]s})", .string },  .{ "{[out]s} = std::string::length({[text]s})", .i64 },
                .{ "{[out]s} = {[text]s} as i64", .i64 },                 .{ "{[out]s} = {[text]s} as f64", .f64 },
                .{ "{[out]s} = {[text]s} as bool", .bool },               .{ "{[out]s} = std::date::parseDate({[text]s})", .i64 },
            };
            const y = try g.freshVar(.string);
            if (g.rarely(3)) {
                try b.bind(y, top);
                const tails = [_][]const u8{ "0, 2", "1, 0", "2, 9" };
                return try g.same("{s} = std::string::substring({s}, {s})", .{ y.name, text.name, tails[g.below(tails.len)] });
            }
            if (g.rarely(3)) {
                try b.bind(y, top);
                return try g.same("{s} = std::string::concat({s}, \"-\", {s})", .{ y.name, text.name, other });
            }
            if (g.rarely(3)) {
                try b.bind(y, top);
                return try g.same("{s} = std::string::splitPart({s}, \"a\", {d})", .{ y.name, text.name, g.below(3) });
            }
            switch (g.below(forms.len)) {
                inline 0...forms.len - 1 => |i| {
                    const out = try g.freshVar(forms[i][1]);
                    try b.bind(out, top);
                    return try g.same(forms[i][0], .{ .text = text.name, .out = out.name });
                },
                else => unreachable,
            }
        }
        const x = b.pickNumeric() orelse return null;
        switch (g.below(4)) {
            0 => {
                const y = try g.freshVar(x.ty);
                const other = (b.pick(x.ty) orelse x).name;
                try b.bind(y, top);
                const functions = [_][]const u8{ "min", "max" };
                return try g.same("{s} = std::math::{s}({s}, {s})", .{ y.name, functions[g.below(functions.len)], x.name, other });
            },
            1 => {
                const y = try g.freshVar(x.ty);
                try b.bind(y, top);
                return try g.same("{s} = std::math::abs({s})", .{ y.name, x.name });
            },
            2 => {
                const y = try g.freshVar(.f64);
                const other = (b.pickNumeric() orelse x).name;
                try b.bind(y, top);
                const functions = [_][]const u8{ "pow", "atan2" };
                return try g.same("{s} = std::math::{s}({s}, {s})", .{ y.name, functions[g.below(functions.len)], x.name, other });
            },
            else => {
                // Dates take integers.
                const d = b.pick(.i64) orelse return null;
                const y = try g.freshVar(if (g.coin()) .string else .i64);
                try b.bind(y, top);
                if (y.ty == .string) return try g.same("{s} = std::date::formatDate({s})", .{ y.name, d.name });
                const parts = [_][]const u8{ "year", "month", "day", "weekday", "dayOfYear", "isoWeek", "isoYear" };
                return try g.same("{s} = std::date::{s}({s})", .{ y.name, parts[g.below(parts.len)], d.name });
            },
        }
    }

    /// `[not] std::string::<test>(s, pattern)` on a bound string.
    fn stringTest(b: *Body) !?Item {
        const g = b.g;
        const text = b.pick(.string) orelse return null;
        const tests = [_][]const u8{ "contains", "startsWith", "endsWith", "like" };
        const patterns = [_][]const u8{ "\"a\"", "\"\"", "\"%a%\"", "\"_\"", "\"a%\"", "\"%\"", "\"b_\"", "\"é\"" };
        const pattern = if (g.coin()) (b.pick(.string) orelse text).name else patterns[g.below(patterns.len)];
        return try g.same("{s}std::string::{s}({s}, {s})", .{ if (g.rarely(3)) "not " else "", tests[g.below(tests.len)], text.name, pattern });
    }

    /// `[not] exists l... { r(...) and ... }` with nested ones down to
    /// `depth`; reads bound variables, binds nothing outside.
    fn nested(b: *Body, depth: usize) !?Item {
        const g = b.g;
        const rel = g.pickRel() orelse return null;
        const mark = b.vars.items.len;
        defer b.vars.shrinkRetainingCapacity(mark);
        const saved = b.estimate;
        defer b.estimate = saved;
        const locals_mark = b.vars.items.len;
        var items: std.ArrayList(Item) = .empty;
        const text = try b.atom(rel, false, false);
        try items.append(g.a, .{ .o = text, .v = text });
        if (g.coin()) if (try b.comparison()) |c| try items.append(g.a, c);
        if (depth > 0 and g.below(3) != 0) if (try b.nested(depth - 1)) |inner| try items.append(g.a, inner);
        const introduced = b.vars.items[locals_mark..];
        const negate = g.rarely(3);
        const prefix: []const u8 = if (negate) "not " else "";
        if (introduced.len == 0) {
            const joined = try join(g.a, items.items);
            return .{ .o = try g.print("{s}({s})", .{ prefix, joined.o }), .v = try g.print("{s}({s})", .{ prefix, joined.v }) };
        }
        var names: std.Io.Writer.Allocating = .init(g.a);
        for (introduced, 0..) |v, i| try names.writer.print("{s}{s}", .{ if (i == 0) "" else ", ", v.name });
        const joined = try join(g.a, items.items);
        return .{
            .o = try g.print("{s}(exists {s} {{ {s} }})", .{ prefix, names.written(), joined.o }),
            .v = try g.print("{s}(exists {s} {{ {s} }})", .{ prefix, names.written(), joined.v }),
        };
    }

    fn negation(b: *Body) !?Item {
        const rel = b.g.pickRel() orelse return null;
        const text = try b.atom(rel, false, true);
        return try b.g.same("not {s}", .{text});
    }

    fn disjunction(b: *Body) !?Item {
        const first = (try b.comparison()) orelse return null;
        const second = (try b.comparison()) orelse return null;
        return .{ .o = try b.g.print("({s} or {s})", .{ first.o, second.o }), .v = try b.g.print("({s} or {s})", .{ second.v, first.v }) };
    }

    fn forall(b: *Body) !?Item {
        const g = b.g;
        var unary: ?Rel = null;
        for (g.rels.items) |rel| if (rel.cols.len == 1 and rel.cols[0] != .symbolic and (unary == null or g.coin())) {
            unary = rel;
        };
        const rel = unary orelse return null;
        const q = try g.freshVar(rel.cols[0]);
        const other = (b.pick(q.ty) orelse return null).name;
        const op = if (q.ty.ordered()) comparisons[g.below(comparisons.len)] else comparisons[g.below(2)];
        const c = try g.literal(q.ty);
        return .{
            .o = try g.print("forall {s} in {s} {{ {s} {s} {s} or {s} = {s} }}", .{ q.name, rel.name, q.name, op, other, q.name, c }),
            .v = try g.print("forall {s} in {s} {{ {s} = {s} or {s} {s} {s} }}", .{ q.name, rel.name, c, q.name, other, flipped(op), q.name }),
        };
    }
};

/// Conjuncts joined by `and`; the variant reverses them.
fn join(a: Allocator, items: []const Item) !Item {
    var o: std.Io.Writer.Allocating = .init(a);
    var v: std.Io.Writer.Allocating = .init(a);
    for (items, 0..) |item, i| {
        if (i != 0) try o.writer.writeAll(" and ");
        try o.writer.writeAll(item.o);
    }
    var i = items.len;
    while (i > 0) {
        i -= 1;
        try v.writer.writeAll(items[i].v);
        if (i != 0) try v.writer.writeAll(" and ");
    }
    return .{ .o = o.written(), .v = v.written() };
}

const Rule = struct { body: Item, head: []const Var };

/// A rule body and the head variables it binds: of `types` when given (a
/// later rule of a union), else drawn from the bound variables.
fn rule(g: *Gen, types: ?[]const Ty, chain: ?Rel) !?Rule {
    var b: Body = .{ .g = g };
    b.wide = g.rarely(10);
    const atoms: usize = if (b.wide) g.range(10, 80) else g.range(1, 4);
    for (0..atoms) |i| {
        const rel = if (i == 0 and chain != null) chain.? else g.pickRel() orelse return null;
        const text = try b.atom(rel, true, false);
        try b.items.append(g.a, .{ .o = text, .v = text });
    }
    for (0..g.below(3)) |_| if (try b.comparison()) |c| try b.items.append(g.a, c);
    for (0..g.below(4)) |_| if (try b.arithmetic(true)) |c| try b.items.append(g.a, c);
    for (0..g.below(3)) |_| if (try b.conversion(true)) |c| try b.items.append(g.a, c);
    for (0..g.below(3)) |_| if (try b.math(true)) |c| try b.items.append(g.a, c);
    if (g.rarely(2)) if (try b.builtin(true)) |c| try b.items.append(g.a, c);
    if (g.rarely(3)) if (try b.stringTest()) |c| try b.items.append(g.a, c);
    if (g.rarely(3)) if (try b.aggregate(true)) |c| try b.items.append(g.a, c);
    if (g.rarely(4)) if (try b.negation()) |c| try b.items.append(g.a, c);
    if (g.rarely(4)) if (try b.disjunction()) |c| try b.items.append(g.a, c);
    if (g.rarely(6)) if (try b.forall()) |c| try b.items.append(g.a, c);
    if (g.rarely(3)) if (try b.nested(if (g.rarely(3)) 8 else 2)) |c| try b.items.append(g.a, c);

    // The head.
    var head: std.ArrayList(Var) = .empty;
    var used = try g.a.alloc(bool, b.locals.items.len);
    @memset(used, false);
    if (types) |tys| {
        for (tys) |ty| {
            var found: ?usize = null;
            for (b.locals.items, 0..) |v, i| if (v.ty == ty and !used[i] and (found == null or g.coin())) {
                found = i;
            };
            if (found) |i| {
                used[i] = true;
                try head.append(g.a, b.locals.items[i]);
                continue;
            }
            if (ty == .symbolic) return null;
            // Bind the column by equality to a bound variable or a constant.
            const h = try g.freshVar(ty);
            const rhs = if (b.pick(ty)) |v| v.name else try g.literal(ty);
            try b.items.append(g.a, .{ .o = try g.print("{s} = {s}", .{ h.name, rhs }), .v = try g.print("{s} = {s}", .{ rhs, h.name }) });
            try head.append(g.a, h);
        }
    } else {
        if (b.locals.items.len == 0) return null;
        const width: usize = if (g.rarely(6)) b.locals.items.len else @min(b.locals.items.len, g.range(1, 4));
        var placed: usize = 0;
        while (placed < width) {
            const i = g.below(b.locals.items.len);
            if (used[i]) {
                // Take the next unused one.
                const j = for (used, 0..) |u, k| {
                    if (!u) break k;
                } else unreachable;
                used[j] = true;
                try head.append(g.a, b.locals.items[j]);
            } else {
                used[i] = true;
                try head.append(g.a, b.locals.items[i]);
            }
            placed += 1;
        }
    }
    var quantified: std.ArrayList([]const u8) = .empty;
    for (b.locals.items, used) |v, u| if (!u) try quantified.append(g.a, v.name);
    const joined = try join(g.a, b.items.items);
    if (quantified.items.len == 0) return .{ .body = joined, .head = head.items };
    const names = try std.mem.join(g.a, ", ", quantified.items);
    std.mem.reverse([]const u8, quantified.items);
    const reversed = try std.mem.join(g.a, ", ", quantified.items);
    return .{ .body = .{ .o = try g.print("exists {s} {{ {s} }}", .{ names, joined.o }), .v = try g.print("exists {s} {{ {s} }}", .{ reversed, joined.v }) }, .head = head.items };
}

fn headText(g: *Gen, head: []const Var) ![]const u8 {
    var out: std.Io.Writer.Allocating = .init(g.a);
    for (head, 0..) |v, i| try out.writer.print("{s}{s}: {t}", .{ if (i == 0) "" else ", ", v.name, v.ty });
    return out.written();
}

/// `define <name>(head) { body }`, in a module when `module` is given. A
/// module sees only its own declarations, so it brings in the top-level
/// relations the body reads.
fn declare(g: *Gen, module: ?[]const u8, name: []const u8, head: []const Var, body: Item) !void {
    const h = try headText(g, head);
    if (module) |ns| {
        const uses = try topLevelUses(g, body.o);
        try g.decls.append(g.a, .{
            .o = try g.print("module {s} {{ {s}define {s}({s}) {{ {s} }} }}", .{ ns, uses, name, h, body.o }),
            .v = try g.print("module {s} {{ {s}define {s}({s}) {{ {s} }} }}", .{ ns, uses, name, h, body.v }),
        });
    } else try g.decls.append(g.a, .{
        .o = try g.print("define {s}({s}) {{ {s} }}", .{ name, h, body.o }),
        .v = try g.print("define {s}({s}) {{ {s} }}", .{ name, h, body.v }),
    });
}

/// `use super::{...}; ` for the top-level relations `text` reads by their
/// plain names, or nothing.
fn topLevelUses(g: *Gen, text: []const u8) ![]const u8 {
    var names: std.ArrayList([]const u8) = .empty;
    for (g.rels.items) |rel| if (std.mem.indexOf(u8, rel.name, "::") == null and readsName(text, rel.name)) try names.append(g.a, rel.name);
    for (g.symbolic.items) |name| if (readsName(text, name)) try names.append(g.a, name);
    if (names.items.len == 0) return "";
    return g.print("use super::{{{s}}}; ", .{try std.mem.join(g.a, ", ", names.items)});
}

/// Whether `name` stands in `text` as a whole, unqualified name.
fn readsName(text: []const u8, name: []const u8) bool {
    const isName = struct {
        fn f(c: u8) bool {
            return std.ascii.isAlphanumeric(c) or c == '_' or c == ':';
        }
    }.f;
    var start: usize = 0;
    while (std.mem.indexOfPos(u8, text, start, name)) |at| : (start = at + 1) {
        const end = at + name.len;
        if ((at == 0 or !isName(text[at - 1])) and (end == text.len or !isName(text[end]))) return true;
    }
    return false;
}

fn derived(g: *Gen, chain: bool) !void {
    const last: ?Rel = if (chain and g.rels.items.len > 0) g.rels.items[g.rels.items.len - 1] else null;
    const first = (try rule(g, null, last)) orelse return;
    const base = try g.relName("r");
    const module: ?[]const u8 = if (g.rarely(4)) try g.print("ns{d}", .{g.below(3)}) else null;
    const name = if (module) |ns| try g.print("{s}::{s}", .{ ns, base }) else base;
    try declare(g, module, base, first.head, first.body);
    const cols = try g.a.alloc(Ty, first.head.len);
    for (cols, first.head) |*c, v| c.* = v.ty;
    // More rules of the same relation: a union.
    if (g.rarely(4)) for (0..g.range(1, 3)) |_| {
        const more = (try rule(g, cols, null)) orelse continue;
        try declare(g, module, base, more.head, more.body);
    };
    try g.rels.append(g.a, .{ .name = name, .cols = cols, .rows = 8 });
}

/// Transitive closure over two columns of one type of a relation.
fn recursion(g: *Gen) !void {
    const rel = g.pickRel() orelse return;
    var from: ?usize = null;
    var to: ?usize = null;
    for (rel.cols, 0..) |x, i| for (rel.cols[i + 1 ..], i + 1..) |y, j| {
        if (x == y and x != .symbolic and x != .f64) {
            from = i;
            to = j;
        }
    };
    const i = from orelse return;
    const j = to.?;
    const ty = rel.cols[i];
    const name = try g.relName("tc");
    var step: std.Io.Writer.Allocating = .init(g.a);
    var base: std.Io.Writer.Allocating = .init(g.a);
    for (0..rel.cols.len) |c| {
        const sep = if (c == 0) "" else ", ";
        try base.writer.print("{s}{s}", .{ sep, if (c == i) "x" else if (c == j) "y" else "_" });
        try step.writer.print("{s}{s}", .{ sep, if (c == i) "y" else if (c == j) "z" else "_" });
    }
    try g.decls.append(g.a, try g.same("define {s}(x: {t}, y: {t}) {{ ({s}) in {s} }}", .{ name, ty, ty, base.written(), rel.name }));
    try g.decls.append(g.a, .{
        .o = try g.print("define {s}(x: {t}, z: {t}) {{ exists y {{ (x, y) in {s} and ({s}) in {s} }} }}", .{ name, ty, ty, name, step.written(), rel.name }),
        .v = try g.print("define {s}(x: {t}, z: {t}) {{ exists y {{ ({s}) in {s} and (x, y) in {s} }} }}", .{ name, ty, ty, step.written(), rel.name, name }),
    });
    const cols = try g.a.alloc(Ty, 2);
    cols[0] = ty;
    cols[1] = ty;
    try g.rels.append(g.a, .{ .name = name, .cols = cols, .rows = 16 });
}

/// Changes to a table, derived or recursive relation: `remove` filters by
/// comparisons of its head columns (some `_`) or lists exact rows; `insert`
/// lists rows or binds its head by equalities. Bodies read no relations, so
/// no change reads what it changes. The relation keeps its entry in `rels`:
/// later declarations read it changed.
fn change(g: *Gen) !void {
    const rel = g.pickRel() orelse return;
    if (std.mem.indexOfScalar(Ty, rel.cols, .symbolic) != null) return;
    for (0..g.range(1, 3)) |_| {
        if (rel.keyed and g.coin()) {
            try update(g, rel);
            continue;
        }
        const insert = g.coin();
        const keyword = if (insert) "insert" else "remove";
        if (g.rarely(3)) {
            // Exact rows.
            var rows: std.Io.Writer.Allocating = .init(g.a);
            for (0..g.range(1, 3)) |r| {
                if (r != 0) try rows.writer.writeAll("; ");
                if (rel.cols.len > 1) try rows.writer.writeByte('(');
                for (rel.cols, 0..) |ty, c| try rows.writer.print("{s}{s}", .{ if (c == 0) "" else ", ", try g.literal(ty) });
                if (rel.cols.len > 1) try rows.writer.writeByte(')');
            }
            try g.decls.append(g.a, try g.same("{s} {s} {{ {s} }}", .{ keyword, rel.name, rows.written() }));
            continue;
        }
        var head: std.Io.Writer.Allocating = .init(g.a);
        var items: std.ArrayList(Item) = .empty;
        for (rel.cols, 0..) |ty, c| {
            if (c != 0) try head.writer.writeAll(", ");
            if (!insert and g.coin()) {
                try head.writer.writeAll("_");
                continue;
            }
            const v = try g.freshVar(ty);
            try head.writer.writeAll(v.name);
            // An insert binds every column; a remove may leave one free.
            if (!insert and g.rarely(4)) continue;
            const op = if (insert) "=" else if (ty.ordered()) comparisons[g.below(comparisons.len)] else comparisons[g.below(2)];
            const lit = try g.literal(ty);
            try items.append(g.a, .{ .o = try g.print("{s} {s} {s}", .{ v.name, op, lit }), .v = try g.print("{s} {s} {s}", .{ lit, flipped(op), v.name }) });
        }
        // A remove whose head binds nothing matches every row; keep it rare.
        if (items.items.len == 0) {
            if (insert or !g.rarely(4)) continue;
            try g.decls.append(g.a, try g.same("remove {s}({s}) {{ 1 = 1 }}", .{ rel.name, head.written() }));
            continue;
        }
        const body = try join(g.a, items.items);
        try g.decls.append(g.a, .{
            .o = try g.print("{s} {s}({s}) {{ {s} }}", .{ keyword, rel.name, head.written(), body.o }),
            .v = try g.print("{s} {s}({s}) {{ {s} }}", .{ keyword, rel.name, head.written(), body.v }),
        });
    }
}

/// `update` of a keyed table: rows picked by a filter on the key (or all),
/// some columns kept (`_`), others set to a literal or to another column
/// of the old row of the same type, read from the unchanged table.
fn update(g: *Gen, rel: Rel) !void {
    const key = try g.freshVar(rel.cols[0]);
    var head: std.Io.Writer.Allocating = .init(g.a);
    var old: std.Io.Writer.Allocating = .init(g.a);
    var items: std.ArrayList(Item) = .empty;
    const olds = try g.a.alloc(Var, rel.cols.len);
    for (rel.cols, olds, 0..) |ty, *o, c| {
        o.* = if (c == 0) key else try g.freshVar(ty);
        try old.writer.print("{s}{s}", .{ if (c == 0) "" else ", ", o.name });
    }
    if (g.coin()) {
        const op = if (rel.cols[0].ordered()) comparisons[g.below(comparisons.len)] else comparisons[g.below(2)];
        const lit = try g.literal(rel.cols[0]);
        try items.append(g.a, .{ .o = try g.print("{s} {s} {s}", .{ key.name, op, lit }), .v = try g.print("{s} {s} {s}", .{ lit, flipped(op), key.name }) });
    }
    var reads_old = false;
    for (rel.cols, 0..) |ty, c| {
        if (c != 0) try head.writer.writeAll(", ");
        if (c == 0) {
            try head.writer.writeAll(key.name);
            continue;
        }
        if (g.coin()) {
            try head.writer.writeAll("_");
            continue;
        }
        const v = try g.freshVar(ty);
        try head.writer.writeAll(v.name);
        // Another column of the old row of the same type, or a literal.
        var source: ?[]const u8 = null;
        for (rel.cols, olds) |other, o| if (other == ty and g.coin()) {
            source = o.name;
        };
        if (source != null) reads_old = true;
        const rhs = source orelse try g.literal(ty);
        try items.append(g.a, .{ .o = try g.print("{s} = {s}", .{ v.name, rhs }), .v = try g.print("{s} = {s}", .{ rhs, v.name }) });
    }
    if (items.items.len == 0) return;
    var body = try join(g.a, items.items);
    if (reads_old) {
        var quantified: std.ArrayList([]const u8) = .empty;
        for (olds[1..]) |o| try quantified.append(g.a, o.name);
        const names = try std.mem.join(g.a, ", ", quantified.items);
        body = .{
            .o = try g.print("exists {s} {{ ({s}) in {s} and {s} }}", .{ names, old.written(), rel.name, body.o }),
            .v = try g.print("exists {s} {{ {s} and ({s}) in {s} }}", .{ names, body.v, old.written(), rel.name }),
        };
    }
    try g.decls.append(g.a, .{
        .o = try g.print("update {s}({s}) {{ {s} }}", .{ rel.name, head.written(), body.o }),
        .v = try g.print("update {s}({s}) {{ {s} }}", .{ rel.name, head.written(), body.v }),
    });
}

/// A call of `rel` with `names[i]` at column `columns[i]` and `_` elsewhere.
fn callAt(g: *Gen, rel: Rel, columns: []const usize, names: []const []const u8) ![]const u8 {
    var out: std.Io.Writer.Allocating = .init(g.a);
    try out.writer.writeByte('(');
    for (0..rel.cols.len) |c| {
        if (c != 0) try out.writer.writeAll(", ");
        const at = std.mem.indexOfScalar(usize, columns, c);
        try out.writer.writeAll(if (at) |i| names[i] else "_");
    }
    try out.writer.print(") in {s}", .{rel.name});
    return out.written();
}

/// A table with a column of type `key` and another of type `other`
/// (positions), drawn among those that have them.
const Columns = struct { rel: Rel, key: usize, other: usize };

fn tableWith(g: *Gen, key: Ty, other: ?Ty) ?Columns {
    var found: ?Columns = null;
    for (g.rels.items) |rel| {
        if (rel.cols.len > 12) continue;
        const k = std.mem.indexOfScalar(Ty, rel.cols, key) orelse continue;
        var o: ?usize = null;
        for (rel.cols, 0..) |ty, i| if (i != k and (if (other) |t| ty == t else ty != .symbolic and !ty.float())) {
            o = i;
        };
        if (o == null) continue;
        if (found == null or g.coin()) found = .{ .rel = rel, .key = k, .other = o.? };
    }
    return found;
}

/// The instances of a requirement: the `keys` (in order) for which
/// `selecting` holds, a predicate that binds them and reads no decision
/// value. No keys: one instance, when `selecting` holds or always.
const Instances = struct {
    keys: []const Var = &.{},
    selecting: ?Item = null,
    /// A one-column relation `selecting` is a call of: `keys[0]` ranges over it.
    range: ?[]const u8 = null,
    /// More keys, bound by `inner` for each of `keys`: a nested `forall`.
    inner_keys: []const Var = &.{},
    inner: ?Item = null,
};

/// `require <name>` with a chain stating `instances`, then the constraint
/// `exists <locals> { <items> }` (the variant reverses the conjunction and
/// the locals). Data calls among `items` are asserted: an instance without
/// their row is false.
fn require(g: *Gen, name: []const u8, instances: Instances, locals: []const []const u8, items: []const Item) !void {
    const body = try join(g.a, items);
    const names = try std.mem.join(g.a, ", ", locals);
    const reversed_locals = try g.a.dupe([]const u8, locals);
    std.mem.reverse([]const u8, reversed_locals);
    const reversed = try std.mem.join(g.a, ", ", reversed_locals);
    try g.decls.append(g.a, .{
        .o = try stated(g, name, instances, false, try g.print("exists {s} {{ {s} }}", .{ names, body.o })),
        .v = try stated(g, name, instances, true, try g.print("exists {s} {{ {s} }}", .{ reversed, body.v })),
    });
}

/// One program's text of a requirement. The chain's form is drawn for each
/// program, so a program and its variant often state the same instances
/// (and key columns) differently: a scalar `implies`, `forall keys
/// where`, `forall key in`, and a nested `forall` or its flattening.
fn stated(g: *Gen, name: []const u8, instances: Instances, variant: bool, constraint: []const u8) ![]const u8 {
    const selecting: ?[]const u8 = if (instances.selecting) |s| (if (variant) s.v else s.o) else null;
    if (instances.keys.len == 0) {
        assert(instances.inner == null);
        const s = selecting orelse return g.print("require {s} {{ {s} }}", .{ name, constraint });
        return g.print("require {s} {{ {s} implies {s} }}", .{ name, s, constraint });
    }
    const s = selecting.?;
    const all = try std.mem.concat(g.a, Var, &.{ instances.keys, instances.inner_keys });
    if (instances.inner) |item| {
        const inner = if (variant) item.v else item.o;
        return switch (g.below(3)) {
            0 => g.print("require {s} {{ forall {s} where {s} {{ forall {s} where {s} {{ {s} }} }} }}", .{ name, try varNames(g, instances.keys), s, try varNames(g, instances.inner_keys), inner, constraint }),
            1 => g.print("require {s} {{ forall {s} where {s} and {s} {{ {s} }} }}", .{ name, try varNames(g, all), s, inner, constraint }),
            else => g.print("require {s} {{ forall {s} where {s} and {s} {{ {s} }} }}", .{ name, try varNames(g, all), inner, s, constraint }),
        };
    }
    if (instances.range) |relation| if (g.coin()) {
        assert(instances.keys.len == 1);
        return g.print("require {s} {{ forall {s} in {s} {{ {s} }} }}", .{ name, instances.keys[0].name, relation, constraint });
    };
    return g.print("require {s} {{ forall {s} where {s} {{ {s} }} }}", .{ name, try varNames(g, instances.keys), s, constraint });
}

fn varNames(g: *Gen, vars: []const Var) ![]const u8 {
    var out: std.Io.Writer.Allocating = .init(g.a);
    for (vars, 0..) |v, i| try out.writer.print("{s}{s}", .{ if (i == 0) "" else ", ", v.name });
    return out.written();
}

/// A selecting part over `key`, which `call` binds: the call and, half the
/// time, one test of a rule's body on it (a comparison, a string test, a
/// negated call, a disjunction). Binds nothing but `key`.
fn selectingPart(g: *Gen, key: Var, call: []const u8) !Item {
    var b: Body = .{ .g = g };
    try b.bind(key, false);
    try b.items.append(g.a, .{ .o = call, .v = call });
    // One test at most: a requirement stays as cheap as its single call.
    const extra: ?Item = switch (g.below(8)) {
        0 => try b.comparison(),
        1 => try b.stringTest(),
        2 => try b.negation(),
        3 => try b.disjunction(),
        else => null,
    };
    if (extra) |c| try b.items.append(g.a, c);
    assert(b.locals.items.len == 0);
    return join(g.a, b.items.items);
}

fn comparison(g: *Gen, lhs: []const u8, op: []const u8, rhs: []const u8) !Item {
    return .{ .o = try g.print("{s} {s} {s}", .{ lhs, op, rhs }), .v = try g.print("{s} {s} {s}", .{ rhs, flipped(op), lhs }) };
}

/// Requirements over decisions `x0`..`x<decisions-1>` keyed by `key`, whose
/// keys `domain` (a call binding `k`) gives: data coefficients and divisions
/// by data (zero now and then), two decisions compared, equalities, a mean,
/// a grouped sum over a join, a decision bounded by data; and
/// decision-dependent defs with data coefficients. Their instances are
/// selected by a table's rows (some columns keys), by the keys of a decision
/// (`(k, _) in x`; data the constraint reads may then lack a row, a false
/// instance), by `domain` under more tests (`selectingPart`), by a nested
/// `forall`, or by a one-column relation.
fn requirements(g: *Gen, key: Ty, decisions: usize, domain: []const u8) !void {
    const ops = [_][]const u8{ "<=", ">=", "<=", ">=", "=" };
    const k: Var = .{ .name = "k", .ty = key };
    for (0..g.range(1, 6)) |r| {
        const i = g.below(decisions);
        const x = try g.print("x{d}", .{i});
        const name = try g.print("req{d}", .{r});
        const keys_of_x = try g.same("(k, _) in {s}", .{x});
        const c = try g.print("{d}.5", .{g.below(20)});
        switch (g.below(10)) {
            // A data coefficient, a division by data, or a bound from data.
            0, 1, 5 => |form| if (tableWith(g, key, .f64)) |t| {
                const row = try g.same("{s}", .{try callAt(g, t.rel, &.{ t.key, t.other }, &.{ "k", "w" })});
                const test_ = if (form == 5)
                    try comparison(g, "v", ops[g.below(2)], "w + 1.0")
                else
                    try comparison(g, if (g.coin()) "w * v" else "v / w", ops[g.below(ops.len)], c);
                switch (g.below(3)) {
                    // The keys the table has.
                    0 => try require(g, name, .{ .keys = &.{k}, .selecting = try g.same("{s}", .{try callAt(g, t.rel, &.{t.key}, &.{"k"})}) }, &.{ "v", "w" }, &.{ try g.same("(k, v) in {s}", .{x}), row, test_ }),
                    // The keys of the decision: the table's row is asserted.
                    1 => try require(g, name, .{ .keys = &.{k}, .selecting = keys_of_x }, &.{ "v", "w" }, &.{ try g.same("(k, v) in {s}", .{x}), row, test_ }),
                    // The table's rows: the data value is a key too.
                    else => try require(g, name, .{ .keys = &.{ k, .{ .name = "w", .ty = .f64 } }, .selecting = row }, &.{"v"}, &.{ try g.same("(k, v) in {s}", .{x}), test_ }),
                }
            },
            // Two decisions of one key.
            2 => {
                const y = try g.print("x{d}", .{g.below(decisions)});
                try require(g, name, .{ .keys = &.{k}, .selecting = keys_of_x }, &.{ "a", "b" }, &.{
                    try g.same("(k, a) in {s}", .{x}),
                    try g.same("(k, b) in {s}", .{y}),
                    try comparison(g, try g.print("a - {d}.0 * b", .{g.below(4)}), ops[g.below(ops.len)], c),
                });
            },
            // The mean of a decision over its keys: one instance, sometimes
            // only when some key passes a selecting part.
            3 => {
                const antecedent: ?Item = if (g.rarely(3)) blk: {
                    const s = try selectingPart(g, k, domain);
                    break :blk .{ .o = try g.print("(exists k {{ {s} }})", .{s.o}), .v = try g.print("(exists k {{ {s} }})", .{s.v}) };
                } else null;
                try require(g, name, .{ .selecting = antecedent }, &.{"t"}, &.{
                    try g.same("t = avg {{ v for k, v where (k, v) in {s} }} orelse -1.0", .{x}),
                    try comparison(g, "t", ops[g.below(2)], c),
                });
            },
            // A sum per group over a join of data and decisions.
            4 => if (tableWith(g, key, null)) |t| {
                const group: Var = .{ .name = "q", .ty = t.rel.cols[t.other] };
                try require(g, name, .{ .keys = &.{group}, .selecting = try g.same("{s}", .{try callAt(g, t.rel, &.{t.other}, &.{"q"})}) }, &.{"t"}, &.{
                    try g.same("t = sum {{ v for k, v where {s} and (k, v) in {s} }}", .{ try callAt(g, t.rel, &.{ t.key, t.other }, &.{ "k", "q" }), x }),
                    try comparison(g, "t", ops[g.below(2)], c),
                });
            },
            // Keys selected as a rule's body would: the decision's own keys
            // under more tests.
            6 => try require(g, name, .{ .keys = &.{k}, .selecting = try selectingPart(g, k, domain) }, &.{"v"}, &.{
                try g.same("(k, v) in {s}", .{x}),
                try comparison(g, "v", ops[g.below(ops.len)], c),
            }),
            // A nested `forall`: for each key, the rows of a table it joins.
            7 => if (tableWith(g, key, null)) |t| {
                const other: Var = .{ .name = "o", .ty = t.rel.cols[t.other] };
                try require(g, name, .{
                    .keys = &.{k},
                    .selecting = if (g.coin()) keys_of_x else try g.same("{s}", .{domain}),
                    .inner_keys = &.{other},
                    .inner = try g.same("{s}", .{try callAt(g, t.rel, &.{ t.key, t.other }, &.{ "k", "o" })}),
                }, &.{"v"}, &.{
                    try g.same("(k, v) in {s}", .{x}),
                    try comparison(g, "v", ops[g.below(2)], c),
                });
            },
            // The keys of a one-column relation: one the decision lacks is a
            // false instance.
            8 => {
                var unary: ?Rel = null;
                for (g.rels.items) |rel| if (rel.cols.len == 1 and rel.cols[0] == key and (unary == null or g.coin())) {
                    unary = rel;
                };
                if (unary) |rel| try require(g, name, .{ .keys = &.{k}, .selecting = try g.same("k in {s}", .{rel.name}), .range = rel.name }, &.{"v"}, &.{
                    try g.same("(k, v) in {s}", .{x}),
                    try comparison(g, "v", ops[g.below(2)], c),
                });
            },
            // A decision-dependent define with data coefficients.
            else => if (tableWith(g, key, .f64)) |t| {
                const s = try g.relName("cost");
                const call = try callAt(g, t.rel, &.{ t.key, t.other }, &.{ "k", "w" });
                try g.decls.append(g.a, .{
                    .o = try g.print("define {s} -> (t: f64) {{ t = sum {{ w * v + {s} for k, v, w where (k, v) in {s} and {s} }} }}", .{ s, c, x, call }),
                    .v = try g.print("define {s} -> (t: f64) {{ sum {{ {s} + v * w for w, v, k where {s} and (k, v) in {s} }} = t }}", .{ s, c, call, x }),
                });
                try g.symbolic.append(g.a, s);
            },
        }
    }
}

/// Decisions over a table's keys, requirements on them, decision-dependent
/// defs and an objective of many summands.
fn model(g: *Gen) !void {
    var keyed: ?Rel = null;
    for (g.rels.items) |rel| if (rel.cols[0] != .symbolic and rel.cols.len <= 6 and (keyed == null or g.coin())) {
        keyed = rel;
    };
    const rel = keyed orelse return;
    const key = rel.cols[0];
    var rest: std.Io.Writer.Allocating = .init(g.a);
    for (rel.cols[1..]) |_| try rest.writer.writeAll(", _");
    const decisions = g.range(1, 3);
    for (0..decisions) |i| {
        const kind = ([_][]const u8{ "continuous", "integer", "binary" })[g.below(3)];
        try g.decls.append(g.a, try g.same("choose x{d}(k: {t}) -> (v: {s}) {{ (k{s}) in {s} and v >= 0.0 and v <= {d}.0 }}", .{ i, key, kind, rest.written(), rel.name, g.range(1, 9) }));
        // Compare direct arithmetic with the same expression expanded
        // from a function in the aggregate's scope.
        const name = try g.relName("s");
        const scale = g.below(4);
        try g.decls.append(g.a, .{
            .o = try g.print("define {s} -> (t: f64) {{ t = sum {{ {d}.5 * v for k, v where (k, v) in x{d} }} }}", .{ name, scale, i }),
            .v = try g.print("function scale{d}(v: f64) -> f64 {{ v * {d}.5 }}\ndefine {s} -> (t: f64) {{ sum {{ scale{d}(v) for v, k where (k, v) in x{d} }} = t }}", .{ i, scale, name, i, i }),
        });
        try g.symbolic.append(g.a, name);
        // A lower bound for every key of the decision.
        if (g.coin()) try require(g, try g.print("low{d}", .{i}), .{ .keys = &.{.{ .name = "k", .ty = key }}, .selecting = try g.same("(k, _) in x{d}", .{i}) }, &.{"v"}, &.{
            try g.same("(k, v) in x{d}", .{i}),
            try comparison(g, "v", ">=", "0.5"),
        });
    }
    try requirements(g, key, decisions, try g.print("(k{s}) in {s}", .{ rest.written(), rel.name }));
    const syms = g.symbolic.items;
    // Wrappers, unions tagged by data, and sums of aggregates.
    for (0..g.below(4)) |_| {
        const name = try g.relName("w");
        switch (g.below(3)) {
            0 => try g.decls.append(g.a, try g.same("define {s} -> (t: f64) {{ t in {s} }}", .{ name, syms[g.below(syms.len)] })),
            1 => {
                const p = syms[g.below(syms.len)];
                const q = syms[g.below(syms.len)];
                try g.decls.append(g.a, .{
                    .o = try g.print("define {s} -> (t: f64) {{ exists a, b {{ a in {s} and b in {s} and t = a + b }} }}", .{ name, p, q }),
                    .v = try g.print("define {s} -> (t: f64) {{ exists b, a {{ t = b + a and b in {s} and a in {s} }} }}", .{ name, q, p }),
                });
            },
            else => {
                // `line(n, c)`: a union tagged by data, summed over its tags.
                const line = try g.relName("line");
                // The variant lists the same branches in reverse.
                var branches: std.ArrayList(Item) = .empty;
                for (0..g.range(2, 4)) |i| {
                    const s = syms[g.below(syms.len)];
                    try branches.append(g.a, .{ .o = try g.print("(n = \"l{d}\" and c in {s})", .{ i, s }), .v = try g.print("(c in {s} and \"l{d}\" = n)", .{ s, i }) });
                }
                var o: std.Io.Writer.Allocating = .init(g.a);
                var v: std.Io.Writer.Allocating = .init(g.a);
                for (branches.items, 0..) |branch, i| {
                    try o.writer.print("{s}{s}", .{ if (i == 0) "" else " or ", branch.o });
                    try v.writer.print("{s}{s}", .{ if (i == 0) "" else " or ", branches.items[branches.items.len - 1 - i].v });
                }
                try g.decls.append(g.a, .{
                    .o = try g.print("define {s}(n: string, c: f64) {{ {s} }}", .{ line, o.written() }),
                    .v = try g.print("define {s}(n: string, c: f64) {{ {s} }}", .{ line, v.written() }),
                });
                try g.decls.append(g.a, .{
                    .o = try g.print("define {s} -> (t: f64) {{ t = sum {{ c for n, c where (n, c) in {s} }} }}", .{ name, line }),
                    .v = try g.print("define {s} -> (t: f64) {{ sum {{ c for c, n where (n, c) in {s} }} = t }}", .{ name, line }),
                });
            },
        }
        try g.symbolic.append(g.a, name);
    }
    if (g.coin()) {
        const s = g.symbolic.items[g.below(g.symbolic.items.len)];
        const limit = g.range(1, 50);
        try require(g, "cap", .{}, &.{"t"}, &.{
            try g.same("t in {s}", .{s}),
            try comparison(g, "t", "<=", try g.print("{d}.0", .{limit})),
        });
    }
    // The objective: a sum of many terms.
    const terms: usize = if (g.rarely(4)) g.range(10, 90) else g.range(1, 5);
    var sum: std.ArrayList([]const u8) = .empty;
    for (0..terms) |_| try sum.append(g.a, try g.print("{s}[]", .{g.symbolic.items[g.below(g.symbolic.items.len)]}));
    const total = try std.mem.join(g.a, " + ", sum.items);
    std.mem.reverse([]const u8, sum.items);
    const reversed = try std.mem.join(g.a, " + ", sum.items);
    const sense = if (g.coin()) "minimize" else "maximize";
    try g.decls.append(g.a, .{
        .o = try g.print("{s} total {{ {s} }}", .{ sense, total }),
        .v = try g.print("{s} total {{ {s} }}", .{ sense, reversed }),
    });
}

/// Draws one program from `smith`; see the file comment.
pub fn generate(a: Allocator, smith: *Smith) !Program {
    var g: Gen = .{ .smith = smith, .a = a };
    for (0..g.range(1, 4)) |_| try g.table();
    if (g.coin()) try g.domain();
    const chain = g.rarely(8);
    const count: usize = if (chain) g.range(15, 60) else g.range(1, 8);
    for (0..count) |_| {
        if (g.rarely(10)) try recursion(&g) else try derived(&g, chain);
        if (g.rarely(6)) try change(&g);
    }
    if (g.rarely(3)) try model(&g);
    var o: std.Io.Writer.Allocating = .init(a);
    var v: std.Io.Writer.Allocating = .init(a);
    // Every aggregate the templates use, imported once.
    try o.writer.writeAll("use std::{sum, count, min, max, avg, argmin, argmax, median, quantile, stddev, stringAgg};\n");
    try v.writer.writeAll("use std::{sum, count, min, max, avg, argmin, argmax, median, quantile, stddev, stringAgg};\n");
    for (g.decls.items) |decl| try o.writer.print("{s}\n", .{decl.o});
    var i = g.decls.items.len;
    while (i > 0) {
        i -= 1;
        try v.writer.print("{s}\n", .{g.decls.items[i].v});
    }
    return .{ .source = try o.toOwnedSliceSentinel(0), .variant = try v.toOwnedSliceSentinel(0), .files = g.files.items };
}
