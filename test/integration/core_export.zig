//! The core calculus of `semantics/Mica/Syntax.lean`, written as the JSON
//! that the Lean oracle (`mica-oracle`, see `semantics/Main.lean`) reads.
//!
//! Elaboration itself is `language/Core.zig`, shared with the planner; this
//! file only encodes Core as Lean expects it:
//!
//! - `forall v in r { φ }` is `not (exists v { r(v) and not φ })`;
//! - a decision bound is a comparison of its decision column;
//! - a constant in a decision column of a `choose` call is a fresh variable
//!   tested against it (decision columns hold decisions syntactically);
//! - a requirement body quantifies its non-key variables;
//! - quantified variables are nested so that a defined variable is
//!   quantified inside the variables its definition reads.
//!
//! Variables are named `v<ref>` and relations `r<id>` (AIR identities).
//! External tables become fact relations `e<i>`, one per distinct table and
//! column types, with the rows `External.load` returns; a program that reads
//! one without a loader is unsupported.
//!
//! Lifetimes: the core tree and all scratch state live in the caller's arena;
//! loaded rows too.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const Air = mica.Air;
const Core = mica.Core;
const Calls = mica.Calls;
const types = mica.types;
const Allocator = std.mem.Allocator;
const Ref = Air.Ref;

pub const Error = Allocator.Error || std.Io.Writer.Error || error{Unsupported};

/// Rows of an external table: of its `width` columns, column `columns[i]`
/// read as `column_types[i]`, allocated in the given arena.
pub const External = struct {
    context: *anyopaque,
    load: *const fn (context: *anyopaque, a: Allocator, table: []const u8, width: u32, columns: []const u32, column_types: []const types.Type) anyerror![]const []const types.Value,
};

/// One external scan, as a fact relation `e<index>`.
const Scan = struct { table: []const u8, width: u32, columns: []const u32, types: []const types.Type };

pub const Term = union(enum) {
    variable: Ref,
    constant: types.Value,
    binary: struct { op: []const u8, lhs: *const Term, rhs: *const Term },
    app: struct { function: []const u8, arg: *const Term },
    string_test: struct { function: []const u8, lhs: *const Term, rhs: *const Term },
};

/// `parameter`: a quantile, or a separator (`Air.Aggregate.parameter`).
pub const Aggregate = struct { kind: Air.Aggregate.Kind, type: []const u8, args: []const Term, result: Ref, parameter: ?types.Value = null };

pub const Formula = union(enum) {
    tt,
    /// A call of relation `relation`, or of external scan `relation` (`e<i>`).
    atom: struct { relation: Air.RelationId, args: []const Term, external: bool = false },
    bind: struct { variable: Ref, term: *const Term },
    cmp: struct { op: []const u8, lhs: *const Term, rhs: *const Term },
    conj: [2]*const Formula,
    disj: [2]*const Formula,
    neg: *const Formula,
    ex: struct { variable: Ref, body: *const Formula },
    reduce: struct { locals: []const Ref, body: *const Formula, aggregates: []const Aggregate },
};

/// Write `air` as a core program (declarations and strata) to `w`. External
/// tables are read through `external`.
pub fn write(a: Allocator, air: *const Air, w: *std.Io.Writer, external: ?External) anyerror!void {
    var scans: std.ArrayList(Scan) = .empty;
    for (air.instructions) |inst| switch (inst.data) {
        .external => |ext| {
            const column_types = try scanTypes(a, air, ext.arguments);
            if (findScan(scans.items, ext.table, ext.columns, column_types) == null) try scans.append(a, .{ .table = ext.table, .width = ext.width, .columns = ext.columns, .types = column_types });
        },
        else => {},
    };
    if (scans.items.len != 0 and external == null) return error.Unsupported;
    var core = try Core.elaborate(a, air);
    defer core.deinit();
    var e: Elaborator = .{ .a = a, .air = air, .scans = scans.items };
    try w.writeAll("{\"decls\":[");
    var first = true;
    for (scans.items, 0..) |scan, index| {
        if (!first) try w.writeAll(",");
        first = false;
        try writeScan(w, a, external.?, scan, index);
    }
    for (core.declarations) |d| {
        if (air.relations[d.definition.relation].headDomain()) |check| if (air.relations[check.target].kind == .variable) continue;
        if (!first) try w.writeAll(",");
        first = false;
        try e.declaration(d, w);
    }
    // Check the promised domain against the oracle's own grounded keys,
    // without treating the decision values as data.
    try w.writeAll("],\"domains\":[");
    first = true;
    for (air.relations, 0..) |relation, id| {
        const check = relation.headDomain() orelse continue;
        if (air.relations[check.target].kind != .variable) continue;
        if (!first) try w.writeAll(",");
        first = false;
        try w.print("{{\"rel\":\"r{d}\",\"decision\":\"r{d}\",\"promised\":\"r{d}\",\"complete\":{}}}", .{ id, check.target, check.promised, check.complete });
    }
    try w.writeAll("],\"strata\":[");
    if (scans.items.len != 0) {
        try w.writeAll("[");
        for (0..scans.items.len) |index| try w.print("{s}\"e{d}\"", .{ if (index == 0) "" else ",", index });
        try w.writeAll("]");
    }
    for (try strata(a, air), 0..) |component, i| {
        if (i != 0 or scans.items.len != 0) try w.writeAll(",");
        try w.writeAll("[");
        for (component, 0..) |id, j| {
            if (j != 0) try w.writeAll(",");
            try w.print("\"r{d}\"", .{id});
        }
        try w.writeAll("]");
    }
    // `key` columns: at most one row per key (`Program.KeyViolated`). A
    // relation read by value without keys (`Air.Key.prefix`) has
    // a key of that prefix: of no columns for `fee`, at most one row.
    try w.writeAll("],\"keys\":[");
    var first_key = true;
    for (air.relations, 0..) |relation, id| {
        if (relation.kind != .relation or relation.key == .none) continue;
        if (!first_key) try w.writeAll(",");
        first_key = false;
        try w.print("{{\"rel\":\"r{d}\",\"cols\":[", .{id});
        if (relation.key.readPrefix()) |width| {
            for (0..width) |column| try w.print("{s}{d}", .{ if (column == 0) "" else ",", column });
        } else for (relation.key.declared(), 0..) |column, i| try w.print("{s}{d}", .{ if (i == 0) "" else ",", column });
        try w.writeAll("]}");
    }
    try w.writeAll("]}");
}

fn findScan(scans: []const Scan, table: []const u8, columns: []const u32, column_types: []const types.Type) ?usize {
    for (scans, 0..) |scan, index| {
        if (std.mem.eql(u8, scan.table, table) and std.mem.eql(u32, scan.columns, columns) and std.mem.eql(types.Type, scan.types, column_types)) return index;
    }
    return null;
}

fn scanTypes(a: Allocator, air: *const Air, arguments: []const Ref) Allocator.Error![]const types.Type {
    const column_types = try a.alloc(types.Type, arguments.len);
    for (column_types, arguments) |*ty, arg| ty.* = air.instructions[arg].result_kind.scalar;
    return column_types;
}

/// The rows of external scan `index` as a `facts` declaration.
fn writeScan(w: *std.Io.Writer, a: Allocator, external: External, scan: Scan, index: usize) anyerror!void {
    const rows = try external.load(external.context, a, scan.table, scan.width, scan.columns, scan.types);
    try w.print("{{\"facts\":{{\"rel\":\"e{d}\",\"rows\":[", .{index});
    for (rows, 0..) |row, i| {
        if (i != 0) try w.writeAll(",");
        try w.writeAll("[");
        for (row, 0..) |value, j| {
            if (j != 0) try w.writeAll(",");
            try writeValue(w, value);
        }
        try w.writeAll("]");
    }
    try w.writeAll("]}}");
}

/// Encodes Core declarations as Lean declarations.
const Elaborator = struct {
    a: Allocator,
    air: *const Air,
    /// External scans, by fact relation index (`e<i>`).
    scans: []const Scan = &.{},
    /// Fresh variables introduced so far (named past the AIR refs).
    fresh: u32 = 0,

    fn declaration(e: *Elaborator, declaration_: Core.Declaration, w: *std.Io.Writer) Error!void {
        const d = declaration_.definition;
        const relation = e.air.relations[d.relation];
        const core_body = declaration_.body orelse return e.facts(d, w);
        const body = try e.formula(core_body);
        switch (relation.kind) {
            .relation => {
                try w.print("{{\"defn\":{{\"rel\":\"r{d}\",\"params\":", .{d.relation});
                try writeVars(w, d.parameters);
                try w.writeAll(",\"body\":");
                try writeFormula(w, body);
                try w.writeAll("}}");
            },
            .variable => {
                const keys = d.parameters[0..@min(relation.kind.variable.key_count, d.parameters.len)];
                try w.print("{{\"var\":{{\"rel\":\"r{d}\",\"keys\":", .{d.relation});
                try writeVars(w, keys);
                try w.writeAll(",\"cols\":[");
                for (d.parameters[keys.len..], 0..) |col, i| {
                    if (i != 0) try w.writeAll(",");
                    const kind = if (i < relation.kind.variable.decisions.len) @tagName(relation.kind.variable.decisions[i]) else "continuous";
                    try w.print("[\"v{d}\",\"{s}\"]", .{ col, kind });
                }
                try w.writeAll("],\"body\":");
                try writeFormula(w, body);
                try w.writeAll("}}");
            },
            .requirement => {
                const keyword = if (relation.metadata.role == .expectation) "check" else "require";
                try w.print("{{\"{s}\":{{\"rel\":\"r{d}\",\"keys\":", .{ keyword, d.relation });
                try writeVars(w, d.parameters);
                var hidden: std.ArrayList(Ref) = .empty;
                for (try e.free(body)) |v| if (std.mem.indexOfScalar(Ref, d.parameters, v) == null) try hidden.append(e.a, v);
                const closed = try e.quantify(hidden.items, body);
                // A requirement or expectation states its instances
                // (`Decl.require`, `Decl.check`): a domain and the condition
                // each must satisfy.
                try w.writeAll(",\"dom\":");
                try writeFormula(w, try e.formula(declaration_.domain.formula));
                try w.writeAll(",\"cond\":");
                try writeFormula(w, closed);
                try w.writeAll("}}");
            },
            .minimize, .maximize => {
                if (d.parameters.len == 0) return error.Unsupported;
                try w.print("{{\"objective\":{{\"sense\":\"{s}\",\"rel\":\"r{d}\",\"result\":\"v{d}\",\"body\":", .{ @tagName(relation.kind), d.relation, d.parameters[d.parameters.len - 1] });
                try writeFormula(w, body);
                try w.writeAll("}}");
            },
        }
    }

    /// A relation's rows, ranges, `empty` or `unit` body as facts.
    fn facts(e: *Elaborator, d: Air.Definition, w: *std.Io.Writer) Error!void {
        switch (e.air.instructions[d.body].data) {
            .facts => |rows| {
                try w.print("{{\"facts\":{{\"rel\":\"r{d}\",\"rows\":[", .{d.relation});
                var first = true;
                for (rows) |row| switch (e.air.instructions[row].data) {
                    .row => |values| {
                        if (!first) try w.writeAll(",");
                        first = false;
                        try w.writeAll("[");
                        for (values, 0..) |ref, i| {
                            if (i != 0) try w.writeAll(",");
                            try writeValue(w, try e.constant(ref));
                        }
                        try w.writeAll("]");
                    },
                    .range => |r| {
                        const lo = try e.constant(r.lhs);
                        const hi = try e.constant(r.rhs);
                        switch (lo) {
                            inline .u8, .u32, .u64, .u128, .i32, .i64 => |start, tag| {
                                var v = start;
                                while (v < @field(hi, @tagName(tag))) : (v += 1) {
                                    if (!first) try w.writeAll(",");
                                    first = false;
                                    try w.writeAll("[");
                                    try writeValue(w, @unionInit(types.Value, @tagName(tag), v));
                                    try w.writeAll("]");
                                }
                            },
                            else => return error.Unsupported,
                        }
                    },
                    else => return error.Unsupported,
                };
                return w.writeAll("]}}");
            },
            .empty => return w.print("{{\"facts\":{{\"rel\":\"r{d}\",\"rows\":[]}}}}", .{d.relation}),
            .unit => return w.print("{{\"facts\":{{\"rel\":\"r{d}\",\"rows\":[[]]}}}}", .{d.relation}),
            else => unreachable,
        }
    }

    fn constant(e: *Elaborator, ref: Ref) Error!types.Value {
        return switch (e.air.instructions[ref].data) {
            .constant => |v| v,
            else => error.Unsupported,
        };
    }

    fn isVariable(e: *const Elaborator, ref: Ref) bool {
        return switch (e.air.instructions[ref].data) {
            .arg, .variable => true,
            else => false,
        };
    }

    fn new(e: *Elaborator, f: Formula) Allocator.Error!*const Formula {
        const result = try e.a.create(Formula);
        result.* = f;
        return result;
    }

    fn newTerm(e: *Elaborator, t: Term) Allocator.Error!*const Term {
        const result = try e.a.create(Term);
        result.* = t;
        return result;
    }

    fn conj(e: *Elaborator, lhs: *const Formula, rhs: *const Formula) Allocator.Error!*const Formula {
        if (lhs.* == .tt) return rhs;
        if (rhs.* == .tt) return lhs;
        return e.new(.{ .conj = .{ lhs, rhs } });
    }

    fn term(e: *Elaborator, ref: Ref) Error!*const Term {
        const result = try e.a.create(Term);
        result.* = switch (e.air.instructions[ref].data) {
            .arg, .variable => .{ .variable = ref },
            .constant => |v| .{ .constant = v },
            inline .add, .subtract, .multiply, .divide, .remainder => |pair, tag| .{ .binary = .{
                .op = switch (tag) {
                    .add => "add",
                    .subtract => "sub",
                    .multiply => "mul",
                    .divide => "div",
                    .remainder => "rem",
                    else => unreachable,
                },
                .lhs = try e.term(pair.lhs),
                .rhs = try e.term(pair.rhs),
            } },
            .math => |m| .{ .app = .{ .function = @tagName(m.function), .arg = try e.term(m.input) } },
            // The oracle converts between numbers only.
            .convert => |c| if (!c.function.target().isNumeric() or !e.air.instructions[c.input].result_kind.scalar.isNumeric())
                return error.Unsupported
            else
                .{ .app = .{ .function = @tagName(c.function), .arg = try e.term(c.input) } },
            .string_match => |s| .{ .string_test = .{ .function = @tagName(s.function), .lhs = try e.term(s.lhs), .rhs = try e.term(s.rhs) } },
            else => return error.Unsupported,
        };
        return result;
    }

    fn comparison(op: Core.Comparison) []const u8 {
        return switch (op) {
            .equal => "eq",
            .not_equal => "ne",
            .less => "lt",
            .less_equal => "le",
            .greater => "gt",
            .greater_equal => "ge",
        };
    }

    /// Encode the Core formula `f`.
    fn formula(e: *Elaborator, f: *const Core.Formula) Error!*const Formula {
        return switch (f.*) {
            .tt => e.new(.tt),
            .ff => e.new(.{ .neg = try e.new(.tt) }),
            .atom => |a| e.call(a),
            .bind => |b| e.new(.{ .bind = .{ .variable = b.variable, .term = try e.term(b.value) } }),
            .cmp => |c| e.new(.{ .cmp = .{ .op = comparison(c.op), .lhs = try e.term(c.lhs), .rhs = try e.term(c.rhs) } }),
            .bound => |b| e.new(.{ .cmp = .{
                .op = switch (b.side) {
                    .lower => "ge",
                    .upper => "le",
                    .fixed => "eq",
                    .present => return error.Unsupported,
                },
                .lhs = try e.term(b.column),
                .rhs = try e.term(b.endpoint),
            } }),
            .conj => |c| blk: {
                var result = try e.new(.tt);
                for (c.items) |item| result = try e.conj(result, try e.formula(item));
                break :blk result;
            },
            .disj => |pair| e.new(.{ .disj = .{ try e.formula(pair.lhs), try e.formula(pair.rhs) } }),
            .neg => |n| e.new(.{ .neg = try e.formula(n.inner) }),
            .exists => |q| e.quantify(q.variables, try e.formula(q.body)),
            .forall => |q| blk: {
                const domain = try e.new(.{ .atom = .{ .relation = q.relation, .args = try e.a.dupe(Term, &.{.{ .variable = q.variable }}) } });
                const counterexample = try e.conj(domain, try e.new(.{ .neg = try e.formula(q.body) }));
                break :blk e.new(.{ .neg = try e.new(.{ .ex = .{ .variable = q.variable, .body = counterexample } }) });
            },
            .reduce => |r| blk: {
                const body = if (r.input) |input| try e.formula(input) else try e.new(.tt);
                const aggregates = try e.a.alloc(Aggregate, r.aggregates.len);
                for (r.aggregates, aggregates) |agg, *dest| {
                    const args = try e.a.alloc(Term, agg.arguments.len);
                    for (agg.arguments, args) |arg, *t| t.* = (try e.term(arg)).*;
                    dest.* = .{ .kind = agg.kind, .type = @tagName(e.air.instructions[agg.result].result_kind.scalar), .args = args, .result = agg.result, .parameter = agg.parameter };
                }
                var result = try e.new(.{ .reduce = .{ .locals = r.locals, .body = body, .aggregates = aggregates } });
                // A constant `else` (`Air.Aggregate.default`): the reduce where a
                // contribution has a value, the default where none has, as
                // `(exists locals, w { body and w := value } and reduce) or
                // (not exists ... and result := default)`.
                for (r.aggregates) |agg| assert(agg.default == null or r.aggregates.len == 1);
                if (r.aggregates.len == 1) if (r.aggregates[0].default) |default| {
                    const agg = r.aggregates[0];
                    var variables: std.ArrayList(Ref) = .empty;
                    try variables.appendSlice(e.a, r.locals);
                    var valued = body;
                    for (agg.arguments) |arg| {
                        const t = try e.term(arg);
                        if (t.* == .variable) continue;
                        const fresh: Ref = @intCast(e.air.instructions.len + e.fresh);
                        e.fresh += 1;
                        try variables.append(e.a, fresh);
                        valued = try e.conj(valued, try e.new(.{ .bind = .{ .variable = fresh, .term = t } }));
                    }
                    const witness = try e.quantify(variables.items, valued);
                    const value = try e.a.create(Term);
                    value.* = .{ .constant = default };
                    const fallback = try e.new(.{ .bind = .{ .variable = agg.result, .term = value } });
                    result = try e.new(.{ .disj = .{ try e.conj(witness, result), try e.conj(try e.new(.{ .neg = witness }), fallback) } });
                };
                if (r.post) |post| result = try e.conj(result, try e.formula(post));
                break :blk result;
            },
        };
    }

    fn call(e: *Elaborator, a: Core.Atom) Error!*const Formula {
        const args = try e.a.alloc(Term, a.args.len);
        switch (a.source) {
            .external => |ref| {
                for (a.args, args) |arg, *t| t.* = (try e.term(arg)).*;
                const ext = e.air.instructions[ref].data.external;
                const index = findScan(e.scans, ext.table, ext.columns, try scanTypes(e.a, e.air, ext.arguments)).?;
                return e.new(.{ .atom = .{ .relation = @intCast(index), .args = args, .external = true } });
            },
            .relation => |relation| {
                const called = e.air.relations[relation];
                // Decision columns hold decisions identified syntactically: a
                // constant there is a test (well-formedness, `Mica.Syntax`),
                // `exists f { r(..., f, ...) and f = c }`.
                var tests: std.ArrayList(struct { variable: Ref, value: Ref }) = .empty;
                for (a.args, args, 0..) |arg, *t, i| {
                    if (called.kind == .variable and i >= called.kind.variable.key_count and !e.isVariable(arg)) {
                        const fresh: Ref = @intCast(e.air.instructions.len + e.fresh);
                        e.fresh += 1;
                        t.* = .{ .variable = fresh };
                        try tests.append(e.a, .{ .variable = fresh, .value = arg });
                    } else t.* = (try e.term(arg)).*;
                }
                var result = try e.new(.{ .atom = .{ .relation = relation, .args = args } });
                for (tests.items) |test_| result = try e.conj(result, try e.new(.{ .cmp = .{
                    .op = "eq",
                    .lhs = try e.newTerm(.{ .variable = test_.variable }),
                    .rhs = try e.term(test_.value),
                } }));
                for (tests.items) |test_| result = try e.new(.{ .ex = .{ .variable = test_.variable, .body = result } });
                return result;
            },
        }
    }

    /// `exists vars { body }`, nested so that a defined variable is quantified
    /// inside the variables its definition reads.
    fn quantify(e: *Elaborator, vars: []const Ref, body: *const Formula) Error!*const Formula {
        var rest: std.ArrayList(Ref) = .empty;
        try rest.appendSlice(e.a, vars);
        var ordered: std.ArrayList(Ref) = .empty;
        while (rest.items.len != 0) {
            const index = for (rest.items, 0..) |v, i| {
                const deps = try e.dependencies(v, body) orelse break i;
                const ready = for (deps) |d| {
                    if (d != v and std.mem.indexOfScalar(Ref, rest.items, d) != null) break false;
                } else true;
                if (ready) break i;
            } else 0;
            try ordered.append(e.a, rest.orderedRemove(index));
        }
        var result = body;
        var i = ordered.items.len;
        while (i > 0) {
            i -= 1;
            result = try e.new(.{ .ex = .{ .variable = ordered.items[i], .body = result } });
        }
        return result;
    }

    /// The variables `v`'s definition in `f` reads, if `f` defines `v`.
    fn dependencies(e: *Elaborator, v: Ref, f: *const Formula) Allocator.Error!?[]const Ref {
        switch (f.*) {
            .bind => |b| if (b.variable == v) {
                var out: std.ArrayList(Ref) = .empty;
                try termVars(e.a, b.term, &out);
                return out.items;
            },
            .conj, .disj => |pair| return try e.dependencies(v, pair[0]) orelse try e.dependencies(v, pair[1]),
            .neg => |inner| return e.dependencies(v, inner),
            .ex => |q| return e.dependencies(v, q.body),
            .reduce => |r| for (r.aggregates) |agg| if (agg.result == v) {
                var out: std.ArrayList(Ref) = .empty;
                for (try e.free(r.body)) |x| if (std.mem.indexOfScalar(Ref, r.locals, x) == null) try out.append(e.a, x);
                for (agg.args) |*t| try termVars(e.a, t, &out);
                return out.items;
            },
            else => {},
        }
        return null;
    }

    /// Free variables of `f` (aggregate results included), with repeats.
    fn free(e: *Elaborator, f: *const Formula) Allocator.Error![]const Ref {
        var out: std.ArrayList(Ref) = .empty;
        switch (f.*) {
            .tt => {},
            .atom => |atom| for (atom.args) |*t| try termVars(e.a, t, &out),
            .bind => |b| {
                try out.append(e.a, b.variable);
                try termVars(e.a, b.term, &out);
            },
            .cmp => |c| {
                try termVars(e.a, c.lhs, &out);
                try termVars(e.a, c.rhs, &out);
            },
            .conj, .disj => |pair| {
                try out.appendSlice(e.a, try e.free(pair[0]));
                try out.appendSlice(e.a, try e.free(pair[1]));
            },
            .neg => |inner| try out.appendSlice(e.a, try e.free(inner)),
            .ex => |q| for (try e.free(q.body)) |v| if (v != q.variable) try out.append(e.a, v),
            .reduce => |r| {
                var inner: std.ArrayList(Ref) = .empty;
                try inner.appendSlice(e.a, try e.free(r.body));
                for (r.aggregates) |agg| for (agg.args) |*t| try termVars(e.a, t, &inner);
                for (inner.items) |v| if (std.mem.indexOfScalar(Ref, r.locals, v) == null) try out.append(e.a, v);
                for (r.aggregates) |agg| try out.append(e.a, agg.result);
            },
        }
        // Distinct, first occurrence order.
        var distinct: std.ArrayList(Ref) = .empty;
        for (out.items) |v| if (std.mem.indexOfScalar(Ref, distinct.items, v) == null) try distinct.append(e.a, v);
        return distinct.items;
    }
};

fn termVars(a: Allocator, t: *const Term, out: *std.ArrayList(Ref)) Allocator.Error!void {
    switch (t.*) {
        .variable => |v| try out.append(a, v),
        .constant => {},
        .binary => |b| {
            try termVars(a, b.lhs, out);
            try termVars(a, b.rhs, out);
        },
        .app => |app| try termVars(a, app.arg, out),
        .string_test => |s| {
            try termVars(a, s.lhs, out);
            try termVars(a, s.rhs, out);
        },
    }
}

/// Strongly connected components of the call graph, dependencies first.
fn strata(a: Allocator, air: *const Air) Allocator.Error![]const []const Air.RelationId {
    return (try Calls.components(a, air.calls.callees)).members;
}

fn writeVars(w: *std.Io.Writer, vars: []const Ref) std.Io.Writer.Error!void {
    try w.writeAll("[");
    for (vars, 0..) |v, i| {
        if (i != 0) try w.writeAll(",");
        try w.print("\"v{d}\"", .{v});
    }
    try w.writeAll("]");
}

fn writeString(w: *std.Io.Writer, s: []const u8) std.Io.Writer.Error!void {
    try w.writeAll("\"");
    for (s) |ch| switch (ch) {
        '"' => try w.writeAll("\\\""),
        '\\' => try w.writeAll("\\\\"),
        0...0x1f => try w.print("\\u{x:0>4}", .{ch}),
        else => try w.writeByte(ch),
    };
    try w.writeAll("\"");
}

pub fn writeValue(w: *std.Io.Writer, v: types.Value) std.Io.Writer.Error!void {
    switch (v) {
        inline .u8, .u32, .u64, .u128, .i32, .i64 => |n, tag| try w.print("{{\"" ++ @tagName(tag) ++ "\":\"{d}\"}}", .{n}),
        // Negative zero is stored as positive zero; floats travel as their bits.
        inline .f32, .f64 => |x, tag| {
            const Bits = @Int(.unsigned, @bitSizeOf(@TypeOf(x)));
            const bits: Bits = @bitCast(if (x == 0) @as(@TypeOf(x), 0) else x);
            try w.print("{{\"" ++ @tagName(tag) ++ "\":\"{d}\"}}", .{bits});
        },
        .string => |s| {
            try w.writeAll("{\"str\":");
            try writeString(w, s);
            try w.writeAll("}");
        },
        .bool => |b| try w.print("{{\"bool\":{}}}", .{b}),
    }
}

fn writeTerm(w: *std.Io.Writer, t: *const Term) std.Io.Writer.Error!void {
    switch (t.*) {
        .variable => |v| try w.print("{{\"var\":\"v{d}\"}}", .{v}),
        .constant => |v| {
            try w.writeAll("{\"const\":");
            try writeValue(w, v);
            try w.writeAll("}");
        },
        .binary => |b| {
            try w.print("{{\"bin\":{{\"op\":\"{s}\",\"lhs\":", .{b.op});
            try writeTerm(w, b.lhs);
            try w.writeAll(",\"rhs\":");
            try writeTerm(w, b.rhs);
            try w.writeAll("}}");
        },
        .app => |app| {
            try w.print("{{\"app\":{{\"fn\":\"{s}\",\"arg\":", .{app.function});
            try writeTerm(w, app.arg);
            try w.writeAll("}}");
        },
        .string_test => |s| {
            try w.print("{{\"test\":{{\"fn\":\"{s}\",\"lhs\":", .{s.function});
            try writeTerm(w, s.lhs);
            try w.writeAll(",\"rhs\":");
            try writeTerm(w, s.rhs);
            try w.writeAll("}}");
        },
    }
}

fn writeFormula(w: *std.Io.Writer, f: *const Formula) std.Io.Writer.Error!void {
    switch (f.*) {
        .tt => try w.writeAll("\"tt\""),
        .atom => |atom| {
            try w.print("{{\"atom\":{{\"rel\":\"{c}{d}\",\"args\":[", .{ @as(u8, if (atom.external) 'e' else 'r'), atom.relation });
            for (atom.args, 0..) |*t, i| {
                if (i != 0) try w.writeAll(",");
                try writeTerm(w, t);
            }
            try w.writeAll("]}}");
        },
        .bind => |b| {
            try w.print("{{\"bind\":{{\"var\":\"v{d}\",\"term\":", .{b.variable});
            try writeTerm(w, b.term);
            try w.writeAll("}}");
        },
        .cmp => |c| {
            try w.print("{{\"cmp\":{{\"op\":\"{s}\",\"lhs\":", .{c.op});
            try writeTerm(w, c.lhs);
            try w.writeAll(",\"rhs\":");
            try writeTerm(w, c.rhs);
            try w.writeAll("}}");
        },
        inline .conj, .disj => |pair, tag| {
            try w.writeAll(if (tag == .conj) "{\"and\":[" else "{\"or\":[");
            try writeFormula(w, pair[0]);
            try w.writeAll(",");
            try writeFormula(w, pair[1]);
            try w.writeAll("]}");
        },
        .neg => |inner| {
            try w.writeAll("{\"not\":");
            try writeFormula(w, inner);
            try w.writeAll("}");
        },
        .ex => |q| {
            try w.print("{{\"ex\":{{\"var\":\"v{d}\",\"body\":", .{q.variable});
            try writeFormula(w, q.body);
            try w.writeAll("}}");
        },
        .reduce => |r| {
            try w.writeAll("{\"reduce\":{\"locals\":");
            try writeVars(w, r.locals);
            try w.writeAll(",\"body\":");
            try writeFormula(w, r.body);
            try w.writeAll(",\"aggs\":[");
            for (r.aggregates, 0..) |agg, i| {
                if (i != 0) try w.writeAll(",");
                try w.print("{{\"kind\":\"{s}\",\"ty\":\"{s}\",\"result\":\"v{d}\",\"args\":[", .{ @tagName(agg.kind), agg.type, agg.result });
                for (agg.args, 0..) |*t, j| {
                    if (j != 0) try w.writeAll(",");
                    try writeTerm(w, t);
                }
                try w.writeAll("]");
                if (agg.parameter) |parameter| {
                    try w.writeAll(",\"param\":");
                    try writeValue(w, parameter);
                }
                try w.writeAll("}");
            }
            try w.writeAll("]}}");
        },
    }
}
