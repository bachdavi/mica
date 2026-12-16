//! Core: AIR elaborated into the core calculus of `semantics/Mica/Syntax.lean`.
//! It is the single elaboration both the planner (`Plan`) and the Lean oracle
//! export (`test/integration/core_export.zig`) consume, so they cannot disagree about:
//!
//! - definitions and tests: an equality `v = e` *defines* `v` (`bind`) when
//!   nothing else in its scope binds `v` (no enclosing scope, no positive
//!   call, no aggregate result, no earlier definition) and `e` does not
//!   read `v`; otherwise it *tests* (`cmp`);
//! - decision bounds of a `choose` body (`bound`, a comparison of a decision
//!   column with a data value);
//! - groups: a reduce has a result for every binding of its groups that
//!   the rest of its conjunction or an enclosing scope supplies. A group
//!   bound by neither (`Reduce.unbound`), or bound only by a projection
//!   (`Reduce.undomained`), is an error (`decisions`);
//! - key domains of `choose` declarations (`Formula.instDom`): the
//!   decision-independent calls connected to the keys and the comparisons
//!   and definitions among keys, else also the keys of `choose` calls.
//!   A requirement or `expect` states its instances instead: its domain is
//!   the call of its `{name}$domain` relation in its body (`true` when it
//!   has no `forall`/`implies` chain, so one instance). Data its body reads
//!   besides that call selects nothing.
//!
//! Terms stay AIR instructions (`Air.Ref`): variables, constants and
//! expressions are shared with AIR, and every formula node keeps the AIR
//! instruction it comes from (its location, and the identity the planner
//! uses for computed columns). Encodings only Lean needs (fresh variables for
//! constant decision arguments, `forall` as `not exists`, quantifying a
//! requirement's non-key variables, quantifier nesting) are left to the
//! serializer.
//!
//! Lifetimes: everything lives in the Core's arena; AIR is borrowed and must
//! outlive the Core.
const std = @import("std");
const assert = std.debug.assert;
const Air = @import("Air.zig");
const Ast = @import("Ast.zig");
const types = @import("../types.zig");
const snaptest = @import("../testing/snaptest.zig");
const Allocator = std.mem.Allocator;
const Ref = Air.Ref;
const Core = @This();

arena: std.heap.ArenaAllocator,
air: *const Air,
/// One per AIR definition, in order.
declarations: []const Declaration,
/// Per relation: whether it depends on decisions (a `choose` relation, or one
/// whose definitions call such a relation; `Program.data` is the negation).
decision_relations: []const bool,

pub const Comparison = enum { equal, not_equal, less, less_equal, greater, greater_equal };

pub const Atom = struct {
    pub const Source = union(enum) { relation: Air.RelationId, external: Ref };
    ref: Ref,
    source: Source,
    /// Variables and constants.
    args: []const Ref,
};

pub const Bind = struct { ref: Ref, variable: Ref, value: Ref };
pub const Cmp = struct { ref: Ref, op: Comparison, lhs: Ref, rhs: Ref };
/// A decision bound of a `choose` body: AIR writes `column >= endpoint` as the
/// equality `variable = endpoint` of a fresh bound variable.
pub const Bound = struct {
    ref: Ref,
    decision: usize,
    side: @FieldType(Air.Definition.Bound, "side"),
    variable: Ref,
    column: Ref,
    endpoint: Ref,
};
pub const Reduce = struct {
    ref: Ref,
    locals: []const Ref,
    groups: []const Ref,
    input: ?*const Formula,
    post: ?*const Formula,
    aggregates: []const Air.Aggregate,
    /// The groups neither the enclosing scope nor another conjunct binds.
    unbound: []const Ref,
    /// The groups bound around the reduce, but not by a domain
    /// (`Elaborator.domainBinds`): only by a projection such as
    /// `tag(_, g)`, whose values are those its data happens to have.
    undomained: []const Ref,
};

pub const Formula = union(enum) {
    tt: Ref,
    ff: Ref,
    atom: Atom,
    bind: Bind,
    cmp: Cmp,
    bound: Bound,
    conj: struct { ref: Ref, items: []const *const Formula },
    disj: struct { ref: Ref, lhs: *const Formula, rhs: *const Formula },
    neg: struct { ref: Ref, inner: *const Formula },
    exists: struct { ref: Ref, variables: []const Ref, body: *const Formula },
    forall: struct { ref: Ref, variable: Ref, relation: Air.RelationId, body: *const Formula },
    reduce: Reduce,

    /// The AIR instruction the formula comes from.
    pub fn ref(f: *const Formula) Ref {
        return switch (f.*) {
            inline else => |data| if (@TypeOf(data) == Ref) data else data.ref,
        };
    }
};

/// The instances of a requirement or `expect`, or the keys of a `choose`
/// declaration.
pub const Domain = union(enum) {
    /// Not a requirement, `expect` or `choose` declaration.
    none,
    /// Only for a `choose` body: an `or` where its domain is read
    /// (`Formula.dom` is none). The planner then takes the keys from the
    /// body's rows.
    unsupported,
    /// For a requirement or `expect`: the call of its `{name}$domain`
    /// relation, a conjunct of its body, or `true` when it states no
    /// instances. For a `choose` declaration: a formula of calls (of data
    /// relations, and possibly of `choose` relations, read at their keys only),
    /// `exists`, and comparisons and definitions among keys.
    formula: *const Formula,
};

pub const Declaration = struct {
    definition: Air.Definition,
    /// Null for facts (rows, ranges, `empty` and `unit` bodies of relations).
    body: ?*const Formula,
    domain: Domain = .none,
};

pub fn deinit(core: *Core) void {
    core.arena.deinit();
    core.* = undefined;
}

/// Elaborate `air`, which must have no diagnostics.
pub fn elaborate(gpa: Allocator, air: *const Air) Allocator.Error!Core {
    assert(air.diagnostics.len == 0);
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    const decision_relations = try decisionRelations(a, air);
    const projecting = try projectingInstances(a, air);
    const declarations = try a.alloc(Declaration, air.definitions.len);
    for (air.definitions, declarations) |d, *dest| {
        const relation = air.relations[d.relation];
        const facts = relation.kind == .relation and switch (air.instructions[d.body].data) {
            .facts, .empty, .unit => true,
            else => false,
        };
        if (facts) {
            dest.* = .{ .definition = d, .body = null };
            continue;
        }
        var e: Elaborator = .{ .a = a, .air = air, .projecting = projecting };
        for (d.domain_columns) |column| try e.domains.append(a, d.parameters[column]);
        if (relation.kind == .variable) {
            e.bounds = d.bounds;
            e.columns = d.parameters[@min(relation.kind.variable.key_count, d.parameters.len)..];
        }
        const body = try e.formula(d.body, &.{});
        const keys: ?[]const Ref = switch (relation.kind) {
            .requirement => d.parameters,
            .variable => d.parameters[0..@min(relation.kind.variable.key_count, d.parameters.len)],
            else => null,
        };
        dest.* = .{
            .definition = d,
            .body = body,
            .domain = if (relation.kind == .requirement) try checkDomain(a, air, body) else if (keys) |k| try instanceDomain(a, air, decision_relations, k, body) else .none,
        };
    }
    return .{ .arena = arena, .air = air, .declarations = declarations, .decision_relations = decision_relations };
}

/// Per relation: whether it is the instances of a requirement or `expect`
/// (`{name}$domain`) whose definition binds some column only by a
/// projection (`Elaborator.domainBinds`), as `forall n where edges(n, _, _)`
/// does. A call of it is then no domain for its arguments.
fn projectingInstances(a: Allocator, air: *const Air) Allocator.Error![]const bool {
    const result = try a.alloc(bool, air.relations.len);
    @memset(result, false);
    for (air.definitions) |d| {
        if (air.relations[d.relation].metadata.role != .instances) continue;
        var e: Elaborator = .{ .a = a, .air = air, .projecting = result };
        try e.domainBinds(d.body, &e.domains, &.{});
        for (d.parameters) |param| {
            if (e.isVariable(param) and std.mem.indexOfScalar(Ref, e.domains.items, param) == null) result[d.relation] = true;
        }
    }
    return result;
}

/// Relations that read decisions (`Air.RelationMetadata.Properties.reads_decisions`).
fn decisionRelations(a: Allocator, air: *const Air) Allocator.Error![]const bool {
    const result = try a.alloc(bool, air.relations.len);
    for (result, air.relations) |*dest, relation| dest.* = relation.metadata.properties.reads_decisions;
    return result;
}

const Elaborator = struct {
    a: Allocator,
    air: *const Air,
    /// The `choose` declaration being elaborated: its bounds and decision columns.
    bounds: []const Air.Definition.Bound = &.{},
    columns: []const Ref = &.{},
    /// Per relation: `projectingInstances`.
    projecting: []const bool,
    /// The variables bound by a domain in the scopes around the formula
    /// being elaborated: the definition's entity-typed head parameters,
    /// then those of each enclosing conjunction (`domainBinds`).
    domains: std.ArrayList(Ref) = .empty,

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

    /// Variables a conjunct binds by itself: arguments of positive calls,
    /// aggregate results, variables bound on both sides of `or`.
    fn binds(e: *Elaborator, ref: Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (e.air.instructions[ref].data) {
            .call => |call| for (call.arguments) |arg| if (e.isVariable(arg)) try out.append(e.a, arg),
            .external => |ext| for (ext.arguments) |arg| if (e.isVariable(arg)) try out.append(e.a, arg),
            .logical_and => |pair| {
                try e.binds(pair.lhs, out);
                try e.binds(pair.rhs, out);
            },
            .exists => |q| {
                var inner: std.ArrayList(Ref) = .empty;
                try e.binds(q.body, &inner);
                if (e.air.instructions[ref].domain_projection) try e.equated(q.body, &inner);
                for (inner.items) |v| if (std.mem.indexOfScalar(Ref, q.variables, v) == null) try out.append(e.a, v);
            },
            .logical_or => |pair| {
                // A side binds a variable also when one of its conjuncts
                // defines it: `r[k] else d` is `r(k, v) or (not exists
                // r(k, _) and v = d)`, which gives `v` a value either way.
                var left: std.ArrayList(Ref) = .empty;
                var right: std.ArrayList(Ref) = .empty;
                try e.binds(pair.lhs, &left);
                try e.equated(pair.lhs, &left);
                try e.binds(pair.rhs, &right);
                try e.equated(pair.rhs, &right);
                for (left.items) |v| if (std.mem.indexOfScalar(Ref, right.items, v) != null) try out.append(e.a, v);
            },
            // Its groups are bound outside (`decisions` rejects one that
            // is not), so an equality on one defines it.
            .reduce => |r| for (r.aggregates) |agg| try out.append(e.a, agg.result),
            else => {},
        }
    }

    /// Adds to `known` the variables formula `ref` binds by a *domain*: a
    /// call whose key columns (`keyColumn`) hold constants, variables it
    /// enumerates, or variables `known` already determines, and what
    /// equalities define from those. Inside `exists`, a quantified variable
    /// (`hidden`) in a key column that nothing determines makes the call a
    /// projection: `exists item { tag(item, g) }` and `tag(_, g)` keep the
    /// values of `g` the data happens to have, so they bind `g` by no
    /// domain. A quantified variable in a key column `known` determines, or
    /// in another column (`exists c { Plant(p, _, c) }`), is no projection.
    /// `known` holds variables of enclosing scopes too.
    fn domainBinds(e: *Elaborator, ref: Ref, known: *std.ArrayList(Ref), hidden: []const Ref) Allocator.Error!void {
        var conjuncts: std.ArrayList(Ref) = .empty;
        try e.flatten(ref, &conjuncts);
        var changed = true;
        while (changed) {
            changed = false;
            for (conjuncts.items) |c| changed = try e.domainConjunct(c, known, hidden) or changed;
        }
    }

    /// One conjunct of `domainBinds`: whether it added to `known`.
    fn domainConjunct(e: *Elaborator, ref: Ref, known: *std.ArrayList(Ref), hidden: []const Ref) Allocator.Error!bool {
        const isKnown = struct {
            fn f(list: []const Ref, v: Ref) bool {
                return std.mem.indexOfScalar(Ref, list, v) != null;
            }
        }.f;
        const before = known.items.len;
        switch (e.air.instructions[ref].data) {
            .call => |call| {
                if (e.projecting[call.relation]) return false;
                for (call.arguments, 0..) |arg, column| {
                    if (!e.isVariable(arg) or !e.air.relations[call.relation].identity().includes(column)) continue;
                    if (isKnown(hidden, arg) and !isKnown(known.items, arg)) return false;
                }
                for (call.arguments) |arg| if (e.isVariable(arg) and !isKnown(known.items, arg)) try known.append(e.a, arg);
            },
            .external => |ext| {
                for (ext.arguments) |arg| if (isKnown(hidden, arg) and !isKnown(known.items, arg)) return false;
                for (ext.arguments) |arg| if (e.isVariable(arg) and !isKnown(known.items, arg)) try known.append(e.a, arg);
            },
            .equal => |pair| for ([_]Ref{ pair.lhs, pair.rhs }) |side| {
                if (!e.isVariable(side) or isKnown(known.items, side)) continue;
                if (e.determined(if (side == pair.lhs) pair.rhs else pair.lhs, known.items)) try known.append(e.a, side);
            },
            .exists => |q| {
                var inner: std.ArrayList(Ref) = .empty;
                try inner.appendSlice(e.a, known.items);
                var quantified: std.ArrayList(Ref) = .empty;
                try quantified.appendSlice(e.a, hidden);
                // A named comprehension explicitly chooses the set of
                // projected rows as its domain, including computed columns.
                if (!e.air.instructions[ref].domain_projection) try quantified.appendSlice(e.a, q.variables);
                try e.domainBinds(q.body, &inner, quantified.items);
                for (inner.items[known.items.len..]) |v| {
                    if (!isKnown(q.variables, v) and !isKnown(known.items, v)) try known.append(e.a, v);
                }
            },
            .logical_or => |pair| {
                var left: std.ArrayList(Ref) = .empty;
                try left.appendSlice(e.a, known.items);
                try e.domainBinds(pair.lhs, &left, hidden);
                var right: std.ArrayList(Ref) = .empty;
                try right.appendSlice(e.a, known.items);
                try e.domainBinds(pair.rhs, &right, hidden);
                for (left.items[known.items.len..]) |v| {
                    if (isKnown(right.items, v) and !isKnown(known.items, v)) try known.append(e.a, v);
                }
            },
            // A result is one per binding of the groups.
            .reduce => |r| for (r.aggregates) |agg| {
                if (!isKnown(known.items, agg.result)) try known.append(e.a, agg.result);
            },
            else => {},
        }
        return known.items.len != before;
    }

    /// Whether column `column` of `relation` is a key: at most one row per
    /// value of the keys. A relation without keys is keyed by every column.
    /// Whether the value `ref` reads only constants and `known` variables.
    fn determined(e: *const Elaborator, ref: Ref, known: []const Ref) bool {
        return switch (e.air.instructions[ref].data) {
            .arg, .variable => std.mem.indexOfScalar(Ref, known, ref) != null,
            .constant => true,
            .add, .subtract, .multiply, .divide, .remainder => |pair| e.determined(pair.lhs, known) and e.determined(pair.rhs, known),
            .math => |math| e.determined(math.input, known),
            .convert => |convert| e.determined(convert.input, known),
            .builtin => |b| for (b.inputs) |input| {
                if (!e.determined(input, known)) break false;
            } else true,
            .string_match => |m| e.determined(m.lhs, known) and e.determined(m.rhs, known),
            else => false,
        };
    }

    /// Variables an equality among the conjuncts of `ref` (through `and`
    /// and `exists`) defines or tests: `v = e` where `e` does not read `v`.
    /// Either way `v` has a value where `ref` holds.
    fn equated(e: *Elaborator, ref: Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (e.air.instructions[ref].data) {
            .equal => |pair| for ([_]Ref{ pair.lhs, pair.rhs }) |side| {
                if (e.isVariable(side) and !e.reads(if (side == pair.lhs) pair.rhs else pair.lhs, side)) try out.append(e.a, side);
            },
            .logical_and => |pair| {
                try e.equated(pair.lhs, out);
                try e.equated(pair.rhs, out);
            },
            .exists => |q| {
                var inner: std.ArrayList(Ref) = .empty;
                try e.equated(q.body, &inner);
                for (inner.items) |v| if (std.mem.indexOfScalar(Ref, q.variables, v) == null) try out.append(e.a, v);
            },
            else => {},
        }
    }

    fn flatten(e: *Elaborator, ref: Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (e.air.instructions[ref].data) {
            .logical_and => |pair| {
                try e.flatten(pair.lhs, out);
                try e.flatten(pair.rhs, out);
            },
            else => try out.append(e.a, ref),
        }
    }

    /// Whether the value `ref` reads variable `v`.
    fn reads(e: *Elaborator, ref: Ref, v: Ref) bool {
        if (ref == v) return true;
        return switch (e.air.instructions[ref].data) {
            .add, .subtract, .multiply, .divide, .remainder => |pair| e.reads(pair.lhs, v) or e.reads(pair.rhs, v),
            .math => |math| e.reads(math.input, v),
            .convert => |convert| e.reads(convert.input, v),
            .builtin => |b| for (b.inputs) |input| {
                if (e.reads(input, v)) break true;
            } else false,
            .string_match => |m| e.reads(m.lhs, v) or e.reads(m.rhs, v),
            else => false,
        };
    }

    /// Eliminate a private result slot `exists t { reduce -> t and t = x }`
    /// when the equality defines x. Keep the comparison when x is already
    /// bound, including by a sibling call, or is read by the aggregate.
    fn directResult(e: *Elaborator, ref: Ref, scope: []const Ref) ?struct { reduce: Ref, output: Ref } {
        const inst = e.air.instructions;
        if (inst[ref].data != .exists or inst[ref].domain_projection) return null;
        const q = inst[ref].data.exists;
        if (q.variables.len != 1 or inst[q.body].data != .logical_and) return null;
        const pair = inst[q.body].data.logical_and;
        if (inst[pair.lhs].data != .reduce or inst[pair.rhs].data != .equal or e.boundOf(pair.rhs) != null) return null;
        const r = inst[pair.lhs].data.reduce;
        const temp = q.variables[0];
        if (r.post != null or r.aggregates.len != 1 or r.aggregates[0].result != temp) return null;
        const eq = inst[pair.rhs].data.equal;
        const output = if (eq.lhs == temp) eq.rhs else if (eq.rhs == temp) eq.lhs else return null;
        if (output == temp or !e.isVariable(output)) return null;
        if (std.mem.indexOfScalar(Ref, scope, output) != null or std.mem.indexOfScalar(Ref, r.groups, output) != null) return null;
        return .{ .reduce = pair.lhs, .output = output };
    }

    /// Elaborate the formula `ref`, whose enclosing scopes bind `context`.
    fn formula(e: *Elaborator, ref: Ref, context: []const Ref) Allocator.Error!*const Formula {
        // A single conjunct that is not an equality or a reduce needs no
        // scope analysis: what it binds, it binds inside (`binds`), where an
        // equality defines what the other side of a disjunction binds.
        switch (e.air.instructions[ref].data) {
            .logical_and, .equal, .reduce => {},
            .exists => if (e.directResult(ref, context) == null) return e.atomic(ref, context),
            else => return e.atomic(ref, context),
        }
        var conjuncts: std.ArrayList(Ref) = .empty;
        try e.flatten(ref, &conjuncts);
        // What each conjunct binds, and what the whole scope binds.
        const bound = try e.a.alloc([]const Ref, conjuncts.items.len);
        var scope: std.ArrayList(Ref) = .empty;
        try scope.appendSlice(e.a, context);
        for (conjuncts.items, bound) |c, *dest| {
            var list: std.ArrayList(Ref) = .empty;
            try e.binds(c, &list);
            dest.* = list.items;
            try scope.appendSlice(e.a, list.items);
        }
        // Keep independent reductions in the same conjunction, so group
        // dependencies and opportunities to share a scan remain visible.
        for (conjuncts.items, bound) |*c, *list| {
            const direct = e.directResult(c.*, scope.items) orelse continue;
            c.* = direct.reduce;
            const result = try e.a.alloc(Ref, 1);
            result[0] = direct.output;
            list.* = result;
            try scope.append(e.a, direct.output);
        }
        // Equalities define variables nothing else binds, first one wins.
        const defines = try e.a.alloc(?Ref, conjuncts.items.len);
        for (conjuncts.items, defines) |c, *dest| {
            dest.* = null;
            const pair = switch (e.air.instructions[c].data) {
                .equal => |pair| pair,
                else => continue,
            };
            if (e.boundOf(c) != null) continue;
            for ([_]Ref{ pair.lhs, pair.rhs }) |side| {
                if (!e.isVariable(side) or std.mem.indexOfScalar(Ref, scope.items, side) != null) continue;
                // `x = x + 1` (or `x = x`) cannot define `x`.
                if (e.reads(if (side == pair.lhs) pair.rhs else pair.lhs, side)) continue;
                dest.* = side;
                try scope.append(e.a, side);
                break;
            }
        }
        // What the conjunction binds by a domain, for its reduces' groups
        // and the formulas inside it, and only those: a sibling's variables
        // are not in scope here.
        const mark = e.domains.items.len;
        defer e.domains.shrinkRetainingCapacity(mark);
        try e.domainBinds(ref, &e.domains, &.{});
        const items = try e.a.alloc(*const Formula, conjuncts.items.len);
        for (conjuncts.items, defines, items, 0..) |c, defined, *item, i| {
            item.* = if (defined) |v| blk: {
                const pair = e.air.instructions[c].data.equal;
                break :blk try e.new(.{ .bind = .{ .ref = c, .variable = v, .value = if (v == pair.lhs) pair.rhs else pair.lhs } });
            } else if (e.boundOf(c)) |b| blk: {
                const pair = e.air.instructions[c].data.equal;
                break :blk try e.new(.{ .bound = .{
                    .ref = c,
                    .decision = b.decision,
                    .side = b.side,
                    .variable = b.value,
                    .column = e.columns[b.decision],
                    .endpoint = if (b.value == pair.lhs) pair.rhs else pair.lhs,
                } });
            } else switch (e.air.instructions[c].data) {
                .reduce => |r| blk: {
                    const aggregates = if (r.aggregates.len == 1 and r.aggregates[0].result != bound[i][0]) renamed: {
                        const copy = try e.a.dupe(Air.Aggregate, r.aggregates);
                        copy[0].result = bound[i][0];
                        break :renamed copy;
                    } else r.aggregates;
                    // Groups are bound by the context or another conjunct.
                    // A variable defined from this reduce's results exists
                    // only per group, so it cannot bind a group.
                    var derived: std.ArrayList(Ref) = .empty;
                    for (aggregates) |agg| try derived.append(e.a, agg.result);
                    var grew = true;
                    while (grew) {
                        grew = false;
                        for (conjuncts.items, defines) |other, d| {
                            const v = d orelse continue;
                            if (std.mem.indexOfScalar(Ref, derived.items, v) != null) continue;
                            const pair = e.air.instructions[other].data.equal;
                            const value = if (v == pair.lhs) pair.rhs else pair.lhs;
                            const reads_result = for (derived.items) |source| {
                                if (e.reads(value, source)) break true;
                            } else false;
                            if (!reads_result) continue;
                            try derived.append(e.a, v);
                            grew = true;
                        }
                    }
                    var others: std.ArrayList(Ref) = .empty;
                    try others.appendSlice(e.a, context);
                    for (bound, defines, 0..) |list, d, j| if (j != i) {
                        try others.appendSlice(e.a, list);
                        if (d) |v| if (std.mem.indexOfScalar(Ref, derived.items, v) == null) try others.append(e.a, v);
                    };
                    var unbound: std.ArrayList(Ref) = .empty;
                    var undomained: std.ArrayList(Ref) = .empty;
                    for (r.groups) |g| {
                        if (std.mem.indexOfScalar(Ref, others.items, g) == null) {
                            try unbound.append(e.a, g);
                        } else if (std.mem.indexOfScalar(Ref, e.domains.items, g) == null) {
                            try undomained.append(e.a, g);
                        }
                    }
                    var inner: std.ArrayList(Ref) = .empty;
                    try inner.appendSlice(e.a, scope.items);
                    try inner.appendSlice(e.a, r.groups);
                    break :blk try e.new(.{ .reduce = .{
                        .ref = c,
                        .locals = r.locals,
                        .groups = r.groups,
                        .input = if (r.input) |input| try e.formula(input, scope.items) else null,
                        .post = if (r.post) |post| try e.formula(post, inner.items) else null,
                        .aggregates = aggregates,
                        .unbound = unbound.items,
                        .undomained = undomained.items,
                    } });
                },
                // As a single conjunct: in the scope of the others.
                else => if (bound[i].len == 0) try e.atomic(c, scope.items) else blk: {
                    var others: std.ArrayList(Ref) = .empty;
                    try others.appendSlice(e.a, context);
                    for (bound, defines, 0..) |list, d, j| {
                        if (j != i) try others.appendSlice(e.a, list);
                        if (d) |v| try others.append(e.a, v);
                    }
                    break :blk try e.atomic(c, others.items);
                },
            };
        }
        if (items.len == 1) return items[0];
        return e.new(.{ .conj = .{ .ref = ref, .items = items } });
    }

    /// The decision bound conjunct `c` (`$bound = endpoint`) states, if any.
    fn boundOf(e: *const Elaborator, c: Ref) ?Air.Definition.Bound {
        const pair = switch (e.air.instructions[c].data) {
            .equal => |pair| pair,
            else => return null,
        };
        for (e.bounds) |b| if (b.value == pair.lhs or b.value == pair.rhs) return b;
        return null;
    }

    /// A conjunct other than a defining equality, a bound, or a reduce.
    fn atomic(e: *Elaborator, ref: Ref, scope: []const Ref) Allocator.Error!*const Formula {
        return switch (e.air.instructions[ref].data) {
            .call => |call| e.new(.{ .atom = .{ .ref = ref, .source = .{ .relation = call.relation }, .args = call.arguments } }),
            .external => |ext| e.new(.{ .atom = .{ .ref = ref, .source = .{ .external = ref }, .args = ext.arguments } }),
            inline .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |pair, tag| e.new(.{ .cmp = .{
                .ref = ref,
                .op = @field(Comparison, @tagName(tag)),
                .lhs = pair.lhs,
                .rhs = pair.rhs,
            } }),
            .logical_or => |pair| e.new(.{ .disj = .{ .ref = ref, .lhs = try e.formula(pair.lhs, scope), .rhs = try e.formula(pair.rhs, scope) } }),
            .logical_not => |inner| e.new(.{ .neg = .{ .ref = ref, .inner = try e.formula(inner, scope) } }),
            .exists => |q| e.new(.{ .exists = .{ .ref = ref, .variables = q.variables, .body = try e.formula(q.body, scope) } }),
            .forall => |q| blk: {
                var inner: std.ArrayList(Ref) = .empty;
                try inner.appendSlice(e.a, scope);
                try inner.append(e.a, q.variable);
                const mark = e.domains.items.len;
                defer e.domains.shrinkRetainingCapacity(mark);
                try e.domains.append(e.a, q.variable);
                break :blk e.new(.{ .forall = .{ .ref = ref, .variable = q.variable, .relation = q.relation, .body = try e.formula(q.body, inner.items) } });
            },
            .unit => e.new(.{ .tt = ref }),
            .empty => e.new(.{ .ff = ref }),
            // Analysis admits nothing else as a formula.
            else => unreachable,
        };
    }
};

/// Variables of the AIR value `ref`, appended to `out`.
pub fn termVariables(air: *const Air, a: Allocator, ref: Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
    switch (air.instructions[ref].data) {
        .arg, .variable => try out.append(a, ref),
        .add, .subtract, .multiply, .divide, .remainder => |pair| {
            try termVariables(air, a, pair.lhs, out);
            try termVariables(air, a, pair.rhs, out);
        },
        .math => |m| try termVariables(air, a, m.input, out),
        .convert => |c| try termVariables(air, a, c.input, out),
        .builtin => |b| for (b.inputs) |input| try termVariables(air, a, input, out),
        .string_match => |s| {
            try termVariables(air, a, s.lhs, out);
            try termVariables(air, a, s.rhs, out);
        },
        else => {},
    }
}

/// Variables used to compute a value in this scope, including intermediates.
/// Follow definitions in either branch, never comparisons or bindings inside
/// a nested reduction, negation or universal quantifier. The growing output
/// is also the worklist; each distinct variable is expanded once.
pub fn valueDependencies(air: *const Air, scratch: Allocator, scope: ?*const Formula, value: Ref) Allocator.Error![]const Ref {
    var bindings: std.ArrayList(Bind) = .empty;
    defer bindings.deinit(scratch);
    if (scope) |body| try collectBindings(scratch, body, &bindings);
    var used: std.ArrayList(Ref) = .empty;
    try termVariables(air, scratch, value, &used);
    var i: usize = 0;
    while (i < used.items.len) {
        const variable = used.items[i];
        if (std.mem.indexOfScalar(Ref, used.items[0..i], variable) != null) {
            _ = used.swapRemove(i);
            continue;
        }
        i += 1;
        for (bindings.items) |binding| {
            if (binding.variable == variable) try termVariables(air, scratch, binding.value, &used);
        }
    }
    return used.toOwnedSlice(scratch);
}

fn collectBindings(a: Allocator, f: *const Formula, bindings: *std.ArrayList(Bind)) Allocator.Error!void {
    switch (f.*) {
        .bind => |b| try bindings.append(a, b),
        .conj => |c| for (c.items) |item| try collectBindings(a, item, bindings),
        .disj => |pair| {
            try collectBindings(a, pair.lhs, bindings);
            try collectBindings(a, pair.rhs, bindings);
        },
        .exists => |q| try collectBindings(a, q.body, bindings),
        else => {},
    }
}

/// The variables among `args` (call arguments).
fn argVariables(air: *const Air, a: Allocator, args: []const Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
    for (args) |arg| switch (air.instructions[arg].data) {
        .arg, .variable => try out.append(a, arg),
        else => {},
    };
}

/// The port of `Formula.instDom` (`semantics/Mica/Syntax.lean`).
const Domains = struct {
    a: Allocator,
    air: *const Air,
    decision_relations: []const bool,
    keys: []const Ref,
    /// `Formula.selecting`: the variables whose comparisons and definitions
    /// the domain keeps.
    selecting: []const Ref = &.{},

    fn selects(d: *const Domains, v: Ref) bool {
        return std.mem.indexOfScalar(Ref, d.selecting, v) != null;
    }

    /// Whether every free variable of `f` is selecting (constants select).
    fn selectsAll(d: *const Domains, f: *const Formula) Allocator.Error!bool {
        var vars: std.ArrayList(Ref) = .empty;
        try freeVariables(d.air, d.a, f, &vars);
        for (vars.items) |v| if (!d.selects(v)) return false;
        return true;
    }

    /// Whether `f` reads no decision: every relation it calls is data.
    fn dataOnly(d: *const Domains, f: *const Formula) bool {
        return switch (f.*) {
            .tt, .ff, .cmp, .bind => true,
            .bound => false,
            .atom => |atom| d.data(atom),
            .conj => |c| for (c.items) |item| {
                if (!d.dataOnly(item)) break false;
            } else true,
            .disj => |o| d.dataOnly(o.lhs) and d.dataOnly(o.rhs),
            .neg => |n| d.dataOnly(n.inner),
            .exists => |q| d.dataOnly(q.body),
            .forall => |q| !d.decision_relations[q.relation] and d.dataOnly(q.body),
            .reduce => |r| (if (r.input) |input| d.dataOnly(input) else true) and (if (r.post) |post| d.dataOnly(post) else true),
        };
    }

    /// `Formula.pureCmp`: comparisons combined by `and`, `or` and `not`.
    /// A bound is a comparison of its column, as Lean reads it.
    fn pureCmp(f: *const Formula) bool {
        return switch (f.*) {
            .cmp, .bound => true,
            .conj => |c| for (c.items) |item| {
                if (!pureCmp(item)) break false;
            } else true,
            .disj => |o| pureCmp(o.lhs) and pureCmp(o.rhs),
            .neg => |n| pureCmp(n.inner),
            else => false,
        };
    }

    /// `Formula.free`: the free variables of `f`, aggregate results included.
    fn freeVariables(air: *const Air, a: Allocator, f: *const Formula, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (f.*) {
            .tt, .ff => {},
            .atom => |atom| try argVariables(air, a, atom.args, out),
            .bind => |b| {
                try out.append(a, b.variable);
                try termVariables(air, a, b.value, out);
            },
            .cmp, .bound => try formulaVariables(air, a, f, out),
            .conj => |c| for (c.items) |item| try freeVariables(air, a, item, out),
            .disj => |o| {
                try freeVariables(air, a, o.lhs, out);
                try freeVariables(air, a, o.rhs, out);
            },
            .neg => |n| try freeVariables(air, a, n.inner, out),
            .exists => |q| {
                var inner: std.ArrayList(Ref) = .empty;
                try freeVariables(air, a, q.body, &inner);
                for (inner.items) |v| if (std.mem.indexOfScalar(Ref, q.variables, v) == null) try out.append(a, v);
            },
            .forall => |q| {
                var inner: std.ArrayList(Ref) = .empty;
                try freeVariables(air, a, q.body, &inner);
                for (inner.items) |v| if (v != q.variable) try out.append(a, v);
            },
            .reduce => |r| {
                var inner: std.ArrayList(Ref) = .empty;
                if (r.input) |input| try freeVariables(air, a, input, &inner);
                for (r.aggregates) |agg| for (agg.arguments) |arg| try termVariables(air, a, arg, &inner);
                for (inner.items) |v| if (std.mem.indexOfScalar(Ref, r.locals, v) == null) try out.append(a, v);
                for (r.aggregates) |agg| try out.append(a, agg.result);
                if (r.post) |post| try freeVariables(air, a, post, out);
            },
        }
    }

    /// The variables of a combination of comparisons (`pureCmp`).
    fn formulaVariables(air: *const Air, a: Allocator, f: *const Formula, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (f.*) {
            .cmp => |c| {
                try termVariables(air, a, c.lhs, out);
                try termVariables(air, a, c.rhs, out);
            },
            .bound => |b| {
                try out.append(a, b.column);
                try termVariables(air, a, b.endpoint, out);
            },
            .conj => |c| for (c.items) |item| try formulaVariables(air, a, item, out),
            .disj => |o| {
                try formulaVariables(air, a, o.lhs, out);
                try formulaVariables(air, a, o.rhs, out);
            },
            .neg => |n| try formulaVariables(air, a, n.inner, out),
            else => {},
        }
    }

    /// `Formula.dataVars`: arguments of the decision-independent calls in
    /// the positive scope of `and` and `exists`, and the key columns of `choose`
    /// calls with `var_keys`. AIR variables are unique, so scopes need no care.
    fn dataVariables(d: *const Domains, f: *const Formula, var_keys: bool, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (f.*) {
            .atom => |atom| {
                if (d.data(atom)) return argVariables(d.air, d.a, atom.args, out);
                if (var_keys and d.varCall(atom)) return argVariables(d.air, d.a, atom.args[0..d.air.relations[atom.source.relation].kind.variable.key_count], out);
            },
            .conj => |c| for (c.items) |item| try d.dataVariables(item, var_keys, out),
            .exists => |q| try d.dataVariables(q.body, var_keys, out),
            else => {},
        }
    }

    /// `Formula.defined`: variables `f` defines from `bound` ones in the
    /// positive scope of `and` and `exists`: `x = e` with every variable of
    /// `e` bound, and the results of an aggregate of data whose outer
    /// variables are bound. AIR variables are unique, so scopes need no care.
    fn definedVariables(d: *const Domains, f: *const Formula, bound: []const Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (f.*) {
            .bind => |b| {
                var vars: std.ArrayList(Ref) = .empty;
                try termVariables(d.air, d.a, b.value, &vars);
                for (vars.items) |v| if (std.mem.indexOfScalar(Ref, bound, v) == null) return;
                try out.append(d.a, b.variable);
            },
            .conj => |c| for (c.items) |item| try d.definedVariables(item, bound, out),
            .exists => |q| try d.definedVariables(q.body, bound, out),
            .reduce => |r| {
                if (!d.dataOnly(f)) return;
                var free: std.ArrayList(Ref) = .empty;
                try freeVariables(d.air, d.a, f, &free);
                outer: for (free.items) |v| {
                    if (std.mem.indexOfScalar(Ref, bound, v) != null) continue;
                    for (r.aggregates) |agg| if (agg.result == v) continue :outer;
                    return;
                }
                for (r.aggregates) |agg| try out.append(d.a, agg.result);
            },
            else => {},
        }
    }

    /// `Formula.selecting`: the keys, the data variables, and variables
    /// defined from them, transitively (`j = k + 1 and i = 2 * j` selects by
    /// `i` too). Lean bounds the rounds by the number of definitions; a round
    /// that adds nothing is the same fixpoint.
    fn selectingVariables(d: *const Domains, body: *const Formula, var_keys: bool) Allocator.Error![]const Ref {
        var bound: std.ArrayList(Ref) = .empty;
        try bound.appendSlice(d.a, d.keys);
        try d.dataVariables(body, var_keys, &bound);
        var defined: std.ArrayList(Ref) = .empty;
        while (true) {
            defined.clearRetainingCapacity();
            try d.definedVariables(body, bound.items, &defined);
            const before = bound.items.len;
            for (defined.items) |v| if (std.mem.indexOfScalar(Ref, bound.items, v) == null) try bound.append(d.a, v);
            if (bound.items.len == before) break;
        }
        return bound.items;
    }

    fn new(d: *const Domains, f: Formula) Allocator.Error!*const Formula {
        const result = try d.a.create(Formula);
        result.* = f;
        return result;
    }

    fn tt(d: *const Domains, ref: Ref) Allocator.Error!*const Formula {
        return d.new(.{ .tt = ref });
    }

    /// Whether `atom` calls a decision-independent relation (`data r`).
    fn data(d: *const Domains, atom: Atom) bool {
        return switch (atom.source) {
            .external => true,
            .relation => |r| !d.decision_relations[r],
        };
    }

    /// Whether `atom` calls a `choose` relation (`varKeys r` is some).
    fn varCall(d: *const Domains, atom: Atom) bool {
        return switch (atom.source) {
            .external => false,
            .relation => |r| d.air.relations[r].kind == .variable,
        };
    }

    /// `Formula.dom`: null for `or` in the domain's scope.
    fn dom(d: *const Domains, f: *const Formula, var_keys: bool) Allocator.Error!?*const Formula {
        switch (f.*) {
            .conj => |c| {
                var items: std.ArrayList(*const Formula) = .empty;
                for (c.items) |item| {
                    const next = try d.dom(item, var_keys) orelse return null;
                    if (next.* != .tt) try items.append(d.a, next);
                }
                return switch (items.items.len) {
                    0 => try d.tt(c.ref),
                    1 => items.items[0],
                    else => try d.new(.{ .conj = .{ .ref = c.ref, .items = items.items } }),
                };
            },
            .exists => |q| {
                const body = try d.dom(q.body, var_keys) orelse return null;
                if (body.* == .tt) return body;
                return try d.new(.{ .exists = .{ .ref = q.ref, .variables = q.variables, .body = body } });
            },
            .atom => |atom| {
                if (d.data(atom) or (var_keys and d.varCall(atom))) return f;
                return try d.tt(atom.ref);
            },
            .cmp => |c| {
                var vars: std.ArrayList(Ref) = .empty;
                try termVariables(d.air, d.a, c.lhs, &vars);
                try termVariables(d.air, d.a, c.rhs, &vars);
                for (vars.items) |v| if (!d.selects(v)) return try d.tt(c.ref);
                return f;
            },
            .bind => |b| {
                var vars: std.ArrayList(Ref) = .empty;
                try vars.append(d.a, b.variable);
                try termVariables(d.air, d.a, b.value, &vars);
                for (vars.items) |v| if (!d.selects(v)) return try d.tt(b.ref);
                return f;
            },
            // `Formula.pureCmp`: a combination of comparisons is read like
            // one comparison.
            // Any part that reads no decision selects, when its variables
            // do: a combination of comparisons, a negated call, an
            // aggregate of data, `forall` over data.
            .disj => |o| {
                if (d.dataOnly(f) and try d.selectsAll(f)) return f;
                return if (pureCmp(f)) try d.tt(o.ref) else null;
            },
            .neg => |n| return if (d.dataOnly(n.inner) and try d.selectsAll(n.inner)) f else try d.tt(n.ref),
            .forall, .reduce => return if (d.dataOnly(f) and try d.selectsAll(f)) f else try d.tt(f.ref()),
            .tt, .ff, .bound => return try d.tt(f.ref()),
        }
    }

    /// `Formula.callVars`: the call arguments a domain binds (a `choose` call
    /// binds its keys only), outside the `exists` that binds them.
    fn callVariables(d: *const Domains, f: *const Formula, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (f.*) {
            .atom => |atom| {
                const args = if (d.varCall(atom)) atom.args[0..d.air.relations[atom.source.relation].kind.variable.key_count] else atom.args;
                try argVariables(d.air, d.a, args, out);
            },
            .conj => |c| for (c.items) |item| try d.callVariables(item, out),
            .exists => |q| {
                var inner: std.ArrayList(Ref) = .empty;
                try d.callVariables(q.body, &inner);
                for (inner.items) |v| if (std.mem.indexOfScalar(Ref, q.variables, v) == null) try out.append(d.a, v);
            },
            else => {},
        }
    }

    /// `Formula.aliasVars`: variables defined from `bound` ones.
    fn aliasVariables(d: *const Domains, f: *const Formula, bound: []const Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (f.*) {
            .bind => |b| {
                var vars: std.ArrayList(Ref) = .empty;
                try termVariables(d.air, d.a, b.value, &vars);
                for (vars.items) |v| if (std.mem.indexOfScalar(Ref, bound, v) == null) return;
                try out.append(d.a, b.variable);
            },
            .conj => |c| for (c.items) |item| try d.aliasVariables(item, bound, out),
            .exists => |q| {
                var inner: std.ArrayList(Ref) = .empty;
                try d.aliasVariables(q.body, bound, &inner);
                for (inner.items) |v| if (std.mem.indexOfScalar(Ref, q.variables, v) == null) try out.append(d.a, v);
            },
            else => {},
        }
    }

    /// `Formula.bindsKeys`.
    fn bindsKeys(d: *const Domains, candidate: *const Formula) Allocator.Error!bool {
        var bound: std.ArrayList(Ref) = .empty;
        try d.callVariables(candidate, &bound);
        var aliases: std.ArrayList(Ref) = .empty;
        try d.aliasVariables(candidate, bound.items, &aliases);
        for (d.keys) |k| {
            if (std.mem.indexOfScalar(Ref, bound.items, k) == null and std.mem.indexOfScalar(Ref, aliases.items, k) == null) return false;
        }
        return true;
    }

    /// `Formula.domain`: comparisons and definitions on data select
    /// instances, and data calls that share no variable with the keys too,
    /// as in a `define` (it is not pruned).
    fn domain(d: *Domains, body: *const Formula, var_keys: bool) Allocator.Error!?*const Formula {
        d.selecting = try d.selectingVariables(body, var_keys);
        return d.dom(body, var_keys);
    }
};

/// `Formula.instDom`: the data domain when it binds every key, else the
/// domain with the keys of `choose` calls.
fn instanceDomain(a: Allocator, air: *const Air, decision_relations: []const bool, keys: []const Ref, body: *const Formula) Allocator.Error!Domain {
    var d: Domains = .{ .a = a, .air = air, .decision_relations = decision_relations, .keys = keys };
    // A body that is one data call binding every key is its own domain.
    if (body.* == .atom and d.data(body.atom)) {
        const all = for (keys) |k| {
            if (std.mem.indexOfScalar(Ref, body.atom.args, k) == null) break false;
        } else true;
        if (all) return .{ .formula = body };
    }
    const data = try d.domain(body, false) orelse return .unsupported;
    if (try d.bindsKeys(data)) return .{ .formula = data };
    const with_vars = try d.domain(body, true) orelse return .unsupported;
    return .{ .formula = with_vars };
}

/// A requirement or expectation states its domain: the call of its instances
/// (`RelationMetadata.Role.instances`) in its body. One that does not quantify has
/// the one empty instance.
fn checkDomain(a: Allocator, air: *const Air, body: *const Formula) Allocator.Error!Domain {
    if (instancesCall(air, body)) |call| return .{ .formula = call };
    const all = try a.create(Formula);
    all.* = .{ .tt = body.ref() };
    return .{ .formula = all };
}

fn instancesCall(air: *const Air, f: *const Formula) ?*const Formula {
    switch (f.*) {
        .atom => |atom| return switch (atom.source) {
            .relation => |r| if (air.relations[r].metadata.role == .instances) f else null,
            .external => null,
        },
        .conj => |c| {
            for (c.items) |item| if (instancesCall(air, item)) |call| return call;
            return null;
        },
        .exists => |q| return instancesCall(air, q.body),
        else => return null,
    }
}

/// Whether a `choose` call in a domain binds only its keys there (its decision
/// columns are quantified away).
pub fn keyCall(core: *const Core, atom: Atom) bool {
    return switch (atom.source) {
        .external => false,
        .relation => |r| core.air.relations[r].kind == .variable,
    };
}

// Rendering, for tests and debugging: one declaration per paragraph, with
// variable names (scopes may shadow them) and `:=` for definitions.

pub fn render(core: *const Core, w: *std.Io.Writer) std.Io.Writer.Error!void {
    for (core.declarations, 0..) |declaration, i| {
        if (i != 0) try w.writeAll("\n");
        try core.renderDeclaration(declaration, w);
    }
}

pub fn renderAlloc(core: *const Core, gpa: Allocator) Allocator.Error![]u8 {
    var out: std.Io.Writer.Allocating = .init(gpa);
    errdefer out.deinit();
    core.render(&out.writer) catch return error.OutOfMemory;
    return out.toOwnedSlice();
}

fn renderDeclaration(core: *const Core, declaration: Declaration, w: *std.Io.Writer) std.Io.Writer.Error!void {
    const d = declaration.definition;
    const relation = core.air.relations[d.relation];
    try w.print("{s} {s}(", .{ switch (relation.kind) {
        .relation => "define",
        .variable => "choose",
        .requirement => "require",
        .minimize => "minimize",
        .maximize => "maximize",
    }, relation.name });
    const keys = if (relation.kind == .variable) @min(relation.kind.variable.key_count, d.parameters.len) else d.parameters.len;
    for (d.parameters[0..keys], 0..) |param, i| {
        if (i != 0) try w.writeAll(", ");
        try w.print("{s}: {s}", .{ core.name(param), core.air.instructions[param].result_kind.name() });
    }
    try w.writeAll(")");
    if (relation.kind == .variable) {
        try w.writeAll(" -> (");
        for (d.parameters[keys..], 0..) |param, i| {
            if (i != 0) try w.writeAll(", ");
            try w.print("{s}: {s}", .{ core.name(param), if (i < relation.kind.variable.decisions.len) @tagName(relation.kind.variable.decisions[i]) else "continuous" });
        }
        try w.writeAll(")");
    }
    try w.writeAll("\n");
    const body = declaration.body orelse return w.writeAll("  facts\n");
    try w.writeAll("  body: ");
    try core.renderFormula(body, w, false);
    try w.writeAll("\n");
    switch (declaration.domain) {
        .none => {},
        .unsupported => try w.writeAll("  domain: unsupported (or)\n"),
        .formula => |f| {
            try w.writeAll("  domain: ");
            try core.renderFormula(f, w, true);
            try w.writeAll("\n");
        },
    }
}

fn name(core: *const Core, ref: Ref) []const u8 {
    return switch (core.air.instructions[ref].data) {
        .arg, .variable => |text| text,
        else => "?",
    };
}

fn renderNames(core: *const Core, refs: []const Ref, w: *std.Io.Writer) std.Io.Writer.Error!void {
    for (refs, 0..) |ref, i| {
        if (i != 0) try w.writeAll(", ");
        try w.writeAll(core.name(ref));
    }
}

fn renderFormula(core: *const Core, f: *const Formula, w: *std.Io.Writer, domain: bool) std.Io.Writer.Error!void {
    switch (f.*) {
        .tt => try w.writeAll("true"),
        .ff => try w.writeAll("false"),
        .atom => |atom| {
            const keys = if (domain and core.keyCall(atom)) core.air.relations[atom.source.relation].kind.variable.key_count else atom.args.len;
            switch (atom.source) {
                .relation => |r| try w.writeAll(core.air.relations[r].name),
                .external => |ref| try w.print("@\"{s}\"", .{core.air.instructions[ref].data.external.table}),
            }
            try w.writeAll("(");
            for (atom.args, 0..) |arg, i| {
                if (i != 0) try w.writeAll(", ");
                if (i >= keys) try w.writeAll("_") else try core.renderTerm(arg, w);
            }
            try w.writeAll(")");
        },
        .bind => |b| {
            try w.print("{s} := ", .{core.name(b.variable)});
            try core.renderTerm(b.value, w);
        },
        .cmp => |c| {
            try core.renderTerm(c.lhs, w);
            try w.print(" {s} ", .{comparisonSymbol(c.op)});
            try core.renderTerm(c.rhs, w);
        },
        .bound => |b| {
            try w.print("bound {s} {s} ", .{ core.name(b.column), switch (b.side) {
                .lower => ">=",
                .upper => "<=",
                .fixed => "=",
                .present => "present",
            } });
            try core.renderTerm(b.endpoint, w);
        },
        .conj => |c| for (c.items, 0..) |item, i| {
            if (i != 0) try w.writeAll(" and ");
            try core.renderFormula(item, w, domain);
        },
        .disj => |pair| {
            try w.writeAll("(");
            try core.renderFormula(pair.lhs, w, domain);
            try w.writeAll(" or ");
            try core.renderFormula(pair.rhs, w, domain);
            try w.writeAll(")");
        },
        .neg => |n| {
            try w.writeAll("not (");
            try core.renderFormula(n.inner, w, domain);
            try w.writeAll(")");
        },
        .exists => |q| {
            try w.writeAll("exists ");
            try core.renderNames(q.variables, w);
            try w.writeAll(" { ");
            try core.renderFormula(q.body, w, domain);
            try w.writeAll(" }");
        },
        .forall => |q| {
            try w.print("forall {s} in {s} {{ ", .{ core.name(q.variable), core.air.relations[q.relation].name });
            try core.renderFormula(q.body, w, domain);
            try w.writeAll(" }");
        },
        .reduce => |r| {
            try w.writeAll("reduce");
            if (r.groups.len != 0) {
                try w.writeAll(" by ");
                try core.renderNames(r.groups, w);
            }
            try w.writeAll(" { ");
            if (r.input) |input| try core.renderFormula(input, w, domain) else try w.writeAll("true");
            try w.writeAll(" } ");
            for (r.aggregates, 0..) |agg, i| {
                if (i != 0) try w.writeAll(", ");
                try w.print("{s}(", .{@tagName(agg.kind)});
                for (agg.arguments, 0..) |arg, j| {
                    if (j != 0) try w.writeAll(", ");
                    try core.renderTerm(arg, w);
                }
                try w.print(") -> {s}", .{core.name(agg.result)});
                if (agg.default) |value| {
                    try w.writeAll(" else ");
                    try renderValue(value, w);
                }
            }
            if (r.post) |post| {
                try w.writeAll(" then { ");
                try core.renderFormula(post, w, domain);
                try w.writeAll(" }");
            }
        },
    }
}

fn comparisonSymbol(op: Comparison) []const u8 {
    return switch (op) {
        .equal => "=",
        .not_equal => "!=",
        .less => "<",
        .less_equal => "<=",
        .greater => ">",
        .greater_equal => ">=",
    };
}

fn renderValue(value: Air.Value, w: *std.Io.Writer) std.Io.Writer.Error!void {
    switch (value) {
        .string => |s| try w.print("\"{s}\"", .{s}),
        .bool => |b| try w.print("{}", .{b}),
        inline .f32, .f64 => |x| try w.print("{d}", .{x}),
        inline else => |n| try w.print("{d}", .{n}),
    }
}

fn renderTerm(core: *const Core, ref: Ref, w: *std.Io.Writer) std.Io.Writer.Error!void {
    switch (core.air.instructions[ref].data) {
        .arg, .variable => |text| try w.writeAll(text),
        .constant => |value| try renderValue(value, w),
        inline .add, .subtract, .multiply, .divide, .remainder => |pair, tag| {
            try w.writeAll("(");
            try core.renderTerm(pair.lhs, w);
            try w.writeAll(switch (tag) {
                .add => " + ",
                .subtract => " - ",
                .multiply => " * ",
                .divide => " / ",
                .remainder => " % ",
                else => unreachable,
            });
            try core.renderTerm(pair.rhs, w);
            try w.writeAll(")");
        },
        .math => |m| {
            try w.print("{s}(", .{types.stdName(m.function)});
            try core.renderTerm(m.input, w);
            try w.writeAll(")");
        },
        .convert => |c| {
            try w.writeAll("(");
            try core.renderTerm(c.input, w);
            try w.print(" {s})", .{c.function.syntax()});
        },
        .builtin => |b| {
            try w.print("{s}(", .{types.stdName(b.function)});
            for (b.inputs, 0..) |input, i| {
                if (i != 0) try w.writeAll(", ");
                try core.renderTerm(input, w);
            }
            try w.writeAll(")");
        },
        .string_match => |s| {
            try w.print("{s}(", .{types.stdName(s.function)});
            try core.renderTerm(s.lhs, w);
            try w.writeAll(", ");
            try core.renderTerm(s.rhs, w);
            try w.writeAll(")");
        },
        else => try w.print("%{d}", .{ref}),
    }
}

fn renderSource(source: [:0]const u8) ![]u8 {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var core = try elaborate(gpa, &air);
    defer core.deinit();
    return core.renderAlloc(gpa);
}

test "equalities define unless something else binds the variable" {
    try snaptest.snapOwned(@src(),
        \\define t(k0: i64, k1: i64)
        \\  facts
        \\
        \\define defined(x: i64, y: i64)
        \\  body: exists _ { t(x, _) } and y := (x + 1)
        \\
        \\define tested(x: i64, y: i64)
        \\  body: t(x, y) and y = (x + 1)
        \\
        \\define self(x: i64)
        \\  body: exists _ { t(x, _) } and x = (x * 1)
        \\
    , renderSource(
        \\define t { (1, 2) }
        \\define defined(x: i64, y: i64) { (x, _) in t and y = x + 1 }
        \\define tested(x: i64, y: i64) { (x, y) in t and y = x + 1 }
        \\define self(x: i64) { (x, _) in t and x = x * 1 }
    ));
}

test "an objective is its value, a term" {
    try snaptest.snapOwned(@src(),
        \\define price(k0: i64, k1: f64)
        \\  facts
        \\
        \\define ok(k0: bool)
        \\  facts
        \\
        \\choose buy(k: i64) -> (x: integer)
        \\  body: exists _ { price(k, _) }
        \\  domain: exists _ { price(k, _) }
        \\
        \\define spend(t: f64)
        \\  body: reduce { price(k, c) and buy(k, x) } sum(k, c, (c * x)) -> t
        \\
        \\minimize direct(value: f64)
        \\  body: reduce { buy(k, x) } sum(k, x) -> value
        \\
        \\minimize scaled(value: f64)
        \\  body: exists @sum { reduce { buy(k, x) } sum(k, x) -> @sum and value := ((2 * @sum) + 1) }
        \\
        \\define first(value: f64)
        \\  body: price(1, value)
        \\
        \\define zero(value: f64)
        \\  body: ok(true) and value := 0
        \\
        \\minimize mixed(value: f64)
        \\  body: exists $read, $read { spend($read) and first($read) and value := ($read + $read) }
        \\
        \\minimize constant(value: f64)
        \\  body: exists $read { zero($read) and value := $read }
        \\
    , renderSource(
        \\use std::{sum};
        \\define price { (1, 2.0); (2, 3.0) }
        \\define ok { true }
        \\choose buy(k: i64) -> (x: integer) { (k, _) in price }
        \\define spend -> (t: f64) { t = sum { c * x for k, c, x where (k, c) in price and (k, x) in buy } }
        \\minimize direct { sum { x for k, x where (k, x) in buy } }
        \\minimize scaled { 2.0 * sum { x for k, x where (k, x) in buy } + 1.0 }
        \\define first -> (value: f64) { (1, value) in price }
        \\define zero -> (value: f64) { true in ok and value = 0.0 }
        \\minimize mixed { spend[] + first[] }
        \\minimize constant { zero[] }
    ));
}

test "a reduce has a result per binding of its groups around it" {
    try snaptest.snapOwned(@src(),
        \\define edge(k0: i64, k1: u32)
        \\  facts
        \\
        \\define node(k0: u32)
        \\  facts
        \\
        \\define total(g: u32, t: u32)
        \\  body: node(g) and reduce by g { edge(k, y) and edge(k, g) } sum(k, y, (y - 2)) -> t
        \\
        \\define big(g: u32)
        \\  body: exists t { total(g, t) and t > 1 }
        \\
    , renderSource(
        \\use std::{sum};
        \\define edge { (2, 1); (3, 3); (3, 4) }
        \\define node { 1; 2; 3; 4 }
        \\define total(g: u32, t: u32) { g in node and t = sum { y - 2 for k, y where (k, y) in edge and (k, g) in edge } }
        \\define big(g: u32) { exists t { (g, t) in total and t > 1 } }
    ));
}

test "a defaulted read defines its value on both sides of its disjunction, so an equation on it tests" {
    try snaptest.snapOwned(@src(),
        \\define r(k: i64, v: f64)
        \\  facts
        \\
        \\define d(k0: i64)
        \\  facts
        \\
        \\define equation(k: i64)
        \\  body: exists $read { (r(k, $read) or not (exists _ { r(k, _) }) and $read := 0) and d(k) and $read = 2 }
        \\
        \\define inequality(k: i64)
        \\  body: exists $read { (r(k, $read) or not (exists _ { r(k, _) }) and $read := 0) and d(k) and $read <= 2 }
        \\
        \\define either(k: i64, v: f64)
        \\  body: d(k) and (v := 1 or v := 2) and v = 2
        \\
    , renderSource(
        \\define r(k: i64) -> (v: f64) { (1, 2.0) }
        \\define d { 1; 2 }
        \\define equation(k: i64) { k in d and r[k] orelse 0.0 = 2.0 }
        \\define inequality(k: i64) { k in d and r[k] orelse 0.0 <= 2.0 }
        \\define either(k: i64, v: f64) { k in d and (v = 1.0 or v = 2.0) and v = 2.0 }
    ));
}

test "choose bodies keep bounds apart from the keys' domain" {
    try snaptest.snapOwned(@src(),
        \\define cap(k0: i64, k1: f64)
        \\  facts
        \\
        \\choose x(k: i64) -> (v: integer)
        \\  body: exists c { cap(k, c) and bound v <= c and bound v >= 0 and c > 0 }
        \\  domain: exists c { cap(k, c) and c > 0 }
        \\
        \\choose fixed() -> (v: continuous)
        \\  body: bound v = 3
        \\  domain: true
        \\
    , renderSource(
        \\define cap { (1, 3.0); (2, 0.0) }
        \\choose x(k: i64) -> (v: integer) { exists c { (k, c) in cap and v <= c and v >= 0.0 and c > 0.0 } }
        \\choose fixed -> (v: continuous) { v = 3.0 }
    ));
}

test "calls that bind no key select too, as in a definition" {
    try snaptest.snapOwned(@src(),
        \\define r2(k0: i64)
        \\  facts
        \\
        \\define r3(value: bool)
        \\  body: exists $if { (r2(8) and $if := true or not (r2(8)) and $if := false) and value := $if }
        \\
        \\choose q(x: i64) -> (v: integer)
        \\  body: exists $read { r3($read) and $read = true and r2(x) }
        \\  domain: exists $read { r3($read) and $read = true and r2(x) }
        \\
        \\choose p(x: i64) -> (v: integer)
        \\  body: r2(x) and r2(8)
        \\  domain: r2(x) and r2(8)
        \\
    , renderSource(
        \\define r2 { 9; 5 }
        \\define r3 -> bool { 8 in r2 }
        \\choose q(x: i64) -> (v: integer) { r3 and x in r2 }
        \\choose p(x: i64) -> (v: integer) { x in r2 and 8 in r2 }
    ));
}

test "calls, definitions, equalities and comparisons among data connect a call to the keys" {
    try snaptest.snapOwned(@src(),
        \\define t3(k0: f64, k1: f64, k2: u32)
        \\  facts
        \\
        \\define r6(k0: f64)
        \\  facts
        \\
        \\define e(k0: f64)
        \\  facts
        \\
        \\define t(k0: i64)
        \\  facts
        \\
        \\define s(k0: i64)
        \\  facts
        \\
        \\choose q1(x16: u32) -> (v0: continuous)
        \\  body: exists x14, x15, x18 { t3(x14, x15, x16) and r6(x18) and e(x18) and (x15 / x18) >= 0 }
        \\  domain: exists x14, x15, x18 { t3(x14, x15, x16) and r6(x18) and e(x18) and (x15 / x18) >= 0 }
        \\
        \\choose q(k: i64) -> (v: continuous)
        \\  body: exists y { t(k) and y = (k + 1) and s(y) }
        \\  domain: exists y { t(k) and y = (k + 1) and s(y) }
        \\
        \\choose p(k: i64) -> (v: continuous)
        \\  body: exists y { t(k) and s(y) and (y - 1) = k }
        \\  domain: exists y { t(k) and s(y) and (y - 1) = k }
        \\
    , renderSource(
        \\define t3 { (2.5, 0.0, 9) }
        \\define r6 { 2.0 }
        \\define e { 1.0 }
        \\define t { 1; 2; 3 }
        \\define s { 3; 4 }
        \\choose q1(x16: u32) -> (v0: continuous) { exists x14, x15, x18 { (x14, x15, x16) in t3 and x18 in r6 and x18 in e and (x15 / x18) >= 0.0 } }
        \\choose q(k: i64) -> (v: continuous) { exists y { k in t and y = k + 1 and y in s } }
        \\choose p(k: i64) -> (v: continuous) { exists y { k in t and y in s and y - 1 = k } }
    ));
}

test "comparisons on data select a choose's keys" {
    try snaptest.snapOwned(@src(),
        \\define t(k0: i64)
        \\  facts
        \\
        \\define label(k0: i64, k1: string)
        \\  facts
        \\
        \\choose none(x: i64) -> (v: binary)
        \\  body: t(x) and x > (10 / 0)
        \\  domain: t(x) and x > (10 / 0)
        \\
        \\choose asserted(x: i64) -> (v: binary)
        \\  body: t(x) and (10 / 0) > 1
        \\  domain: t(x) and (10 / 0) > 1
        \\
        \\choose labelled(x: i64) -> (v: binary)
        \\  body: exists l { t(x) and label(x, l) and l = "a" }
        \\  domain: exists l { t(x) and label(x, l) and l = "a" }
        \\
        \\choose either(x: i64) -> (v: continuous)
        \\  body: t(x) and (x = 8 or x = 9) and bound v >= 1
        \\  domain: t(x) and (x = 8 or x = 9)
        \\
    , renderSource(
        \\define t { 8; 9 }
        \\define label { (8, "a") }
        \\choose none(x: i64) -> (v: binary) { x in t and x > 10 / 0 }
        \\choose asserted(x: i64) -> (v: binary) { x in t and 10 / 0 > 1 }
        \\choose labelled(x: i64) -> (v: binary) { exists l { x in t and (x, l) in label and l = "a" } }
        \\choose either(x: i64) -> (v: continuous) { x in t and (x = 8 or x = 9) and v >= 1.0 }
    ));
}

test "negation, forall and aggregates on data filter a choose's keys" {
    try snaptest.snapOwned(@src(),
        \\define t(k0: i64)
        \\  facts
        \\
        \\define bad(k0: i64)
        \\  facts
        \\
        \\define w(k0: i64, k1: f64)
        \\  facts
        \\
        \\choose x(k: i64) -> (v: continuous)
        \\  body: exists s { t(k) and not (bad(k)) and forall j in t { j > 0 } and reduce by k { w(k, y) } sum(y, y) -> s and bound v <= s }
        \\  domain: exists s { t(k) and not (bad(k)) and forall j in t { j > 0 } and reduce by k { w(k, y) } sum(y, y) -> s }
        \\
    , renderSource(
        \\use std::{sum};
        \\define t { 1; 2 }
        \\define bad { 2 }
        \\define w { (1, 5.0); (2, 6.0) }
        \\choose x(k: i64) -> (v: continuous) { exists s { k in t and not k in bad and (forall j in t { j > 0 }) and s = sum { y for y where (k, y) in w } and v <= s } }
    ));
}

test "a requirement's domain is the call of its stated instances; body data does not select" {
    try snaptest.snapOwned(@src(),
        \\define t(k0: i64)
        \\  facts
        \\
        \\define label(k0: i64, k1: string)
        \\  facts
        \\
        \\choose r(x: i64) -> (v: binary)
        \\  body: t(x)
        \\  domain: t(x)
        \\
        \\define headed$domain(x: i64)
        \\  body: t(x) and x > 8
        \\
        \\require headed(x: i64)
        \\  body: headed$domain(x) and exists l, v { label(x, l) and l = "a" and r(x, v) and v >= 1 }
        \\  domain: headed$domain(x)
        \\
        \\define ranged$domain(x: i64)
        \\  body: t(x)
        \\
        \\require ranged(x: i64)
        \\  body: ranged$domain(x) and exists v { r(x, v) and v >= 1 }
        \\  domain: ranged$domain(x)
        \\
        \\define nested$domain(x: i64, l: string)
        \\  body: t(x) and label(x, l)
        \\
        \\require nested(x: i64, l: string)
        \\  body: nested$domain(x, l) and exists v { r(x, v) and v >= 1 }
        \\  domain: nested$domain(x, l)
        \\
        \\define keysFromDecisions$domain(x: i64)
        \\  body: exists _ { r(x, _) }
        \\
        \\require keysFromDecisions(x: i64)
        \\  body: keysFromDecisions$domain(x) and exists v { r(x, v) and v >= 1 }
        \\  domain: keysFromDecisions$domain(x)
        \\
        \\require single()
        \\  body: exists v { r(8, v) and v >= 1 }
        \\  domain: true
        \\
    , renderSource(
        \\define t { 8; 9 }
        \\define label { (8, "a") }
        \\choose r(x: i64) -> (v: binary) { x in t }
        \\require headed { forall x where x in t and x > 8 { exists l, v { (x, l) in label and l = "a" and (x, v) in r and v >= 1 } } }
        \\require ranged { forall x in t { exists v { (x, v) in r and v >= 1 } } }
        \\require nested { forall x where x in t { forall l where (x, l) in label { exists v { (x, v) in r and v >= 1 } } } }
        \\require keysFromDecisions { forall x where (x, _) in r { exists v { (x, v) in r and v >= 1 } } }
        \\require single { exists v { (8, v) in r and v >= 1 } }
    ));
}

test "a cast to an entity is checked; its report holds the values reaching it that are not keys" {
    // The guard `kind = "plant"` keeps "b" out of `plants`' report; the field
    // read of `big` and the decision read of `r` do not guard their casts.
    // A cast of a value already of the entity is the identity.
    try snaptest.snapOwned(@src(),
        \\define Plant(id: string, cap: f64)
        \\  facts
        \\
        \\define site(id: string, kind: string)
        \\  facts
        \\
        \\define plants(p: string)
        \\  body: exists id { exists $cast { $cast = id and Plant$as0($cast) and site(id, "plant") and p := $cast } }
        \\
        \\define big(id: string)
        \\  body: exists $cast, $field { $cast = id and Plant$as1($cast) and Plant($cast, $field) and site(id, "plant") and $field > 6 }
        \\
        \\define same(p: string)
        \\  body: exists $cast { $cast := p and exists _ { Plant(p, _) } and p = $cast }
        \\
        \\choose x(p: string) -> (v: continuous)
        \\  body: exists _ { Plant(p, _) }
        \\  domain: exists _ { Plant(p, _) }
        \\
        \\define r$domain(id: string)
        \\  body: site(id, "plant")
        \\
        \\require r(id: string)
        \\  body: r$domain(id) and exists $cast, $read { $cast = id and Plant$as3($cast) and x($cast, $read) and $read <= 1 }
        \\  domain: r$domain(id)
        \\
        \\define Plant$as0($key: string)
        \\  body: exists $other { Plant($key, $other) }
        \\
        \\define Plant$as1($key: string)
        \\  body: exists $other { Plant($key, $other) }
        \\
        \\define Plant$as3($key: string)
        \\  body: exists $other { Plant($key, $other) }
        \\
        \\define Plant$keys($key: string)
        \\  body: exists $other { Plant($key, $other) }
        \\
        \\define Plant$as0$missing($value: string)
        \\  body: exists id { site(id, "plant") and $value := id and not (Plant$as0($value)) }
        \\
        \\define Plant$as1$missing($value: string)
        \\  body: exists id { site(id, "plant") and $value := id and not (Plant$as1($value)) }
        \\
        \\define Plant$as3$missing($value: string)
        \\  body: exists id { r$domain(id) and $value := id and not (Plant$as3($value)) }
        \\
    , renderSource(
        \\entity Plant(id: string) { cap: f64 }
        \\define site(id: string) -> (kind: string) { ("a", "plant"); ("b", "store") }
        \\define plants(p: Plant) { exists id { (id, "plant") in site and p = id as Plant } }
        \\define big(id: string) { (id, "plant") in site and (id as Plant).cap > 6.0 }
        \\define same(p: Plant) { (p, _) in Plant and p = p as Plant }
        \\choose x(p: Plant) -> (v: continuous) { (p, _) in Plant }
        \\require r { forall id where (id, "plant") in site { x[id as Plant] <= 1.0 } }
    ));
}

test "a key of an entity with a composite key is one variable per key column" {
    // `j: Op` is the columns `j.order, j.step`; a call, a read, `in`, a
    // field and a comparison take them all; `(o, s) as Op` builds one.
    try snaptest.snapOwned(@src(),
        \\define Order(id: string, due: f64)
        \\  facts
        \\
        \\define Op(order: string, step: i64, hours: f64)
        \\  facts
        \\
        \\define next(j.order: string, j.step: i64, n.order: string, n.step: i64)
        \\  body: exists $other { Op(n.order, n.step, $other) } and exists $cast, $cast { $cast = j.order and $cast = (j.step + 1) and Op$as0($cast, $cast) and exists $other { Op(j.order, j.step, $other) } and n.order = $cast and n.step = $cast }
        \\
        \\define pair(i.order: string, i.step: i64, k.order: string, k.step: i64)
        \\  body: exists $field, $field { Op(i.order, i.step, $field) and Op(k.order, k.step, $field) and exists $other { Op(i.order, i.step, $other) } and exists $other { Op(k.order, k.step, $other) } and (i.order < k.order or i.order = k.order and i.step < k.step) and $field = $field }
        \\
        \\define due(j.order: string, j.step: i64, d: f64)
        \\  body: exists $read, $read, $field { next(j.order, j.step, $read, $read) and Order($read, $field) and exists $other, $other { next(j.order, j.step, $other, $other) } and d := $field }
        \\
        \\define Op$as0($key: string, $key: i64)
        \\  body: exists $other { Op($key, $key, $other) }
        \\
        \\define Op$as0$missing($value: string, $value: i64)
        \\  body: exists n.step, n.order, j.step, j.order { exists $other { Op(n.order, n.step, $other) } and exists $other { Op(j.order, j.step, $other) } and $value := j.order and $value := (j.step + 1) and not (Op$as0($value, $value)) }
        \\
    , renderSource(
        \\entity Order(id: string) { due: f64 }
        \\entity Op(order: Order, step: i64) { hours: f64 }
        \\define next(j: Op) -> (n: Op) { j in Op and n = (j.order, j.step + 1) as Op }
        \\define pair(i: Op, k: Op) { i in Op and k in Op and i < k and i.hours = k.hours }
        \\define due(j: Op, d: f64) { j in next and d = next[j].order.due }
    ));
}

test "a read is the value of the row with its keys, joined to the formula around it" {
    try snaptest.snapOwned(@src(),
        \\define Site(id: string, cap: f64)
        \\  facts
        \\
        \\define Site(k0: string, k1: f64)
        \\  facts
        \\
        \\define cost(s: string, c: f64)
        \\  facts
        \\
        \\define tax(s: string, t: f64)
        \\  facts
        \\
        \\define base(v: f64)
        \\  body: v := 1
        \\
        \\choose x(s: string) -> (v: continuous)
        \\  body: exists $read { cost(s, $read) and Site$keys(s) and bound v <= $read }
        \\  domain: exists $read { cost(s, $read) and Site$keys(s) }
        \\
        \\define total(s: string, t: f64)
        \\  body: exists $read, $read, $read { x(s, $read) and tax(s, $read) and base($read) and Site$keys(s) and t := (($read * $read) + $read) }
        \\
        \\define cheap(s: string)
        \\  body: Site$keys(s) and not (exists $read { cost(s, $read) and $read > 3 })
        \\
        \\define filled(s: string, c: f64)
        \\  body: exists $cast, $read { $cast := s and (tax($cast, $read) or not (exists _ { tax($cast, _) }) and $read := 0) and Site$keys(s) and c := $read }
        \\
        \\define root(s: string, r: f64)
        \\  body: exists $field, $field { Site(s, $field) and Site(s, $field) and Site$keys(s) and r := (sqrt($field) + max($field, 1)) }
        \\
        \\define r$domain(s: string)
        \\  body: Site$keys(s)
        \\
        \\require r(s: string)
        \\  body: r$domain(s) and exists $read, $field { total(s, $read) and Site(s, $field) and $read <= $field }
        \\  domain: r$domain(s)
        \\
        \\define Site$keys($key: string)
        \\  body: exists $other { Site($key, $other) }
        \\
    , renderSource(
        \\entity Site(id: string) { cap: f64 }
        \\define Site { ("n", 4.0) }
        \\define cost(s: Site) -> (c: f64) { ("n", 2.0) }
        \\define tax(s: Site) -> (t: f64) { ("n", 0.5) }
        \\define base -> (v: f64) { v = 1.0 }
        \\choose x(s: Site) -> (v: continuous) { s in Site and v <= cost[s] }
        \\define total(s: Site) -> (t: f64) { s in Site and t = x[s] * tax[s] + base[] }
        \\define cheap(s: Site) { s in Site and not cost[s] > 3.0 }
        \\define filled(s: Site, c: f64) { s in Site and c = tax[s as Site] orelse 0.0 }
        \\define root(s: Site, r: f64) { s in Site and r = std::math::sqrt(s.cap) + std::math::max(s.cap, 1.0) }
        \\require r { forall s in Site { total[s] <= s.cap } }
    ));
}

test "`in` binds every column of a relation, or its keys" {
    try snaptest.snapOwned(@src(),
        \\define $range103($value: i64)
        \\  facts
        \\
        \\define pair(k0: i64, k1: i64)
        \\  facts
        \\
        \\define cost(a: i64, b: i64, c: f64)
        \\  facts
        \\
        \\choose x(a: i64, b: i64) -> (v: continuous)
        \\  body: exists $other { cost(a, b, $other) }
        \\  domain: exists $other { cost(a, b, $other) }
        \\
        \\define both(a: i64, b: i64)
        \\  body: pair(a, b) and exists $other { cost(a, b, $other) } and exists $other { x(a, b, $other) }
        \\
        \\define positive$domain(a: i64, b: i64)
        \\  body: exists $other { cost(a, b, $other) }
        \\
        \\require positive(a: i64, b: i64)
        \\  body: positive$domain(a, b) and exists $read { cost(a, b, $read) and $read > 0 }
        \\  domain: positive$domain(a, b)
        \\
        \\define positive$left(a: i64, b: i64, value: f64)
        \\  body: positive$domain(a, b) and exists $read { cost(a, b, $read) and value := $read }
        \\
        \\define nested$domain(a: i64, b: i64, c: i64)
        \\  body: $range103(a) and pair(b, c)
        \\
        \\require nested(a: i64, b: i64, c: i64)
        \\  body: nested$domain(a, b, c) and (a != b or c > 0)
        \\  domain: nested$domain(a, b, c)
        \\
        \\define r$domain(a: i64, b: i64)
        \\  body: both(a, b)
        \\
        \\require r(a: i64, b: i64)
        \\  body: r$domain(a, b) and exists $read, $read { x(a, b, $read) and cost(a, b, $read) and $read >= $read }
        \\  domain: r$domain(a, b)
        \\
    , renderSource(
        \\define pair { (1, 2) }
        \\define cost(a: i64, b: i64) -> (c: f64) { (1, 2, 0.5) }
        \\choose x(a: i64, b: i64) -> (v: continuous) { (a, b) in cost }
        \\define both(a: i64, b: i64) { (a, b) in pair and (a, b) in cost and (a, b) in x }
        \\expect positive { forall (a, b) in cost { cost[a, b] > 0.0 } }
        \\expect nested { forall a in 1..3 { forall (b, c) in pair { a != b or c > 0 } } }
        \\require r { forall (a, b) in both { x[a, b] >= cost[a, b] } }
    ));
}

test "a max or min bounding a requirement is one constraint per element; abs, max and min of two bound by parts" {
    try snaptest.snapOwned(@src(),
        \\define $range82($value: i64)
        \\  facts
        \\
        \\define item(i: i64, w: f64)
        \\  facts
        \\
        \\choose x(i: i64) -> (v: continuous)
        \\  body: exists $other { item(i, $other) }
        \\  domain: exists $other { item(i, $other) }
        \\
        \\choose peak() -> (v: continuous)
        \\  body: true
        \\  domain: true
        \\
        \\define top$domain(i: i64)
        \\  body: exists $other { item(i, $other) }
        \\
        \\require top(i: i64)
        \\  body: top$domain(i) and exists $read, $read, $read { peak($read) and item(i, $read) and x(i, $read) and $read >= ($read * $read) }
        \\  domain: top$domain(i)
        \\
        \\define bottom$domain(k: i64, i: i64)
        \\  body: $range82(k) and exists $other { item(i, $other) } and i != k
        \\
        \\require bottom(k: i64, i: i64)
        \\  body: bottom$domain(k, i) and exists $read, $read { peak($read) and x(i, $read) and $read <= $read }
        \\  domain: bottom$domain(k, i)
        \\
        \\define near$domain(i: i64)
        \\  body: exists $other { item(i, $other) }
        \\
        \\require near(i: i64)
        \\  body: near$domain(i) and exists $read, $read, $read { peak($read) and x(i, $read) and item(i, $read) and $read >= ($read - $read) and $read >= (0 - ($read - $read)) }
        \\  domain: near$domain(i)
        \\
        \\define under$domain(i: i64)
        \\  body: exists $other { item(i, $other) }
        \\
        \\require under(i: i64)
        \\  body: under$domain(i) and exists $read, $read, $read { x(i, $read) and item(i, $read) and peak($read) and $read <= $read and $read <= $read }
        \\  domain: under$domain(i)
        \\
        \\define data(m: f64)
        \\  body: reduce { item(i, w) } max(i, w, w) -> m else 0
        \\
    , renderSource(
        \\use std::{min, max};
        \\define item(i: i64) -> (w: f64) { (1, 2.0); (2, 3.0) }
        \\choose x(i: i64) -> (v: continuous) { i in item }
        \\choose peak -> (v: continuous);
        \\require top { peak[] >= max { item[i] * x[i] for i where i in item } }
        \\require bottom { forall k in 1..3 { min { x[i] for i where i in item and i != k } >= peak[] } }
        \\require near { forall i in item { peak[] >= std::math::abs(x[i] - item[i]) } }
        \\require under { forall i in item { x[i] <= std::math::min(item[i], peak[]) } }
        \\define data(m: f64) { m = max { w for i, w where (i, w) in item } orelse 0.0 }
    ));
}

test "a change reads the rows it changes by key" {
    try snaptest.snapOwned(@src(),
        \\define d$base(k: i64, v: f64)
        \\  facts
        \\
        \\define update$0(k: i64, v: f64)
        \\  body: exists $other { d$base(k, $other) } and exists $read { d$base(k, $read) and k > 1 and v := (1.1 * $read) }
        \\
        \\define d(k: i64, v: f64)
        \\  body: (d$base(k, v) and not (exists $other { update$0(k, $other) }) or update$0(k, v) and exists $other { d$base(k, $other) })
        \\
    , renderSource(
        \\define d(k: i64) -> (v: f64) { (1, 2.0); (2, 3.0) }
        \\update d(k, v) { k > 1 and v = 1.1 * d[k] }
    ));
}

test "entity parameters get their keys from body bindings or data" {
    try snaptest.snapOwned(@src(),
        \\define Plant(id: string, cap: f64)
        \\  facts
        \\
        \\define Op(plant: string, step: i64)
        \\  facts
        \\
        \\define Plant(k0: string, k1: f64)
        \\  facts
        \\
        \\define Op(k0: string, k1: i64)
        \\  facts
        \\
        \\define big(p: string)
        \\  body: exists $field { Plant(p, $field) and $field > 5 }
        \\
        \\define next(j.plant: string, j.step: i64, n.plant: string, n.step: i64)
        \\  body: Op(n.plant, n.step) and Op(j.plant, j.step) and n.plant = j.plant and n.step = (j.step + 1)
        \\
        \\define site(s: string)
        \\  facts
        \\
        \\define named(p: string)
        \\  body: site(p)
        \\
        \\define total(p: string, t: f64)
        \\  body: Plant$keys(p) and reduce by p { Plant(p, c) } sum(c, c) -> t
        \\
        \\define Plant$keys($key: string)
        \\  body: exists $other { Plant($key, $other) }
        \\
    , renderSource(
        \\entity Plant(id: string) { cap: f64 }
        \\entity Op(plant: Plant, step: i64);
        \\define Plant { ("a", 9.0); ("b", 1.0) }
        \\define Op { ("a", 1); ("a", 2) }
        \\define big(p: Plant) { p.cap > 5.0 }
        \\define next(j: Op) -> (n: Op) { j in Op and n.plant = j.plant and n.step = j.step + 1 }
        \\define site(s: Plant) { "a"; "c" }
        \\define named(p: Plant) { p in site }
        \\define total(p: Plant, t: f64) { p in Plant and t = std::sum { c for c where (p, c) in Plant } }
    ));
}

test "an expectation in an entity is an expectation of each row, with the fields as variables" {
    try snaptest.snapOwned(@src(),
        \\define Machine(id: string, cpu: f64, memory: f64)
        \\  facts
        \\
        \\define Op(machine: string, step: i64)
        \\  facts
        \\
        \\define Machine::positiveCpu$domain(id: string)
        \\  body: Machine$keys(id)
        \\
        \\require Machine::positiveCpu(id: string)
        \\  body: Machine::positiveCpu$domain(id) and exists cpu, memory { Machine(id, cpu, memory) and cpu > 0 }
        \\  domain: Machine::positiveCpu$domain(id)
        \\
        \\define Machine::enoughMemory$domain(id: string)
        \\  body: Machine$keys(id)
        \\
        \\require Machine::enoughMemory(id: string)
        \\  body: Machine::enoughMemory$domain(id) and exists cpu, memory { Machine(id, cpu, memory) and memory >= cpu }
        \\  domain: Machine::enoughMemory$domain(id)
        \\
        \\define Op::firstStep$domain(machine: string, step: i64)
        \\  body: Op(machine, step)
        \\
        \\require Op::firstStep(machine: string, step: i64)
        \\  body: Op::firstStep$domain(machine, step) and step >= 1
        \\  domain: Op::firstStep$domain(machine, step)
        \\
        \\define Machine(k0: string, k1: f64, k2: f64)
        \\  facts
        \\
        \\define Op(k0: string, k1: i64)
        \\  facts
        \\
        \\define Machine$keys($key: string)
        \\  body: exists $other, $other { Machine($key, $other, $other) }
        \\
    , renderSource(
        \\entity Machine(id: string) {
        \\    cpu: f64,
        \\    memory: f64,
        \\    expect positiveCpu { cpu > 0.0 }
        \\    expect enoughMemory { memory >= cpu }
        \\}
        \\entity Op(machine: Machine, step: i64) { expect firstStep { step >= 1 } }
        \\define Machine { ("a", 2.0, 4.0) }
        \\define Op { ("a", 1) }
    ));
}
