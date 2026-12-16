//! Decision-dependency analysis on the core calculus (`Core.zig`). It runs
//! after elaboration, so it reads the same formulas the planner and the Lean
//! semantics do: a definition (`bind`) gives its variable the value's
//! dependency but never makes a formula depend on decisions, while a test
//! (`cmp`) of a decision value does. Analysing AIR instead would have to guess
//! which equalities define, and a guess that a definition tests made the
//! relations reading it look decision-dependent.
//!
//! Two facts come out of a monotone fixed point over the declarations:
//! - a variable or column's strongest dependency: data, integral decisions,
//!   or continuous decisions. Either decision kind makes it symbolic;
//! - a *guarded* formula or relation: whether a row holds depends on decision
//!   values (it carries constraints). Only requirements may consume guards;
//!   the rest of the model must not depend on them.
//!
//! Scratch arrays live only for `run`; the symbolic columns and retained
//! diagnostic notes belong to the `owned` allocator (the AIR arena).
const std = @import("std");
const assert = std.debug.assert;
const Air = @import("Air.zig");
const Core = @import("Core.zig");
const Calls = @import("Calls.zig");
const Ref = Air.Ref;
const Allocator = std.mem.Allocator;

pub const Result = struct {
    /// Per relation and column: whether its values depend on a decision.
    symbolic: []const []const bool,
    /// Per relation: whether a row of it holds depending on decision values.
    /// Allocated in `owned`.
    guarded: []const bool,
    /// Per AIR instruction, for variables: whether the value depends on a
    /// decision. Allocated in `scratch`.
    variables: []const bool,
    /// The first unsupported decision dependency or misannotated column.
    diagnostic: ?Air.Diagnostic,
};

/// A continuous input dominates an integral one: strict comparisons can
/// only be tightened by one when every contributing decision is integral.
const Dependency = enum {
    data,
    integral,
    continuous,

    fn join(x: Dependency, y: Dependency) Dependency {
        return @fromBackingInt(@intCast(@max(@backingInt(x), @backingInt(y))));
    }

    fn symbolic(a: Allocator, deps: []const Dependency) ![]bool {
        const flags = try a.alloc(bool, deps.len);
        for (flags, deps) |*flag, dep| flag.* = dep != .data;
        return flags;
    }
};

/// Analyse `air`, which must have no diagnostics.
pub fn run(scratch: Allocator, owned: Allocator, air: *const Air) Allocator.Error!Result {
    var core = try Core.elaborate(scratch, air);
    defer core.deinit();
    const columns = try scratch.alloc([]Dependency, air.relations.len);
    for (air.relations, columns) |relation, *cols| {
        cols.* = try scratch.alloc(Dependency, relation.columns.len);
        @memset(cols.*, .data);
        if (relation.kind != .variable) continue;
        const variable = relation.kind.variable;
        const outputs = cols.*[variable.key_count..];
        @memset(outputs, .integral);
        for (variable.decisions, 0..) |kind, i| if (kind == .continuous) {
            outputs[i] = .continuous;
        };
    }
    var analysis: Analysis = .{
        .scratch = scratch,
        .air = air,
        .variables = try scratch.alloc(Dependency, air.instructions.len),
        .guards = try scratch.alloc(bool, air.instructions.len),
        .columns = columns,
        .guarded = try owned.alloc(bool, air.relations.len),
    };
    @memset(analysis.variables, .data);
    @memset(analysis.guards, false);
    @memset(analysis.guarded, false);
    try analysis.solve(core.declarations);
    const symbolic = try owned.alloc([]const bool, columns.len);
    for (symbolic, columns) |*flags, deps| flags.* = try Dependency.symbolic(owned, deps);
    var result: Result = .{
        .symbolic = symbolic,
        .guarded = analysis.guarded,
        .variables = try Dependency.symbolic(scratch, analysis.variables),
        .diagnostic = try analysis.domainError(scratch, owned, core.declarations),
    };
    if (result.diagnostic != null) return result;
    // Check the lowered guard after dependency propagation so aliases,
    // relational calls and derived predicates are covered as well as reads.
    for (air.instructions, analysis.guards) |inst, guarded| {
        if (inst.conditional_guard and guarded) {
            result.diagnostic = .{
                .tag = .invalid_declaration,
                .location = inst.location,
                .message = "an `if` condition or computed Boolean must depend only on data before solving; use a `require` condition to constrain decisions",
            };
            return result;
        }
    }
    result.diagnostic = try analysis.membershipError(scratch, owned, core.declarations) orelse try analysis.modelError(owned, core.declarations);
    return result;
}

const Analysis = struct {
    scratch: Allocator,
    air: *const Air,
    /// Per AIR instruction, for variables: whether the value depends on a
    /// decision.
    variables: []Dependency,
    /// Per AIR instruction, for formulas (by `Core.Formula.ref`): whether the
    /// formula's truth depends on decision values. Read once `solve` is done.
    guards: []bool,
    /// Per relation and column, including dependencies through aliases.
    columns: []const []Dependency,
    /// Per relation: some row of it holds only under decision values.
    guarded: []bool,
    changed: bool = false,

    fn mark(an: *Analysis, value: *Dependency, dep: Dependency) void {
        const next = value.join(dep);
        if (next == value.*) return;
        value.* = next;
        an.changed = true;
    }

    fn isVariable(an: *const Analysis, ref: Ref) bool {
        return switch (an.air.instructions[ref].data) {
            .arg, .variable => true,
            else => false,
        };
    }

    /// Whether the value `ref` depends on a decision.
    fn term(an: *const Analysis, ref: Ref) bool {
        return an.dependency(ref) != .data;
    }

    fn dependency(an: *const Analysis, ref: Ref) Dependency {
        return switch (an.air.instructions[ref].data) {
            .arg, .variable => an.variables[ref],
            .add, .subtract, .multiply, .divide, .remainder => |pair| an.dependency(pair.lhs).join(an.dependency(pair.rhs)),
            .string_match => |s| an.dependency(s.lhs).join(an.dependency(s.rhs)),
            .math => |m| an.dependency(m.input),
            .convert => |c| an.dependency(c.input),
            .builtin => |b| blk: {
                var dep: Dependency = .data;
                for (b.inputs) |input| dep = dep.join(an.dependency(input));
                break :blk dep;
            },
            else => .data,
        };
    }

    /// Settle local bindings before publishing a head. Only changed
    /// columns and guards can affect the relation's callers.
    fn solve(an: *Analysis, declarations: []const Core.Declaration) Allocator.Error!void {
        var pending = try Calls.Worklist.init(an.scratch, an.air.relations.len);
        for (declarations) |d| if (d.body != null) pending.add(d.definition.relation);
        while (pending.pop()) |id| {
            var published = false;
            for (an.air.definitionsOf(id)) |index| {
                const declaration = declarations[index];
                const body = declaration.body orelse continue;
                const definition = declaration.definition;
                const guard = while (true) {
                    an.changed = false;
                    const guarded = an.formula(body);
                    if (!an.changed) break guarded;
                };
                for (definition.parameters, an.columns[id]) |parameter, *column| {
                    an.mark(column, an.dependency(parameter));
                }
                if (guard and !an.guarded[id] and an.air.relations[id].kind != .variable) {
                    an.guarded[id] = true;
                    an.changed = true;
                }
                published = published or an.changed;
            }
            if (published) for (an.air.calls.callers.get(id)) |caller| pending.add(caller);
        }
    }

    /// Propagate dependencies through `f`; whether `f` is guarded.
    fn formula(an: *Analysis, f: *const Core.Formula) bool {
        const guard = switch (f.*) {
            .tt, .ff, .bound => false,
            .atom => |atom| switch (atom.source) {
                .external => false,
                .relation => |relation| blk: {
                    // A constant in a decision column, or a variable there
                    // that another argument repeats, tests the decision's
                    // value (`Mica.Syntax`: such arguments are `cmp` tests).
                    var tests = false;
                    const columns = an.columns[relation];
                    for (atom.args, columns, 0..) |arg, dep, i| {
                        const symbolic = dep != .data;
                        if (symbolic and an.isVariable(arg)) an.mark(&an.variables[arg], dep);
                        if (symbolic and !an.isVariable(arg)) tests = true;
                        for (atom.args[0..i], columns[0..i]) |previous, previous_symbolic| {
                            if (previous == arg and (symbolic or previous_symbolic != .data)) tests = true;
                        }
                    }
                    break :blk tests or an.guarded[relation];
                },
            },
            // A definition gives its variable the value's dependency; it
            // never decides whether a row holds.
            .bind => |b| blk: {
                an.mark(&an.variables[b.variable], an.dependency(b.value));
                break :blk false;
            },
            .cmp => |c| an.term(c.lhs) or an.term(c.rhs),
            .conj => |c| blk: {
                var any = false;
                for (c.items) |item| any = an.formula(item) or any;
                break :blk any;
            },
            .disj => |pair| blk: {
                const lhs = an.formula(pair.lhs);
                const rhs = an.formula(pair.rhs);
                break :blk lhs or rhs;
            },
            .neg => |n| an.formula(n.inner),
            .exists => |q| an.formula(q.body),
            .forall => |q| blk: {
                const body = an.formula(q.body);
                break :blk body or an.guarded[q.relation];
            },
            // A guarded input is an error (`membershipError`), not a guard of
            // the result: the aggregate's rows are its groups.
            .reduce => |r| blk: {
                if (r.input) |input| _ = an.formula(input);
                // Decision-valued locals only identify (and are dropped,
                // `Air.dropDecisionIdentities`): the value decides.
                for (r.aggregates) |agg| for (agg.arguments, 0..) |arg, i| {
                    const value = agg.kind != .count and i == agg.arguments.len - 1;
                    const local = std.mem.indexOfScalar(Ref, r.locals, arg) != null;
                    if (value or !local) an.mark(&an.variables[agg.result], an.dependency(arg));
                };
                break :blk if (r.post) |post| an.formula(post) else false;
            },
        };
        an.guards[f.ref()] = guard;
        return guard;
    }

    fn guardOf(an: *const Analysis, f: *const Core.Formula) bool {
        return an.guards[f.ref()];
    }

    /// The first aggregate (in source order) whose contributions are selected
    /// by decision values, explained at the condition that selects them.
    /// Reported before any nested unsupported comparison: the user needs to
    /// change membership, not just its operator.
    fn membershipError(an: *const Analysis, scratch: Allocator, owned: Allocator, declarations: []const Core.Declaration) Allocator.Error!?Air.Diagnostic {
        var first: ?Core.Reduce = null;
        for (declarations) |declaration| if (declaration.body) |body| an.findMembership(body, &first);
        const r = first orelse return null;
        const cause = an.membershipCause(r.input.?);
        const kind = if (r.aggregates.len > 0) @tagName(r.aggregates[0].kind) else "the aggregate";
        var notes: std.ArrayList(Air.Diagnostic.Note) = .empty;
        const inst = an.air.instructions[cause];
        if (inst.data == .call) {
            const callee = inst.data.call.relation;
            const name = Air.displayName(an.air.relations[callee].name);
            try notes.append(owned, .{
                .location = inst.location,
                .message = if (an.air.relations[callee].kind == .variable)
                    try std.fmt.allocPrint(owned, "'{s}' is a decision", .{name})
                else
                    try std.fmt.allocPrint(owned, "'{s}' is decision-dependent", .{name}),
            });
            try notes.appendSlice(owned, try an.air.decisionChain(owned, scratch, callee));
        } else try notes.append(owned, .{ .location = inst.location, .message = "this condition is decision-dependent" });
        return .{
            .tag = .stage,
            .location = if (r.aggregates.len > 0) r.aggregates[0].location else an.air.instructions[r.ref].location,
            .message = try std.fmt.allocPrint(owned, "the filter of this {s} decides which contributions it has, so it must be data (known before solving), but it is decision-dependent", .{kind}),
            .notes = notes.items,
            .help = "Keep an aggregate's range and filter data. To count selected items, sum a binary decision over a fixed range instead of filtering on selected = 1; for a weighted total, sum data_weight * selected. State conditions on decision values in a `require`.",
        };
    }

    fn findMembership(an: *const Analysis, f: *const Core.Formula, first: *?Core.Reduce) void {
        switch (f.*) {
            .tt, .ff, .bound, .atom, .bind, .cmp => {},
            .conj => |c| for (c.items) |item| an.findMembership(item, first),
            .disj => |pair| {
                an.findMembership(pair.lhs, first);
                an.findMembership(pair.rhs, first);
            },
            .neg => |n| an.findMembership(n.inner, first),
            .exists => |q| an.findMembership(q.body, first),
            .forall => |q| an.findMembership(q.body, first),
            .reduce => |r| {
                if (r.input) |input| {
                    if (an.guardOf(input) and (first.* == null or r.ref < first.*.?.ref)) first.* = r;
                    an.findMembership(input, first);
                }
                if (r.post) |post| an.findMembership(post, first);
            },
        }
    }

    /// Follow conjunctions and quantifiers to the first guarded condition.
    fn membershipCause(an: *const Analysis, root: *const Core.Formula) Ref {
        var f = root;
        while (true) {
            switch (f.*) {
                .conj => |c| f = for (c.items) |item| {
                    if (an.guardOf(item)) break item;
                } else return f.ref(),
                .exists => |q| f = q.body,
                .forall => |q| f = q.body,
                else => return f.ref(),
            }
        }
    }

    /// Projecting away a decision's values leaves fixed keys. Only a
    /// symbolic key or a test of a symbolic value changes the domain.
    fn domainError(an: *const Analysis, scratch: Allocator, owned: Allocator, declarations: []const Core.Declaration) Allocator.Error!?Air.Diagnostic {
        for (declarations) |decl| {
            const def = decl.definition;
            const relation = an.air.relations[def.relation];
            if (relation.kind != .variable) continue;
            const body = decl.body orelse continue;
            const cause = if (an.guardOf(body)) an.membershipCause(body) else for (def.parameters[0..relation.kind.variable.key_count]) |key| {
                if (an.term(key)) break body.ref();
            } else continue;
            const inst = an.air.instructions[cause];
            const name = Air.displayName(an.air.relations[relation.choiceView() orelse def.relation].name);
            const message = if (inst.data == .call) blk: {
                const to = an.air.relations[inst.data.call.relation];
                const target = an.air.relations[to.choiceView() orelse inst.data.call.relation];
                break :blk try std.fmt.allocPrint(owned, "the keys of '{s}' must be data (known before solving), but this reads '{s}', {s}", .{ name, Air.displayName(target.name), if (to.kind == .variable) "a decision" else "which is decision-dependent" });
            } else try std.fmt.allocPrint(owned, "the keys of '{s}' must be data (known before solving), but depend on decision values", .{name});
            return .{
                .tag = .stage,
                .location = inst.location,
                .message = message,
                .notes = if (inst.data == .call) try an.air.decisionChain(owned, scratch, inst.data.call.relation) else &.{},
                .help = "Select a decision's keys from data, and state conditions on decision values in a `require`.",
            };
        }
        return null;
    }

    /// The first construct (in source order) HiGHS cannot model.
    fn modelError(an: *const Analysis, owned: Allocator, declarations: []const Core.Declaration) Allocator.Error!?Air.Diagnostic {
        var found: ?Air.Diagnostic = null;
        for (declarations) |declaration| if (declaration.body) |body| try an.formulaErrors(owned, body, false, &found);
        return found;
    }

    fn report(found: *?Air.Diagnostic, location: Air.Location, message: []const u8) void {
        reportTag(found, .nonlinear, location, message);
    }

    fn reportTag(found: *?Air.Diagnostic, tag: Air.Diagnostic.Tag, location: Air.Location, message: []const u8) void {
        if (found.*) |previous| if (previous.location.start <= location.start) return;
        found.* = .{ .tag = tag, .location = location, .message = message };
    }

    /// A reducer's groups come from a domain around it: one result per
    /// member, empty groups included. Not from its own rows, nor from a
    /// projection of data, whose values are only those the data happens
    /// to have (`Core.Reduce.undomained`).
    fn groupErrors(an: *const Analysis, owned: Allocator, r: Core.Reduce, found: *?Air.Diagnostic) Allocator.Error!void {
        if (r.aggregates.len == 0) return;
        const location = r.aggregates[0].location;
        const kind = @tagName(r.aggregates[0].kind);
        for (r.unbound) |g| {
            const variable = an.variableName(g);
            reportTag(found, .invalid_aggregate, location, try std.fmt.allocPrint(owned, "{s} reads '{s}', but nothing outside it binds '{s}'; range '{s}' over its domain outside the aggregate, e.g. a head parameter `{s} in Entity` or `forall {s} in relation`", .{ kind, variable, variable, variable, variable, variable }));
        }
        for (r.undomained) |g| {
            const variable = an.variableName(g);
            reportTag(found, .invalid_aggregate, location, try std.fmt.allocPrint(owned, "'{s}' takes its values from a match that leaves a key column open (`_` or a variable it hides), so {s} has groups only for the values the data happens to have; range '{s}' over its domain: an entity (`{s} in Entity`), a relation's keys (`{s} in relation`), or a match on every column", .{ variable, kind, variable, variable, variable }));
        }
    }

    fn variableName(an: *const Analysis, ref: Ref) []const u8 {
        return switch (an.air.instructions[ref].data) {
            .arg, .variable => |text| text,
            else => "?",
        };
    }

    /// `negated`: whether `f` stands under an odd number of negations, so
    /// its comparisons are complemented when it is lowered.
    fn formulaErrors(an: *const Analysis, owned: Allocator, f: *const Core.Formula, negated: bool, found: *?Air.Diagnostic) Allocator.Error!void {
        const location = an.air.instructions[f.ref()].location;
        switch (f.*) {
            .tt, .ff => {},
            .atom => |atom| for (atom.args) |arg| an.termErrors(arg, found),
            .bind => |b| an.termErrors(b.value, found),
            .bound => |b| {
                if (an.term(b.endpoint)) reportTag(found, .stage, an.air.instructions[b.endpoint].location, "decision bounds must be data; compare decision values in a `require`");
                an.termErrors(b.endpoint, found);
            },
            .cmp => |c| {
                an.termErrors(c.lhs, found);
                an.termErrors(c.rhs, found);
                // The comparison as lowered: complemented under negation
                // (`<=` becomes `>`, `=` becomes `!=`). Strict comparisons
                // and `!=` are exact only over integer decisions.
                const strict = switch (c.op) {
                    .less, .greater, .not_equal => true,
                    .equal, .less_equal, .greater_equal => false,
                } != negated;
                if (strict and (an.dependency(c.lhs) == .continuous or an.dependency(c.rhs) == .continuous)) report(found, location, if (negated)
                    "negated, this comparison of continuous decisions is strict (<, >, !=), which has no LP/MIP form; state the other side with a margin (e.g. `x >= c + 1.0`), or make the decisions integer"
                else
                    "a strict comparison (<, >, !=) of continuous decisions has no LP/MIP form; use <= or >= (with a margin if needed), or make the decisions integer");
            },
            .conj => |c| for (c.items) |item| try an.formulaErrors(owned, item, negated, found),
            .disj => |pair| {
                try an.formulaErrors(owned, pair.lhs, negated, found);
                try an.formulaErrors(owned, pair.rhs, negated, found);
            },
            .neg => |n| try an.formulaErrors(owned, n.inner, !negated, found),
            .exists => |q| try an.formulaErrors(owned, q.body, negated, found),
            // `forall x in r { φ }` is `not exists x { r(x) and not φ }`:
            // `φ` keeps its polarity.
            .forall => |q| try an.formulaErrors(owned, q.body, negated, found),
            .reduce => |r| {
                try an.groupErrors(owned, r, found);
                for (r.aggregates) |agg| {
                    for (agg.arguments) |arg| an.termErrors(arg, found);
                    if (an.aggregateError(agg, r.locals)) |e| reportTag(found, e.tag, agg.location, e.message);
                    // A decision-valued local is not part of a contribution's
                    // identity (`Air.dropDecisionIdentities`): rows that differ
                    // only in it would merge unless the value tells them apart.
                    const value: ?Ref = if (agg.kind == .count) null else agg.arguments[agg.arguments.len - 1];
                    const used = if (value != null and an.term(value.?)) try Core.valueDependencies(an.air, an.scratch, r.input, value.?) else &.{};
                    defer an.scratch.free(used);
                    for (r.locals) |local| {
                        if (!an.term(local) or std.mem.indexOfScalar(Ref, used, local) != null) continue;
                        reportTag(found, .stage, an.air.instructions[local].location, "this variable is decision-dependent, so it cannot tell contributions apart; use it in the value, or write `_` where it is bound");
                    }
                }
                if (r.input) |input| try an.hiddenKeys(owned, input, r, found);
                if (r.input) |input| try an.formulaErrors(owned, input, false, found);
                if (r.post) |post| try an.formulaErrors(owned, post, negated, found);
            },
        }
    }

    /// A decision value is no part of a contribution's identity
    /// (`Air.dropDecisionIdentities`): the data that selects it is. So every
    /// key of a call that reads a decision value inside the reducer `r` must
    /// be a constant, a group, or listed after `for`. A key quantified inside
    /// (`u(_, x)`, an inner `exists`) would merge the values of its rows
    /// before the solve, and add each distinct value once after it.
    fn hiddenKeys(an: *const Analysis, owned: Allocator, f: *const Core.Formula, r: Core.Reduce, found: *?Air.Diagnostic) Allocator.Error!void {
        switch (f.*) {
            .tt, .ff, .bind, .cmp, .bound, .reduce => {},
            .conj => |c| for (c.items) |item| try an.hiddenKeys(owned, item, r, found),
            .disj => |pair| {
                try an.hiddenKeys(owned, pair.lhs, r, found);
                try an.hiddenKeys(owned, pair.rhs, r, found);
            },
            .neg => |n| try an.hiddenKeys(owned, n.inner, r, found),
            .exists => |q| {
                // Projecting the keys of a choice hides all candidates and
                // the bit itself. No decision value enters the contribution.
                if (an.air.instructions[q.ref].domain_projection and q.body.* == .atom and
                    q.body.atom.source == .relation and an.air.relations[q.body.atom.source.relation].choiceView() != null) return;
                try an.hiddenKeys(owned, q.body, r, found);
            },
            .forall => |q| try an.hiddenKeys(owned, q.body, r, found),
            .atom => |atom| {
                const relation = switch (atom.source) {
                    .relation => |id| id,
                    .external => return,
                };
                const symbolic = an.columns[relation];
                const reads_decision = for (atom.args, symbolic) |arg, column| {
                    if (column != .data and an.term(arg)) break true;
                } else false;
                if (!reads_decision) return;
                for (atom.args, symbolic) |arg, column| {
                    if (column != .data) continue;
                    const name = switch (an.air.instructions[arg].data) {
                        .arg, .variable => |name| name,
                        else => continue,
                    };
                    if (std.mem.indexOfScalar(Ref, r.locals, arg) != null or std.mem.indexOfScalar(Ref, r.groups, arg) != null) continue;
                    const location = an.air.instructions[arg].location;
                    const relation_name = an.air.relations[relation].name;
                    const message = if (name.len == 0 or name[0] == '_' or name[0] == '$')
                        try std.fmt.allocPrint(owned, "this key selects a value of decision '{s}', but the aggregate does not list it: values of different keys would count as one contribution. Name it and list it after `for`", .{relation_name})
                    else
                        try std.fmt.allocPrint(owned, "'{s}' selects a value of decision '{s}', but the aggregate does not list it: values of different '{s}' would count as one contribution. List '{s}' after `for`", .{ name, relation_name, name, name });
                    reportTag(found, .invalid_aggregate, location, message);
                }
            },
        }
    }

    fn termErrors(an: *const Analysis, ref: Ref, found: *?Air.Diagnostic) void {
        const inst = an.air.instructions[ref];
        const message: ?[]const u8 = switch (inst.data) {
            .multiply => |b| if (an.term(b.lhs) and an.term(b.rhs)) "multiplying two decision-dependent values is not linear; LP/MIP backends accept linear requirements only" else null,
            .divide => |b| if (an.term(b.rhs)) "dividing by a decision-dependent value is not linear; LP/MIP backends accept linear requirements only" else if (an.term(b.lhs) and !inst.result_kind.scalar.isFloat()) "truncating integer division of a decision-dependent value is not linear; divide reals, or make the quotient an integer decision" else null,
            .remainder => |b| if (an.term(b.lhs) or an.term(b.rhs)) "a remainder of a decision-dependent value is not linear; LP/MIP backends accept linear requirements only" else null,
            .math => |m| if (an.term(m.input)) "a math function of a decision-dependent value is not linear; LP/MIP backends accept linear requirements only" else null,
            .convert => |c| if (an.term(c.input)) "converting a decision-dependent value to another number type is not linear; declare the decision with the type you need" else null,
            .builtin => |b| for (b.inputs) |input| {
                if (an.term(input)) break switch (b.function) {
                    .abs => "the absolute value of a decision-dependent value is linear only as a lower bound's other side: write `x >= std::math::abs(...)`",
                    .max => "the larger of decision-dependent values is linear only as a lower bound's other side: write `x >= std::math::max(a, b)`",
                    .min => "the smaller of decision-dependent values is linear only as an upper bound's other side: write `x <= std::math::min(a, b)`",
                    else => "this std:: function of a decision-dependent value is not linear; LP/MIP backends accept linear requirements only",
                };
            } else null,
            else => null,
        };
        if (message) |text| report(found, inst.location, text);
        switch (inst.data) {
            .add, .subtract, .multiply, .divide, .remainder => |pair| {
                an.termErrors(pair.lhs, found);
                an.termErrors(pair.rhs, found);
            },
            .string_match => |s| {
                an.termErrors(s.lhs, found);
                an.termErrors(s.rhs, found);
            },
            .math => |m| an.termErrors(m.input, found),
            .convert => |c| an.termErrors(c.input, found),
            .builtin => |b| for (b.inputs) |input| an.termErrors(input, found),
            else => {},
        }
    }

    /// A decision-valued local does not identify contributions: it is
    /// dropped from the identity (`Air.analyze`), as the data locals that
    /// select it determine it.
    fn aggregateError(an: *const Analysis, agg: Air.Aggregate, locals: []const Ref) ?struct { tag: Air.Diagnostic.Tag, message: []const u8 } {
        if (agg.kind.dataOnly()) for (agg.arguments) |arg| {
            if (an.term(arg)) return .{ .tag = .stage, .message = "a statistic (argmin, argmax, median, quantile, stddev, stringAgg) reads data only, but this value is decision-dependent" };
        };
        // `count` has no value: every argument identifies.
        const identity = if (agg.kind == .count) agg.arguments.len else agg.arguments.len - 1;
        for (agg.arguments[0..identity]) |arg| {
            if (an.term(arg) and std.mem.indexOfScalar(Ref, locals, arg) == null) return .{ .tag = .stage, .message = "the `for` variables of an aggregate name its contributions, so they must be data, but this one is decision-dependent" };
        }
        if (agg.kind != .count and an.term(agg.arguments[identity]) and agg.kind != .sum and agg.kind != .avg) return .{ .tag = .nonlinear, .message = switch (agg.kind) {
            .max => "a max of decision-dependent values is linear only as a requirement's whole constraint, bounded from above: `require r { forall ... { x >= max { ... } } }`, one constraint per element",
            .min => "a min of decision-dependent values is linear only as a requirement's whole constraint, bounded from below: `require r { forall ... { x <= min { ... } } }`, one constraint per element",
            else => "of the aggregates, only sum and avg of decision-dependent values are linear; LP/MIP backends accept linear requirements only",
        } };
        return null;
    }
};
