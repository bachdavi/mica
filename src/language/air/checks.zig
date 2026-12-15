//! Expectation and requirement instances, head domains and diagnostic side values.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const Analyzer = @import("Analyzer.zig");
const Lowering = @import("Lowering.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const reducers = @import("aggregates.zig");
const entity_analysis = @import("entities.zig");
const solution = @import("results.zig");
const symbolic_analysis = @import("symbolic.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const TypeVar = Types.TypeVar;
const no_entity = Analyzer.no_entity;
const Param = entity_analysis.Param;
const Declaration = Names.Declaration;
const Aggregate = Air.Aggregate;
const Ref = Air.Ref;
const RelationId = Air.RelationId;

/// The number of variables the `forall`s leading an expectation's body declare.
/// For a requirement, also the `for` variables of a `max` or `min`
/// that bounds its constraint (`epigraph`).
pub fn chainWidth(a: *const Analyzer, body: Ast.Node.Index, requirement: bool) usize {
    var width: usize = 0;
    var current = body;
    while (true) {
        current = a.ungrouped(current);
        switch (a.tree.nodeTag(current)) {
            .forall => {
                const q = a.tree.fullQuantifier(current).?;
                width += q.variables.len;
                current = q.body;
            },
            .implies => {
                if (!selects(a, current)) return width;
                current = a.tree.nodeData(current).node_and_node[1];
            },
            else => {
                if (requirement) if (epigraph(a, current)) |bound| {
                    width += a.tree.listItems(a.tree.nodeData(bound.reducer).reducer.variables).?.len;
                };
                return width;
            },
        }
    }
}

/// `bound >= max { value for xs where body }` or `bound <= min { ... }`
/// (either way round) as a requirement's constraint: every element is
/// at most (at least) the bound, which is linear, so the requirement
/// has one instance per element with the constraint `bound >= value`.
/// The `for` variables join its keys and the reducer's body its
/// selecting part. No element, no instance. A reducer with `orelse` is
/// an ordinary term.
const Epigraph = struct { bound: Ast.Node.Index, reducer: Ast.Node.Index, upper: bool, token: Ast.TokenIndex };

pub fn epigraph(a: *const Analyzer, index: Ast.Node.Index) ?Epigraph {
    const n = a.tree.node(a.ungrouped(index));
    if (n.tag != .greater_equal and n.tag != .less_equal) return null;
    const larger = n.data.node_and_node[@intFromBool(n.tag == .less_equal)];
    const smaller = n.data.node_and_node[@intFromBool(n.tag == .greater_equal)];
    for ([_]bool{ true, false }) |upper| {
        const reducer = a.ungrouped(if (upper) smaller else larger);
        if (a.tree.nodeTag(reducer) != .reducer) continue;
        const kind = Names.standardAggregate(a, reducer) orelse continue;
        if (kind != (if (upper) Aggregate.Kind.max else Aggregate.Kind.min)) continue;
        const r = a.tree.nodeData(reducer).reducer;
        if (r.value == 0 or a.tree.nodeTag(r.value) == .reducer_arguments or r.default != 0) continue;
        return .{ .bound = if (upper) larger else smaller, .reducer = reducer, .upper = upper, .token = n.main_token };
    }
    return null;
}

/// Whether a requirement's or expectation's body states instances: it starts
/// with `forall` or `implies`, or is a requirement's `epigraph`.
pub fn chained(a: *const Analyzer, body: Ast.Node.Index, requirement: bool) bool {
    return quantified(a, body) or (requirement and epigraph(a, body) != null);
}

/// One check of an expectation (`checkParts`): the instances of `chain`'s
/// `forall`s and `implies` (none for a formula that quantifies nothing),
/// and `conjunct`, one conjunct of the formula that ends the chain.
const Part = struct { chain: Ast.Node.Index, conjunct: Ast.Node.Index };

/// The checks of an expectation, when its body is a conjunction or ends its
/// `forall` chain in one: each conjunct is then an expectation of its own,
/// with its own instances and reported at its own location, so
/// `forall x in p { ... } and forall y in q { ... }` names the failing `x`
/// or `y`, and `forall x in p { x > 0 and x < 9 }` the failing comparison.
/// The conjuncts of a chain share its variables and nothing else (a formula
/// declares no variable it does not quantify), so this is the same
/// formula. Null with one conjunct. Allocated in `scratch`.
pub fn checkParts(a: *Analyzer, def: Ast.full.Definition) Allocator.Error!?[]const Part {
    if (def.kind != .expect_decl) return null;
    var formulas: std.ArrayList(Ast.Node.Index) = .empty;
    try splitConjuncts(a, def.body orelse return null, &formulas);
    var parts: std.ArrayList(Part) = .empty;
    var conjuncts: std.ArrayList(Ast.Node.Index) = .empty;
    for (formulas.items) |formula| {
        conjuncts.clearRetainingCapacity();
        try splitConjuncts(a, chainEnd(a, formula), &conjuncts);
        for (conjuncts.items) |conjunct| try parts.append(a.scratch, .{ .chain = formula, .conjunct = conjunct });
    }
    if (parts.items.len < 2) return null;
    return parts.items;
}

/// The formula that ends the expectation chain `body`: `body` itself
/// (ungrouped) when it quantifies nothing.
fn chainEnd(a: *const Analyzer, body: Ast.Node.Index) Ast.Node.Index {
    var current = body;
    while (true) {
        current = a.ungrouped(current);
        switch (a.tree.nodeTag(current)) {
            .forall => current = a.tree.fullQuantifier(current).?.body,
            .implies => {
                if (!selects(a, current)) return current;
                current = a.tree.nodeData(current).node_and_node[1];
            },
            else => return current,
        }
    }
}

/// An expectation constrains nothing: before solving it is a
/// requirement whose false instances are reported; in a query it is
/// evaluated over the run like any relation.
pub fn expectKind(a: *const Analyzer) Air.Relation.Kind {
    return if (a.mode == .query) .relation else .requirement;
}

pub fn splitConjuncts(a: *Analyzer, index: Ast.Node.Index, list: *std.ArrayList(Ast.Node.Index)) Allocator.Error!void {
    const node = a.ungrouped(index);
    if (a.tree.nodeTag(node) != .logical_and) return list.append(a.scratch, node);
    const pair = a.tree.nodeData(node).node_and_node;
    try splitConjuncts(a, pair[0], list);
    try splitConjuncts(a, pair[1], list);
}

pub fn declareInstances(a: *Analyzer, name: []const u8, cols: []TypeVar) Error!void {
    const domain = try std.fmt.allocPrint(a.gpa, "{s}$domain", .{name});
    try a.names.relations.put(a.scratch, domain, @intCast(a.builder.relations.items.len));
    try a.addRelation(cols, .{ .name = domain, .columns = &.{}, .metadata = .{ .role = .instances } });
}

/// A further conjunct of an expectation (`checkParts`), as the expectation `name`
/// with the instances of `chain`; of `entity` for one in an entity.
pub fn declarePart(a: *Analyzer, name: []const u8, chain: Ast.Node.Index, entity: ?RelationId) Error!void {
    const cols = try a.scratch.alloc(TypeVar, chainWidth(a, chain, false));
    for (cols) |*col| col.* = try Types.newType(a);
    try a.names.relations.put(a.scratch, name, @intCast(a.builder.relations.items.len));
    try a.addRelation(cols, .{
        .name = name,
        .columns = &.{},
        .kind = expectKind(a),
        .metadata = .{ .role = .{ .expectation = .{ .entity = entity } } },
    });
    if (quantified(a, chain)) try declareInstances(a, name, cols);
}

/// Whether an expectation's body starts with `forall` or `implies`: it then
/// names its instances, and has a relation of them (`RelationMetadata.Role.instances`).
pub fn quantified(a: *const Analyzer, body: Ast.Node.Index) bool {
    const node = a.ungrouped(body);
    return switch (a.tree.nodeTag(node)) {
        .forall => true,
        .implies => selects(a, node),
        else => false,
    };
}

/// Whether the `implies` node `index` continues an instance chain: its
/// antecedent selects instances. One that reads decision values cannot
/// (instances are known before the solve); it is part of the constraint
/// then, `not a or b`.
pub fn selects(a: *const Analyzer, index: Ast.Node.Index) bool {
    return !readsDecisionValues(a, a.tree.nodeData(index).node_and_node[0]);
}

/// Whether the formula `index` reads a column `symbolic_heads` marks: a
/// read of one (`open[w]`) or a call that passes it something other
/// than `_` (`make(p, m, u)`). Names come from the cache
/// `markSymbolicHeads` filled.
pub fn readsDecisionValues(a: *const Analyzer, index: Ast.Node.Index) bool {
    const first = a.tree.firstToken(index);
    const last = a.tree.lastToken(index);
    const tags = a.tree.nodes.items(.tag);
    for (symbolic_analysis.nodesBetween(a, first, last)) |node| {
        switch (tags[node]) {
            .read, .identifier, .field => {
                const read = Names.readOf(a, @intCast(node)) orelse continue;
                const id = cachedRelation(a, read.name) orelse continue;
                if (std.mem.indexOfScalar(bool, a.inference.symbolic_heads[id], true) != null) return true;
            },
            .call => {
                const call = a.tree.fullCall(@intCast(node)).?;
                const id = cachedRelation(a, call.name) orelse continue;
                const marks = a.inference.symbolic_heads[id];
                if (call.arguments.len != marks.len) continue;
                for (call.arguments, marks) |argument, mark| {
                    if (mark and !isWildcard(a, argument)) return true;
                }
            },
            else => {},
        }
    }
    return false;
}

fn cachedRelation(a: *const Analyzer, name: Ast.Node.Index) ?RelationId {
    const resolved = a.names.resolved_names[name] orelse return null;
    const id = a.names.relations.get(resolved) orelse return null;
    return if (id < a.inference.symbolic_heads.len) id else null;
}

fn isWildcard(a: *const Analyzer, index: Ast.Node.Index) bool {
    return a.tree.nodeTag(index) == .identifier and std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(index)), "_");
}

/// An expectation that quantifies. Its body is a chain of `forall`s and
/// `implies`, then a condition: the variables of the head and of the
/// `forall`s are its columns, the ranges, filters and antecedents select
/// its instances, and the condition is what each instance must satisfy.
/// So `forall m, h where machine(m, h) { h > 0.0 }` lowers to
///
///     c$domain(m, h) { machine(m, h) }
///     c(m, h)        { c$domain(m, h) and h > 0.0 }
///
/// and the instances of `c$domain` without a row of `c` fail. The
/// condition is `conjunct`, one conjunct of the formula that ends the
/// chain (`checkParts`), or that whole formula when null.
///
/// When the condition of an expectation is a comparison, its sides that
/// show a value (`shownSides`) get a relation each, keyed like the
/// instances (`RelationMetadata.Role.side`):
///
///     c$right(m, h, value) { c$domain(m, h) and value = cap[m] }
pub fn lowerCheck(a: *Analyzer, index: Ast.Node.Index, id: RelationId, chain: Ast.Node.Index, conjunct: ?Ast.Node.Index) Error!void {
    const token = a.tree.nodeMainToken(index);
    const domain = a.names.relations.get(try std.fmt.allocPrint(a.scratch, "{s}$domain", .{a.builder.relations.items[id].name})).?;
    const columns = a.inference.columns.items[id];
    var parts: std.ArrayList(Ref) = .empty;
    defer parts.deinit(a.scratch);
    // Found in the domain pass, where the instance variables are bound.
    var sides: [2]?Ast.Node.Index = .{ null, null };
    for ([_]CheckPass{ .domain, .check, .left, .right }) |pass| {
        const selecting = pass == .domain;
        const side: ?u1 = switch (pass) {
            .domain, .check => null,
            .left => 0,
            .right => 1,
        };
        if (side) |which| if (sides[which] == null) continue;
        a.beginDefinition(switch (pass) {
            .domain => domain,
            .check => id,
            .left, .right => try declareSide(a, id, side.?, sides[side.?].?),
        });
        a.lowering.body_tokens = .{ a.tree.firstToken(chain), a.tree.lastToken(chain) };
        const params = try a.gpa.alloc(Ref, columns.len + @intFromBool(side != null));
        const layout = a.entities.layouts.get(id);
        var column: usize = 0;
        var variable_index: usize = 0;
        var current = chain;
        while (true) {
            current = a.ungrouped(current);
            const n = a.tree.node(current);
            switch (n.tag) {
                .forall => {
                    const q = a.tree.fullQuantifier(current).?;
                    const first = column;
                    for (q.variables) |variable| {
                        const param: Param = if (layout) |list| list[variable_index] else .{ .column = @intCast(column) };
                        variable_index += 1;
                        if (param.entity == no_entity) {
                            params[column] = try Lowering.declare(a, variable, 0, columns[column], true);
                        } else {
                            const declared = try Lowering.declareComposite(a, variable, 0, param.entity, columns[column..][0..param.width], true);
                            @memcpy(params[column..][0..param.width], declared);
                        }
                        column += param.width;
                    }
                    if (selecting) {
                        if (q.relation) |relation_node| try parts.append(a.scratch, try a.membership(relation_node, params[first..column], false));
                        if (q.filter) |filter| try parts.append(a.scratch, try Lowering.lowerPredicate(a, filter, false));
                    }
                    current = q.body;
                },
                .implies => {
                    if (!selects(a, current)) break;
                    if (selecting) try parts.append(a.scratch, try Lowering.lowerPredicate(a, n.data.node_and_node[0], false));
                    current = n.data.node_and_node[1];
                },
                else => break,
            }
        }
        const bound: ?Epigraph = if (a.builder.relations.items[id].metadata.role == .expectation) null else epigraph(a, current);
        if (bound) |e| {
            const r = a.tree.nodeData(e.reducer).reducer;
            for (a.tree.listItems(r.variables).?) |variable| {
                params[column] = try Lowering.declare(a, variable, 0, columns[column], true);
                column += 1;
                variable_index += 1;
            }
            if (selecting) {
                if (r.body != 0) {
                    try checkElementKeys(a, e);
                    try parts.append(a.scratch, try Lowering.lowerPredicate(a, r.body, false));
                } else {
                    // `x >= max { load[m] for m }`: an element per key
                    // the value reads.
                    try parts.append(a.scratch, try reducers.valueRows(a, r));
                }
            }
        }
        assert(column == columns.len);
        if (conjunct) |c| assert(bound == null and a.tree.firstToken(current) <= a.tree.firstToken(c) and a.tree.lastToken(c) <= a.tree.lastToken(current));
        if (selecting) {
            const names = try a.gpa.alloc([]const u8, params.len);
            for (names, params) |*name, param| name.* = a.builder.instructions.items[param].data.arg;
            a.builder.relations.items[id].metadata.names = names;
            if (a.builder.relations.items[id].metadata.role == .expectation) sides = shownSides(a, conjunct orelse current);
        }
        var body: Ref = undefined;
        if (selecting) {
            body = parts.items[0];
            for (parts.items[1..]) |part| body = try a.emit(token, .{ .logical_and = .{ .lhs = body, .rhs = part } }, null);
        } else if (side) |which| {
            const instance = try a.deltaCall(domain, params[0..columns.len], false, token);
            const value = try lowerSideValue(a, sides[which].?);
            params[columns.len] = value.param;
            body = try a.emit(token, .{ .logical_and = .{ .lhs = instance, .rhs = value.formula } }, null);
        } else {
            const instance = try a.deltaCall(domain, params, false, token);
            const constraint = if (bound) |e| element: {
                const mark = a.lowering.pending.items.len;
                const value = a.tree.nodeData(e.reducer).reducer.value;
                const comparison = try Lowering.lowerComparison(a, if (e.upper) .greater_equal else .less_equal, e.token, e.bound, value);
                break :element try Lowering.wrapPending(a, mark, comparison);
            } else try Lowering.lowerPredicate(a, conjunct orelse current, false);
            body = try a.emit(token, .{ .logical_and = .{ .lhs = instance, .rhs = constraint } }, null);
        }
        try a.finishDefinition(params, &.{}, body);
    }
}

const CheckPass = enum { domain, check, left, right };

/// The sides of an expectation's condition that a failing instance
/// shows (`RelationMetadata.Role.side`), left then right: those of a comparison that
/// are neither literals nor the instance's own variables, which its keys
/// show. None for any other condition, or for keys of an entity with a
/// composite key, which are several values. Reads the bindings of the
/// instance variables.
fn shownSides(a: *const Analyzer, condition: Ast.Node.Index) [2]?Ast.Node.Index {
    const node = a.ungrouped(condition);
    switch (a.tree.nodeTag(node)) {
        .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => {},
        else => return .{ null, null },
    }
    const pair = a.tree.nodeData(node).node_and_node;
    if (entity_analysis.compositeOf(a, pair[0]) != null or entity_analysis.compositeOf(a, pair[1]) != null) return .{ null, null };
    var result: [2]?Ast.Node.Index = undefined;
    for (pair, &result) |operand, *shown| shown.* = if (showsValue(a, operand)) operand else null;
    return result;
}

fn showsValue(a: *const Analyzer, operand: Ast.Node.Index) bool {
    const node = a.ungrouped(operand);
    return switch (a.tree.nodeTag(node)) {
        .integer, .float, .string, .boolean => false,
        .negate => switch (a.tree.nodeTag(a.ungrouped(a.tree.nodeData(node).node))) {
            .integer, .float => false,
            else => true,
        },
        // Unbound, a name reads the relation it names.
        .identifier => Lowering.lookupBinding(a, a.tree.tokenSlice(a.tree.nodeMainToken(node))) == null,
        else => true,
    };
}

/// `{name}$left` or `{name}$right` of the expectation `id` (`RelationMetadata.Role.side`):
/// its columns, then the value of `operand`.
fn declareSide(a: *Analyzer, id: RelationId, which: u1, operand: Ast.Node.Index) Error!RelationId {
    const side: RelationId = @intCast(a.builder.relations.items.len);
    const keys = a.inference.columns.items[id];
    const columns = try a.scratch.alloc(TypeVar, keys.len + 1);
    @memcpy(columns[0..keys.len], keys);
    columns[keys.len] = try Types.newType(a);
    const names = try a.gpa.alloc([]const u8, keys.len + 1);
    @memcpy(names[0..keys.len], a.builder.relations.items[id].metadata.names);
    const first = a.tree.firstToken(operand);
    const last = a.tree.lastToken(operand);
    names[keys.len] = try a.gpa.dupe(u8, a.tree.source[a.tree.tokenStart(first) .. a.tree.tokenStart(last) + a.tree.tokenSlice(last).len]);
    const name = try std.fmt.allocPrint(a.gpa, "{s}${s}", .{ a.builder.relations.items[id].name, if (which == 0) "left" else "right" });
    try a.addRelation(columns, .{ .name = name, .columns = &.{}, .metadata = .{ .role = .side, .names = names } });
    return side;
}

/// The head column `value` of a side relation (`declareSide`, the
/// current relation) and the formula `value = operand`, as an objective
/// lowers its term.
fn lowerSideValue(a: *Analyzer, operand: Ast.Node.Index) Error!struct { param: Ref, formula: Ref } {
    const token = a.tree.firstToken(operand);
    const columns = a.inference.columns.items[a.lowering.relation];
    const param = try a.emit(token, .{ .arg = "value" }, columns[columns.len - 1]);
    const mark = a.lowering.pending.items.len;
    const term = a.ungrouped(operand);
    const formula = if (a.tree.nodeTag(term) == .reducer) try reducers.lowerReducer(a, term, param, false) else equation: {
        const value = try Lowering.lowerTerm(a, operand);
        try Types.unify(a, columns[columns.len - 1], a.inference.inst_types.items[value].?, token);
        break :equation try a.emit(token, .{ .equal = .{ .lhs = param, .rhs = value } }, null);
    };
    return .{ .param = param, .formula = try Lowering.wrapPending(a, mark, formula) };
}

/// The `for` variables of an `epigraph` are keys of the requirement's
/// instances, so none may hold a decision value: its body binds them
/// from data and the keys of decisions, and the value reads decisions
/// (`max { load[m] for m in machine }`).
fn checkElementKeys(a: *Analyzer, e: Epigraph) Error!void {
    const r = a.tree.nodeData(e.reducer).reducer;
    const first = a.tree.firstToken(r.body);
    const last = a.tree.lastToken(r.body);
    const kind = @tagName(a.names.aggregate_kinds[e.reducer].?);
    const tags = a.tree.nodes.items(.tag);
    for (symbolic_analysis.nodesBetween(a, first, last)) |index| {
        if (tags[index] != .call) continue;
        const call = a.tree.fullCall(index).?;
        const id = a.names.relations.get(try Names.resolveName(a, call.name)) orelse continue;
        if (id >= a.inference.symbolic_heads.len) continue;
        const marks = a.inference.symbolic_heads[id];
        const arguments = call.arguments;
        if (marks.len != arguments.len) continue;
        for (arguments, marks) |argument, symbolic| {
            if (!symbolic or Lowering.isAnything(a, argument)) continue;
            const name = symbolic_analysis.variableName(a, argument) orelse continue;
            for (a.tree.listItems(r.variables).?) |variable| {
                if (!std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(variable)), name)) continue;
                const relation_name = a.builder.relations.items[id].name;
                const failure = a.fail(.stage, a.tree.nodeMainToken(argument), "'{s}' holds a value of decision '{s}', but the `for` variables of a {s} that bounds a requirement name its constraints, one per element, so they must be data", .{ name, relation_name, kind });
                if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "List only keys after `for` and read the value in the term, e.g. `{s} {{ {s}[k] for k where ... }}`.", .{ kind, relation_name });
                return failure;
            }
        }
    }
}

/// An expectation, or a conjunct of one, that quantifies nothing: one
/// instance. A comparison's sides that show a value get a relation of
/// one column each (`lowerCheck`).
pub fn lowerClosedCheck(a: *Analyzer, id: RelationId, body: Ast.Node.Index) Error!void {
    a.lowering.bindings.clearRetainingCapacity();
    const sides = shownSides(a, body);
    for ([_]?Ast.Node.Index{ null, sides[0], sides[1] }, [_]?u1{ null, 0, 1 }) |operand, side| {
        if (side != null and operand == null) continue;
        a.beginDefinition(if (side) |which| try declareSide(a, id, which, operand.?) else id);
        a.lowering.body_tokens = .{ a.tree.firstToken(body), a.tree.lastToken(body) };
        if (operand) |node| {
            const value = try lowerSideValue(a, node);
            try a.finishDefinition(try a.gpa.dupe(Ref, &.{value.param}), &.{}, value.formula);
        } else try a.finishDefinition(&.{}, &.{}, try Lowering.lowerPredicate(a, body, false));
    }
}

/// `f(k in D)` is an ordinary keyed declaration plus
/// `forall k in D { k in f }` and `forall k in f { k in D }`.
/// Both inspect the final relation, including inserts and removals.
pub fn lowerHeadChecks(a: *Analyzer, entry: Declaration) Error!void {
    const def = a.tree.fullDefinition(entry.node).?;
    if (def.domain_checks[0] == 0) return;
    if (entry.choice != null) return;
    a.names.scope = entry.scope;
    const target = try Names.relation(a, def.name);
    const name = a.builder.relations.items[target].name;
    const token = a.tree.nodeMainToken(def.name);
    var promised: ?RelationId = null;
    for (def.domain_checks, [_][]const u8{ "complete", "withinDomain" }) |chain, suffix| {
        const label = try std.fmt.allocPrint(a.gpa, "{s}::{s}", .{ name, suffix });
        const check = if (a.names.relations.contains(label))
            try std.fmt.allocPrint(a.gpa, "{s}${d}", .{ label, entry.node })
        else
            label;
        const id: RelationId = @intCast(a.builder.relations.items.len);
        try declarePart(a, check, chain, null);
        const complete = chain == def.domain_checks[0];
        if (a.mode == .grounding) {
            if (complete) promised = a.names.relations.get(try std.fmt.allocPrint(a.scratch, "{s}$domain", .{check})).?;
            a.builder.relations.items[id].metadata.role.expectation.head_domain = .{ .target = target, .promised = promised.?, .complete = complete };
        }
        try entity_analysis.expandChain(a, id, chain, false);
        const first_edge = a.builder.edges.items.len;
        try lowerCheck(a, entry.node, id, chain, null);
        // Even if the body supplies all keys, the promised domain must
        // be known before solving. Include every read in a comprehension.
        if (complete and def.kind == .choose_decl and a.mode == .grounding) {
            for (first_edge..a.builder.edges.items.len) |i| {
                var edge = a.builder.edges.items[i];
                if (edge.from != promised.?) continue;
                edge.from = target;
                try a.builder.edges.append(a.scratch, edge);
            }
        }
        // Saved declarations have already passed their pre-solve checks.
        // Their memberships still provide types to the query.
        if (a.mode == .query and !Names.inQuery(a, token) and !solution.isAfterSolve(a, label))
            a.builder.relations.items[id].metadata.role = .ordinary;
    }
}
