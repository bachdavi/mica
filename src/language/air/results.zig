//! Saved decision values and relations read between solves.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const Analyzer = @import("Analyzer.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const entity_analysis = @import("entities.zig");
const lookups = @import("reads.zig");
const recursion = @import("recursion.zig");
const assert = std.debug.assert;
const Error = Analyzer.Error;
const TypeVar = Types.TypeVar;
const Scope = Names.Scope;
const moduleOf = Names.moduleOf;
const fileParent = Names.fileParent;
const bit = Types.bit;
const Ref = Air.Ref;
const RelationId = Air.RelationId;
const Type = Air.Type;
const displayName = Air.displayName;
const results_scheme = Air.results_scheme;

/// A relation of the run's results (`Relation.results`). `decision` is
/// the `choose` whose solved values it holds, with the head `parameters`
/// of that declaration: it has the decision's columns, keys first.
pub const Results = struct { relation: RelationId, table: []const u8, token: Ast.TokenIndex, decision: ?RelationId = null, parameters: []const Ast.Node.Index = &.{} };

/// Whether declaration `decl` names the run's results, which only exist
/// after solving: a name or path that starts with a name its file brings
/// in from `solution` (`Scope.results`). A variable named like one
/// counts too: its expectation then holds after solving as it would
/// before.
pub fn readsSolution(a: *const Analyzer, decl: Ast.Node.Index) bool {
    const first = a.tree.firstToken(decl);
    const last = a.tree.lastToken(decl);
    var token = first;
    while (token <= last) : (token += 1) {
        if (a.tree.tokenTag(token) != .identifier) continue;
        if (token > first and a.tree.tokenTag(token - 1) == .double_colon) continue;
        if (bringsResults(a, a.tree.tokenSlice(token))) return true;
    }
    return false;
}

/// Whether a `use` the current scope sees brings `name` in from
/// `solution`.
pub fn bringsResults(a: *const Analyzer, name: []const u8) bool {
    const module = moduleOf(a.names.scope);
    var current: ?*Scope = a.names.scope;
    while (current) |scope| : (current = fileParent(module, scope)) {
        if (scope.results.contains(name)) return true;
    }
    return false;
}

/// Query mode: whether `name` is one of the saved model's expectations
/// that hold after solving (`Options.after_solve`), which a query sees
/// under `model::`.
pub fn isAfterSolve(a: *const Analyzer, name: []const u8) bool {
    const own = std.mem.cutPrefix(u8, name, "model::") orelse return false;
    for (a.after_solve_names) |candidate| if (std.mem.eql(u8, candidate, own)) return true;
    return false;
}

/// `{name}$domain`: an expectation's instances, with the expectation's columns and
/// so their types.
/// What a model reads of a run before its last solve, and who reads
/// the rest.
pub const results_help = "Between solves a `define` or a `require` reads `solution::<decision>::value`, `solution::round`, `solution::objective` and `solution::status`; the run's other results exist after the last solve, where an `output` or an `expect` reads them.";

/// Declares the relations of a run's results that a model reads
/// between solves: `solution::{decision}::value` for every decision
/// (its keys, then its solved values), and `solution::round(n: i64)`,
/// `solution::objective(value: f64)` and `solution::status(status:
/// string)`. Each is defined by one scan of a results source
/// (`lowerResults`), which has no rows before the first solve.
pub fn declareResults(a: *Analyzer) Error!void {
    assert(a.query_start == null and a.results.items.len == 0);
    for (a.declarations.items) |entry| {
        const def = a.tree.fullDefinition(entry.node).?;
        if (def.kind != .choose_decl) continue;
        a.names.scope = entry.scope;
        const token = a.tree.nodeMainToken(entry.node);
        const decision_name = try Names.headName(a, def.name);
        const public = a.names.relations.get(decision_name).?;
        const decision = a.relations.items[public].choice_bits orelse public;
        const name = try std.fmt.allocPrint(a.gpa, "solution::{s}::value", .{a.relations.items[public].name});
        if (a.names.relations.contains(name)) continue;
        // The decision's columns for now; `shapeResults` gives it
        // their final layout.
        const id = try declareResult(a, name, a.columns.items[public]);
        try a.results.append(a.scratch, .{
            .relation = id,
            .table = try std.fmt.allocPrint(a.gpa, results_scheme ++ "value/{s}", .{a.relations.items[decision].name}),
            .token = token,
            .decision = public,
            .parameters = a.head_parameters.items[public],
        });
    }
    if (a.declarations.items.len == 0) return;
    const token = a.tree.nodeMainToken(a.declarations.items[0].node);
    inline for (.{ .{ "round", Type.i64 }, .{ "objective", Type.f64 }, .{ "status", Type.string } }) |fixed| {
        const name = "solution::" ++ fixed[0];
        if (!a.names.relations.contains(name)) {
            const cols = try a.scratch.alloc(TypeVar, 1);
            cols[0] = try Types.newType(a);
            try Types.constrain(a, cols[0], bit(fixed[1]), token);
            const id = try declareResult(a, name, cols);
            try a.results.append(a.scratch, .{ .relation = id, .table = results_scheme ++ fixed[0], .token = token });
        }
    }
}

fn declareResult(a: *Analyzer, name: []const u8, cols: []const TypeVar) Error!RelationId {
    const id: RelationId = @intCast(a.relations.items.len);
    try a.names.relations.put(a.scratch, name, id);
    try a.columns.append(a.scratch, cols);
    try a.relations.append(a.gpa, .{ .name = name, .columns = &.{}, .results = true });
    return id;
}

/// Gives the solved values of each decision the decision's own columns
/// (after `expandComposites`), so its keys have the decision's types,
/// entities included, and brackets read it by them (`declaredKeys`).
pub fn shapeResults(a: *Analyzer) Error!void {
    for (a.results.items) |result| {
        const decision = result.decision orelse continue;
        a.columns.items[result.relation] = a.columns.items[decision];
        if (a.layouts.get(decision)) |layout| try a.layouts.put(a.scratch, result.relation, layout);
        const signature = a.relations.items[decision];
        try a.saved_decisions.append(a.scratch, .{ .relation = result.relation, .keys = if (signature.choice_bits != null) signature.key_columns.len else signature.key_count });
        try lookups.noteHead(a, result.relation, result.parameters);
    }
}

/// Defines each relation of `results` by a scan of its source, every
/// column read in order.
pub fn lowerResults(a: *Analyzer) Error!void {
    for (a.results.items) |result| {
        const id = result.relation;
        a.beginDefinition(id);
        const cols = a.columns.items[id];
        const params = try a.gpa.alloc(Ref, cols.len);
        const read = try a.gpa.alloc(u32, cols.len);
        for (params, read, cols, 0..) |*param, *column, ty, i| {
            param.* = try a.emit(result.token, .{ .arg = try std.fmt.allocPrint(a.gpa, "k{d}", .{i}) }, ty);
            column.* = @intCast(i);
        }
        const body = try a.emit(result.token, .{ .external = .{ .table = result.table, .width = @intCast(cols.len), .columns = read, .arguments = params } }, null);
        try a.finishDefinition(params, &.{}, body);
    }
}

/// A read of the run's results needs them in scope, as in an output:
/// through a name the file brings in from `solution`.
pub fn checkResultsInScope(a: *Analyzer, index: Ast.Node.Index) Error!void {
    const written = try Names.qualifiedName(a, index);
    const first = written[0 .. std.mem.indexOf(u8, written, "::") orelse written.len];
    if (bringsResults(a, first)) return;
    const failure = a.fail(.unknown_relation, a.tree.nodeMainToken(index), "unknown relation '{s}'", .{written});
    if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = "The run's results are no part of the model; add `use solution;` to this file.";
    return failure;
}

/// The keys of decisions, objectives and changes are known before the
/// first solve, so none of them reads the run's results, through any
/// number of relations.
pub fn checkResultsReaders(a: *Analyzer) Error!void {
    if (a.results.items.len == 0) return;
    const sources = try a.scratch.alloc(RelationId, a.results.items.len);
    for (sources, a.results.items) |*source, result| source.* = result.relation;
    const readers = try (try recursion.dependencies(a, true)).reach(a.scratch, sources);
    // A change first: what reads the changed relation reads the results
    // only through it.
    for ([_]bool{ true, false }) |changes| for (a.edges.items) |edge| {
        if (!readers[edge.to]) continue;
        const from = a.relations.items[edge.from];
        const of_change = for (a.delta_declarations.items) |declaration| {
            if (declaration.relation == edge.from) break true;
        } else false;
        if (of_change != changes) continue;
        const what: []const u8 = if (changes) "a change applies" else switch (from.kind) {
            .variable => "the keys of a decision are known",
            .minimize, .maximize => "an objective is stated",
            .relation, .requirement => continue,
        };
        const to = a.relations.items[edge.to];
        try a.diagnostics.append(a.gpa, .{
            .tag = .stage,
            .location = a.locations[edge.token],
            .message = try std.fmt.allocPrint(a.gpa, "{s} before the first solve, but this reads '{s}', {s}", .{ what, displayName(to.name), if (to.results) "a result of the run" else "which is computed from the run's results" }),
            .notes = if (to.results) &.{} else try recursion.edgeChain(a, edge.to),
            .help = "A `define` may read the run's results, and a `require` that reads such a definition adds its instances after each solve.",
        });
        return error.AnalysisFailed;
    };
}

/// Query mode: fills `saved_decisions` from the decisions the prelude
/// redefines as relations of their saved values.
pub fn noteSavedDecisions(a: *Analyzer) Error!void {
    for (a.skipped_decisions.items) |entry| {
        a.names.scope = entry.scope;
        const def = a.tree.fullDefinition(entry.node).?;
        const id = a.names.relations.get(try Names.headName(a, def.name)) orelse continue;
        const params = (try entity_analysis.paramColumns(a, id, def.parameters.len)) orelse continue;
        const logical = def.parameters.len - def.decisions.len;
        const keys = if (logical == 0) 0 else params[logical - 1].column + params[logical - 1].width;
        try a.saved_decisions.append(a.scratch, .{ .relation = id, .keys = keys });
        try lookups.noteHead(a, id, def.parameters);
    }
}
