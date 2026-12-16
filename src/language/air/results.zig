//! Saved decision values and relations read between solves.
const std = @import("std");
const choice_analysis = @import("choices.zig");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const Analyzer = @import("Analyzer.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const entity_analysis = @import("entities.zig");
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

/// Scratch state specific to one analysis mode. Query analysis gets
/// decisions from the prelude; grounding can read the previous solve.
pub const Mode = union(enum) {
    query: struct {
        skipped_decisions: std.ArrayList(Names.Declaration) = .empty,
    },
    grounding: struct {
        skipped_outputs: std.StringHashMapUnmanaged(void) = .empty,
        skipped_expects: std.StringHashMapUnmanaged(void) = .empty,
        usage: enum { none, imported, needed } = .none,
        results: std.ArrayList(Results) = .empty,
    },

    pub fn skippedDecisions(mode: *const Mode) []const Names.Declaration {
        return if (mode.* == .query) mode.query.skipped_decisions.items else &.{};
    }

    pub fn skippedOutputCount(mode: *const Mode) usize {
        return if (mode.* == .grounding) mode.grounding.skipped_outputs.count() else 0;
    }

    pub fn resultRelations(mode: *const Mode) []const Results {
        return if (mode.* == .grounding) mode.grounding.results.items else &.{};
    }
};

/// A `use` alone does not require solution tables. Only declarations
/// evaluated between solves need them, including changes checked for
/// illegal dependencies by `checkResultsReaders`.
pub fn noteRead(a: *Analyzer, decl: Ast.Node.Index) void {
    if (a.mode == .grounding and a.mode.grounding.usage == .imported and readsSolution(a, decl))
        a.mode.grounding.usage = .needed;
}

/// Grounding defers outputs and post-solve expectations. A query instead
/// reads decisions from the prelude and checks only deferred expectations.
pub fn skipDeclaration(a: *Analyzer, entry: Names.Declaration, def: Ast.full.Definition, name: []const u8) Error!bool {
    const token = a.tree.nodeMainToken(entry.node);
    switch (a.mode) {
        .grounding => |*model| {
            if (def.kind == .output_decl) {
                try Names.claimDeclaration(a, name, token);
                if (a.names.relations.contains(name) or (try model.skipped_outputs.fetchPut(a.scratch, name, {})) != null)
                    return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                return true;
            }
            if (def.kind == .expect_decl and readsSolution(a, entry.node)) {
                if (entry.entity == null) try Names.claimDeclaration(a, name, token);
                if (a.names.relations.contains(name) or model.skipped_outputs.contains(name) or (try model.skipped_expects.fetchPut(a.scratch, name, {})) != null)
                    return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                try a.builder.after_solve.append(a.gpa, name);
                return true;
            }
            if (model.skipped_outputs.contains(name) or model.skipped_expects.contains(name))
                return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
            noteRead(a, entry.node);
            return false;
        },
        .query => |*query| {
            const in_query = Names.inQuery(a, token);
            const top = name[0 .. std.mem.indexOf(u8, name, "::") orelse name.len];
            if (in_query) {
                if (a.names.reserved.contains(top))
                    return a.fail(.name, token, "'{s}' belongs to the saved run; expressions may not declare into '{s}'", .{ name, top });
                try a.names.query_names.put(a.scratch, name, {});
            } else try a.names.reserved.put(a.scratch, top, {});
            if (def.kind != .choose_decl and def.kind != .require_decl and def.kind != .expect_decl) return false;
            if (in_query) return a.fail(.invalid_declaration, token, "expressions may not declare decisions or requirements", .{});
            if (def.kind == .expect_decl and isAfterSolve(a, name)) return false;
            if (def.kind == .choose_decl) try query.skipped_decisions.append(a.scratch, entry);
            return true;
        },
    }
}

/// A relation of the run's results (`RelationMetadata.Role.results`). `decision` is
/// the `choose` whose solved values it holds, with the head `parameters`
/// of that declaration: it has the decision's columns, keys first.
pub const Results = struct { relation: RelationId, table: []const u8, token: Ast.TokenIndex, decision: ?RelationId = null, parameters: []const Ast.Node.Index = &.{} };

/// Whether declaration `decl` names the run's results, which only exist
/// after solving: a name or path that starts with a name its file brings
/// in from `solution` (`Scope.results`). A variable named like one
/// counts too: its expectation then holds after solving as it would
/// before.
fn readsSolution(a: *const Analyzer, decl: Ast.Node.Index) bool {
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
    for (a.options.after_solve) |candidate| if (std.mem.eql(u8, candidate, own)) return true;
    return false;
}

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
    if (a.mode != .grounding or a.mode.grounding.usage != .needed) return;
    assert(a.mode.grounding.results.items.len == 0);
    for (a.decls.entries.items) |entry| {
        const def = a.tree.fullDefinition(entry.node).?;
        if (def.kind != .choose_decl) continue;
        a.names.scope = entry.scope;
        const token = a.tree.nodeMainToken(entry.node);
        const decision_name = try Names.headName(a, def.name);
        const public = a.names.relations.get(decision_name).?;
        const decision = a.builder.relations.items[public].choiceBits() orelse public;
        const name = try std.fmt.allocPrint(a.gpa, "solution::{s}::value", .{a.builder.relations.items[public].name});
        if (a.names.relations.contains(name)) continue;
        // The decision's columns for now; `shapeResults` gives it
        // their final layout.
        const id = try declareResult(a, name, a.inference.columns.items[public]);
        try a.mode.grounding.results.append(a.scratch, .{
            .relation = id,
            .table = try std.fmt.allocPrint(a.gpa, results_scheme ++ "value/{s}", .{a.builder.relations.items[decision].name}),
            .token = token,
            .decision = public,
            .parameters = a.decls.heads.items[public].parameters,
        });
    }
    if (a.decls.entries.items.len == 0) return;
    const token = a.tree.nodeMainToken(a.decls.entries.items[0].node);
    inline for (.{ .{ "round", Type.i64 }, .{ "objective", Type.f64 }, .{ "status", Type.string } }) |fixed| {
        const name = "solution::" ++ fixed[0];
        if (!a.names.relations.contains(name)) {
            const cols = try a.scratch.alloc(TypeVar, 1);
            cols[0] = try Types.newType(a);
            try Types.constrain(a, cols[0], bit(fixed[1]), token);
            const id = try declareResult(a, name, cols);
            try a.mode.grounding.results.append(a.scratch, .{ .relation = id, .table = results_scheme ++ fixed[0], .token = token });
        }
    }
}

fn declareResult(a: *Analyzer, name: []const u8, cols: []const TypeVar) Error!RelationId {
    const id: RelationId = @intCast(a.builder.relations.items.len);
    try a.names.relations.put(a.scratch, name, id);
    try a.addRelation(cols, .{ .name = name, .columns = &.{}, .metadata = .{ .role = .results } });
    return id;
}

/// Gives the solved values of each decision the decision's own columns
/// (after `expandComposites`), so its keys have the decision's types,
/// entities included, and brackets read it by them (`declaredKeys`).
pub fn shapeResults(a: *Analyzer) Error!void {
    for (a.mode.resultRelations()) |result| {
        const decision = result.decision orelse continue;
        a.inference.columns.items[result.relation] = a.inference.columns.items[decision];
        if (a.entities.layouts.get(decision)) |layout| try a.entities.layouts.put(a.scratch, result.relation, layout);
        const signature = a.builder.relations.items[decision];
        try a.decls.noteHead(a.scratch, result.relation, result.parameters);
        a.decls.heads.items[result.relation].saved_keys = if (signature.choiceBits() != null) signature.key.declared().len else signature.kind.variable.key_count;
    }
}

/// Defines each relation of `results` by a scan of its source, every
/// column read in order.
pub fn lowerResults(a: *Analyzer) Error!void {
    for (a.mode.resultRelations()) |result| {
        const id = result.relation;
        a.beginDefinition(id);
        const cols = a.inference.columns.items[id];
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
    if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = "The run's results are no part of the model; add `use solution;` to this file.";
    return failure;
}

/// The keys of decisions, objectives and changes are known before the
/// first solve, so none of them reads the run's results, through any
/// number of relations.
pub fn checkResultsReaders(a: *Analyzer) Error!void {
    if (a.mode.resultRelations().len == 0) return;
    const sources = try a.scratch.alloc(RelationId, a.mode.resultRelations().len);
    for (sources, a.mode.resultRelations()) |*source, result| source.* = result.relation;
    const readers = try (try recursion.dependencies(a, true)).reach(a.scratch, sources);
    // A change first: what reads the changed relation reads the results
    // only through it.
    for ([_]bool{ true, false }) |changes| for (a.builder.edges.items) |edge| {
        if (!readers[edge.to]) continue;
        const from = a.builder.relations.items[edge.from];
        const of_change = for (a.changes.declarations.items) |declaration| {
            if (declaration.relation == edge.from) break true;
        } else false;
        if (of_change != changes) continue;
        const what: []const u8 = if (changes) "a change applies" else switch (from.kind) {
            .variable => "the keys of a decision are known",
            .minimize, .maximize => "an objective is stated",
            .relation, .requirement => continue,
        };
        const to = a.builder.relations.items[edge.to];
        try a.builder.diagnostics.append(a.gpa, .{
            .tag = .stage,
            .location = a.locations[edge.token],
            .message = try std.fmt.allocPrint(a.gpa, "{s} before the first solve, but this reads '{s}', {s}", .{ what, displayName(to.name), if (to.metadata.role == .results) "a result of the run" else "which is computed from the run's results" }),
            .notes = if (to.metadata.role == .results) &.{} else try recursion.edgeChain(a, edge.to),
            .help = "A `define` may read the run's results, and a `require` that reads such a definition adds its instances after each solve.",
        });
        return error.AnalysisFailed;
    };
}

/// Query mode: records key widths from the decisions the prelude
/// redefines as relations of their saved values.
pub fn noteSavedDecisions(a: *Analyzer) Error!void {
    for (a.mode.skippedDecisions()) |entry| {
        a.names.scope = entry.scope;
        const def = a.tree.fullDefinition(entry.node).?;
        const id = a.names.relations.get(try Names.headName(a, def.name)) orelse continue;
        const params = (try entity_analysis.paramColumns(a, id, def.parameters.len)) orelse continue;
        const logical = def.parameters.len - def.decisions.len;
        const keys = if (logical == 0) 0 else params[logical - 1].column + params[logical - 1].width;
        try a.decls.noteHead(a.scratch, id, def.parameters);
        // The prelude declares one parameter per physical column. Field
        // lookup indexes the logical head through the composite layout.
        if (!choice_analysis.entityChoice(a, def)) a.decls.heads.items[id].parameters = def.parameters;
        a.decls.heads.items[id].saved_keys = keys;
    }
}
