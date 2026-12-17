//! Resolve changes to base relations, lower their deltas and validate dependencies.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const Analyzer = @import("Analyzer.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const recursion = @import("recursion.zig");
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const TypeVar = Types.TypeVar;
const Scope = Names.Scope;
const Declaration = Names.Declaration;
const Ref = Air.Ref;
const RelationId = Air.RelationId;

pub const State = struct {
    declarations: std.ArrayList(DeltaDeclaration) = .empty,
    deltas: std.ArrayList(Delta) = .empty,
};

/// One `insert`, `remove` or `update` declaration: a relation of its
/// own (`{scope}::insert${n}`), which nothing can name, changing the
/// relation `target` names.
pub const DeltaDeclaration = struct {
    relation: RelationId,
    kind: enum { insert, remove, update },
    target: Ast.Node.Index,
    token: Ast.TokenIndex,
    scope: *Scope,
};

/// A relation changed by deltas (see `lowerDeltas`).
/// Its own definitions are lowered into `base` (`{target}$base`), which
/// shares its column types and annotations; `lowerDeltas` then defines
/// `target` from `base`, `insert` and `remove`. The same name in several
/// files is one relation, so their changes form a union.
pub const Delta = struct {
    target: RelationId,
    base: RelationId,
    /// Usually one each; a query's changes are separate relations from
    /// those of the saved model it reads.
    inserts: std.ArrayList(RelationId) = .empty,
    removes: std.ArrayList(RelationId) = .empty,
    updates: std.ArrayList(RelationId) = .empty,
    /// The first delta declaration, where diagnostics point.
    token: Ast.TokenIndex,
};

/// Registers a change declaration as a relation of its
/// own. Its target is resolved once `use` declarations are (`resolveDeltas`).
pub fn collectChange(a: *Analyzer, entry: Declaration, def: Ast.full.Definition) Error!void {
    const kind: @FieldType(DeltaDeclaration, "kind") = switch (def.kind) {
        .insert_decl => .insert,
        .remove_decl => .remove,
        else => .update,
    };
    for (def.parameters) |param| if (a.tree.nodeTag(param) == .key_binding)
        return a.fail(.change, a.tree.nodeMainToken(param), "a change takes its key from the relation it changes; drop `key`", .{});
    const id: RelationId = @intCast(a.builder.relations.items.len);
    const local = try std.fmt.allocPrint(a.gpa, "{t}${d}", .{ kind, a.changes.declarations.items.len });
    const name = try Names.qualify(a, entry.scope.path, local);
    const cols = try a.scratch.alloc(TypeVar, a.arity(def));
    for (cols) |*col| col.* = try Types.newType(a);
    try a.names.relations.put(a.scratch, name, id);
    try a.addRelation(cols, .{ .name = name, .columns = &.{}, .kind = .relation });
    try a.changes.declarations.append(a.scratch, .{ .relation = id, .kind = kind, .target = def.name, .token = a.tree.nodeMainToken(entry.node), .scope = entry.scope });
}

pub fn findDelta(a: *const Analyzer, target: RelationId) ?*Delta {
    for (a.changes.deltas.items) |*delta| if (delta.target == target) return delta;
    return null;
}

/// The delta whose `remove` relation is `id`.
pub fn removing(a: *const Analyzer, id: RelationId) ?*const Delta {
    for (a.changes.deltas.items) |*delta| if (std.mem.indexOfScalar(RelationId, delta.removes.items, id) != null) return delta;
    return null;
}

/// The delta whose `update` relation is `id`.
pub fn updating(a: *const Analyzer, id: RelationId) ?*const Delta {
    for (a.changes.deltas.items) |*delta| if (std.mem.indexOfScalar(RelationId, delta.updates.items, id) != null) return delta;
    return null;
}

/// The delta one of whose changes is the relation `id`.
pub fn changing(a: *const Analyzer, id: RelationId) ?*const Delta {
    for (a.changes.deltas.items) |*delta| for ([_][]const RelationId{ delta.inserts.items, delta.removes.items, delta.updates.items }) |list| {
        if (std.mem.indexOfScalar(RelationId, list, id) != null) return delta;
    };
    return null;
}

pub fn recordChanges(a: *const Analyzer, result: *Air) Allocator.Error!void {
    const changes = try a.gpa.alloc(Air.Change, a.changes.deltas.items.len);
    for (changes, a.changes.deltas.items) |*change, delta| change.* = .{ .target = delta.target, .base = delta.base };
    result.changes = changes;
    var selections: std.ArrayList(Air.Selection) = .empty;
    for (a.changes.declarations.items) |declaration| {
        if (declaration.kind == .insert) continue;
        const delta = changing(a, declaration.relation) orelse continue;
        try selections.append(a.gpa, .{
            .relation = declaration.relation,
            .target = delta.target,
            .kind = if (declaration.kind == .remove) .remove else .update,
            .location = a.locations[declaration.token],
        });
    }
    result.selections = selections.items;
}

pub fn isDeltaRelation(a: *const Analyzer, id: RelationId) bool {
    for (a.changes.declarations.items) |declaration| if (declaration.relation == id) return true;
    return false;
}

/// Resolve each delta's target like any reference. Deltas take the
/// target's column types, and the target's own definitions move to a new
/// base relation.
pub fn resolveDeltas(a: *Analyzer) Error!void {
    for (a.changes.declarations.items) |declaration| {
        a.names.scope = declaration.scope;
        const target = try Names.relation(a, declaration.target);
        // From here on the declaration's head names the change itself,
        // as every other head names its relation.
        a.names.resolved_names[declaration.target] = a.builder.relations.items[declaration.relation].name;
        const name = a.builder.relations.items[target].name;
        const signature = a.builder.relations.items[target];
        if (signature.metadata.role == .module_constant)
            return a.fail(.change, declaration.token, "'{s}' is a constant; only relations can be changed", .{name});
        if (signature.metadata.properties.requires_binding)
            return a.fail(.change, declaration.token, "'{s}' is a function; only relations can be changed", .{name});
        if (signature.kind != .relation or Names.isOutput(a, target) or signature.choiceBits() != null)
            return a.fail(.change, declaration.token, "insert, remove and update change relations declared with 'define'; '{s}' is {s}", .{ name, switch (signature.kind) {
                .relation => if (signature.choiceBits() != null) "a decision" else "an output",
                .variable => "a decision",
                .requirement => "a requirement",
                .minimize, .maximize => "an objective",
            } });
        if (declaration.kind == .update and signature.key.declaredKey() == null) {
            const failure = a.fail(.change, declaration.token, "'{s}' has no key; update replaces rows by key", .{name});
            if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = "Declare its key columns before `->` in a head, e.g. `define route(from: string, to: string) -> (cost: f64)`, or change rows with remove and insert.";
            return failure;
        }
        const width = a.inference.columns.items[target].len;
        const listed = a.inference.columns.items[declaration.relation].len;
        try a.checkArity(width, listed, declaration.token);
        a.inference.columns.items[declaration.relation] = a.inference.columns.items[target];
        const delta = findDelta(a, target) orelse created: {
            const base: RelationId = @intCast(a.builder.relations.items.len);
            try a.addRelation(a.inference.columns.items[target], .{ .name = try std.fmt.allocPrint(a.gpa, "{s}$base", .{name}), .columns = &.{} });
            try a.changes.deltas.append(a.scratch, .{ .target = target, .base = base, .token = declaration.token });
            break :created &a.changes.deltas.items[a.changes.deltas.items.len - 1];
        };
        const list = switch (declaration.kind) {
            .insert => &delta.inserts,
            .remove => &delta.removes,
            .update => &delta.updates,
        };
        if (std.mem.indexOfScalar(RelationId, list.items, declaration.relation) == null) try list.append(a.scratch, declaration.relation);
    }
}

/// Define each changed relation from its base and its changes:
/// `target(x) :- (base(x) and not remove(x) and not updated(key(x)))
/// or (update(x) and based(key(x))) or insert(x)`, where `updated(k)`
/// is a row of an update with key `k` and `based(k)` one of the base.
pub fn lowerDeltas(a: *Analyzer) Error!void {
    if (a.changes.deltas.items.len == 0) return;
    // All bases are complete. Only targets are appended below.
    const bases = try Air.DefinitionIndex.init(a.scratch, a.builder.relations.items.len, a.builder.definitions.items);
    for (a.changes.deltas.items) |delta| {
        const token = delta.token;
        a.beginDefinition(delta.target);
        const columns = a.inference.columns.items[delta.target];
        // Name columns as the base's first definition does.
        const indices = bases.get(delta.base);
        const names: []const Ref = if (indices.len == 0) &.{} else a.builder.definitions.items[indices[0]].parameters;
        const params = try a.gpa.alloc(Ref, columns.len);
        for (params, columns, 0..) |*param, column, i| {
            const name = if (names.len == columns.len) a.builder.instructions.items[names[i]].data.arg else try std.fmt.allocPrint(a.gpa, "k{d}", .{i});
            param.* = try a.emit(token, .{ .arg = name }, column);
        }
        var body = try a.deltaCall(delta.base, params, false, token);
        for (delta.removes.items) |remove| {
            const removed = try a.emit(token, .{ .logical_not = try a.deltaCall(remove, params, true, token) }, null);
            body = try a.emit(token, .{ .logical_and = .{ .lhs = body, .rhs = removed } }, null);
        }
        const keys = a.builder.relations.items[delta.target].key.declared();
        for (delta.updates.items) |update| {
            const replaced = try a.emit(token, .{ .logical_not = try a.keyCall(update, params, keys, true, token) }, null);
            body = try a.emit(token, .{ .logical_and = .{ .lhs = body, .rhs = replaced } }, null);
        }
        for (delta.updates.items) |update| {
            // Only rows the base has: an update never inserts.
            const based = try a.keyCall(delta.base, params, keys, false, token);
            const updated = try a.emit(token, .{ .logical_and = .{ .lhs = try a.deltaCall(update, params, false, token), .rhs = based } }, null);
            body = try a.emit(token, .{ .logical_or = .{ .lhs = body, .rhs = updated } }, null);
        }
        for (delta.inserts.items) |insert| body = try a.emit(token, .{ .logical_or = .{ .lhs = body, .rhs = try a.deltaCall(insert, params, false, token) } }, null);
        try a.finishDefinition(params, &.{}, body);
    }
}

/// A change must not read the relation it changes, even through other
/// relations: the changed relation is defined from it.
pub fn checkDeltas(a: *Analyzer) Error!void {
    if (a.changes.deltas.items.len == 0) return;
    const graph = try recursion.dependencies(a, false);
    var reached = try std.DynamicBitSetUnmanaged.initEmpty(a.scratch, a.builder.relations.items.len);
    var stack: std.ArrayList(RelationId) = .empty;
    for (a.changes.deltas.items) |delta| {
        reached.unsetAll();
        stack.clearRetainingCapacity();
        try stack.appendSlice(a.scratch, delta.inserts.items);
        try stack.appendSlice(a.scratch, delta.removes.items);
        while (stack.pop()) |id| {
            if (id == delta.target) {
                const failure = a.fail(.change, delta.token, "a change to '{s}' cannot read what is computed from '{s}'", .{ a.builder.relations.items[delta.target].name, a.builder.relations.items[delta.target].name });
                if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = "A change may read the relation it changes itself, which it sees unchanged.";
                return failure;
            }
            if (reached.isSet(id)) continue;
            reached.set(id);
            for (graph.get(id)) |next| if (!reached.isSet(next)) try stack.append(a.scratch, next);
        }
    }
}
