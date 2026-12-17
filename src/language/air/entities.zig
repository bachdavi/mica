//! Entity registration, physical key layouts, ranges and entity-valued expressions.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const profile = @import("../../diagnostics/profile.zig");
const Calls = @import("../Calls.zig");
const optimize = @import("../optimize.zig");
const Analyzer = @import("Analyzer.zig");
const Lowering = @import("Lowering.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const reducers = @import("aggregates.zig");
const cast_analysis = @import("casts.zig");
const change_analysis = @import("changes.zig");
const requirements = @import("checks.zig");
const choice_analysis = @import("choices.zig");
const lookups = @import("reads.zig");
const symbolic_analysis = @import("symbolic.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const TypeVar = Types.TypeVar;
const no_entity = Analyzer.no_entity;
const Composite = Lowering.Composite;
const Scope = Names.Scope;
const Declaration = Names.Declaration;
const solution_reserved = Names.solution_reserved;
const hasStandardSegment = Names.hasStandardSegment;
const hasSegment = Names.hasSegment;
const moduleOf = Names.moduleOf;
const fileParent = Names.fileParent;
const maskNameCapacity = Types.maskNameCapacity;
const maskName = Types.maskName;
const EntityLiteral = Air.EntityLiteral;
const KeyGroup = Air.KeyGroup;
const Ref = Air.Ref;
const RelationId = Air.RelationId;

pub const State = struct {
    declarations: std.ArrayList(Declaration) = .empty,
    types: std.ArrayList(Entity) = .empty,
    /// Unary key relation for each entity ranged over by a `forall`.
    keys: std.ArrayList(struct { entity: RelationId, relation: RelationId, token: Ast.TokenIndex }) = .empty,
    /// Only relations with composite parameters need a physical layout.
    layouts: std.AutoHashMapUnmanaged(RelationId, []const Param) = .empty,
    seen_literals: std.HashMapUnmanaged(EntityLiteral, void, LiteralContext, std.hash_map.default_max_load_percentage) = .empty,
};

/// An `entity` declaration: its relation, its key columns (`width` of
/// them from `key`, contiguous), and scope. With one key column, the
/// entity is that column's type; with several (a composite key), a key
/// is the tuple of their values, and a variable of the entity stands for
/// one variable per key column (`Binding.parts`).
pub const Entity = struct {
    name: []const u8,
    relation: RelationId,
    key: u32,
    width: u32 = 1,
    node: Ast.Node.Index,
    scope: *Scope,

    pub fn composite(e: Entity) bool {
        return e.width > 1;
    }
};

/// A head parameter: `width` columns from `column`; `entity` is the
/// entity with a composite key whose keys it holds, `no_entity` for a
/// parameter of one column.
pub const Param = struct { column: u32, width: u32 = 1, entity: u32 = no_entity };

pub fn recordEntities(a: *Analyzer) Error!void {
    {
        const block = profile.beginBlock("air.record_entity_columns");
        defer profile.endBlock(block);
        try recordEntityColumns(a);
    }
    {
        const block = profile.beginBlock("air.record_entity_literals");
        defer profile.endBlock(block);
        try recordEntityLiterals(a);
    }
}

/// Fills `entity_literals`: entity-typed constants in equalities and
/// call arguments (where a misspelled key matches nothing; `!=` and
/// orderings may compare with a sentinel on purpose), once per entity
/// and value.
fn recordEntityLiterals(a: *Analyzer) Error!void {
    if (a.entities.types.items.len == 0) return;
    // A `remove` names keys of the rows it removes, which the entity
    // then no longer has: its definitions' instructions are skipped.
    const in_remove = try a.scratch.alloc(bool, a.builder.instructions.items.len);
    @memset(in_remove, false);
    for (a.builder.definitions.items) |definition| {
        const removes = for (a.changes.deltas.items) |delta| {
            if (std.mem.indexOfScalar(RelationId, delta.removes.items, definition.relation) != null) break true;
        } else false;
        if (removes) @memset(in_remove[definition.start..definition.end], true);
    }
    for (a.builder.instructions.items, in_remove) |inst, skip| {
        if (skip) continue;
        var operands: [2]Ref = undefined;
        var count: usize = 0;
        var arguments: []const Ref = &.{};
        switch (inst.data) {
            .equal => |pair| {
                operands = .{ pair.lhs, pair.rhs };
                count = 2;
            },
            .call => |call| arguments = call.arguments,
            else => {},
        }
        for (operands[0..count]) |ref| try recordEntityLiteral(a, ref, null);
        for (arguments) |ref| try recordEntityLiteral(a, ref, null);
    }
}

/// `EntityLiteral`s by entity and value, the location ignored.
const LiteralContext = struct {
    pub fn hash(_: LiteralContext, literal: EntityLiteral) u64 {
        var hasher = std.hash.Wyhash.init(literal.entity);
        hasher.update(@tagName(literal.value));
        switch (literal.value) {
            .string => |text| hasher.update(text),
            inline else => |value| hasher.update(std.mem.asBytes(&value)),
        }
        return hasher.final();
    }
    pub fn eql(_: LiteralContext, x: EntityLiteral, y: EntityLiteral) bool {
        if (x.entity != y.entity or x.output != y.output or std.meta.activeTag(x.value) != std.meta.activeTag(y.value)) return false;
        return switch (x.value) {
            .string => |text| std.mem.eql(u8, text, y.value.string),
            else => std.meta.eql(x.value, y.value),
        };
    }
};

/// Explicit `let` annotations can supply keys even without a comparison
/// or call. Capture those before the constant's instructions are rewound.
pub fn recordEntityLiteral(a: *Analyzer, ref: Ref, output: ?RelationId) Error!void {
    const inst = a.builder.instructions.items[ref];
    if (inst.data != .constant) return;
    const ty = a.inference.inst_types.items[ref] orelse return;
    const tag = a.inference.info(ty).entity;
    if (tag == no_entity) return;
    const value = Types.coerceConstant(inst.data.constant, try Types.resolvedType(a, ty, inst.location));
    const literal: EntityLiteral = .{ .entity = a.entities.types.items[tag].relation, .value = value, .location = inst.location, .output = output };
    if ((try a.entities.seen_literals.getOrPut(a.scratch, literal)).found_existing) return;
    try a.builder.entity_literals.append(a.gpa, literal);
}

/// Fills `key_of` for the data relations with entity-typed columns,
/// entities included: an entity's field typed by another entity holds
/// keys of that one. Columns of an entity's own type (its key) are not
/// compared with itself.
fn recordEntityColumns(a: *Analyzer) Error!void {
    if (a.entities.types.items.len == 0) return;
    // Per relation, in one pass each: whether a definition of it is data
    // (rows or external), and the entity it holds itself (an entity, or
    // the base of a changed one), whose keys its rows define rather
    // than reference.
    const data = try a.scratch.alloc(bool, a.builder.relations.items.len);
    @memset(data, false);
    for (a.builder.definitions.items) |definition| if (!data[definition.relation]) {
        for (a.builder.instructions.items[definition.start..definition.end]) |inst| {
            if (inst.data == .facts or inst.data == .external) data[definition.relation] = true;
        }
    };
    const owns = try a.scratch.alloc(?RelationId, a.builder.relations.items.len);
    @memset(owns, null);
    for (a.entities.types.items) |entity| owns[entity.relation] = entity.relation;
    for (a.changes.deltas.items) |delta| if (owns[delta.target] == delta.target and owns[delta.base] == null) {
        owns[delta.base] = delta.target;
    };
    for (a.builder.relations.items, a.inference.columns.items, data, owns, 0..) |*signature, columns, is_data, own, id| {
        if (signature.kind != .relation) continue;
        if (!is_data) continue;
        var any = false;
        const key_of = try a.gpa.alloc(?RelationId, columns.len);
        for (key_of, columns) |*entity, ty| {
            const tag = a.inference.info(ty).entity;
            entity.* = if (tag == no_entity) null else a.entities.types.items[tag].relation;
            if (own != null and entity.* == own) entity.* = null;
            any = any or entity.* != null;
        }
        if (any) signature.metadata.entities.key_of = key_of;
        if (own == null) {
            var groups: std.ArrayList(KeyGroup) = .empty;
            for (groupsOf(a, @intCast(id))) |group| try groups.append(a.gpa, .{ .column = group.column, .entity = a.entities.types.items[group.entity].relation });
            signature.metadata.entities.key_groups = groups.items;
        }
    }
}

/// The entity named `text` from the current scope: declared in its
/// module or brought in by a `use` of its file. A path (`data::Customer`)
/// resolves as a relation's does (`resolveText`): from `super::`, the
/// current module, a `use` of its first segment, or the root.
pub fn findEntity(a: *const Analyzer, text: []const u8) ?u32 {
    const module = moduleOf(a.names.scope);
    const first = text[0 .. std.mem.indexOf(u8, text, "::") orelse text.len];
    if (first.len != text.len and std.mem.eql(u8, first, "super")) {
        var base = module.path;
        var rest = text;
        while (std.mem.startsWith(u8, rest, "super::")) : (rest = rest["super::".len..]) {
            if (base.len == module.root.len) return null;
            base = base[0 .. std.mem.lastIndexOf(u8, base, "::") orelse 0];
        }
        return entityNamed(a, base, rest);
    }
    var current: ?*Scope = a.names.scope;
    while (current) |scope| : (current = fileParent(module, scope)) {
        if (scope == a.names.scope or scope == module) if (entityNamed(a, scope.path, text)) |entity| return entity;
        if (scope.aliases.get(text)) |target| if (entityNamed(a, "", target)) |entity| return entity;
        if (first.len != text.len) if (scope.aliases.get(first)) |target| if (entityNamed(a, target, text[first.len + 2 ..])) |entity| return entity;
    }
    if (first.len != text.len) return entityNamed(a, module.root, text);
    return null;
}

/// The text of a type name: `T`, or a path `a::b::T` (`Parse.expectTypeName`).
pub fn typeText(a: *const Analyzer, type_node: Ast.Node.Index) []const u8 {
    return a.tree.getNodeSource(type_node);
}

/// The entity whose qualified name is `prefix::text` (`text` without a
/// prefix).
fn entityNamed(a: *const Analyzer, prefix: []const u8, text: []const u8) ?u32 {
    for (a.entities.types.items, 0..) |entity, i| {
        const name = entity.name;
        if (prefix.len == 0) {
            if (std.mem.eql(u8, name, text)) return @intCast(i);
            continue;
        }
        if (name.len == prefix.len + 2 + text.len and std.mem.startsWith(u8, name, prefix) and
            std.mem.startsWith(u8, name[prefix.len..], "::") and std.mem.endsWith(u8, name, text)) return @intCast(i);
    }
    return null;
}

/// The entity with a composite key that `type_node` names, if any.
pub fn compositeType(a: *const Analyzer, type_node: Ast.Node.Index) ?u32 {
    const entity = findEntity(a, typeText(a, type_node)) orelse return null;
    return if (a.entities.types.items[entity].composite()) entity else null;
}

pub fn entityOf(a: *const Analyzer, id: RelationId) ?u32 {
    for (a.entities.types.items, 0..) |entity, i| if (entity.relation == id) return @intCast(i);
    return null;
}

pub fn isEntity(a: *const Analyzer, id: RelationId) bool {
    for (a.entities.types.items) |entity| if (entity.relation == id) return true;
    return false;
}

/// The entity whose key column is column `column` of `id`, if any.
pub fn entityKey(a: *const Analyzer, id: RelationId, column: usize) ?u32 {
    for (a.entities.types.items, 0..) |entity, i| if (entity.relation == id and entity.key == column and !entity.composite()) return @intCast(i);
    return null;
}

/// Gives each parameter of an entity with a composite key its key's
/// columns: `define next(j: Op) -> (n: Op)` has the columns of `j`, then
/// those of `n` (`layouts`). Heads are sized by their parameters while
/// declared; this runs once `use` declarations name the entities. A requirement or
/// check gets a variable of its `forall` chain the same way, from the
/// relation it ranges over (`binderParams`).
pub fn expandComposites(a: *Analyzer) Error!void {
    const any = for (a.entities.types.items) |entity| {
        if (entity.composite()) break true;
    } else false;
    if (!any) return;
    // A domain can itself be a keyed definition declared later. Expand
    // its layout before copying the widths of its keys into the head.
    var heads: std.ArrayList(Declaration) = .empty;
    const ordinary = a.decls.entries.items;
    for (ordinary) |entry| {
        if (a.tree.fullDefinition(entry.node).?.domain_checks[0] != 0)
            try heads.append(a.scratch, entry)
        else if (a.tree.nodeTag(entry.node) != .output_decl)
            try expandDeclaration(a, entry, false, false);
    }
    const saved_start = heads.items.len;
    for (a.mode.skippedDecisions()) |entry| {
        if (a.tree.fullDefinition(entry.node).?.domain_checks[0] != 0)
            try heads.append(a.scratch, entry)
        else
            try expandDeclaration(a, entry, false, true);
    }
    if (heads.items.len != 0) {
        var by_name: std.StringHashMapUnmanaged(u32) = .empty;
        for (heads.items, 0..) |entry, i| {
            a.names.scope = entry.scope;
            try by_name.put(a.scratch, try Names.headName(a, a.tree.fullDefinition(entry.node).?.name), @intCast(i));
        }
        var edges: std.ArrayList(Calls.Edge) = .empty;
        for (heads.items, 0..) |entry, i| {
            a.names.scope = entry.scope;
            const chain = a.tree.fullDefinition(entry.node).?.domain_checks[0];
            for (a.tree.fullQuantifier(chain).?.variables) |v| {
                const group = a.tree.nodeData(v).binding;
                if (a.tree.listItems(group.name).?[0] != v or a.tree.nodeTag(group.value) != .relation_name) continue;
                if (by_name.get(try Names.resolveName(a, group.value))) |to|
                    try edges.append(a.scratch, .{ .from = @intCast(i), .to = to });
            }
        }
        const graph = try Calls.Graph.init(a.scratch, heads.items.len, edges.items, false);
        for ((try Calls.components(a.scratch, graph)).members) |component| {
            for (component) |i| try expandDeclaration(a, heads.items[i], false, i >= saved_start);
        }
    }
    for (ordinary) |entry| try expandDeclaration(a, entry, a.tree.nodeTag(entry.node) != .output_decl, false);
}

fn expandDeclaration(a: *Analyzer, entry: Declaration, chains: bool, saved: bool) Error!void {
    a.names.scope = entry.scope;
    const def = a.tree.fullDefinition(entry.node).?;
    switch (def.kind) {
        .definition, .choose_decl, .output_decl => {
            if (chains or def.headless) return;
            const id = a.names.relations.get(try Names.headName(a, def.name)) orelse return;
            if (a.entities.layouts.contains(id)) return;
            var params: std.ArrayList(Param) = .empty;
            var composite = false;
            var width: u32 = 0;
            const parameters = if (entry.choice != null or (saved and choice_analysis.entityChoice(a, def))) a.decls.heads.items[id].parameters else def.parameters;
            for (parameters) |marked| {
                const param = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
                const entity: u32 = if (a.tree.nodeTag(param) == .typed_binding)
                    compositeType(a, a.tree.nodeData(param).binding.value) orelse no_entity
                else if (def.kind == .output_decl)
                    try projectedEntity(a, def, param)
                else
                    (try multipleDomainParam(a, param)).entity;
                const w: u32 = if (entity == no_entity) 1 else a.entities.types.items[entity].width;
                composite = composite or entity != no_entity;
                try params.append(a.scratch, .{ .column = width, .width = w, .entity = entity });
                width += w;
            }
            if (!composite) return;
            const old = a.inference.columns.items[id];
            // The saved values of a decision (query mode) have its
            // columns already.
            if (old.len != (if (saved) width else def.parameters.len)) return;
            const cols = try a.scratch.alloc(TypeVar, width);
            for (params.items, 0..) |param, i| {
                if (param.entity == no_entity) {
                    cols[param.column] = if (saved) old[param.column] else old[i];
                    continue;
                }
                const e = a.entities.types.items[param.entity];
                for (cols[param.column..][0..param.width], 0..) |*col, part| {
                    col.* = if (saved) old[param.column + part] else try Types.newType(a);
                    try Types.unify(a, col.*, a.inference.columns.items[e.relation][e.key + part], a.tree.nodeMainToken(def.name));
                }
            }
            a.inference.columns.items[id] = cols;
            const signature = &a.builder.relations.items[id];
            if (signature.key == .columns and !saved) {
                var keys: std.ArrayList(u32) = .empty;
                for (signature.key.columns) |key| for (0..params.items[key].width) |part| try keys.append(a.gpa, params.items[key].column + @as(u32, @intCast(part)));
                signature.key = .{ .columns = keys.items };
            }
            if (signature.kind == .variable and !saved) {
                const logical = def.parameters.len - def.decisions.len;
                signature.kind.variable.key_count = if (logical == 0) 0 else params.items[logical - 1].column + params.items[logical - 1].width;
            }
            try a.entities.layouts.put(a.scratch, id, params.items);
        },
        .require_decl, .expect_decl => {
            if (!chains) return;
            const body = def.body orelse return;
            const named = a.names.relations.get(try Names.headName(a, def.name)) orelse return;
            const name = a.builder.relations.items[named].name;
            if (try requirements.checkParts(a, def)) |parts| {
                for (parts, 1..) |part, number| {
                    const id = if (number == 1) named else a.names.relations.get(try std.fmt.allocPrint(a.scratch, "{s}${d}", .{ name, number })) orelse continue;
                    try expandChain(a, id, part.chain, false);
                }
                return;
            }
            if (requirements.chained(a, body, def.kind == .require_decl)) try expandChain(a, named, body, def.kind == .require_decl);
        },
        else => {},
    }
}

/// The columns of requirement or expectation `id` for the variables of the
/// `forall` chain `body`, with those of its instances (`$domain`).
pub fn expandChain(a: *Analyzer, id: RelationId, body: Ast.Node.Index, requirement: bool) Error!void {
    var params: std.ArrayList(Param) = .empty;
    var composite = false;
    var width: u32 = 0;
    var current = body;
    while (true) {
        current = a.ungrouped(current);
        switch (a.tree.nodeTag(current)) {
            .forall => {
                const q = a.tree.fullQuantifier(current).?;
                const binders = if (q.relation) |relation_node| try binderParams(a, relation_node, q.variables.len) else null;
                for (q.variables, 0..) |v, i| {
                    const param: Param = if (binders) |list| list[i] else try multipleDomainParam(a, v);
                    composite = composite or param.entity != no_entity;
                    try params.append(a.scratch, .{ .column = width, .width = param.width, .entity = param.entity });
                    width += param.width;
                }
                current = q.body;
            },
            .implies => {
                if (!requirements.selects(a, current)) break;
                current = a.tree.nodeData(current).node_and_node[1];
            },
            else => {
                if (requirement) if (requirements.epigraph(a, current)) |bound| {
                    for (a.tree.listItems(a.tree.nodeData(bound.reducer).reducer.variables).?) |_| {
                        try params.append(a.scratch, .{ .column = width });
                        width += 1;
                    }
                };
                break;
            },
        }
    }
    if (!composite) return;
    const old = a.inference.columns.items[id];
    assert(old.len == params.items.len);
    const cols = try a.scratch.alloc(TypeVar, width);
    for (params.items, old) |param, ty| {
        if (param.entity == no_entity) {
            cols[param.column] = ty;
            continue;
        }
        const e = a.entities.types.items[param.entity];
        for (cols[param.column..][0..param.width], 0..) |*col, part| {
            col.* = try Types.newType(a);
            try Types.unify(a, col.*, a.inference.columns.items[e.relation][e.key + part], a.tree.nodeMainToken(body));
        }
    }
    a.inference.columns.items[id] = cols;
    try a.entities.layouts.put(a.scratch, id, params.items);
    const domain = a.names.relations.get(try std.fmt.allocPrint(a.scratch, "{s}$domain", .{a.builder.relations.items[id].name})) orelse return;
    a.inference.columns.items[domain] = cols;
    try a.entities.layouts.put(a.scratch, domain, params.items);
}

/// The parameters of `relation` as `count` variables bound with `in`
/// see them (`membership`): an entity's key (one variable for the
/// whole key), every parameter, or the key parameters. Null when they
/// are one column each.
pub fn binderParams(a: *Analyzer, domain: Ast.Node.Index, count: usize) Error!?[]const Param {
    return matchParams(a, domain, count, false);
}

pub fn matchParams(a: *Analyzer, domain: Ast.Node.Index, count: usize, whole: bool) Error!?[]const Param {
    const relation_node = Lowering.domainSource(a, domain);
    if (a.tree.nodeTag(relation_node) == .comprehension) {
        // Before lowering the body (also when sizing `forall` instances)
        // only the composite widths of the projected columns matter.
        const r = a.tree.nodeData(relation_node).reducer;
        const terms = reducers.projectionTerms(a, r);
        try a.checkArity(terms.len, count, a.tree.nodeMainToken(relation_node));
        const names = a.tree.listItems(r.variables).?;
        const source = reducers.projectionDomain(a, r);
        const layout = try a.scratch.alloc(Param, terms.len);
        var column: u32 = 0;
        for (terms, layout) |term, *param| {
            const value = reducers.projectionSource(a, r, term);
            var entity = compositeOf(a, value) orelse no_entity;
            if (a.tree.nodeTag(value) == .identifier) {
                const name = a.tree.tokenSlice(a.tree.nodeMainToken(value));
                for (names, 0..) |v, i| {
                    if (!std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(v)), name)) continue;
                    entity = (try multipleDomainParam(a, v)).entity;
                    if (source) |s| if (try binderParams(a, s, names.len)) |params| {
                        entity = params[i].entity;
                    };
                    break;
                }
            }
            param.* = .{ .column = column, .entity = entity, .width = if (entity == no_entity) 1 else a.entities.types.items[entity].width };
            column += param.width;
        }
        return layout;
    }
    // A range (`1..4`) is one column; `expandComposites` runs before
    // `lowerRangeDomains` names it.
    if (a.tree.nodeTag(relation_node) == .range_domain) return null;
    if (Lowering.localDomain(a, relation_node)) |binding| {
        const layout = binding.domain.?.layout;
        try a.checkArity(layout.len, count, a.tree.nodeMainToken(relation_node));
        return layout;
    }
    const named = a.names.relations.get(try Names.resolveName(a, relation_node)) orelse return null;
    const id = lookups.describedBy(a, named);
    if (entityOf(a, id)) |entity| {
        const e = a.entities.types.items[entity];
        if (!e.composite() or count != 1) return null;
        return try a.scratch.dupe(Param, &.{.{ .column = e.key, .width = e.width, .entity = entity }});
    }
    const layout = a.entities.layouts.get(id) orelse return null;
    const declared = try lookups.readKeys(a, id);
    // A flattened key can have the same arity as a logical full row.
    // Only an explicit composite operand selects the full row in that case.
    if (count == layout.len) {
        if (!whole and declared != null and declared.?.len == count) return null;
        return layout;
    }
    const keys = declared orelse return null;
    var params: std.ArrayList(Param) = .empty;
    for (layout) |param| if (std.mem.indexOfScalar(u32, keys, param.column) != null) try params.append(a.scratch, param);
    return if (params.items.len == count) params.items else null;
}

/// Declares each entity's relation, with its key column typed by the
/// entity. Field types are applied by `lowerEntities`, after `use` declarations.
pub fn registerEntities(a: *Analyzer) Error!void {
    for (a.entities.declarations.items) |entry| {
        const data = a.tree.nodeData(entry.node).definition;
        const token = a.tree.nodeMainToken(entry.node);
        a.names.scope = entry.scope;
        const name = try Names.qualify(a, entry.scope.path, try Names.qualifiedName(a, data.name));
        if (hasStandardSegment(name)) return a.fail(.name, token, "'std' is reserved for the standard library; rename '{s}'", .{name});
        if (Names.declaresResults(a, name, token)) return a.fail(.name, token, solution_reserved, .{name});
        if (hasSegment(name, "super")) return a.fail(.name, token, "'super' names the module around this one; rename '{s}'", .{name});
        try Names.claimDeclaration(a, name, token);
        try Names.registerModulePrefixes(a, name, token);
        try a.names.families.put(a.scratch, name, {});
        if (a.names.relations.contains(name)) return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
        const fields = a.tree.listItems(data.variables).?;
        var key: ?u32 = null;
        var width: u32 = 0;
        for (fields, 0..) |field, column| {
            const field_token = a.tree.nodeMainToken(field);
            const field_name = a.tree.tokenSlice(field_token);
            for (fields[0..column]) |prior| {
                if (std.mem.eql(u8, field_name, a.tree.tokenSlice(a.tree.nodeMainToken(prior))))
                    return a.fail(.entity, field_token, "duplicate field '{s}' in entity '{s}'", .{ field_name, name });
            }
            const inner = if (a.tree.nodeTag(field) == .key_binding) a.tree.nodeData(field).node else field;
            if (a.tree.nodeTag(inner) != .typed_binding)
                return a.fail(.entity, a.tree.nodeMainToken(field), "entity fields state their type, e.g. `capacity: f64`", .{});
            if (a.tree.nodeTag(field) != .key_binding) continue;
            if (key) |first| if (first + width != column)
                return a.fail(.entity, a.tree.nodeMainToken(field), "the key fields of entity '{s}' are not adjacent; list them one after another", .{name});
            if (key == null) key = @intCast(column);
            width += 1;
        }
        const key_column = key orelse return a.fail(.entity, token, "entity '{s}' marks no key field, e.g. `key id: string`", .{name});
        const id: RelationId = @intCast(a.builder.relations.items.len);
        const cols = try a.scratch.alloc(TypeVar, fields.len);
        for (cols) |*col| col.* = try Types.newType(a);
        try a.names.relations.put(a.scratch, name, id);
        const key_columns = try a.gpa.alloc(u32, width);
        for (key_columns, key_column..) |*column, c| column.* = @intCast(c);
        try a.addRelation(cols, .{ .name = name, .columns = &.{}, .kind = .relation, .key = .{ .columns = key_columns } });
        const entity: u32 = @intCast(a.entities.types.items.len);
        try a.entities.types.append(a.scratch, .{ .name = name, .relation = id, .key = key_column, .width = width, .node = entry.node, .scope = entry.scope });
        // A composite key's columns take their fields' types
        // (`lowerEntities`), which may be entities.
        if (width > 1) continue;
        // The key's type is the entity's: a scalar type, never another entity.
        const binding = a.tree.nodeData(a.tree.nodeData(fields[key_column]).node).binding;
        try Types.constrain(a, cols[key_column], try Types.annotationMask(a, binding.value), a.tree.nodeMainToken(binding.value));
        a.inference.info(cols[key_column]).entity = entity;
    }
}

/// An entity is defined empty, with its fields as columns; `define`s of the
/// entity add its rows.
pub fn lowerEntities(a: *Analyzer) Error!void {
    for (a.entities.types.items) |entity| {
        const data = a.tree.nodeData(entity.node).definition;
        const token = a.tree.nodeMainToken(entity.node);
        a.names.scope = entity.scope;
        a.beginDefinition(entity.relation);
        const fields = a.tree.listItems(data.variables).?;
        const params = try a.gpa.alloc(Ref, fields.len);
        for (fields, params, a.inference.columns.items[entity.relation], 0..) |field, *param, ty, column| {
            const inner = if (a.tree.nodeTag(field) == .key_binding) a.tree.nodeData(field).node else field;
            const binding = a.tree.nodeData(inner).binding;
            if (compositeType(a, binding.value)) |other| return a.fail(.entity, a.tree.nodeMainToken(binding.value), "field '{s}' would hold a key of '{s}', which has {d} key columns; an entity's field holds a key of an entity with one", .{ a.tree.tokenSlice(a.tree.nodeMainToken(binding.name)), a.entities.types.items[other].name, a.entities.types.items[other].width });
            if (column != entity.key or entity.composite()) try Types.annotate(a, ty, binding.value, null);
            param.* = try a.emit(a.tree.nodeMainToken(binding.name), .{ .arg = a.tree.tokenSlice(a.tree.nodeMainToken(binding.name)) }, ty);
        }
        const body = try a.emit(token, .empty, null);
        try a.finishDefinition(params, &.{}, body);
    }
}

pub fn multipleDomainParam(a: *Analyzer, node: Ast.Node.Index) Error!Param {
    const data = a.tree.nodeData(node);
    if (data == .binding) {
        const variables = a.tree.listItems(data.binding.name).?;
        if (try binderParams(a, data.binding.value, variables.len)) |params|
            return params[std.mem.indexOfScalar(Ast.Node.Index, variables, node).?];
    }
    return .{ .column = 0 };
}

fn projectedEntity(a: *Analyzer, def: Ast.full.Definition, slot: Ast.Node.Index) Error!u32 {
    const data = a.tree.nodeData(slot);
    if (data != .node or data.node == 0) return no_entity;
    const value = a.ungrouped(data.node);
    if (a.tree.nodeTag(value) == .cast) return compositeType(a, a.tree.nodeData(value).node_and_node[1]) orelse no_entity;
    if (a.tree.nodeTag(value) != .identifier) return no_entity;
    const q = a.tree.fullQuantifier(def.body orelse return no_entity) orelse return no_entity;
    const name = a.tree.tokenSlice(a.tree.nodeMainToken(value));
    for (q.variables, 0..) |v, i| {
        if (!std.mem.eql(u8, name, a.tree.tokenSlice(a.tree.nodeMainToken(v)))) continue;
        if (q.relation) |r| if (try binderParams(a, r, q.variables.len)) |params| return params[i].entity;
        return (try multipleDomainParam(a, v)).entity;
    }
    return no_entity;
}

pub fn keysOf(a: *const Analyzer, entity: RelationId) ?RelationId {
    for (a.entities.keys.items) |keys| if (keys.entity == entity) return keys.relation;
    return null;
}

/// Declares `{entity}$keys` for each entity an `in` ranges over (of a
/// `forall`, an `exists` or a membership), ahead of the passes that size
/// their state by the relations.
pub fn declareEntityKeys(a: *Analyzer) Error!void {
    if (a.decls.entries.items.len > 1) for (a.decls.entries.items[1..], a.decls.entries.items[0 .. a.decls.entries.items.len - 1]) |entry, before| assert(before.node < entry.node);
    for (a.tree.nodes.items(.tag), 0..) |tag, index| {
        const node = switch (tag) {
            .local_binding => blk: {
                const rhs = a.ungrouped(a.tree.nodeData(@intCast(index)).binding.value);
                const read = Names.readOf(a, rhs) orelse continue;
                if (read.arguments.len != 0) continue;
                break :blk read.name;
            },
            .forall, .exists => a.tree.nodeData(@intCast(index)).forall.relation,
            .range_binding, .cast => a.tree.nodeData(@intCast(index)).node_and_node[1],
            else => continue,
        };
        if (node == 0 or a.decls.range_domains.contains(node) or a.tree.nodeTag(node) == .comprehension) continue;
        // A node belongs to the first declaration after it: a parent
        // follows its children, and declarations are in node order.
        const holder: ?Declaration = symbolic_analysis.declarationOf(a, @intCast(index));
        a.names.scope = (holder orelse continue).scope;
        if (tag == .cast) {
            try cast_analysis.declareCastSite(a, @intCast(index), node, holder.?);
            continue;
        }
        const entity = a.names.relations.get(try Names.resolveName(a, node)) orelse continue;
        if (!isEntity(a, entity) or keysOf(a, entity) != null) continue;
        // `in` over a composite key calls the entity itself (`membership`).
        if (a.entities.types.items[entityOf(a, entity).?].composite()) continue;
        const key = for (a.entities.types.items) |candidate| {
            if (candidate.relation == entity) break candidate.key;
        } else unreachable;
        const id: RelationId = @intCast(a.builder.relations.items.len);
        try a.addRelation(try a.scratch.dupe(TypeVar, &.{a.inference.columns.items[entity][key]}), .{ .name = try std.fmt.allocPrint(a.gpa, "{s}$keys", .{a.builder.relations.items[entity].name}), .columns = &.{} });
        try a.entities.keys.append(a.scratch, .{ .entity = entity, .relation = id, .token = a.tree.nodeMainToken(node) });
    }
}

/// `{entity}$keys(k) { exists fields { entity(k, fields) } }`, the
/// same for the key relation of each cast to an entity.
pub fn lowerEntityKeys(a: *Analyzer) Error!void {
    for (a.casts.sites.items) |site| {
        const e = a.entities.types.items[site.entity];
        a.beginDefinition(site.check);
        const params = try a.gpa.alloc(Ref, e.width);
        for (params, a.inference.columns.items[site.check]) |*param, ty| param.* = try a.emit(site.token, .{ .arg = "$key" }, ty);
        const row = try a.scratch.alloc(Ref, a.inference.columns.items[e.relation].len);
        @memset(row, params[0]);
        @memcpy(row[e.key..][0..e.width], params);
        const body = try a.keyCall(e.relation, row, a.builder.relations.items[e.relation].key.declared(), false, site.token);
        try a.finishDefinition(params, &.{}, body);
    }
    for (a.entities.keys.items) |keys| {
        const key = for (a.entities.types.items) |candidate| {
            if (candidate.relation == keys.entity) break candidate.key;
        } else unreachable;
        a.beginDefinition(keys.relation);
        const param = try a.emit(keys.token, .{ .arg = "$key" }, a.inference.columns.items[keys.relation][0]);
        const row = try a.scratch.alloc(Ref, a.inference.columns.items[keys.entity].len);
        @memset(row, param);
        const body = try a.keyCall(keys.entity, row, &.{key}, false, keys.token);
        try a.finishDefinition(try a.gpa.dupe(Ref, &.{param}), &.{}, body);
    }
}

/// Types the head columns stated as entities (`j: Job`) before any body
/// is lowered, so a field read on a value bound by a call (`j.cpu` with
/// `assign(j, m, x)`) finds its entity whatever the declaration order.
/// Scalar annotations still apply when their definition is lowered.
pub fn annotateEntityHeads(a: *Analyzer) Error!void {
    if (a.entities.types.items.len == 0) return;
    for (a.decls.entries.items) |entry| {
        a.names.scope = entry.scope;
        const def = a.tree.fullDefinition(entry.node).?;
        if (def.headless) continue;
        const named = try Names.relation(a, def.name);
        const id = if (change_analysis.findDelta(a, named)) |delta| delta.base else named;
        try annotateEntityParameters(a, if (entry.choice != null) a.decls.heads.items[id].parameters else def.parameters, id);
    }
    // Query mode: the prelude defines a decision's saved values under its
    // name, keys first, with scalar key columns.
    for (a.mode.skippedDecisions()) |entry| {
        a.names.scope = entry.scope;
        const def = a.tree.fullDefinition(entry.node).?;
        const id = a.names.relations.get(try Names.headName(a, def.name)) orelse continue;
        try annotateEntityParameters(a, if (choice_analysis.entityChoice(a, def)) a.decls.heads.items[id].parameters else def.parameters, id);
    }
}

/// The first column of each of `count` head parameters of `id` (by
/// its `layouts`), or null when the head does not fit its columns.
pub fn paramColumns(a: *Analyzer, id: RelationId, count: usize) Allocator.Error!?[]const Param {
    if (a.entities.layouts.get(id)) |layout| return if (layout.len == count) layout else null;
    if (a.inference.columns.items[id].len != count) return null;
    const params = try a.scratch.alloc(Param, count);
    for (params, 0..) |*param, i| param.* = .{ .column = @intCast(i) };
    return params;
}

fn annotateEntityParameters(a: *Analyzer, parameters: []const Ast.Node.Index, id: RelationId) Error!void {
    const params = (try paramColumns(a, id, parameters.len)) orelse return;
    for (parameters, params) |marked, column| {
        const param = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
        if (a.tree.nodeTag(param) != .typed_binding or column.entity != no_entity) continue;
        const type_node = a.tree.nodeData(param).binding.value;
        const token = a.tree.nodeMainToken(type_node);
        const entity = findEntity(a, typeText(a, type_node)) orelse continue;
        const key = a.entities.types.items[entity];
        try Types.unify(a, a.inference.columns.items[id][column.column], a.inference.columns.items[key.relation][key.key], token);
    }
}

/// Where relation `id` holds keys of entities with composite keys: its
/// parameters of them, and an entity's own key.
pub fn groupsOf(a: *Analyzer, id: RelationId) []const Param {
    const target = lookups.describedBy(a, id);
    if (entityOf(a, target)) |entity| {
        if (!a.entities.types.items[entity].composite()) return &.{};
        const e = a.entities.types.items[entity];
        const groups = a.scratch.alloc(Param, 1) catch return &.{};
        groups[0] = .{ .column = e.key, .width = e.width, .entity = entity };
        return groups;
    }
    const layout = a.entities.layouts.get(target) orelse return &.{};
    var groups: std.ArrayList(Param) = .empty;
    for (layout) |param| if (param.entity != no_entity) groups.append(a.scratch, param) catch return &.{};
    return groups.items;
}

/// Unifies column `column` of `id` with the type `argument` of the term
/// at `token` that fills it. Where the column is one of several that a
/// key of an entity fills (a parameter `f: E`, or the entity's own
/// key), a scalar argument stands for one key column, and a mismatch
/// names that column and lists the key's columns.
pub fn unifyColumn(a: *Analyzer, id: RelationId, column: usize, argument: TypeVar, token: Ast.TokenIndex) Error!void {
    const column_mask = a.inference.info(a.inference.columns.items[id][column]).mask;
    const argument_mask = a.inference.info(argument).mask;
    Types.unify(a, a.inference.columns.items[id][column], argument, token) catch |err| {
        if (err != error.AnalysisFailed) return err;
        const diagnostic = &a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1];
        if (diagnostic.tag != .type_mismatch or diagnostic.help != null) return err;
        const group = for (groupsOf(a, id)) |g| {
            if (column >= g.column and column < g.column + g.width) break g;
        } else return err;
        const name = a.builder.relations.items[id].name;
        const column_name = lookups.columnName(a, id, column) orelse "?";
        const entity_name = a.entities.types.items[group.entity].name;
        if (column_mask & argument_mask == 0) {
            var column_type: [maskNameCapacity]u8 = undefined;
            var argument_type: [maskNameCapacity]u8 = undefined;
            diagnostic.message = try std.fmt.allocPrint(a.gpa, "column {d} of '{s}' is {s}, a {s} key column of {s}, and this is a {s}", .{ column + 1, name, column_name, maskName(&column_type, column_mask), entity_name, maskName(&argument_type, argument_mask) });
        } else {
            diagnostic.message = try std.fmt.allocPrint(a.gpa, "column {d} of '{s}' is {s}, a key column of {s}: {s}", .{ column + 1, name, column_name, entity_name, diagnostic.message });
        }
        diagnostic.help = try compositeHelp(a, id, group);
        return err;
    };
}

/// Help for a term that fills the key columns `group` of `id` one by
/// one: those columns, in order, and how to pass a key whole.
pub fn compositeHelp(a: *Analyzer, id: RelationId, group: Param) Error![]const u8 {
    const e = a.entities.types.items[group.entity];
    const fields = entityFields(a, entityOf(a, e.relation).?)[e.key..][0..e.width];
    var columns: std.Io.Writer.Allocating = .init(a.scratch);
    for (fields, 0..) |field, i| {
        var type_name: [maskNameCapacity]u8 = undefined;
        const mask = a.inference.info(a.inference.columns.items[e.relation][e.key + i]).mask;
        columns.writer.print("{s}{s}: {s}", .{ if (i == 0) "" else ", ", field, maskName(&type_name, mask) }) catch return error.OutOfMemory;
    }
    if (entityOf(a, lookups.describedBy(a, id)) != null)
        return std.fmt.allocPrint(a.gpa, "The key of {s} fills {d} columns, in this order: {s}.", .{ e.name, e.width, columns.written() });
    const parameter = lookups.columnName(a, id, group.column) orelse "?";
    const end = std.mem.indexOfScalar(u8, parameter, '.') orelse parameter.len;
    return std.fmt.allocPrint(a.gpa, "'{s}' is a key of {s}, and fills {d} columns, in this order: {s}. Pass one key of {s} (a variable ranged with `x in {s}`, or a parameter `x: {s}`), or give each key column.", .{ parameter[0..end], e.name, e.width, columns.written(), e.name, e.name, e.name });
}

/// Reports a dot at `token` on `operand`, whose entity is not known
/// there. Names the variable, an entity that declares `field`, and a
/// read of the body that passes the variable (`x[n, s]`): a read gives
/// its value and binds nothing, a call (`x(n, s, _)`) binds and types it.
pub fn unknownEntity(a: *Analyzer, token: Ast.TokenIndex, operand: Ast.Node.Index, field: []const u8) Error {
    const variable = symbolic_analysis.variableName(a, operand) orelse
        return a.fail(.entity, token, "a dot reads a field of an entity's key, and this value is not known to be one here; state its entity, e.g. `d: Depot` in its head or `d in Depot` before the dot", .{});
    const entity = for (a.entities.types.items, 0..) |e, i| {
        if (fieldIndex(a, @intCast(i), field) != null) break e.name;
    } else "Depot";
    const tags = a.tree.nodes.items(.tag);
    const read: ?Ast.Node.Index = search: for (symbolic_analysis.nodesBetween(a, a.lowering.body_tokens[0], a.lowering.body_tokens[1])) |index| {
        if (tags[index] != .read) continue;
        for (a.tree.fullRead(index).?.arguments) |argument| {
            if (std.mem.eql(u8, symbolic_analysis.variableName(a, argument) orelse continue, variable)) break :search index;
        }
    } else null;
    const node = read orelse return a.fail(.entity, token, "'{s}' is not known to be a key of an entity at this dot; state its entity, e.g. `{s}: {s}` in its head or `{s} in {s}` before the dot", .{ variable, variable, entity, variable, entity });
    const call = try callForm(a, node);
    return a.fail(.entity, token, "'{s}' is not known to be a key of an entity at this dot: the read `{s}` gives a value and binds none of its keys; bind '{s}' before the dot, e.g. with `{s} in {s}`{s}{s}{s}", .{
        variable,
        a.tree.getNodeSource(node),
        variable,
        variable,
        entity,
        if (call.len == 0) "" else " or `",
        call,
        if (call.len == 0) "" else "`",
    });
}

/// The call that binds the keys and values of read `index`, `x(n, s, _)`
/// for `x[n, s]`, when its keys lead the relation's columns; else empty.
/// Scratch-owned.
fn callForm(a: *Analyzer, index: Ast.Node.Index) Error![]const u8 {
    const read = a.tree.fullRead(index).?;
    const id = a.names.relations.get(try Names.resolveName(a, read.name)) orelse return "";
    for (read.arguments) |argument| if (compositeOf(a, argument) != null) return "";
    const keys = (try lookups.readColumns(a, id, read.arguments.len)) orelse return "";
    for (keys, 0..) |key, i| if (key != i) return "";
    var text: std.Io.Writer.Allocating = .init(a.scratch);
    const w = &text.writer;
    w.writeAll("(") catch return error.OutOfMemory;
    for (read.arguments, 0..) |argument, i| w.print("{s}{s}", .{ if (i == 0) "" else ", ", a.tree.getNodeSource(argument) }) catch return error.OutOfMemory;
    for (keys.len..a.inference.columns.items[id].len) |_| w.writeAll(", _") catch return error.OutOfMemory;
    w.print(") in {s}", .{a.tree.getNodeSource(read.name)}) catch return error.OutOfMemory;
    return text.written();
}

/// Reports that `entity` has no field `field`, pointing at the relation
/// of that name where one is visible: a dot reads only the fields an
/// entity declares, and a relation keyed by it is read with brackets.
pub fn noField(a: *Analyzer, token: Ast.TokenIndex, entity: u32, field: []const u8) Error {
    const e = a.entities.types.items[entity];
    const fields = try fieldNames(a, entity);
    const listed = if (fields.len == 0) try std.fmt.allocPrint(a.scratch, "it has no fields besides its key", .{}) else try std.fmt.allocPrint(a.scratch, "its fields are {s}", .{fields});
    if (try Names.visibleName(a, field, token + 1)) |resolved| if (a.names.relations.get(resolved)) |id| if (!isEntity(a, id)) {
        if (a.inference.columns.items[id].len <= e.width)
            return a.fail(.entity, token, "'{s}' has no field '{s}' ({s}), and a dot reads only fields; test the relation '{s}' with `(...) in {s}`", .{ e.name, field, listed, a.builder.relations.items[id].name, field });
        return a.fail(.entity, token, "'{s}' has no field '{s}' ({s}), and a dot reads only fields; read the relation '{s}' with brackets, `{s}[...]`", .{ e.name, field, listed, a.builder.relations.items[id].name, field });
    };
    return a.fail(.entity, token, "'{s}' has no field '{s}'; {s}", .{ e.name, field, listed });
}

/// The fields of `entity` besides its key, comma separated, in `scratch`.
fn fieldNames(a: *Analyzer, entity: u32) Allocator.Error![]const u8 {
    const e = a.entities.types.items[entity];
    var names: std.Io.Writer.Allocating = .init(a.scratch);
    for (entityFields(a, entity), 0..) |name, i| if (i < e.key or i >= e.key + e.width or e.composite()) {
        names.writer.print("{s}{s}", .{ if (names.written().len == 0) "" else ", ", name }) catch return error.OutOfMemory;
    };
    return names.written();
}

/// Field `column` of the row of `entity` with key `key` (its key
/// columns' values): a fresh result bound by the formula `exists _ {
/// E(key, ..., result, ...) }` waiting in `pending`, or a value of the
/// key itself. The one key field of an entity is the key as its declared
/// scalar type, `d as u64`: the key itself is of type `E`.
///
/// `d.field else default` is the field where `d` has a row and `default`
/// where it has none: `E(d, ..., result, ...) or (not E(d, _, ...) and
/// result = default)`.
pub fn entityField(a: *Analyzer, token: Ast.TokenIndex, entity: u32, key: []const Ref, column: usize, default: ?Ast.Node.Index) Error!Ref {
    const e = a.entities.types.items[entity];
    assert(key.len == e.width);
    const columns = a.inference.columns.items[e.relation];
    if (column >= e.key and column < e.key + e.width) {
        if (default) |node| return a.fail(.entity, a.tree.nodeMainToken(node), "'{s}' is the key of '{s}', which is the value itself and needs no default", .{ entityFields(a, entity)[column], e.name });
        if (e.composite()) return key[column - e.key];
        return plainKey(a, token, entity, key[0]);
    }
    const result = try a.emit(token, .{ .variable = "$field" }, columns[column]);
    const arguments = try a.gpa.alloc(Ref, columns.len);
    var others: std.ArrayList(Ref) = .empty;
    for (arguments, columns, 0..) |*argument, ty, i| {
        if (i >= e.key and i < e.key + e.width) {
            argument.* = key[i - e.key];
        } else if (i == column) {
            argument.* = result;
        } else {
            argument.* = try a.emit(token, .{ .variable = "_" }, ty);
            try others.append(a.gpa, argument.*);
        }
    }
    // Negative: entities are data, never recursive with their readers,
    // and a field may be read under `not`.
    try Lowering.dependency(a, e.relation, true, token);
    var formula = try a.emit(token, .{ .call = .{ .relation = e.relation, .arguments = arguments } }, null);
    if (others.items.len != 0) formula = try a.emit(token, .{ .exists = .{ .variables = try others.toOwnedSlice(a.gpa), .body = formula } }, null);
    var may_drop = false;
    if (default) |node| {
        const base = Lowering.enterPending(a);
        defer a.lowering.pending_base = base;
        const mark = a.lowering.pending_base;
        const value = try Lowering.lowerTerm(a, node);
        may_drop = Lowering.mayDrop(a, mark);
        const anything = try a.gpa.alloc(Ref, columns.len);
        const fresh = try a.gpa.alloc(Ref, columns.len - e.width);
        var next: usize = 0;
        for (anything, columns, 0..) |*argument, ty, i| {
            if (i >= e.key and i < e.key + e.width) {
                argument.* = key[i - e.key];
                continue;
            }
            argument.* = try a.emit(token, .{ .variable = "_" }, ty);
            fresh[next] = argument.*;
            next += 1;
        }
        assert(next == fresh.len);
        const row = try a.emit(token, .{ .call = .{ .relation = e.relation, .arguments = anything } }, null);
        const witness = try a.emit(token, .{ .exists = .{ .variables = fresh, .body = row } }, null);
        const none = try a.emit(token, .{ .logical_not = witness }, null);
        const missing = try Lowering.guardedValue(a, token, none, result, value, mark);
        formula = try a.emit(token, .{ .logical_or = .{ .lhs = formula, .rhs = missing } }, null);
    }
    try a.lowering.pending.append(a.scratch, .{ .formula = formula, .result = result, .token = token, .floats = true, .may_drop = may_drop });
    return result;
}

/// `key as T` for the key `key` of `entity` with one key column, whose
/// field states the scalar type `T`: a fresh result equal to `key`,
/// waiting in `pending`. Unchecked, as it always holds.
fn plainKey(a: *Analyzer, token: Ast.TokenIndex, entity: u32, key: Ref) Error!Ref {
    const e = a.entities.types.items[entity];
    assert(!e.composite());
    const fields = a.tree.listItems(a.tree.nodeData(e.node).definition.variables).?;
    const type_node = a.tree.nodeData(a.tree.nodeData(fields[e.key]).node).binding.value;
    const ty = try Types.newType(a);
    try Types.annotate(a, ty, type_node, null);
    const key_type = a.inference.inst_types.items[key].?;
    try Types.constrain(a, ty, a.inference.info(key_type).mask, token);
    const result = try a.emit(token, .{ .variable = "$cast" }, ty);
    const formula = try a.emit(token, .{ .equal = .{ .lhs = result, .rhs = key } }, null);
    try a.casts.constraints.append(a.scratch, .{ .lhs = ty, .rhs = key_type, .token = token });
    try a.lowering.pending.append(a.scratch, .{ .formula = formula, .result = result, .token = token, .floats = true });
    return result;
}

/// The entity with a composite key that the term `index` is a key of:
/// a variable of it, or a cast to it. Null for other terms, which are
/// one value.
pub fn compositeOf(a: *const Analyzer, index: Ast.Node.Index) ?u32 {
    const node = a.ungrouped(index);
    const n = a.tree.node(node);
    switch (a.names.tags[node]) {
        .identifier => {
            const binding = Lowering.identifierBinding(a, n) orelse return null;
            return if (binding.entity == no_entity) null else binding.entity;
        },
        .cast => return compositeType(a, n.data.node_and_node[1]),
        .field => return (compositeResult(a, n) orelse return null).entity,
        .read => {
            const read = Names.readOf(a, node) orelse return null;
            const resolved = a.names.resolved_names[read.name] orelse return null;
            const id = a.names.relations.get(resolved) orelse return null;
            const group = lookups.valueGroup(a, id) orelse return null;
            return group.entity;
        },
        else => return null,
    }
}

/// A named result of a multi-column read can itself span several
/// physical columns. Match its logical parameter before flattening.
fn compositeResult(a: *const Analyzer, n: Ast.Node) ?Param {
    const pair = n.data.node_and_node;
    const read = Names.readOf(a, a.ungrouped(pair[0])) orelse return null;
    const id = a.names.relations.get(a.names.resolved_names[read.name] orelse return null) orelse return null;
    const target = lookups.describedBy(a, id);
    if (lookups.valueGroup(a, id) != null or target >= a.decls.heads.items.len) return null;
    const field = a.tree.tokenSlice(a.tree.nodeMainToken(pair[1]));
    const params = a.decls.heads.items[target].parameters;
    for (a.entities.layouts.get(target) orelse return null, 0..) |group, i| {
        if (group.entity == no_entity or i >= params.len or a.tree.nodeTag(params[i]) != .typed_binding) continue;
        const name = a.tree.nodeData(params[i]).binding.name;
        if (std.mem.eql(u8, field, a.tree.tokenSlice(a.tree.nodeMainToken(name)))) return group;
    }
    return null;
}

/// The key of an entity with a composite key that `index` is
/// (`compositeOf`).
pub fn lowerComposite(a: *Analyzer, index: Ast.Node.Index) Error!Composite {
    const node = a.ungrouped(index);
    const n = a.tree.node(node);
    switch (a.names.tags[node]) {
        .identifier => {
            const binding = Lowering.identifierBinding(a, n).?;
            if (binding.local) |local| return .{ .entity = binding.entity, .parts = try optimize.mapRefs(a.gpa, binding.parts, try local.use(a)) };
            return .{ .entity = binding.entity, .parts = binding.parts };
        },
        .cast => return lowerCompositeCast(a, node),
        .field => {
            const group = compositeResult(a, n).?;
            return .{ .entity = group.entity, .parts = try lookups.readValues(a, a.ungrouped(n.data.node_and_node[0]), null, group) };
        },
        .read => {
            const read = Names.readOf(a, node).?;
            const group = lookups.valueGroup(a, a.names.relations.get(a.names.resolved_names[read.name].?).?).?;
            return .{ .entity = group.entity, .parts = try lookups.readValues(a, node, null, group) };
        },
        else => unreachable,
    }
}

/// The field names of `entity`, in column order.
pub fn entityFields(a: *const Analyzer, entity: u32) []const []const u8 {
    const fields = a.tree.listItems(a.tree.nodeData(a.entities.types.items[entity].node).definition.variables).?;
    const names = a.scratch.alloc([]const u8, fields.len) catch return &.{};
    for (fields, names) |field, *name| {
        const inner = if (a.tree.nodeTag(field) == .key_binding) a.tree.nodeData(field).node else field;
        name.* = a.tree.tokenSlice(a.tree.nodeMainToken(a.tree.nodeData(inner).binding.name));
    }
    return names;
}

pub fn fieldIndex(a: *const Analyzer, entity: u32, field: []const u8) ?usize {
    for (entityFields(a, entity), 0..) |name, i| if (std.mem.eql(u8, name, field)) return i;
    return null;
}

/// `(a, b) as E` for an entity `E` with a composite key: one fresh
/// result per key column, each equal to its value, waiting in
/// `pending`; the last also checks that they are a key of `E`
/// (`CastSite`). A key of `E` cast to `E` is itself.
fn lowerCompositeCast(a: *Analyzer, index: Ast.Node.Index) Error!Composite {
    const n = a.tree.node(index);
    const token = n.main_token;
    const entity = compositeType(a, n.data.node_and_node[1]).?;
    const e = a.entities.types.items[entity];
    const operand = n.data.node_and_node[0];
    if (compositeOf(a, operand)) |from| {
        if (from != entity) return a.fail(.type_mismatch, token, "`as` does not turn a key of {s} into a key of {s}; build it from its key values, e.g. `({s}) as {s}`", .{ a.entities.types.items[from].name, e.name, try keyFieldNames(a, entity), e.name });
        return lowerComposite(a, operand);
    }
    const inner = a.ungrouped(operand);
    if (a.tree.nodeTag(inner) != .tuple or a.tree.listItems(inner).?.len != e.width)
        return a.fail(.type_mismatch, token, "a key of {s} is {d} values; build it from its key values, e.g. `({s}) as {s}`", .{ e.name, e.width, try keyFieldNames(a, entity), e.name });
    const site = cast_analysis.castSite(a, index);
    const parts = try a.gpa.alloc(Ref, e.width);
    const operands = try a.scratch.alloc(Ref, e.width);
    for (a.tree.listItems(inner).?, parts, 0..) |item, *part, i| {
        const value = try Lowering.lowerTerm(a, item);
        operands[i] = value;
        const ty = try Types.newType(a);
        try Types.unify(a, ty, a.inference.columns.items[e.relation][e.key + i], token);
        const value_type = a.inference.inst_types.items[value].?;
        try Types.constrain(a, ty, a.inference.info(value_type).mask, token);
        try Types.constrain(a, value_type, a.inference.info(ty).mask, token);
        part.* = try a.emit(token, .{ .variable = "$cast" }, ty);
        try a.casts.constraints.append(a.scratch, .{ .lhs = ty, .rhs = value_type, .token = token });
    }
    for (parts, 0..) |part, i| {
        var formula = try a.emit(token, .{ .equal = .{ .lhs = part, .rhs = operands[i] } }, null);
        if (i + 1 == parts.len) if (site) |number| {
            const id = a.casts.sites.items[number].check;
            try Lowering.dependency(a, id, false, token);
            const check = try a.emit(token, .{ .call = .{ .relation = id, .arguments = parts } }, null);
            formula = try a.emit(token, .{ .logical_and = .{ .lhs = formula, .rhs = check } }, null);
        };
        try a.lowering.pending.append(a.scratch, .{ .formula = formula, .result = part, .token = token, .floats = true });
    }
    return .{ .entity = entity, .parts = parts };
}

/// The key fields of `entity`, comma separated, in `scratch`.
pub fn keyFieldNames(a: *Analyzer, entity: u32) Allocator.Error![]const u8 {
    const e = a.entities.types.items[entity];
    var names: std.Io.Writer.Allocating = .init(a.scratch);
    for (entityFields(a, entity)[e.key..][0..e.width]) |name| names.writer.print("{s}{s}", .{ if (names.written().len == 0) "" else ", ", name }) catch return error.OutOfMemory;
    return names.written();
}
