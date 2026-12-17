//! Per-definition state, bindings and deferred formulas. Scratch lists retain capacity across definitions.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const RefMask = @import("../RefMask.zig");
const types = @import("../../types.zig");
const Catalog = @import("../Catalog.zig");
const optimize = @import("../optimize.zig");
const Analyzer = @import("Analyzer.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const reducers = @import("aggregates.zig");
const cast_analysis = @import("casts.zig");
const choice_analysis = @import("choices.zig");
const entity_analysis = @import("entities.zig");
const lookups = @import("reads.zig");
const safety = @import("safety.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const TypeVar = Types.TypeVar;
const all_types = Types.all_types;
const integer_types = Types.integer_types;
const numeric_types = Types.numeric_types;
const no_entity = Analyzer.no_entity;
const CastCheck = cast_analysis.CastCheck;
const Param = entity_analysis.Param;
const Edge = Analyzer.Edge;
const isStandard = Names.isStandard;
const isPrimitive = Names.isPrimitive;
const stringFunction = Names.stringFunction;
const builtinFunction = Names.builtinFunction;
const bit = Types.bit;
const integerLiteralMask = Types.integerLiteralMask;
const floatLiteralMask = Types.floatLiteralMask;
const maskNameCapacity = Types.maskNameCapacity;
const maskName = Types.maskName;
const Definition = Air.Definition;
const Inst = Air.Inst;
const Ref = Air.Ref;
const RelationId = Air.RelationId;
const Type = Air.Type;
const Value = Air.Value;
const Lowering = @This();

bindings: std.ArrayList(Binding) = .empty,
relation: RelationId = 0,
start: Ref = 0,
edges_start: usize = 0,
bounds_forbidden: bool = false,
pending: std.ArrayList(Pending) = .empty,
pending_base: usize = 0,
evaluating_constant: bool = false,
decision_params: []const Ref = &.{},
/// Find bindings outside aggregates and guarded value branches.
ranging_heads: bool = false,
/// First and last token of the predicate body being lowered.
body_tokens: [2]Ast.TokenIndex = .{ 0, 0 },
decision_bounds: std.ArrayList(Definition.Bound) = .empty,
terms: std.ArrayList(TermFrame) = .empty,

/// Reuse the scratch buffers, but no bindings or deferred expressions from
/// the previous definition. Capture both spans before emitting any AIR.
pub fn begin(l: *Lowering, id: RelationId, start: Ref, edges_start: usize) void {
    assert(l.pending.items.len == 0);
    l.bindings.clearRetainingCapacity();
    l.decision_bounds.clearRetainingCapacity();
    l.* = .{
        .relation = id,
        .start = start,
        .edges_start = edges_start,
        .bindings = l.bindings,
        .pending = l.pending,
        .decision_bounds = l.decision_bounds,
        .terms = l.terms,
    };
}

const Binding = struct {
    literal: bool = false,
    name: []const u8,
    /// For a deferred local, `ref` and `parts` address its template.
    ref: Ref,
    local: ?*const Local = null,
    domain: ?Domain = null,
    domain_source: ?Ast.Node.Index = null,
    formula: bool = false,
    projection: ?usize = null,
    parts: []const Ref = &.{},
    entity: u32 = no_entity,
    record: ?RelationId = null,
    synthetic: bool = false,
};

/// A key of an entity with a composite key as a term: its key values.
pub const Composite = struct { entity: u32, parts: []const Ref };

pub fn declare(a: *Analyzer, index: Ast.Node.Index, scope_start: usize, ty: TypeVar, head: bool) Error!Ref {
    const token = a.tree.nodeMainToken(index);
    const name = a.tree.tokenSlice(token);
    const synthetic = a.tree.nodeData(index) == .node;
    if (!synthetic) try checkConstantShadow(a, token, name);
    if (std.mem.eql(u8, name, "_")) return a.fail(.invalid_declaration, token, "'_' stands for any value and cannot be declared", .{});
    if (isPrimitive(name)) return a.fail(.name, token, "'{s}' is a type and cannot be a name; rename this variable", .{name});
    // Mica has no shadowing: a name means one variable from its
    // declaration to the end of that scope, nested scopes included.
    for (a.lowering.bindings.items, 0..) |binding, i| {
        if (binding.synthetic != synthetic) continue;
        if (!std.mem.eql(u8, binding.name, name)) continue;
        if (i >= scope_start) return a.fail(.duplicate_variable, token, "duplicate variable '{s}'", .{name});
        return a.fail(.duplicate_variable, token, "variable '{s}' is already declared in an enclosing scope, and a variable cannot shadow another; rename this one", .{name});
    }
    for (a.lowering.decision_params) |param| {
        if (std.mem.eql(u8, a.builder.instructions.items[param].data.arg, name))
            return a.fail(.duplicate_variable, token, "variable '{s}' is already declared as a decision column, and a variable cannot shadow another; rename this one", .{name});
    }
    const owned = try a.gpa.dupe(u8, name);
    const label = if (synthetic and a.tree.tokenTag(token) != .identifier) label: {
        if (!head or a.builder.relations.items[a.lowering.relation].choiceView() == null) break :label "value";
        // An unnamed entity result still needs a column label for saved
        // rows. It is not a source binding.
        var candidate: []const u8 = "candidate";
        while (lookupBinding(a, candidate) != null) candidate = try std.fmt.allocPrint(a.gpa, "_{s}", .{candidate});
        break :label candidate;
    } else owned;
    const ref = try a.emit(token, if (head) .{ .arg = label } else .{ .variable = owned }, ty);
    try a.lowering.bindings.append(a.scratch, .{ .name = owned, .ref = ref, .synthetic = synthetic });
    return ref;
}

/// Declares a variable of entity `entity`, which has a composite key:
/// one variable per key column, typed `types`, named after the key
/// fields (`j.order`). Returns them.
pub fn declareComposite(a: *Analyzer, index: Ast.Node.Index, scope_start: usize, entity: u32, column_types: []const TypeVar, head: bool) Error![]const Ref {
    const e = a.entities.types.items[entity];
    assert(column_types.len == e.width);
    const token = a.tree.nodeMainToken(index);
    const first = try declare(a, index, scope_start, column_types[0], head);
    const binding = &a.lowering.bindings.items[a.lowering.bindings.items.len - 1];
    const parts = try a.gpa.alloc(Ref, e.width);
    const fields = entity_analysis.entityFields(a, entity_analysis.entityOf(a, e.relation).?);
    const base = if (head) a.builder.instructions.items[first].data.arg else binding.name;
    for (parts, column_types, 0..) |*part, ty, i| {
        const name = try std.fmt.allocPrint(a.gpa, "{s}.{s}", .{ base, fields[e.key + i] });
        const data: Inst.Data = if (head) .{ .arg = name } else .{ .variable = name };
        if (i == 0) a.builder.instructions.items[first].data = data;
        part.* = if (i == 0) first else try a.emit(token, data, ty);
    }
    binding.parts = parts;
    binding.entity = entity;
    return parts;
}

/// Declares the variables a quantifier or reducer binds, ranging over
/// `domain` (`in`) if any: a variable of a key of an entity with a
/// composite key is one per key column (`binderParams`). Returns the
/// variables, those of such a key expanded, in `gpa`.
pub fn declareBinders(a: *Analyzer, nodes: []const Ast.Node.Index, domain: ?Ast.Node.Index, scope_start: usize) Error![]Ref {
    const binders = if (domain) |node| try entity_analysis.binderParams(a, node, nodes.len) else null;
    return declareLayout(a, nodes, binders, scope_start);
}

pub fn declareLayout(a: *Analyzer, nodes: []const Ast.Node.Index, binders: ?[]const entity_analysis.Param, scope_start: usize) Error![]Ref {
    var variables: std.ArrayList(Ref) = .empty;
    for (nodes, 0..) |node, i| {
        const entity: u32 = if (binders) |list| list[i].entity else (try entity_analysis.multipleDomainParam(a, node)).entity;
        if (entity == no_entity) {
            try variables.append(a.gpa, try declare(a, node, scope_start, try Types.newType(a), false));
            continue;
        }
        const e = a.entities.types.items[entity];
        const column_types = try a.scratch.alloc(TypeVar, e.width);
        for (column_types, 0..) |*ty, part| {
            ty.* = try Types.newType(a);
            try Types.unify(a, ty.*, a.inference.columns.items[e.relation][e.key + part], a.tree.nodeMainToken(node));
        }
        try variables.appendSlice(a.gpa, try declareComposite(a, node, scope_start, entity, column_types, false));
    }
    return variables.items;
}

pub fn identifierBinding(a: *const Analyzer, n: Ast.Node) ?Binding {
    const name = a.tree.tokenSlice(n.main_token);
    if (n.data != .node) return lookupBinding(a, name);
    for (a.lowering.bindings.items) |binding| if (binding.synthetic and std.mem.eql(u8, binding.name, name)) return binding;
    return null;
}

/// The binding of the variable `name`, if any.
pub fn lookupBinding(a: *const Analyzer, name: []const u8) ?Binding {
    var i = a.lowering.bindings.items.len;
    while (i != 0) {
        i -= 1;
        if (!a.lowering.bindings.items[i].synthetic and std.mem.eql(u8, a.lowering.bindings.items[i].name, name)) return a.lowering.bindings.items[i];
    }
    return null;
}

/// `_` as an argument is a fresh variable
/// of type `ty`, existentially quantified around its atom by the caller;
/// null for any other term.
pub fn anonymous(a: *Analyzer, index: Ast.Node.Index, ty: TypeVar) Error!?Ref {
    if (!isAnything(a, index)) return null;
    return try a.emit(a.tree.nodeMainToken(index), .{ .variable = "_" }, ty);
}

pub fn isAnything(a: *const Analyzer, index: Ast.Node.Index) bool {
    return a.tree.nodeTag(index) == .identifier and std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(index)), "_");
}

pub fn recordRead(a: *Analyzer, index: Ast.Node.Index) Error!?RelationId {
    const read = Names.readOf(a, index) orelse return null;
    const name = try Names.resolveName(a, read.name);
    if (isStandard(name) or Names.isFunction(a, name)) return null;
    if (a.names.relations.get(name)) |id| if (a.decls.constants.contains(id)) return null;
    const id = try Names.referencedRelation(a, read.name);
    const keys = (try lookups.declaredKeys(a, id)) orelse return null;
    if (a.inference.columns.items[id].len <= keys.keys.len + 1 or lookups.valueGroup(a, id) != null) return null;
    return id;
}

/// Forward all result columns of a keyed read, in declaration order.
pub fn forwardRecord(a: *Analyzer, expr: Ast.Node.Index, outputs: []const Ref) Error!Ref {
    const token = a.tree.nodeMainToken(expr);
    const base = enterPending(a);
    defer a.lowering.pending_base = base;
    const mark = a.lowering.pending_base;
    const values = try lookups.readProjection(a, expr, null, null, .all);
    try a.checkArity(outputs.len, values.len, token);
    var body = try compare(a, .equal, token, outputs[0], values[0]);
    for (outputs[1..], values[1..]) |output, value| {
        const eq = try compare(a, .equal, token, output, value);
        body = try a.emit(token, .{ .logical_and = .{ .lhs = body, .rhs = eq } }, null);
    }
    return wrapPending(a, mark, body);
}

fn checkConstantShadow(a: *Analyzer, token: Ast.TokenIndex, name: []const u8) Error!void {
    if (a.decls.constants.count() == 0) return;
    const resolved = try Names.visibleName(a, name, token) orelse return;
    const id = a.names.relations.get(resolved) orelse return;
    if (a.decls.constants.contains(id)) return a.fail(.duplicate_variable, token, "'{s}' cannot shadow a module constant", .{name});
}

fn localName(a: *Analyzer, node: Ast.Node.Index) Error![]const u8 {
    const token = a.tree.nodeMainToken(node);
    const name = a.tree.tokenSlice(token);
    if (isPrimitive(name) or std.mem.eql(u8, name, "_")) return a.fail(.name, token, "invalid local name '{s}'", .{name});
    try checkConstantShadow(a, token, name);
    if (lookupBinding(a, name) != null or a.decisionOperand(node) != null) return a.fail(.duplicate_variable, token, "local '{s}' cannot shadow another binding", .{name});
    return name;
}

/// A checked expression, in scratch until the enclosing block ends.
/// Its private refs start at `start`; earlier refs are lexical captures.
/// Keep type cells shared, but give independent uses fresh witnesses.
pub const Local = struct {
    source: Ast.Node.Index,
    start: Ref,
    instructions: []const Inst,
    types: []const ?TypeVar,
    reads: []const Pending,
    edges: []const Edge,
    checks: []const CastCheck,
    bounds: []const Definition.Bound,

    pub const Shift = struct {
        start: Ref,
        offset: Ref,

        pub fn map(s: Shift, ref: Ref) Allocator.Error!Ref {
            return if (ref < s.start) ref else ref + s.offset;
        }
    };

    pub fn use(local: *const Local, a: *Analyzer) Error!Shift {
        // Multiple fields or references in one expression share the read.
        for (a.lowering.pending.items[a.lowering.pending_base..]) |p| if (p.local == local)
            return .{ .start = local.start, .offset = p.result - local.reads[0].result };
        const shift = Shift{ .start = local.start, .offset = @as(Ref, @intCast(a.builder.instructions.items.len)) - local.start };
        try a.builder.instructions.ensureUnusedCapacity(a.gpa, local.instructions.len);
        try a.inference.inst_types.appendSlice(a.scratch, local.types);
        for (local.instructions) |original| {
            var inst = original;
            if (shift.offset != 0) inst.data = try optimize.mapData(a.gpa, original.data, shift);
            a.builder.instructions.appendAssumeCapacity(inst);
        }
        try a.builder.edges.appendSlice(a.scratch, local.edges);
        try a.casts.checks.ensureUnusedCapacity(a.scratch, local.checks.len);
        for (local.checks) |check| a.casts.checks.appendAssumeCapacity(.{ .site = check.site, .formula = try shift.map(check.formula) });
        try a.lowering.pending.ensureUnusedCapacity(a.scratch, local.reads.len);
        for (local.reads, 0..) |read, i| {
            var p = read;
            p.local = if (i == 0) local else null;
            p.formula = try shift.map(read.formula);
            p.result = try shift.map(read.result);
            if (shift.offset != 0) p.extra = try optimize.mapRefs(a.gpa, read.extra, shift);
            a.lowering.pending.appendAssumeCapacity(p);
        }
        return shift;
    }

    /// Formula and domain uses have independent witnesses and inherit
    /// the polarity of the use, not the position of the `let`.
    pub fn predicate(local: *const Local, a: *Analyzer, negative: bool, token: Ast.TokenIndex) Error!Shift {
        const edges = a.builder.edges.items.len;
        const shift = try local.use(a);
        if (negative) for (a.builder.edges.items[edges..]) |*edge| {
            edge.negative = !edge.negative;
        };
        if (local.bounds.len != 0 and a.lowering.bounds_forbidden)
            return a.fail(.invalid_declaration, token, "a decision bound must be a conjunct of the `choose` body", .{});
        for (local.bounds) |bound| {
            var mapped = bound;
            mapped.value = try shift.map(bound.value);
            try a.lowering.decision_bounds.append(a.scratch, mapped);
        }
        return shift;
    }
};

pub fn lowerLocals(a: *Analyzer, items: Ast.Node.SubRange) Error!void {
    for (a.tree.span(items)) |item| {
        const top = a.lowering.bindings.items.len;
        const start = a.builder.instructions.items.len;
        const edges = a.builder.edges.items.len;
        const checks = a.casts.checks.items.len;
        const bounds = a.lowering.decision_bounds.items.len;
        const base = enterPending(a);
        defer a.lowering.pending_base = base;
        const mark = a.lowering.pending_base;
        try lowerLocal(a, item);
        // Pure scalar expressions already have use-site semantics.
        const rhs = a.ungrouped(a.tree.nodeData(item).binding.value);
        if (a.lowering.pending.items.len == mark and a.names.tags[rhs] != .comprehension and !Ast.isPredicateTag(a.names.tags[rhs])) continue;
        const local = try a.scratch.create(Local);
        local.* = .{
            .source = rhs,
            .start = @intCast(start),
            .instructions = try a.scratch.dupe(Inst, a.builder.instructions.items[start..]),
            .types = try a.scratch.dupe(?TypeVar, a.inference.inst_types.items[start..]),
            .reads = try a.scratch.dupe(Pending, a.lowering.pending.items[mark..]),
            .edges = try a.scratch.dupe(Edge, a.builder.edges.items[edges..]),
            .checks = try a.scratch.dupe(CastCheck, a.casts.checks.items[checks..]),
            .bounds = try a.scratch.dupe(Definition.Bound, a.lowering.decision_bounds.items[bounds..]),
        };
        for (a.lowering.bindings.items[top..]) |*binding| binding.local = local;
        a.rewindInstructions(start);
        a.lowering.pending.shrinkRetainingCapacity(mark);
        a.builder.edges.shrinkRetainingCapacity(edges);
        a.casts.checks.shrinkRetainingCapacity(checks);
        a.lowering.decision_bounds.shrinkRetainingCapacity(bounds);
    }
}

/// The projection is the entire row identity. The `for` bindings are
/// existential witnesses, private to each use of the domain.
const Domain = struct { layout: []const Param, witnesses: []const Ref };

fn localNameBinding(a: *const Analyzer, node: Ast.Node.Index) ?Binding {
    if (a.tree.nodeTag(node) != .relation_name or a.tree.span(a.tree.nodeData(node).extra_range).len != 1) return null;
    return lookupBinding(a, a.tree.tokenSlice(a.tree.nodeMainToken(node)));
}

pub fn localDomain(a: *const Analyzer, node: Ast.Node.Index) ?Binding {
    const binding = localNameBinding(a, node) orelse return null;
    return if (binding.domain != null) binding else null;
}

pub fn domainSource(a: *const Analyzer, node: Ast.Node.Index) Ast.Node.Index {
    const binding = localNameBinding(a, node) orelse return node;
    return binding.domain_source orelse node;
}

/// A bare scalar still reads its value. A bare entity, keyed relation
/// or set names its domain, preserving the source's key layout.
fn namedDomain(a: *Analyzer, node: Ast.Node.Index) Error!?Ast.Node.Index {
    if (a.tree.nodeTag(node) == .range_domain) return node;
    const read = Names.readOf(a, node) orelse return null;
    if (read.arguments.len != 0) return null;
    const id = a.names.relations.get(try Names.resolveName(a, read.name)) orelse return null;
    const signature = a.builder.relations.items[id];
    if (signature.metadata.role == .module_constant) return null;
    if (try lookups.declaredKeys(a, id)) |declared| {
        if (declared.keys.len == 0) return null;
    } else if (!a.decls.isUserDefinition(id) and !entity_analysis.isEntity(a, id)) return null;
    _ = try Names.referencedRelation(a, read.name);
    return read.name;
}

pub fn lowerDomain(a: *Analyzer, name: []const u8, index: Ast.Node.Index, negative: bool) Error!Binding {
    const r = a.tree.nodeData(index).reducer;
    const top = a.lowering.bindings.items.len;
    defer a.lowering.bindings.shrinkRetainingCapacity(top);
    const base = enterPending(a);
    defer a.lowering.pending_base = base;
    const mark = a.lowering.pending_base;
    defer a.lowering.pending.shrinkRetainingCapacity(mark);
    const keys = try reducers.projectionBinders(a, r);
    const binder = try reducers.projectionFilter(a, r.body, r, negative);
    const terms = reducers.projectionTerms(a, r);
    const layout = try a.scratch.alloc(Param, terms.len);
    var parts: std.ArrayList(Ref) = try .initCapacity(a.scratch, terms.len);
    for (terms, layout) |term, *param| {
        param.* = .{ .column = @intCast(parts.items.len) };
        if (entity_analysis.compositeOf(a, term)) |entity| {
            const key = try entity_analysis.lowerComposite(a, term);
            param.entity = entity;
            param.width = @intCast(key.parts.len);
            try parts.appendSlice(a.scratch, key.parts);
        } else try parts.append(a.scratch, try lowerTerm(a, term));
    }
    const rows = try reducers.projectionRows(a, r, keys, binder, mark);
    // Check before adding the consumer's membership equalities. A test
    // like `1 in xs` must not supply a range for `{ x for x }`.
    const bound = try reducers.projectionBounds(a, rows.input, rows.locals.items);
    defer bound.deinit(a.scratch);
    for (keys) |key| try safety.init(a).requireBound(key, bound);
    return .{ .name = name, .ref = rows.input, .parts = parts.items, .domain = .{ .layout = layout, .witnesses = rows.locals.items } };
}

fn lowerLocal(a: *Analyzer, item: Ast.Node.Index) Error!void {
    const b = a.tree.nodeData(item).binding;
    const token = a.tree.nodeMainToken(b.name);
    const typed = a.tree.nodeTag(b.name) == .typed_binding;
    const node = if (typed) a.tree.nodeData(b.name).binding.name else b.name;
    if (a.tree.nodeTag(b.value) == .comprehension) {
        if (typed or a.tree.nodeTag(node) != .identifier) return a.fail(.type_mismatch, token, "a relation needs a single untyped name", .{});
        const binding = try lowerDomain(a, try localName(a, node), b.value, false);
        return a.lowering.bindings.append(a.scratch, binding);
    }
    const rhs = a.ungrouped(b.value);
    const source = a.tree.node(rhs);
    if (Ast.isPredicateTag(a.names.tags[rhs])) {
        if (a.tree.nodeTag(node) != .identifier) return a.fail(.type_mismatch, token, "a Boolean expression needs a single name", .{});
        if (typed) try checkBooleanType(a, b.name);
        const name = try localName(a, node);
        const formula = try lowerFormula(a, rhs, false);
        return a.lowering.bindings.append(a.scratch, .{ .name = name, .ref = formula, .formula = true });
    }
    if (source.tag == .identifier) if (identifierBinding(a, source)) |binding| {
        if (binding.domain != null or binding.domain_source != null or binding.formula) {
            if ((typed and !binding.formula) or a.tree.nodeTag(node) != .identifier) return a.fail(.type_mismatch, token, "a domain or formula needs a single name; a domain cannot have a type annotation", .{});
            if (typed) try checkBooleanType(a, b.name);
            var alias = binding;
            alias.name = try localName(a, node);
            return a.lowering.bindings.append(a.scratch, alias);
        }
    };
    if (try namedDomain(a, rhs)) |domain| {
        if (typed or a.tree.nodeTag(node) != .identifier) return a.fail(.type_mismatch, token, "a domain needs a single untyped name", .{});
        return a.lowering.bindings.append(a.scratch, .{ .name = try localName(a, node), .ref = 0, .domain_source = domain });
    }
    if (try recordRead(a, rhs)) |id| {
        if (typed) return a.fail(.type_mismatch, token, "a record needs field access or destructuring", .{});
        const values = try lookups.readProjection(a, rhs, null, null, .all);
        if (a.tree.nodeTag(node) == .variables) {
            const names = a.tree.listItems(node).?;
            try a.checkArity(values.len, names.len, token);
            for (names, values, 0..) |v, value, i| {
                if (isAnything(a, v)) continue;
                const name = try localName(a, v);
                try a.lowering.bindings.append(a.scratch, .{ .name = name, .ref = value, .projection = i });
            }
        } else {
            const name = try localName(a, node);
            try a.lowering.bindings.append(a.scratch, .{ .name = name, .ref = values[0], .parts = values, .record = id });
        }
        return;
    }
    if (a.tree.nodeTag(node) == .variables) return a.fail(.type_mismatch, token, "destructuring needs a read with multiple values", .{});
    const name = try localName(a, node);
    if (entity_analysis.compositeOf(a, b.value)) |entity| {
        const composite = try entity_analysis.lowerComposite(a, b.value);
        if (typed and entity_analysis.compositeType(a, a.tree.nodeData(b.name).binding.value) != entity) return a.fail(.type_mismatch, token, "incompatible composite key", .{});
        try a.lowering.bindings.append(a.scratch, .{ .name = name, .ref = composite.parts[0], .parts = composite.parts, .entity = entity });
        return;
    }
    const value = try lowerTerm(a, b.value);
    const ty = a.inference.inst_types.items[value].?;
    if (typed) {
        try Types.annotate(a, ty, a.tree.nodeData(b.name).binding.value, null);
        const owner = a.lowering.relation;
        try entity_analysis.recordEntityLiteral(a, value, if (Names.isOutput(a, owner)) owner else null);
    }
    try a.lowering.bindings.append(a.scratch, .{ .name = name, .ref = value, .literal = !typed and isLiteral(a, rhs) });
}

pub fn isLiteral(a: *const Analyzer, index: Ast.Node.Index) bool {
    const node = a.tree.node(a.ungrouped(index));
    return switch (node.tag) {
        .integer, .float, .string, .boolean => true,
        .negate => switch (a.tree.nodeTag(node.data.node)) {
            .integer, .float => true,
            else => false,
        },
        else => false,
    };
}

/// Each occurrence of a named literal has its own type, just like the
/// literal in source. Share its parsed value, never its unification cell.
pub fn useLiteral(a: *Analyzer, token: Ast.TokenIndex, value: Value, original: TypeVar) Error!Ref {
    const ty = try Types.newType(a);
    const source = a.inference.info(original).*;
    a.inference.info(ty).mask = source.mask;
    a.inference.info(ty).integer_literal = source.integer_literal;
    return a.emit(token, .{ .constant = value }, ty);
}

fn checkBooleanType(a: *Analyzer, name: Ast.Node.Index) Error!void {
    const ty = try Types.newType(a);
    try Types.constrain(a, ty, bit(.bool), a.tree.nodeMainToken(name));
    try Types.annotate(a, ty, a.tree.nodeData(name).binding.value, null);
}

/// Conjunctions are flattened before planning. Keep the filter on
/// each conjunct so it can follow an inferred key into a nested branch.
fn markValueGuard(a: *Analyzer, guard: Ref) void {
    const inst = &a.builder.instructions.items[guard];
    if (inst.value_guard) return;
    inst.value_guard = true;
    if (inst.data == .logical_and) {
        markValueGuard(a, inst.data.logical_and.lhs);
        markValueGuard(a, inst.data.logical_and.rhs);
    }
}

/// Bind a branch's result on its own domain. Reads and checks introduced
/// since `mark` belong under the guard, never in the surrounding join.
pub fn guardedValue(a: *Analyzer, token: Ast.TokenIndex, guard: Ref, result: Ref, value: Ref, mark: usize) Error!Ref {
    const eq = try compare(a, .equal, token, result, value);
    const body = try wrapPending(a, mark, eq);
    markValueGuard(a, guard);
    return a.emit(token, .{ .logical_and = .{ .lhs = guard, .rhs = body } }, null);
}

/// Partition the input by the condition and its relational negation.
/// Without explicit arms, return the truth value of the condition.
fn lowerConditional(a: *Analyzer, token: Ast.TokenIndex, guard_node: Ast.Node.Index, arms: ?[2]Ast.Node.Index) Error!Ref {
    const result = try a.emit(token, .{ .variable = "$if" }, try Types.newType(a));
    const condition = try lowerGuard(a, guard_node, .guard);
    const negated = try a.emit(token, .{ .logical_not = condition }, null);
    a.builder.instructions.items[negated].conditional_guard = a.mode == .grounding;
    var branches: [2]Ref = undefined;
    var total = true;
    for (&branches, [_]Ref{ condition, negated }, 0..) |*branch, guard, i| {
        const base = enterPending(a);
        defer a.lowering.pending_base = base;
        const mark = a.lowering.pending_base;
        const value = if (arms) |expr| try lowerTerm(a, expr[i]) else blk: {
            const ty = try Types.newType(a);
            try Types.constrain(a, ty, bit(.bool), token);
            break :blk try a.emit(token, .{ .constant = .{ .bool = i == 0 } }, ty);
        };
        total = total and !mayDrop(a, mark);
        branch.* = try guardedValue(a, token, guard, result, value, mark);
    }
    const formula = try a.emit(token, .{ .logical_or = .{ .lhs = branches[0], .rhs = branches[1] } }, null);
    try a.lowering.pending.append(a.scratch, .{ .formula = formula, .result = result, .token = token, .floats = true, .may_drop = !total, .total_conditional = total });
    return result;
}

/// A default covers missing reads, not arithmetic errors. For an optional
/// choose bound the presence bit travels beside the endpoint: missing
/// bounds require neither a sentinel numeric value nor an infinite cell.
fn defaultedTerm(a: *Analyzer, token: Ast.TokenIndex, target: Ast.Node.Index, default: ?Ast.Node.Index, decision: ?usize) Error!Ref {
    const base = enterPending(a);
    defer a.lowering.pending_base = base;
    const mark = a.lowering.pending_base;
    const raw = try lowerTerm(a, target);
    const ty = try Types.newType(a);
    const value = if (default != null) raw else blk: {
        try Types.constrain(a, a.inference.inst_types.items[raw].?, numeric_types, token);
        try Types.constrain(a, ty, bit(.f64), token);
        break :blk try a.emit(token, .{ .convert = .{ .function = .into(.f64), .input = raw } }, ty);
    };
    const result = try a.emit(token, .{ .variable = "$default" }, ty);
    const present = try withPending(a, mark, try a.emit(token, .unit, null));
    var yes = try wrapPending(a, mark, try compare(a, .equal, token, result, value));
    const absent = try a.emit(token, .{ .logical_not = present }, null);
    const fallback = if (default) |node| try lowerTerm(a, node) else try a.emit(token, .{ .constant = .{ .f64 = 0 } }, ty);
    const drops = mayDrop(a, mark);
    var no = try guardedValue(a, token, absent, result, fallback, mark);
    var extra: []const Ref = &.{};
    var guard: ?Ref = null;
    if (decision) |column| {
        const flag = try a.emit(token, .{ .variable = "$present" }, ty);
        const one = try a.emit(token, .{ .constant = .{ .f64 = 1 } }, ty);
        yes = try a.emit(token, .{ .logical_and = .{ .lhs = yes, .rhs = try compare(a, .equal, token, flag, one) } }, null);
        no = try a.emit(token, .{ .logical_and = .{ .lhs = no, .rhs = try compare(a, .equal, token, flag, fallback) } }, null);
        const output = try a.emit(token, .{ .variable = "$bound" }, ty);
        try a.lowering.decision_bounds.append(a.scratch, .{ .decision = column, .side = .present, .value = output });
        guard = try compare(a, .equal, token, output, flag);
        extra = try a.gpa.dupe(Ref, &.{flag});
    }
    var formula = try a.emit(token, .{ .logical_or = .{ .lhs = yes, .rhs = no } }, null);
    if (guard) |eq| formula = try a.emit(token, .{ .logical_and = .{ .lhs = formula, .rhs = eq } }, null);
    try a.lowering.pending.append(a.scratch, .{ .formula = formula, .result = result, .extra = extra, .token = token, .floats = true, .may_drop = drops });
    return result;
}

const TermFrame = struct { index: Ast.Node.Index, lhs: ?Ref = null };

pub fn lowerTerm(a: *Analyzer, root: Ast.Node.Index) Error!Ref {
    return lowerTree(a, root, .arithmetic, false);
}

const TreeKind = enum { arithmetic, conjunction, disjunction, guard };

/// Emit in postorder, retaining the left value while visiting the right
/// subtree. Stop at scope boundaries: each disjunct owns its witnesses,
/// while adjacent conjuncts let the same pending values float out.
fn lowerTree(a: *Analyzer, root: Ast.Node.Index, comptime kind: TreeKind, negative: bool) Error!Ref {
    const stack = &a.lowering.terms;
    const top = stack.items.len;
    defer stack.shrinkRetainingCapacity(top);
    var index = a.ungrouped(root);
    while (true) {
        const descend = switch (a.names.tags[index]) {
            .logical_and => kind == .conjunction or kind == .guard,
            .logical_or => kind == .disjunction,
            .add, .subtract, .multiply, .divide, .remainder => kind == .arithmetic,
            .negate => if (kind == .arithmetic) neg: {
                const child = a.tree.nodeData(index).node;
                if (a.tree.nodeTag(child) != .integer and a.tree.nodeTag(child) != .float) {
                    try stack.append(a.scratch, .{ .index = index });
                    index = a.ungrouped(child);
                    continue;
                }
                break :neg false;
            } else false,
            else => false,
        };
        if (descend) {
            try stack.append(a.scratch, .{ .index = index });
            index = a.ungrouped(a.tree.nodeData(index).node_and_node[0]);
            continue;
        }
        var value = switch (kind) {
            .arithmetic => try lowerAtom(a, index),
            .disjunction => try lowerPredicate(a, index, negative),
            .conjunction => try lowerOperand(a, index, negative),
            .guard => try lowerGuard(a, index, .guard_conjunct),
        };
        while (stack.items.len > top) {
            const frame = &stack.items[stack.items.len - 1];
            const n = a.tree.node(frame.index);
            if (n.tag == .negate) {
                value = try negate(a, n.main_token, value);
            } else if (frame.lhs) |lhs| {
                const pair: Inst.Binary = .{ .lhs = lhs, .rhs = value };
                value = switch (kind) {
                    .arithmetic => try arithmetic(a, n, lhs, value),
                    .conjunction, .guard => try a.emit(n.main_token, .{ .logical_and = pair }, null),
                    .disjunction => try a.emit(n.main_token, .{ .logical_or = pair }, null),
                };
            } else {
                frame.lhs = value;
                index = a.ungrouped(n.data.node_and_node[1]);
                break;
            }
            _ = stack.pop();
        } else return value;
    }
}

fn negate(a: *Analyzer, token: Ast.TokenIndex, rhs: Ref) Error!Ref {
    const ty = a.inference.inst_types.items[rhs].?;
    try Types.constrain(a, ty, numeric_types, token);
    const zero = try a.emit(token, .{ .constant = .{ .u64 = 0 } }, ty);
    return a.emit(token, .{ .subtract = .{ .lhs = zero, .rhs = rhs } }, ty);
}

fn arithmetic(a: *Analyzer, n: Ast.Node, lhs: Ref, rhs: Ref) Error!Ref {
    const tag = n.tag;
    const ty = a.inference.inst_types.items[lhs].?;
    if (tag == .remainder) for ([_]Ref{ lhs, rhs }) |operand| {
        const mask = a.inference.info(a.inference.inst_types.items[operand].?).mask;
        var name: [maskNameCapacity]u8 = undefined;
        if (mask & integer_types == 0) return a.fail(.type_mismatch, n.main_token, "'%' takes integer operands, found {s}", .{maskName(&name, mask)});
    };
    try Types.constrain(a, ty, if (tag == .remainder) integer_types else numeric_types, n.main_token);
    try Types.unify(a, ty, a.inference.inst_types.items[rhs].?, n.main_token);
    const pair: Inst.Binary = .{ .lhs = lhs, .rhs = rhs };
    return a.emit(n.main_token, switch (tag) {
        .add => .{ .add = pair },
        .subtract => .{ .subtract = pair },
        .multiply => .{ .multiply = pair },
        .divide => .{ .divide = pair },
        .remainder => .{ .remainder = pair },
        else => unreachable,
    }, ty);
}

fn lowerAtom(a: *Analyzer, index: Ast.Node.Index) Error!Ref {
    const n = a.tree.node(index);
    if (a.lowering.evaluating_constant) switch (n.tag) {
        .integer, .float, .string, .boolean, .identifier, .read, .grouped, .negate, .add, .subtract, .multiply, .divide, .remainder => {},
        .cast => if (cast_analysis.scalarTarget(a, n.data.node_and_node[1]) == null) return a.fail(.type_mismatch, n.main_token, "a constant needs a scalar type", .{}),
        else => return a.fail(.invalid_declaration, n.main_token, "a module let requires a constant expression", .{}),
    };
    if (Ast.isPredicateTag(a.names.tags[index]))
        return lowerConditional(a, n.main_token, index, null);
    switch (a.names.tags[index]) {
        .block => {
            const top = a.lowering.bindings.items.len;
            defer a.lowering.bindings.shrinkRetainingCapacity(top);
            try lowerLocals(a, n.data.block.items);
            return lowerTerm(a, n.data.block.body);
        },
        .conditional => {
            const c = n.data.conditional;
            return lowerConditional(a, n.main_token, c.condition, .{ c.yes, c.no });
        },
        .read => return lookups.lowerRead(a, index, null),
        .field => return choice_analysis.lowerField(a, n, null),
        .field_default => {
            var target = a.ungrouped(n.data.node_and_node[0]);
            const default = n.data.node_and_node[1];
            if (a.tree.nodeTag(target) == .reducer) return reducers.lowerReducer(a, target, null, default);
            // `orelse` attaches to the lookup itself, before its joins.
            // Follow aliases of a lookup, including a destructured field.
            while (a.tree.nodeTag(target) == .identifier and !Names.isRead(a, target)) {
                const binding = identifierBinding(a, a.tree.node(target)) orelse break;
                const local = binding.local orelse break;
                if (binding.record != null) break;
                if (binding.projection) |i| return (try lookups.readProjection(a, local.source, default, null, .{ .position = i }))[0];
                if (local.reads.len != 0 and !Names.isRead(a, local.source) and a.tree.nodeTag(local.source) != .field and a.tree.nodeTag(local.source) != .identifier) {
                    return defaultedTerm(a, n.main_token, target, default, null);
                }
                target = local.source;
            }
            if (Names.isRead(a, target)) return lookups.lowerRead(a, target, default);
            if (a.names.tags[target] == .call) return lowerTerm(a, target);
            if (a.tree.nodeTag(target) != .field)
                return a.fail(.invalid_declaration, n.main_token, "`orelse` needs a read or an expression with a potentially missing value", .{});
            return choice_analysis.lowerField(a, a.tree.node(target), default);
        },
        .cast => return cast_analysis.lowerCast(a, index),
        .negate => {
            const operand = a.tree.node(n.data.node);
            const literal = a.tree.tokenSlice(operand.main_token);
            if (operand.tag == .integer and literal[0] != '-') {
                const magnitude = std.fmt.parseInt(u64, literal, 10) catch return a.fail(.invalid_literal, n.main_token, "integer is outside the i64 range", .{});
                if (magnitude > @as(u64, 1) << 63) return a.fail(.invalid_literal, n.main_token, "integer is outside the i64 range", .{});
                const ty = try Types.newType(a);
                const value: i64 = @intCast(-@as(i128, magnitude));
                a.inference.info(ty).integer_literal = true;
                try Types.constrain(a, ty, integerLiteralMask(value), n.main_token);
                return a.emit(n.main_token, .{ .constant = .{ .i64 = value } }, ty);
            }
            if (operand.tag == .float and literal[0] != '-') {
                // A negative float literal is a constant, so `r(k, -0.5)`
                // filters like `r(k, 0.5)`. `0 - x` is `-x` except at
                // zero, where it is +0.
                const magnitude = std.fmt.parseFloat(f64, literal) catch return a.fail(.invalid_literal, n.main_token, "invalid f64 literal", .{});
                if (!std.math.isFinite(magnitude)) return a.fail(.invalid_literal, n.main_token, "f64 literal must be finite", .{});
                const ty = try Types.newType(a);
                try Types.constrain(a, ty, floatLiteralMask(magnitude), n.main_token);
                return a.emit(n.main_token, .{ .constant = .{ .f64 = if (magnitude == 0) 0 else -magnitude } }, ty);
            }
            return negate(a, n.main_token, try lowerTerm(a, n.data.node));
        },
        .reducer => return reducers.lowerReducer(a, index, null, null),
        else => {},
    }
    const text = a.tree.tokenSlice(n.main_token);
    if (n.tag == .identifier and n.data == .node) {
        for (a.lowering.bindings.items) |b| if (b.synthetic and std.mem.eql(u8, b.name, text)) return b.ref;
        return a.fail(.unbound_variable, n.main_token, "missing result binding", .{});
    }
    if (n.tag == .identifier) {
        if (std.mem.eql(u8, text, "_")) return a.fail(.unbound_variable, n.main_token, "'_' (any value) is only allowed in a membership test or external table pattern", .{});
        if (a.decisionOperand(index) != null) return a.fail(.invalid_declaration, n.main_token, "a `choose` body only bounds its decisions: '{s}' may stand only as one side of an `=`, `<=` or `>=` against data; state other conditions on it in a `require`", .{text});
        if (lookupBinding(a, text)) |binding| {
            if (binding.domain != null or binding.domain_source != null) return a.fail(.type_mismatch, n.main_token, "'{s}' is a domain; use it after `in`", .{text});
            if (binding.formula) return lowerConditional(a, n.main_token, index, null);
            if (binding.record != null) return a.fail(.type_mismatch, n.main_token, "select a field of '{s}'", .{text});
            if (binding.entity == no_entity) {
                if (binding.local) |local| return (try local.use(a)).map(binding.ref);
                if (binding.literal) return useLiteral(a, n.main_token, a.builder.instructions.items[binding.ref].data.constant, a.inference.inst_types.items[binding.ref].?);
                return binding.ref;
            }
            const e = a.entities.types.items[binding.entity];
            return a.fail(.type_mismatch, n.main_token, "'{s}' is a key of {s}, which has {d} key columns, so it is not one value here; pass it whole to a relation, compare it, or read a field, e.g. `{s}.{s}`", .{ text, e.name, e.width, text, entity_analysis.entityFields(a, entity_analysis.entityOf(a, e.relation).?)[e.key] });
        }
        const failure = a.fail(.unbound_variable, n.main_token, "variable '{s}' is not declared; use a head parameter or quantifier", .{text});
        if (failure == error.AnalysisFailed) {
            a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].unresolved_name = try a.gpa.dupe(u8, text);
            try Names.helpUse(a, text);
            try Names.helpStandard(a, text);
        }
        return failure;
    }
    const ty = try Types.newType(a);
    const value: Value = switch (n.tag) {
        .integer => blk: {
            a.inference.info(ty).integer_literal = true;
            if (text[0] == '-') {
                const v = std.fmt.parseInt(i64, text, 10) catch return a.fail(.invalid_literal, n.main_token, "integer is outside the i64 range", .{});
                try Types.constrain(a, ty, integerLiteralMask(v), n.main_token);
                break :blk .{ .i64 = v };
            }
            const v = std.fmt.parseInt(u128, text, 10) catch return a.fail(.invalid_literal, n.main_token, "integer is outside the u128 range", .{});
            try Types.constrain(a, ty, integerLiteralMask(v), n.main_token);
            break :blk if (v > std.math.maxInt(u64)) .{ .u128 = v } else .{ .u64 = @intCast(v) };
        },
        .float => blk: {
            const v = std.fmt.parseFloat(f64, text) catch return a.fail(.invalid_literal, n.main_token, "invalid f64 literal", .{});
            if (!std.math.isFinite(v)) return a.fail(.invalid_literal, n.main_token, "f64 literal must be finite", .{});
            try Types.constrain(a, ty, floatLiteralMask(v), n.main_token);
            break :blk .{ .f64 = v };
        },
        .string => blk: {
            const parsed = std.json.parseFromSlice([]const u8, a.scratch, text, .{ .allocate = .alloc_always }) catch |err| switch (err) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return a.fail(.invalid_literal, n.main_token, "invalid string encoding or escape", .{}),
            };
            defer parsed.deinit();
            if (!std.unicode.utf8ValidateSlice(parsed.value)) return a.fail(.invalid_literal, n.main_token, "string is not valid UTF-8", .{});
            try Types.constrain(a, ty, bit(.string), n.main_token);
            break :blk .{ .string = try a.gpa.dupe(u8, parsed.value) };
        },
        .boolean => blk: {
            try Types.constrain(a, ty, bit(.bool), n.main_token);
            break :blk .{ .bool = a.tree.tokenTag(n.main_token) == .keyword_true };
        },
        else => return a.fail(.invalid_literal, n.main_token, "expected a scalar expression", .{}),
    };
    return a.emit(n.main_token, .{ .constant = value }, ty);
}

/// Aggregate parameters can be literals or module constants.
pub fn literalValue(a: *Analyzer, index: Ast.Node.Index) Error!?Value {
    if (Names.readOf(a, index)) |read| {
        const id = a.names.relations.get(try Names.resolveName(a, read.name)) orelse return null;
        if (read.arguments.len == 0 and a.decls.constants.contains(id)) return try a.constantValue(id);
        return null;
    }
    switch (a.tree.nodeTag(index)) {
        .integer, .float, .string => {},
        else => return null,
    }
    const ref = try lowerTerm(a, index);
    return a.builder.instructions.items[ref].data.constant;
}

pub fn dependency(a: *Analyzer, id: RelationId, negative: bool, token: Ast.TokenIndex) Allocator.Error!void {
    try a.builder.edges.append(a.scratch, .{ .from = a.lowering.relation, .to = id, .negative = negative, .token = token });
}

/// A reducer lowered inside a term, waiting for the innermost formula
/// that reads its result (`wrapPending`): `formula` defines `result`.
/// A term's result and the formula defining it, to quantify around the
/// formula that reads it. `floats`: a read, field access or cast,
/// quantified around the enclosing conjunction instead, through `and`,
/// up to a branch of `or`, a `not`, a quantifier or a reducer. Its
/// result is fresh, so this is the same as quantifying at the atom
/// (`exists` distributes over `and`); it joins the row with the
/// formula's other atoms.
/// `extra`: further results of the same formula, quantified with
/// `result` (the columns of a read of a composite key).
const Pending = struct {
    local: ?*const Local = null,
    formula: Ref,
    result: Ref,
    extra: []const Ref = &.{},
    token: Ast.TokenIndex,
    floats: bool = false,
    /// Compute once outside a guard and its negation. Duplicating nested
    /// guards here would expand the formula tree exponentially.
    total_conditional: bool = false,
    /// Can this projection lose a binding? A fallback is total only
    /// if its own reads yield a value for every missing key.
    may_drop: bool = false,
};

pub fn mayDrop(a: *const Analyzer, mark: usize) bool {
    for (a.lowering.pending.items[mark..]) |item| if (item.may_drop) return true;
    return false;
}

/// A local can share witnesses only within one pending formula. Save
/// the surrounding boundary until this formula has been wrapped.
pub fn enterPending(a: *Analyzer) usize {
    const previous = a.lowering.pending_base;
    a.lowering.pending_base = a.lowering.pending.items.len;
    return previous;
}

pub fn lowerPredicate(a: *Analyzer, index: Ast.Node.Index, negative: bool) Error!Ref {
    const base = enterPending(a);
    defer a.lowering.pending_base = base;
    const mark = a.lowering.pending_base;
    const formula = try lowerFormula(a, index, negative);
    return wrapPending(a, mark, formula);
}

/// An operand of `and`: like `lowerPredicate`, but floating results
/// stay pending for the formula around it, as `exists` distributes over
/// `and`. The variables a floating result reads are bound outside (only
/// quantifiers bind inside, and they wrap their own).
fn lowerOperand(a: *Analyzer, index: Ast.Node.Index, negative: bool) Error!Ref {
    const base = enterPending(a);
    defer a.lowering.pending_base = base;
    const mark = a.lowering.pending_base;
    const formula = try lowerFormula(a, index, negative);
    return wrapOperand(a, mark, formula, .join);
}

const OperandScope = enum { join, guard, guard_conjunct };

/// Compute the aggregate once, as in `let t = sum { ... }; if t > 0 ...`.
/// Only the comparison belongs inside the branch and its negation.
/// Ordinary reads must stay in the guard so absence selects `else`.
fn lowerGuard(a: *Analyzer, index: Ast.Node.Index, scope: OperandScope) Error!Ref {
    const n = a.tree.node(a.ungrouped(index));
    if (n.tag == .logical_and) return lowerTree(a, index, .guard, true);
    const base = enterPending(a);
    defer a.lowering.pending_base = base;
    const mark = a.lowering.pending_base;
    const formula = try lowerFormula(a, index, true);
    return wrapOperand(a, mark, formula, scope);
}

fn wrapOperand(a: *Analyzer, mark: usize, formula: Ref, scope: OperandScope) Error!Ref {
    // A sibling conjunct or a missing read can guard a partial operation
    // inside a conditional, even when both arms always supply a result.
    const share = scope == .guard and a.builder.instructions.items[formula].data != .logical_and and !mayDrop(a, mark);
    var floating: std.ArrayList(Pending) = .empty;
    var kept = mark;
    for (a.lowering.pending.items[mark..]) |pending| {
        // A cast or lookup can depend on a reducer witness. Keep it in
        // the same existential scope as the reducer that binds it.
        const carry = if (scope == .join) pending.floats and kept == mark else a.builder.instructions.items[pending.formula].data == .reduce or (share and pending.total_conditional and kept == mark);
        if (carry) {
            // The conditional itself floats through enclosing `and`s.
            // Its aggregate result must remain in scope wherever it goes.
            var lifted = pending;
            // Only some of a local's witnesses may float out of a
            // guard. They cannot stand for the whole expression there.
            lifted.local = null;
            lifted.floats = true;
            try floating.append(a.scratch, lifted);
        } else {
            a.lowering.pending.items[kept] = pending;
            kept += 1;
        }
    }
    a.lowering.pending.shrinkRetainingCapacity(kept);
    const wrapped = try wrapPending(a, mark, formula);
    try a.lowering.pending.appendSlice(a.scratch, floating.items);
    return wrapped;
}

/// `exists results { reducers and formula }` for the reducers lowered
/// since `mark`: a reducer in a term is computed around the innermost
/// formula that reads it, so `not p(sum { ... })` negates the call only.
pub fn wrapPending(a: *Analyzer, mark: usize, formula: Ref) Error!Ref {
    const wrapped = try withPending(a, mark, formula);
    a.lowering.pending.shrinkRetainingCapacity(mark);
    return wrapped;
}

pub fn withPending(a: *Analyzer, mark: usize, formula: Ref) Error!Ref {
    if (a.lowering.pending.items.len == mark) return formula;
    const pending = a.lowering.pending.items[mark..];
    var results: std.ArrayList(Ref) = .empty;
    for (pending) |item| {
        try results.append(a.gpa, item.result);
        try results.appendSlice(a.gpa, item.extra);
    }
    var body = formula;
    var i = pending.len;
    while (i != 0) {
        i -= 1;
        body = try a.emit(pending[i].token, .{ .logical_and = .{ .lhs = pending[i].formula, .rhs = body } }, null);
    }
    const token = pending[0].token;
    return a.emit(token, .{ .exists = .{ .variables = results.items, .body = body } }, null);
}

/// A fresh output of an objective or expectation can receive a reducer
/// directly. In source equalities both sides are ordinary terms: only Core
/// has the scope needed to distinguish a definition from a comparison.
pub fn lowerResult(a: *Analyzer, operand: Ast.Node.Index, output: Ref) Error!Ref {
    const mark = a.lowering.pending.items.len;
    const term = a.ungrouped(operand);
    const formula = if (a.tree.nodeTag(term) == .reducer)
        try reducers.lowerReducer(a, term, output, null)
    else
        try compare(a, .equal, a.tree.firstToken(operand), output, try lowerTerm(a, operand));
    return wrapPending(a, mark, formula);
}

/// The comparison `lhs tag rhs` of two terms.
pub fn lowerComparison(a: *Analyzer, tag: Ast.Node.Tag, token: Ast.TokenIndex, lhs_node: Ast.Node.Index, rhs_node: Ast.Node.Index) Error!Ref {
    const left = entity_analysis.compositeOf(a, lhs_node);
    const right = entity_analysis.compositeOf(a, rhs_node);
    if (left != null or right != null) {
        if (left != right) {
            const entity = (left orelse right).?;
            if (left != null and right != null) return a.fail(.type_mismatch, token, "a key of {s} is compared with a key of {s}", .{ a.entities.types.items[left.?].name, a.entities.types.items[right.?].name });
            return a.fail(.type_mismatch, token, "a key of {s} is {d} values and compares only with another key of {s}; compare a field, e.g. `x.{s}`", .{ a.entities.types.items[entity].name, a.entities.types.items[entity].width, a.entities.types.items[entity].name, entity_analysis.entityFields(a, entity)[a.entities.types.items[entity].key] });
        }
        const lhs = try entity_analysis.lowerComposite(a, lhs_node);
        const rhs = try entity_analysis.lowerComposite(a, rhs_node);
        return compareKeys(a, tag, token, lhs.parts, rhs.parts);
    }
    const lhs = try lowerTerm(a, lhs_node);
    const rhs = try lowerTerm(a, rhs_node);
    return compare(a, tag, token, lhs, rhs);
}

/// Two keys of an entity with a composite key, column by column: equal
/// when every column is, and ordered lexicographically.
fn compareKeys(a: *Analyzer, tag: Ast.Node.Tag, token: Ast.TokenIndex, lhs: []const Ref, rhs: []const Ref) Error!Ref {
    assert(lhs.len == rhs.len and lhs.len > 1);
    switch (tag) {
        .equal, .not_equal => {
            var result: ?Ref = null;
            for (lhs, rhs) |l, r| {
                const part = try compare(a, tag, token, l, r);
                result = if (result) |previous| try a.emit(token, if (tag == .equal) .{ .logical_and = .{ .lhs = previous, .rhs = part } } else .{ .logical_or = .{ .lhs = previous, .rhs = part } }, null) else part;
            }
            return result.?;
        },
        .less, .less_equal, .greater, .greater_equal => {
            // From the last column: `l0 < r0 or (l0 = r0 and rest)`,
            // where the last column compares with `tag` itself.
            const strict: Ast.Node.Tag = if (tag == .less or tag == .less_equal) .less else .greater;
            var i = lhs.len - 1;
            var result = try compare(a, tag, token, lhs[i], rhs[i]);
            while (i != 0) {
                i -= 1;
                const before = try compare(a, strict, token, lhs[i], rhs[i]);
                const same = try compare(a, .equal, token, lhs[i], rhs[i]);
                const then = try a.emit(token, .{ .logical_and = .{ .lhs = same, .rhs = result } }, null);
                result = try a.emit(token, .{ .logical_or = .{ .lhs = before, .rhs = then } }, null);
            }
            return result;
        },
        else => unreachable,
    }
}

fn compare(a: *Analyzer, tag: Ast.Node.Tag, token: Ast.TokenIndex, lhs: Ref, rhs: Ref) Error!Ref {
    try Types.unify(a, a.inference.inst_types.items[lhs].?, a.inference.inst_types.items[rhs].?, token);
    if (tag != .equal and tag != .not_equal) try Types.constrain(a, a.inference.inst_types.items[lhs].?, all_types & ~bit(.bool), token);
    const binary: Inst.Binary = .{ .lhs = lhs, .rhs = rhs };
    const data: Inst.Data = switch (tag) {
        .equal => .{ .equal = binary },
        .not_equal => .{ .not_equal = binary },
        .less => .{ .less = binary },
        .less_equal => .{ .less_equal = binary },
        .greater => .{ .greater = binary },
        .greater_equal => .{ .greater_equal = binary },
        else => unreachable,
    };
    return a.emit(token, data, null);
}

/// `x >= std::math::abs(e)` is `x >= e and x >= -e`, `x >= max(a, b)` is
/// `x >= a and x >= b`, and `x <= min(a, b)` is `x <= a and x <= b`
/// (either way round): the same for data, and linear where the function
/// of a decision value is not. Null for any other comparison.
fn functionBound(a: *Analyzer, n: Ast.Node) Error!?Ref {
    if (n.tag != .greater_equal and n.tag != .less_equal) return null;
    const larger = n.data.node_and_node[@intFromBool(n.tag == .less_equal)];
    const smaller = n.data.node_and_node[@intFromBool(n.tag == .greater_equal)];
    for ([_]bool{ true, false }) |upper| {
        const read = Names.readOf(a, a.ungrouped(if (upper) smaller else larger)) orelse continue;
        const function = builtinFunction(try Names.resolveName(a, read.name)) orelse continue;
        if (function != (if (upper) types.Builtin.max else types.Builtin.min) and !(upper and function == .abs)) continue;
        if (read.arguments.len != function.arity().?) continue;
        const bound = try lowerTerm(a, if (upper) larger else smaller);
        const bound_type = a.inference.inst_types.items[bound].?;
        var formula: ?Ref = null;
        for (read.arguments) |argument| {
            const input = try lowerTerm(a, argument);
            var part = try compare(a, if (upper) .greater_equal else .less_equal, n.main_token, bound, input);
            if (function == .abs) {
                // Negation needs a signed type.
                try Types.constrain(a, bound_type, bit(.i32) | bit(.i64) | bit(.f32) | bit(.f64), n.main_token);
                const zero = try a.emit(n.main_token, .{ .constant = .{ .u64 = 0 } }, bound_type);
                const negated = try a.emit(n.main_token, .{ .subtract = .{ .lhs = zero, .rhs = input } }, bound_type);
                const other = try compare(a, .greater_equal, n.main_token, bound, negated);
                part = try a.emit(n.main_token, .{ .logical_and = .{ .lhs = part, .rhs = other } }, null);
            }
            formula = if (formula) |so_far| try a.emit(n.main_token, .{ .logical_and = .{ .lhs = so_far, .rhs = part } }, null) else part;
        }
        return formula;
    }
    return null;
}

fn membershipTerms(a: *Analyzer, token: Ast.TokenIndex, target: Ast.Node.Index, nodes: []const Ast.Node.Index, negative: bool) Error!Ref {
    const whole = for (nodes) |node| {
        if (entity_analysis.compositeOf(a, node) != null) break true;
    } else false;
    const layout = try entity_analysis.matchParams(a, target, nodes.len, whole);
    var values: std.ArrayList(Ref) = try .initCapacity(a.scratch, nodes.len);
    var computed: std.ArrayList(Ref) = .empty;
    var temporaries: std.ArrayList(Ref) = .empty;
    for (nodes, 0..) |node, i| {
        var expected = if (layout) |list| list[i].entity else no_entity;
        // An entity's own key may be passed whole before its fields.
        const given = entity_analysis.compositeOf(a, node);
        if (i == 0 and layout == null and given != null and a.tree.nodeTag(target) == .relation_name) {
            if (a.names.relations.get(try Names.resolveName(a, target))) |id| {
                if (entity_analysis.entityOf(a, id)) |entity| expected = entity;
            }
        }
        if (isAnything(a, node)) {
            const width = if (expected == no_entity) 1 else a.entities.types.items[expected].width;
            for (0..width) |_| {
                const witness = (try anonymous(a, node, try Types.newType(a))).?;
                try temporaries.append(a.gpa, witness);
                try values.append(a.scratch, witness);
            }
            continue;
        }
        if (given != null or expected != no_entity) {
            if (given != expected) {
                const name = a.tree.tokenSlice(a.tree.nodeMainToken(target));
                if (expected == no_entity) return a.fail(.type_mismatch, a.tree.firstToken(node), "this is a key of {s}, but '{s}' does not hold keys of {s} here", .{ a.entities.types.items[given.?].name, name, a.entities.types.items[given.?].name });
                if (given == null) return a.fail(.type_mismatch, a.tree.firstToken(node), "'{s}' holds keys of {s} here, which are {d} values: bind a variable of {s} (`x in {s}`), or one variable per column", .{ name, a.entities.types.items[expected].name, a.entities.types.items[expected].width, a.entities.types.items[expected].name, name });
                return a.fail(.type_mismatch, a.tree.firstToken(node), "this is a key of {s}, but '{s}' holds keys of {s} here", .{ a.entities.types.items[given.?].name, name, a.entities.types.items[expected].name });
            }
            try values.appendSlice(a.scratch, (try entity_analysis.lowerComposite(a, node)).parts);
            continue;
        }
        var value = try lowerTerm(a, node);
        if (!safety.isVariable(a, value) and a.builder.instructions.items[value].data != .constant) {
            const expression = value;
            value = try a.emit(token, .{ .variable = "$arithmetic" }, a.inference.inst_types.items[expression].?);
            try temporaries.append(a.gpa, value);
            try computed.append(a.scratch, try a.emit(token, .{ .equal = .{ .lhs = value, .rhs = expression } }, null));
        }
        try values.append(a.scratch, value);
    }
    var result = try a.membership(target, values.items, negative);
    for (computed.items) |equation| result = try a.emit(token, .{ .logical_and = .{ .lhs = result, .rhs = equation } }, null);
    if (temporaries.items.len == 0) return result;
    return a.emit(token, .{ .exists = .{ .variables = temporaries.items, .body = result } }, null);
}

fn lowerFormula(a: *Analyzer, root: Ast.Node.Index, negative: bool) Error!Ref {
    const index = a.ungrouped(root);
    const n = a.tree.node(index);
    switch (a.names.tags[index]) {
        .is_true, .read, .identifier => {
            const value = if (n.tag == .is_true) n.data.node else index;
            const inner = a.ungrouped(value);
            const operand = a.tree.node(inner);
            if (operand.tag == .identifier) if (identifierBinding(a, operand)) |binding| {
                if (binding.formula) {
                    const shift = try binding.local.?.predicate(a, negative, n.main_token);
                    return shift.map(binding.ref);
                }
            };
            const lhs = try lowerTerm(a, value);
            const ty = try Types.newType(a);
            try Types.constrain(a, ty, bit(.bool), n.main_token);
            const rhs = try a.emit(n.main_token, .{ .constant = .{ .bool = true } }, ty);
            return compare(a, .equal, n.main_token, lhs, rhs);
        },
        .block => {
            const top = a.lowering.bindings.items.len;
            defer a.lowering.bindings.shrinkRetainingCapacity(top);
            try lowerLocals(a, n.data.block.items);
            return lowerFormula(a, n.data.block.body, negative);
        },
        .external => {
            const external = n.data.external;
            const table_ref = try lowerTerm(a, external.table);
            const table = a.builder.instructions.items[table_ref].data.constant.string;
            const table_token = a.tree.nodeMainToken(external.table);
            if (table.len == 0) return a.fail(.invalid_literal, n.main_token, "external table name must not be empty", .{});
            const schema: ?[]const Catalog.Column = if (a.options.catalog) |catalog| switch (try catalog.resolve(a.scratch, table)) {
                .columns => |cols| cols,
                .failure => |failure| return a.fail(switch (failure.kind) {
                    .invalid_name => .invalid_literal,
                    .unknown_table => .unknown_table,
                    .catalog_error => .catalog_error,
                }, table_token, "{s}", .{failure.message}),
            } else null;
            const terms = a.tree.span(external.arguments);
            if (schema) |source_columns| if (source_columns.len != terms.len)
                return a.fail(.arity_mismatch, table_token, "'{s}' has {d} column{s}; the reference lists {d}", .{ table, source_columns.len, if (source_columns.len == 1) "" else "s", terms.len });
            var read: usize = 0;
            for (terms) |term| read += @intFromBool(!isAnything(a, term));
            const columns = try a.gpa.alloc(u32, read);
            const arguments = try a.gpa.alloc(Ref, read);
            try a.inference.external_columns.ensureUnusedCapacity(a.scratch, read);
            var next: usize = 0;
            for (terms, 0..) |term, i| {
                if (isAnything(a, term)) continue;
                const token = a.tree.nodeMainToken(term);
                const source: ?Type = if (schema) |source_columns| switch (source_columns[i].kind) {
                    .typed => |source| source,
                    .text => null,
                    .unsupported => return a.fail(.unsupported_column_type, token, "column {d} of '{s}' ({s}) has unsupported source type {s}", .{ i + 1, table, source_columns[i].name, source_columns[i].type_name }),
                    .missing => return a.fail(.unknown_column, token, "column {d} of '{s}' is not in this run's input snapshot (expressions read only the columns the model read)", .{ i + 1, table }),
                } else null;
                if (schema) |source_columns| try lookups.checkColumnOrder(a, table, source_columns, term, i);
                const value = try lowerTerm(a, term);
                a.inference.external_columns.appendAssumeCapacity(.{
                    .type_var = a.inference.inst_types.items[value].?,
                    .source = source,
                    .source_name = if (schema) |source_columns| source_columns[i].name else "",
                    .source_type_name = if (schema) |source_columns| source_columns[i].type_name else "",
                    .table = table,
                    .column = @intCast(i),
                    .token = token,
                });
                columns[next] = @intCast(i);
                arguments[next] = value;
                next += 1;
            }
            assert(next == read);
            return a.emit(n.main_token, .{ .external = .{ .table = table, .width = @intCast(terms.len), .columns = columns, .arguments = arguments } }, null);
        },
        // Parentheses group; floating results pass through them.
        .range_binding => {
            const match = a.tree.fullMembership(index).?;
            return membershipTerms(a, n.main_token, match.name, match.arguments, negative);
        },
        .call => {
            const call = a.tree.fullCall(index).?;
            if (localNameBinding(a, call.name)) |binding| {
                if (binding.domain != null or binding.domain_source != null)
                    return a.fail(.type_mismatch, n.main_token, "'{s}' is a local domain, not a function; use `in`", .{binding.name});
                if (binding.formula) return a.fail(.type_mismatch, n.main_token, "'{s}' is a formula; use its name without parentheses", .{binding.name});
            }
            const name = try Names.resolveName(a, call.name);
            if (isStandard(name)) {
                if (stringFunction(name)) |function| {
                    try a.checkArity(2, call.arguments.len, n.main_token);
                    const lhs = try lowerTerm(a, call.arguments[0]);
                    const rhs = try lowerTerm(a, call.arguments[1]);
                    try Types.constrain(a, a.inference.inst_types.items[lhs].?, bit(.string), n.main_token);
                    try Types.constrain(a, a.inference.inst_types.items[rhs].?, bit(.string), n.main_token);
                    const ty = try Types.newType(a);
                    try Types.constrain(a, ty, bit(.bool), n.main_token);
                    const expression = try a.emit(n.main_token, .{ .string_match = .{ .function = function, .lhs = lhs, .rhs = rhs } }, ty);
                    const value = try a.emit(n.main_token, .{ .constant = .{ .bool = true } }, ty);
                    return a.emit(n.main_token, .{ .equal = .{ .lhs = expression, .rhs = value } }, null);
                }
                return a.fail(.unknown_builtin, n.main_token, "unknown builtin '{s}'", .{name});
            }
            _ = try Names.referencedRelation(a, call.name);
            return a.fail(.invalid_declaration, n.main_token, "'{s}' is a relation, not a function; match its keys or a full row with `in`", .{name});
        },
        .logical_not => {
            const old = a.lowering.bounds_forbidden;
            a.lowering.bounds_forbidden = true;
            defer a.lowering.bounds_forbidden = old;
            // Reads, fields and casts stay inside the negation, scoped at
            // the comparison or call that reads them: `not cap[m] > 0.0`
            // is `not exists c { cap(m, c) and c > 0.0 }`, so `not` is
            // classical (`a implies b` is `not a or b`, De Morgan holds)
            // and holds for a key without the row.
            // One negation for odd chains, two for even chains. Keeping
            // the double negation matters: it cannot bind an outer variable.
            var child = a.ungrouped(n.data.node);
            const second = a.tree.nodeMainToken(child);
            var odd = true;
            while (a.names.tags[child] == .logical_not) {
                odd = !odd;
                child = a.ungrouped(a.tree.nodeData(child).node);
            }
            var operand = try lowerPredicate(a, child, negative != odd);
            if (!odd) operand = try a.emit(second, .{ .logical_not = operand }, null);
            return a.emit(n.main_token, .{ .logical_not = operand }, null);
        },
        .logical_and, .logical_or => {
            const old = a.lowering.bounds_forbidden;
            a.lowering.bounds_forbidden = old or n.tag == .logical_or;
            defer a.lowering.bounds_forbidden = old;
            // A field read belongs to its own branch of `or`: the other
            // branch holds for keys without that row. Under `and` it
            // floats on to the formula around the conjunction.
            return if (n.tag == .logical_or) lowerTree(a, index, .disjunction, negative) else lowerTree(a, index, .conjunction, negative);
        },
        .exists, .forall => {
            const old = a.lowering.bounds_forbidden;
            a.lowering.bounds_forbidden = old or n.tag == .forall;
            defer a.lowering.bounds_forbidden = old;
            const q = a.tree.fullQuantifier(index).?;
            const top = a.lowering.bindings.items.len;
            defer {
                assert(a.lowering.bindings.items.len >= top);
                a.lowering.bindings.shrinkRetainingCapacity(top);
            }
            const variables = try declareBinders(a, q.variables, q.relation, top);
            // A unary relation, a range or an entity is the domain of a
            // `forall` instruction; `in` over keys or several columns
            // selects like a filter.
            const direct = if (q.relation) |relation_node| unary: {
                if (a.tree.nodeTag(relation_node) == .comprehension or localDomain(a, relation_node) != null) break :unary false;
                const named = try Names.referencedRelation(a, domainSource(a, relation_node));
                break :unary variables.len == 1 and (entity_analysis.isEntity(a, named) or a.inference.columns.items[named].len == 1);
            } else false;
            if (n.tag == .exists) {
                // `exists x in r where f { b }` is `exists x { x in r and f and b }`.
                var body: ?Ref = null;
                if (q.relation) |relation_node| body = try a.membership(relation_node, variables, negative);
                for ([_]?Ast.Node.Index{ q.filter, q.body }) |part| if (part) |node| {
                    const lowered = try lowerPredicate(a, node, negative);
                    body = if (body) |lhs| try a.emit(n.main_token, .{ .logical_and = .{ .lhs = lhs, .rhs = lowered } }, null) else lowered;
                };
                assert(a.lowering.bindings.items.len == top + q.variables.len);
                return a.emit(n.main_token, .{ .exists = .{ .variables = variables, .body = body.? } }, null);
            }
            if (!direct or q.filter != null) {
                // `forall v where d { b }` is `not exists v { d and not b }`.
                // The body keeps its field reads: an instance without
                // the row does not satisfy it.
                var selected: ?Ref = if (q.relation) |relation_node| try a.membership(relation_node, variables, !negative) else null;
                if (q.filter) |filter| {
                    const lowered = try lowerPredicate(a, filter, !negative);
                    selected = if (selected) |lhs| try a.emit(n.main_token, .{ .logical_and = .{ .lhs = lhs, .rhs = lowered } }, null) else lowered;
                }
                const holds = try lowerPredicate(a, q.body, negative);
                const fails = try a.emit(n.main_token, .{ .logical_not = holds }, null);
                const counterexample = try a.emit(n.main_token, .{ .logical_and = .{ .lhs = selected.?, .rhs = fails } }, null);
                const found = try a.emit(n.main_token, .{ .exists = .{ .variables = variables, .body = counterexample } }, null);
                return a.emit(n.main_token, .{ .logical_not = found }, null);
            }
            // A unary relation, a range or an entity, unfiltered.
            const relation_node = q.relation.?;
            const named = try Names.referencedRelation(a, domainSource(a, relation_node));
            const id = if (entity_analysis.isEntity(a, named)) entity_analysis.keysOf(a, named).? else named;
            try a.checkArity(1, a.inference.columns.items[id].len, a.tree.nodeMainToken(relation_node));
            try Types.unify(a, a.inference.inst_types.items[variables[0]].?, a.inference.columns.items[id][0], n.main_token);
            // forall is antitone in its domain, monotone in its body.
            try dependency(a, id, !negative, a.tree.nodeMainToken(relation_node));
            const body = try lowerPredicate(a, q.body, negative);
            assert(a.lowering.bindings.items.len == top + q.variables.len);
            return a.emit(n.main_token, .{ .forall = .{ .variable = variables[0], .relation = id, .body = body } }, null);
        },
        .implies => {
            // `a implies b` is `not a or b`. Leading an expectation or a
            // requirement it selects instances instead (`lowerCheck`),
            // which holds for the same assignments.
            const old = a.lowering.bounds_forbidden;
            a.lowering.bounds_forbidden = true;
            defer a.lowering.bounds_forbidden = old;
            const antecedent = try lowerPredicate(a, n.data.node_and_node[0], !negative);
            const fails = try a.emit(n.main_token, .{ .logical_not = antecedent }, null);
            const consequent = try lowerPredicate(a, n.data.node_and_node[1], negative);
            return a.emit(n.main_token, .{ .logical_or = .{ .lhs = fails, .rhs = consequent } }, null);
        },
        .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => {
            const operands = n.data.node_and_node;
            const left = a.decisionOperand(operands[0]);
            const right = a.decisionOperand(operands[1]);
            if (left orelse right) |decision| {
                if (a.lowering.bounds_forbidden or (left != null and right != null) or
                    (n.tag != .equal and n.tag != .less_equal and n.tag != .greater_equal))
                    return a.fail(.invalid_declaration, n.main_token, "a `choose` body bounds its decisions with `=`, `<=` or `>=` comparisons against data, joined by `and`; state other conditions in a `require`", .{});
                const expr = a.ungrouped(operands[@intFromBool(left != null)]);
                const endpoint = endpoint: {
                    if (a.tree.nodeTag(expr) == .field_default and n.tag != .equal) {
                        const pair = a.tree.nodeData(expr).node_and_node;
                        const fallback = a.tree.node(pair[1]);
                        if (fallback.tag == .identifier and std.mem.eql(u8, a.tree.tokenSlice(fallback.main_token), "unbounded") and identifierBinding(a, fallback) == null and !Names.isRead(a, pair[1]))
                            break :endpoint try defaultedTerm(a, n.main_token, pair[0], null, decision);
                    }
                    break :endpoint try lowerTerm(a, expr);
                };
                const ty = a.inference.inst_types.items[endpoint].?;
                try Types.constrain(a, ty, numeric_types, n.main_token);
                // A fresh, free output carries the endpoint out of any enclosing exists.
                const value = try a.emit(n.main_token, .{ .variable = "$bound" }, ty);
                try a.lowering.decision_bounds.append(a.scratch, .{
                    .decision = decision,
                    .side = if (n.tag == .equal) .fixed else if ((n.tag == .greater_equal) == (left != null)) .lower else .upper,
                    .value = value,
                });
                return a.emit(n.main_token, .{ .equal = .{ .lhs = value, .rhs = endpoint } }, null);
            }
            if (try functionBound(a, n)) |formula| return formula;
            return lowerComparison(a, n.tag, n.main_token, n.data.node_and_node[0], n.data.node_and_node[1]);
        },
        else => return a.fail(.invalid_literal, n.main_token, "expected a predicate or comparison", .{}),
    }
}

pub fn freeVariables(a: *Analyzer, ref: Ref, used: RefMask) Allocator.Error!void {
    switch (a.builder.instructions.items[ref].data) {
        .math => |math| try freeVariables(a, math.input, used),
        .convert => |conv| try freeVariables(a, conv.input, used),
        .builtin => |b| for (b.inputs) |input| try freeVariables(a, input, used),
        .string_match => |s| {
            try freeVariables(a, s.lhs, used);
            try freeVariables(a, s.rhs, used);
        },
        .arg, .variable => used.set(ref, true),
        .call => |call| for (call.arguments) |arg| {
            try freeVariables(a, arg, used);
        },
        .external => |external| for (external.arguments) |arg| {
            try freeVariables(a, arg, used);
        },
        .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .logical_and, .logical_or => |b| {
            try freeVariables(a, b.lhs, used);
            try freeVariables(a, b.rhs, used);
        },
        .logical_not => |r| try freeVariables(a, r, used),
        .exists => |q| {
            try freeVariables(a, q.body, used);
            for (q.variables) |v| used.set(v, false);
        },
        .forall => |q| {
            try freeVariables(a, q.body, used);
            used.set(q.variable, false);
        },
        .reduce => |r| {
            for (r.groups) |v| used.set(v, true);
            for (r.aggregates) |agg| used.set(agg.result, true);
        },
        else => {},
    }
}
