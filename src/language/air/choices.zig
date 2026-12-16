//! Finite entity choices: declare the public view, shape its candidate family and lower exactly-one constraints.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const RefMask = @import("../RefMask.zig");
const Analyzer = @import("Analyzer.zig");
const Lowering = @import("Lowering.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const change_analysis = @import("changes.zig");
const requirements = @import("checks.zig");
const entity_analysis = @import("entities.zig");
const lookups = @import("reads.zig");
const assert = std.debug.assert;
const Error = Analyzer.Error;
const TypeVar = Types.TypeVar;
const no_entity = Analyzer.no_entity;
const Declaration = Names.Declaration;
const bit = Types.bit;
const RangedParam = Analyzer.RangedParam;
const Aggregate = Air.Aggregate;
const DecisionType = Air.DecisionType;
const Ref = Air.Ref;
const RelationId = Air.RelationId;
const Type = Air.Type;

pub const State = struct {
    declarations: std.ArrayList(Choice) = .empty,
    /// Direct choices and whole-tuple forwarders share one selection.
    selections: []?RelationId = &.{},
};

pub fn aliasSavedChoices(a: *Analyzer) Error!void {
    for (a.mode.skippedDecisions()) |entry| {
        const def = a.tree.fullDefinition(entry.node).?;
        if (!entityChoice(a, def)) continue;
        a.names.scope = entry.scope;
        const view = a.names.relations.get(try Names.headName(a, def.name)) orelse continue;
        // The saved scan has flattened scalar columns. Field reads use
        // the original logical head, including composite result names.
        a.decls.heads.items[view].parameters = try choiceParameters(a, def);
        if (std.mem.cutPrefix(u8, a.builder.relations.items[view].name, "model::")) |name| {
            const alias = try std.fmt.allocPrint(a.gpa, "solution::{s}::value", .{name});
            try a.names.relations.put(a.scratch, alias, view);
        }
    }
}

pub fn validateChoices(a: *Analyzer) Error!void {
    for (a.choices.declarations.items) |choice| {
        a.names.scope = choice.entry.scope;
        for (a.tree.fullDefinition(choice.entry.node).?.decisions) |param| {
            const ty = a.tree.nodeData(param).binding.value;
            if (entity_analysis.findEntity(a, entity_analysis.typeText(a, ty)) == null)
                return a.fail(.invalid_declaration, a.tree.nodeMainToken(ty), "unknown choice result type '{s}'; expected an entity, binary, integer, or continuous", .{entity_analysis.typeText(a, ty)});
        }
    }
}

/// Analyzer-only links between a source declaration and its AIR relations.
pub const Choice = struct {
    entry: Declaration,
    view: RelationId,
    bits: RelationId,
    one: RelationId,
    domain: ?RelationId,
};

pub fn entityChoice(a: *const Analyzer, def: Ast.full.Definition) bool {
    if (def.kind != .choose_decl) return false;
    for (def.decisions) |binding| {
        const ty = a.tree.nodeData(binding).binding.value;
        const name = a.tree.tokenSlice(a.tree.nodeMainToken(ty));
        if (std.meta.stringToEnum(DecisionType, name) != null or std.meta.stringToEnum(Type, name) != null) return false;
    }
    return true;
}

// The parser stores decision names in the head and their typed bindings
// separately. Candidate rows need the bindings for entity layout and ranges.
fn choiceParameters(a: *Analyzer, def: Ast.full.Definition) ![]const Ast.Node.Index {
    const params = try a.scratch.dupe(Ast.Node.Index, def.parameters);
    @memcpy(params[params.len - def.decisions.len ..], def.decisions);
    return params;
}

pub fn declareChoice(a: *Analyzer, entry: Declaration, def: Ast.full.Definition, name: []const u8) Error!usize {
    const count = def.parameters.len - def.decisions.len;
    const keys = try a.gpa.alloc(u32, count);
    for (keys, 0..) |*key, i| key.* = @intCast(i);
    const cols = try a.scratch.alloc(TypeVar, def.parameters.len);
    for (cols) |*col| col.* = try Types.newType(a);
    const view: RelationId = @intCast(a.builder.relations.items.len);
    try a.names.relations.put(a.scratch, name, view);
    try a.addRelation(cols, .{ .name = name, .columns = &.{}, .key = if (count == 0) .{ .prefix = 0 } else .{ .columns = keys } });
    try a.decls.noteHead(a.scratch, view, try choiceParameters(a, def));

    // Only the public view participates in source name resolution.
    const bits: RelationId = @intCast(a.builder.relations.items.len);
    try a.addRelation(&.{}, .{
        .name = try std.fmt.allocPrint(a.gpa, "{s}$bits", .{name}),
        .columns = &.{},
        .kind = .{ .variable = .{ .key_count = 0, .decisions = &.{.binary} } },
        .metadata = .{ .role = .{ .choice_member = view } },
    });
    a.builder.relations.items[view].metadata.role = .{ .choice_view = bits };
    const one: RelationId = @intCast(a.builder.relations.items.len);
    const requirement = try std.fmt.allocPrint(a.gpa, "{s}$one", .{name});
    try a.addRelation(cols[0..count], .{ .name = requirement, .columns = &.{}, .kind = .requirement, .metadata = .{ .role = .{ .choice_member = view } } });
    const domain: ?RelationId = if (count == 0) null else @intCast(a.builder.relations.items.len);
    if (domain != null) try requirements.declareInstances(a, requirement, cols[0..count]);
    try a.choices.declarations.append(a.scratch, .{ .entry = entry, .view = view, .bits = bits, .one = one, .domain = domain });
    return a.choices.declarations.items.len - 1;
}

// Share type variables with the view after composite keys have expanded.
pub fn shapeChoice(a: *Analyzer, choice: Choice) Error!void {
    const row = a.inference.columns.items[choice.view];
    const keys = a.builder.relations.items[choice.view].key.declared().len;
    const cols = try a.scratch.alloc(TypeVar, row.len + 1);
    @memcpy(cols[0..row.len], row);
    cols[row.len] = try Types.newType(a);
    try Types.constrain(a, cols[row.len], bit(.f64), a.tree.nodeMainToken(choice.entry.node));
    a.inference.columns.items[choice.bits] = cols;
    a.builder.relations.items[choice.bits].kind.variable.key_count = row.len;
    a.inference.columns.items[choice.one] = row[0..keys];
    if (choice.domain) |domain| a.inference.columns.items[domain] = row[0..keys];
}

pub fn lowerChoice(a: *Analyzer, choice: Choice) Error!void {
    const token = a.tree.nodeMainToken(choice.entry.node);
    var def = a.tree.fullDefinition(choice.entry.node).?;
    def.parameters = a.decls.heads.items[choice.view].parameters;
    const columns = a.inference.columns.items[choice.bits];
    const width = columns.len - 1;
    const ty = columns[width];
    const keys = a.builder.relations.items[choice.view].key.declared();
    const exact = def.domain_checks[0] != 0;

    // One binary per surviving tuple, with all candidate entities in
    // scope in the predicate. Only the final binary is a decision value.
    a.beginDefinition(choice.bits);
    const row = try a.gpa.alloc(Ref, columns.len);
    var ranged: std.ArrayList(RangedParam) = .empty;
    try a.lowerHead(def, token, choice.view, choice.view, row[0..width], &ranged);
    row[width] = try a.emit(token, .{ .arg = "value" }, ty);
    var predicate = if (exact) try Lowering.lowerPredicate(a, a.tree.nodeData(def.domain_checks[0]).forall.filter, false) else try a.emit(token, .unit, null);
    if (def.body) |body| {
        a.lowering.body_tokens = .{ a.tree.firstToken(body), a.tree.lastToken(body) };
        const filter = try Lowering.lowerPredicate(a, body, false);
        predicate = if (exact) try a.emit(token, .{ .logical_and = .{ .lhs = predicate, .rhs = filter } }, null) else filter;
    }
    predicate = try a.rangeHeads(def, choice.view, row[0..width], ranged.items, predicate);
    try a.finishDefinition(row, &.{}, predicate);

    a.beginDefinition(choice.view);
    const params = try a.gpa.alloc(Ref, width);
    for (params, row[0..width], columns[0..width]) |*param, arg, col| param.* = try a.emit(token, a.builder.instructions.items[arg].data, col);
    const selected = try rowCall(a, choice.view, params, false, token);
    try a.finishDefinition(params, &.{}, selected);

    // Explicit domains require an instance even when no tuple survives.
    // Inferred domains project just the keys of surviving candidates.
    if (choice.domain) |domain| {
        a.beginDefinition(domain);
        const group = try a.gpa.alloc(Ref, keys.len);
        var head = def;
        head.parameters = def.parameters[0 .. def.parameters.len - def.decisions.len];
        ranged.clearRetainingCapacity();
        try a.lowerHead(head, token, choice.view, choice.view, group, &ranged);
        const instances = if (exact)
            try Lowering.lowerPredicate(a, a.tree.nodeData(def.domain_checks[0]).forall.filter, false)
        else
            try a.membership(def.name, group, false);
        try a.finishDefinition(group, &.{}, instances);
    }

    a.beginDefinition(choice.one);
    const args = try a.gpa.alloc(Ref, columns.len);
    const group = args[0..keys.len];
    const names = try a.gpa.alloc([]const u8, group.len);
    for (group, names, row[0..group.len], columns[0..group.len]) |*arg, *name, original, col| {
        name.* = a.builder.instructions.items[original].data.arg;
        arg.* = try a.emit(token, .{ .arg = name.* }, col);
    }
    a.builder.relations.items[choice.one].metadata.names = names;
    const instance = if (choice.domain) |domain| try a.deltaCall(domain, group, false, token) else null;
    const locals = args[group.len..];
    for (locals, columns[group.len..]) |*arg, col| arg.* = try a.emit(token, .{ .variable = "$candidate" }, col);
    const input = try a.deltaCall(choice.bits, args, true, token);
    const total = try a.emit(token, .{ .variable = "$sum" }, ty);
    const aggregates = try a.gpa.dupe(Aggregate, &.{.{ .kind = .sum, .arguments = locals, .result = total, .location = a.locations[token] }});
    const sum = try a.emit(token, .{ .reduce = .{ .input = input, .post = null, .groups = group, .locals = locals, .aggregates = aggregates } }, null);
    const one = try a.emit(token, .{ .constant = .{ .f64 = 1 } }, ty);
    const equal = try a.emit(token, .{ .equal = .{ .lhs = total, .rhs = one } }, null);
    const both = try a.emit(token, .{ .logical_and = .{ .lhs = sum, .rhs = equal } }, null);
    const constraint = try a.emit(token, .{ .exists = .{ .variables = try a.gpa.dupe(Ref, &.{total}), .body = both } }, null);
    const body = if (instance) |member| try a.emit(token, .{ .logical_and = .{ .lhs = member, .rhs = constraint } }, null) else constraint;
    try a.finishDefinition(group, &.{}, body);
}

pub fn selection(a: *const Analyzer, id: RelationId) ?RelationId {
    return if (id < a.choices.selections.len) a.choices.selections[id] else null;
}

pub fn findSelections(a: *Analyzer) Error!void {
    if (a.choices.declarations.items.len == 0) return;
    a.choices.selections = try a.scratch.alloc(?RelationId, a.builder.relations.items.len);
    for (a.builder.relations.items, a.choices.selections) |signature, *bits| bits.* = signature.choiceBits();
    const seen = try a.scratch.alloc(bool, a.choices.selections.len);
    @memset(seen, false);
    const forwards = try a.scratch.alloc(?RelationId, a.choices.selections.len);
    @memset(forwards, null);
    for (a.decls.entries.items) |entry| {
        const def = a.tree.fullDefinition(entry.node).?;
        if (def.kind != .definition) continue;
        a.names.scope = entry.scope;
        const id = try Names.relation(a, def.name);
        if (seen[id]) {
            // A union is not a transparent forwarding definition.
            forwards[id] = null;
            continue;
        }
        seen[id] = true;
        if (selection(a, id) != null or change_analysis.findDelta(a, id) != null or def.headless) continue;
        const body = a.ungrouped(def.body orelse continue);
        const args = try a.scratch.alloc(Ast.Node.Index, def.parameters.len);
        const target = if (a.tree.fullMembership(body)) |call| blk: {
            if (a.tree.nodeTag(call.name) != .relation_name) continue;
            if (args.len != call.arguments.len) continue;
            @memcpy(args, call.arguments);
            break :blk call.name;
        } else if (a.tree.nodeTag(body) == .equal) blk: {
            // `define f(j in Job) -> Machine { assigned[j] }` and
            // `define f(j: Job, m: Machine) { assigned[j] = m }`.
            const pair = a.tree.nodeData(body).node_and_node;
            const side: usize = if (Names.isRead(a, pair[0])) 0 else 1;
            const read = Names.readOf(a, pair[side]) orelse continue;
            if (args.len != read.arguments.len + 1) continue;
            @memcpy(args[0..read.arguments.len], read.arguments);
            args[args.len - 1] = pair[1 - side];
            break :blk read.name;
        } else continue;
        const callee = a.names.relations.get(try Names.resolveName(a, target)) orelse continue;
        if (a.inference.columns.items[id].len != a.inference.columns.items[callee].len) continue;
        for (args, def.parameters) |arg, marked| {
            const p = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
            const variable = if (a.tree.nodeTag(p) == .typed_binding) a.tree.nodeData(p).binding.name else p;
            if (variable == arg) continue;
            if (a.tree.nodeTag(arg) != .identifier or !std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(variable)), a.tree.tokenSlice(a.tree.nodeMainToken(arg)))) break;
        } else forwards[id] = callee;
    }
    var changed = true;
    while (changed) {
        changed = false;
        for (forwards, a.choices.selections) |target, *bits| {
            if (bits.* != null) continue;
            bits.* = selection(a, target orelse continue) orelse continue;
            changed = true;
        }
    }
}

/// A chosen row is a candidate whose bit is set. In a solution the
/// public view is ordinary data; during grounding keep the comparison
/// in its consumer, where it can become a constraint or a sum weight.
pub fn rowCall(a: *Analyzer, id: RelationId, args: []const Ref, negative: bool, token: Ast.TokenIndex) Error!Ref {
    if (selection(a, id)) |bits| {
        const ty = a.inference.columns.items[bits][args.len];
        const one = try a.emit(token, .{ .constant = .{ .f64 = 1 } }, ty);
        const all = try a.gpa.alloc(Ref, args.len + 1);
        @memcpy(all[0..args.len], args);
        all[args.len] = one;
        try Lowering.dependency(a, bits, negative, token);
        const ref = try a.emit(token, .{ .call = .{ .relation = bits, .arguments = all } }, null);
        a.builder.instructions.items[ref].choice_test = true;
        return ref;
    }
    try Lowering.dependency(a, id, negative, token);
    return a.emit(token, .{ .call = .{ .relation = id, .arguments = args } }, null);
}

/// Only one selection can be multiplied into an affine contribution.
/// Leave other filters relational: they may be used only after solving.
pub fn selectionCount(a: *const Analyzer, ref: Ref) usize {
    const inst = a.builder.instructions.items[ref];
    return switch (inst.data) {
        .logical_and => |pair| selectionCount(a, pair.lhs) + selectionCount(a, pair.rhs),
        .exists => |q| selectionCount(a, q.body),
        else => @intFromBool(inst.choice_test),
    };
}

/// In a positive conjunct of a sum, a choice test filters candidates
/// by data and weights each surviving contribution by the selected bit.
/// Lift read witnesses into the reduction; user quantifiers, negation and
/// disjunction keep their original semantics and eligibility checks.
pub fn weightSelection(a: *Analyzer, ref: Ref, locals: *std.ArrayList(Ref)) Error!?Ref {
    const inst = a.builder.instructions.items[ref];
    switch (inst.data) {
        .logical_and => |pair| {
            const left = try weightSelection(a, pair.lhs, locals);
            const right = try weightSelection(a, pair.rhs, locals);
            assert(left == null or right == null);
            return left orelse right;
        },
        .exists => |q| {
            for (q.variables) |v| {
                const data = a.builder.instructions.items[v].data;
                if (data != .variable or !(std.mem.eql(u8, data.variable, "$read") or std.mem.eql(u8, data.variable, "_"))) return null;
            }
            const weight = try weightSelection(a, q.body, locals) orelse return null;
            try locals.appendSlice(a.gpa, q.variables);
            a.builder.instructions.items[ref] = a.builder.instructions.items[q.body];
            return weight;
        },
        .call => |call| if (inst.choice_test) {
            const weight = call.arguments[call.arguments.len - 1];
            a.builder.instructions.items[weight].data = .{ .variable = "$selected" };
            try locals.append(a.gpa, weight);
            return weight;
        },
        else => {},
    }
    return null;
}

/// `d.field`: a fresh result bound by the entity row of key `d`, the
/// formula `exists _ { E(d, ..., result, ...) }` waiting in `pending`
/// for the formula around the term, as for a reducer. The entity is
/// `d`'s type, which must be known at the dot.
///
/// `d.field orelse default` is the field where `d` has a row and `default`
/// where it has none: `E(d, ..., result, ...) or (not E(d, _, ...) and
/// result = default)`.
pub fn lowerField(a: *Analyzer, n: Ast.Node, default: ?Ast.Node.Index) Error!Ref {
    if (a.choices.declarations.items.len == 0 or default != null) return lookups.fieldValue(a, n, default);
    const mark = a.lowering.pending.items.len;
    const field = try lookups.fieldValue(a, n, default);
    const ty = a.inference.inst_types.items[field].?;
    const cell = a.inference.info(ty).*;
    if (cell.entity != no_entity or cell.mask & bit(.f64) == 0) return field;
    // `assigned[j].rate` is the sum of each candidate's rate times
    // its selection. The entire candidate tuple identifies the row.
    const token = n.main_token;
    var locals: std.ArrayList(Ref) = .empty;
    var input: ?Ref = null;
    var weight: ?Ref = null;
    var arguments: std.ArrayList(Ref) = .empty;
    var first = mark;
    for (a.lowering.pending.items[mark..], mark..) |item, i| {
        if (weight == null) {
            if (selectionCount(a, item.formula) != 1) continue;
            const before = locals.items.len;
            weight = try weightSelection(a, item.formula, &locals) orelse continue;
            first = i;
            try arguments.append(a.gpa, item.result);
            try arguments.appendSlice(a.gpa, item.extra);
            for (locals.items[before..]) |part| if (part != weight.?) {
                try arguments.append(a.gpa, part);
            };
        }
        try locals.append(a.gpa, item.result);
        try locals.appendSlice(a.gpa, item.extra);
        input = if (input) |lhs| try a.emit(token, .{ .logical_and = .{ .lhs = lhs, .rhs = item.formula } }, null) else item.formula;
    }
    const selected = weight orelse return field;
    // A sum defaults to zero, but a read of an absent key has no row.
    // Project the candidate keys independently of the selected bit.
    const scan = a.builder.instructions.items[a.lowering.pending.items[first].formula].data;
    const present = if (scan == .call) blk: {
        const id = a.builder.relations.items[scan.call.relation].choiceView().?;
        const member = try a.keyCall(scan.call.relation, scan.call.arguments, a.builder.relations.items[id].key.declared(), true, token);
        a.builder.instructions.items[member].domain_projection = true;
        break :blk member;
    } else null;
    try Types.unify(a, ty, a.inference.inst_types.items[selected].?, token);
    const value = try a.emit(token, .{ .multiply = .{ .lhs = field, .rhs = selected } }, ty);
    try arguments.append(a.gpa, value);
    const used = try RefMask.init(a.scratch, a.lowering.start, @intCast(a.builder.instructions.items.len));
    defer used.deinit(a.scratch);
    try Lowering.freeVariables(a, input.?, used);
    for (locals.items) |local| used.set(local, false);
    var groups: std.ArrayList(Ref) = .empty;
    var refs = used.bits.iterator(.{});
    while (refs.next()) |offset| try groups.append(a.gpa, used.start + @as(Ref, @intCast(offset)));
    const result = try a.emit(token, .{ .variable = "$chosenField" }, ty);
    const aggregates = try a.gpa.dupe(Aggregate, &.{.{ .kind = .sum, .arguments = arguments.items, .result = result, .location = a.locations[token] }});
    const formula = try a.emit(token, .{ .reduce = .{ .input = input, .post = null, .groups = groups.items, .locals = locals.items, .aggregates = aggregates } }, null);
    a.lowering.pending.shrinkRetainingCapacity(first);
    const guarded = if (present) |guard| try a.emit(token, .{ .logical_and = .{ .lhs = guard, .rhs = formula } }, null) else formula;
    try a.lowering.pending.append(a.scratch, .{ .formula = guarded, .result = result, .token = token, .floats = true, .may_drop = true });
    return result;
}
