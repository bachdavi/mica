//! Keyed relation reads, projections and field access.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const Catalog = @import("../Catalog.zig");
const Analyzer = @import("Analyzer.zig");
const Lowering = @import("Lowering.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const choice_analysis = @import("choices.zig");
const entity_analysis = @import("entities.zig");
const safety = @import("safety.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const no_entity = Analyzer.no_entity;
const Composite = Lowering.Composite;
const Param = entity_analysis.Param;
const isStandard = Names.isStandard;
const maskNameCapacity = Types.maskNameCapacity;
const maskName = Types.maskName;
const Ref = Air.Ref;
const RelationId = Air.RelationId;

/// Column names compare without case and separators: `store_id`,
/// `StoreId` and `store id` are one name.
fn sameColumnName(x: []const u8, y: []const u8) bool {
    var i: usize = 0;
    var j: usize = 0;
    while (true) {
        while (i < x.len and !std.ascii.isAlphanumeric(x[i])) i += 1;
        while (j < y.len and !std.ascii.isAlphanumeric(y[j])) j += 1;
        if (i == x.len or j == y.len) return i == x.len and j == y.len;
        if (std.ascii.toLower(x[i]) != std.ascii.toLower(y[j])) return false;
        i += 1;
        j += 1;
    }
}

/// External references are positional, so a variable named after
/// another column of its source reads the wrong one (columns in a
/// different order than the reference assumes). Rejected unless the
/// variable also names the column it reads.
pub fn checkColumnOrder(a: *Analyzer, table: []const u8, source_columns: []const Catalog.Column, term: Ast.Node.Index, position: usize) Error!void {
    if (a.tree.nodeTag(term) != .identifier) return;
    const token = a.tree.nodeMainToken(term);
    const name = a.tree.tokenSlice(token);
    if (sameColumnName(name, source_columns[position].name)) return;
    for (source_columns, 0..) |column, other| {
        if (other == position or !sameColumnName(name, column.name)) continue;
        return a.fail(.unknown_column, token, "'{s}' reads column {d} of '{s}', named '{s}', but column {d} is the one named '{s}'; a reference lists the source's columns in their order (rename the variable if it means column {d})", .{ name, position + 1, table, source_columns[position].name, other + 1, column.name, position + 1 });
    }
}

/// How `lowerRelationCall` reads a defaulted argument (`v else d`):
/// `.value` passes `v`; `.witness` passes a fresh variable, for the
/// test whether the call has a row for its other arguments.
const CallMode = enum { value, witness };

/// The call `call` (of a relation, not a builtin) at `token`. Arguments
/// that are neither variables nor constants (and `_`) become temporaries
/// quantified around the call.
pub fn lowerRelationCall(a: *Analyzer, token: Ast.TokenIndex, call: Ast.full.Call, negative: bool, mode: CallMode) Error!Ref {
    const id = try Names.referencedRelation(a, call.name);
    const cols = a.inference.columns.items[id];
    const arguments = try alignArguments(a, id, call.arguments, token);
    try a.checkArity(cols.len, arguments.len, token);
    const args = try a.gpa.alloc(Ref, cols.len);
    var computed: std.ArrayList(Ref) = .empty;
    var temporaries: std.ArrayList(Ref) = .empty;
    var column: usize = 0;
    while (column < cols.len) : (column += 1) {
        const argument = arguments[column];
        const col = cols[column];
        const ref = &args[column];
        if (entity_analysis.compositeOf(a, argument)) |_| {
            // One argument, a key of an entity with a composite key,
            // fills its columns.
            const key = try entity_analysis.lowerComposite(a, argument);
            for (key.parts, cols[column..][0..key.parts.len], args[column..][0..key.parts.len]) |part, ty, *dest| {
                try Types.unify(a, ty, a.inference.inst_types.items[part].?, a.tree.firstToken(argument));
                dest.* = part;
            }
            column += key.parts.len - 1;
            continue;
        }
        var arg = argument;
        if (a.tree.nodeTag(arg) == .defaulted) {
            const else_token = a.tree.nodeMainToken(arg);
            if (mode == .witness) {
                ref.* = try a.emit(else_token, .{ .variable = "_" }, col);
                try temporaries.append(a.gpa, ref.*);
                continue;
            }
            arg = a.tree.nodeData(arg).node_and_node[0];
            if (a.tree.nodeTag(arg) != .identifier or Lowering.isAnything(a, arg))
                return a.fail(.invalid_literal, else_token, "`orelse` gives a variable a value when the call has no row; write a variable before it, e.g. `cost(l, c orelse 0.0)`", .{});
        }
        if (try Lowering.anonymous(a, arg, col)) |fresh| {
            ref.* = fresh;
            try temporaries.append(a.gpa, fresh);
            continue;
        }
        ref.* = try Lowering.lowerTerm(a, arg);
        try entity_analysis.unifyColumn(a, id, column, a.inference.inst_types.items[ref.*].?, a.tree.nodeMainToken(arg));
        if (!safety.isVariable(a, ref.*) and a.builder.instructions.items[ref.*].data != .constant) {
            const expression = ref.*;
            ref.* = try a.emit(token, .{ .variable = "$arithmetic" }, col);
            try temporaries.append(a.gpa, ref.*);
            try computed.append(a.scratch, try a.emit(token, .{ .equal = .{ .lhs = ref.*, .rhs = expression } }, null));
        }
    }
    var result = try choice_analysis.rowCall(a, id, args, negative, token);
    for (computed.items) |comparison_ref|
        result = try a.emit(token, .{ .logical_and = .{ .lhs = result, .rhs = comparison_ref } }, null);
    return if (temporaries.items.len == 0) result else a.emit(token, .{ .exists = .{ .variables = temporaries.items, .body = result } }, null);
}

/// The argument of each column of `id` for the arguments `nodes` of a
/// call: a key of an entity with a composite key stands at the first of
/// its columns (the others repeat it), and `_` can match a whole key
/// when there are fewer arguments than columns. A
/// key must stand where the relation holds keys of its entity. In
/// `scratch`; `nodes` itself when every argument is one column.
fn alignArguments(a: *Analyzer, id: RelationId, nodes: []const Ast.Node.Index, token: Ast.TokenIndex) Error![]const Ast.Node.Index {
    const width = a.inference.columns.items[id].len;
    var composite = false;
    for (nodes) |node| composite = composite or entity_analysis.compositeOf(a, node) != null;
    const groups = entity_analysis.groupsOf(a, id);
    if (!composite and (groups.len == 0 or nodes.len == width)) return nodes;
    var used: usize = 0;
    for (nodes) |node| {
        used += if (entity_analysis.compositeOf(a, node)) |entity| a.entities.types.items[entity].width else 1;
    }
    if (used > width) return a.fail(.arity_mismatch, token, "'{s}' has {d} columns; these arguments fill {d}", .{ a.builder.relations.items[id].name, width, used });
    var missing = width - used;
    var aligned: std.ArrayList(Ast.Node.Index) = .empty;
    for (nodes) |node| {
        const column = aligned.items.len;
        if (entity_analysis.compositeOf(a, node)) |entity| {
            const group = for (groups) |g| {
                if (g.column == column) break g;
            } else null;
            if (group == null or group.?.entity != entity) {
                const failure = a.fail(.type_mismatch, a.tree.firstToken(node), "this argument is a key of {s}, but column {d} of '{s}' does not hold keys of {s}", .{ a.entities.types.items[entity].name, column + 1, a.builder.relations.items[id].name, a.entities.types.items[entity].name });
                if (group) |g| if (failure == error.AnalysisFailed) {
                    a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "It holds keys of {s}.", .{a.entities.types.items[g.entity].name});
                };
                return failure;
            }
            try aligned.appendNTimes(a.scratch, node, a.entities.types.items[entity].width);
            continue;
        }
        const group_width: usize = for (groups) |g| {
            if (g.column == column) break a.entities.types.items[g.entity].width;
        } else 1;
        if (Lowering.isAnything(a, node) and group_width > 1 and missing >= group_width - 1) {
            try aligned.appendNTimes(a.scratch, node, group_width);
            missing -= group_width - 1;
            continue;
        }
        try aligned.append(a.scratch, node);
    }
    if (aligned.items.len != width) {
        const failure = a.fail(.arity_mismatch, token, "'{s}' has {d} columns; these arguments fill {d}", .{ a.builder.relations.items[id].name, width, aligned.items.len });
        if (failure == error.AnalysisFailed) {
            const e = a.entities.types.items[groups[0].entity];
            a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "A key of {s} fills {d} columns. A variable holds one when its head states it (`x: {s}`) or `in` ranges it over keys of {s} (`exists x in {s}`, `forall (x, y) in {s}`).", .{ e.name, e.width, e.name, e.name, e.name, a.builder.relations.items[id].name });
        }
        return failure;
    }
    return aligned.items;
}

/// A call with defaulted arguments, `r(k, v else d)`, is
/// `r(k, v) or (not r(k, _) and v = d)`: the call's values where it has a
/// row for `k`, else the defaults. As for a reducer's `orelse`, the core
/// and the planner see only constructs they already have; the other
/// arguments must be bound around the call, as under `not`.
pub fn lowerDefaultedCall(a: *Analyzer, token: Ast.TokenIndex, call: Ast.full.Call, negative: bool) Error!Ref {
    // The ordinary arguments are repeated under negation in the witness.
    const old = a.lowering.bounds_forbidden;
    a.lowering.bounds_forbidden = true;
    defer a.lowering.bounds_forbidden = old;
    const some = try lowerRelationCall(a, token, call, negative, .value);
    const witness = try lowerRelationCall(a, token, call, !negative, .witness);
    a.lowering.bounds_forbidden = old;
    var empty = try a.emit(token, .{ .logical_not = witness }, null);
    for (call.arguments) |arg| {
        if (a.tree.nodeTag(arg) != .defaulted) continue;
        const pair = a.tree.nodeData(arg).node_and_node;
        const else_token = a.tree.nodeMainToken(arg);
        const value = try Lowering.lowerTerm(a, pair[0]);
        const base = Lowering.enterPending(a);
        defer a.lowering.pending_base = base;
        const mark = a.lowering.pending_base;
        const default = try Lowering.lowerTerm(a, pair[1]);
        empty = try Lowering.guardedValue(a, else_token, empty, value, default, mark);
    }
    return a.emit(token, .{ .logical_or = .{ .lhs = some, .rhs = empty } }, null);
}

/// The key columns a read `name[...]` supplies: a decision's keys, a
/// relation's declared inputs, or none for a relation of one column (a
/// scalar). Null where nothing says which columns are keys. Allocated
/// in `scratch` or borrowed from the relation.
pub fn readKeys(a: *Analyzer, base: RelationId) Allocator.Error!?[]const u32 {
    if (try declaredKeys(a, base)) |declared| return declared.keys;
    if (a.inference.columns.items[describedBy(a, base)].len == 1) return &.{};
    return null;
}

/// The keys a declaration states: a decision's (whose other columns
/// are decisions, `decision`), saved or not, or a relation's key
/// columns. Null when it states none. Allocated in `scratch` or
/// borrowed from the relation.
pub fn declaredKeys(a: *Analyzer, base: RelationId) Allocator.Error!?struct { keys: []const u32, decision: bool } {
    const id = describedBy(a, base);
    const signature = a.builder.relations.items[id];
    const leading: ?usize = if (signature.kind == .variable) signature.kind.variable.key_count else a.decls.savedKeys(id);
    if (leading) |count| {
        const keys = try a.scratch.alloc(u32, count);
        for (keys, 0..) |*key, i| key.* = @intCast(i);
        return .{ .keys = keys, .decision = true };
    }
    if (signature.key == .columns) return .{ .keys = signature.key.columns, .decision = false };
    if (signature.key.readPrefix() == 0) return .{ .keys = &.{}, .decision = false };
    return null;
}

/// How many columns the bracket terms of `read` fill: one per term, or
/// a composite key's columns for a key of an entity with one.
pub fn readWidth(a: *const Analyzer, read: Ast.full.Call) usize {
    var width: usize = 0;
    for (read.arguments) |node| width += if (entity_analysis.compositeOf(a, node)) |entity| a.entities.types.items[entity].width else 1;
    return width;
}

/// The columns of `id` that the brackets of a read of `width` columns
/// fill, in order; the other columns are its values. The brackets give
/// exactly the declared keys. Saved solution tables use leading keys.
/// Some column must be left as the value. Null when the read is none
/// of these; `readValues` reports why. Allocated in `scratch` or
/// borrowed from the relation.
pub fn readColumns(a: *Analyzer, id: RelationId, width: usize) Allocator.Error!?[]const u32 {
    const count = a.inference.columns.items[id].len;
    if (width >= count) return null;
    if (try declaredKeys(a, id)) |declared| {
        if (width == declared.keys.len) return declared.keys;
        return null;
    }
    const prefix = try a.scratch.alloc(u32, width);
    for (prefix, 0..) |*column, c| column.* = @intCast(c);
    return prefix;
}

/// The relation whose declarations describe `id`: a changed relation
/// for its base (which a change and the relation's own rules read),
/// else `id`.
pub fn describedBy(a: *const Analyzer, id: RelationId) RelationId {
    for (a.changes.deltas.items) |delta| if (delta.base == id) return delta.target;
    return id;
}

/// The name the head of relation `id` gives `column`, if it has a head.
pub fn columnName(a: *const Analyzer, base: RelationId, column: usize) ?[]const u8 {
    const id = describedBy(a, base);
    for (a.entities.types.items, 0..) |entity, e| if (entity.relation == id) return entity_analysis.entityFields(a, @intCast(e))[column];
    if (id >= a.decls.heads.items.len) return null;
    const parameters = a.decls.heads.items[id].parameters;
    var index = column;
    var part: ?usize = null;
    if (a.entities.layouts.get(id)) |layout| {
        index = for (layout, 0..) |param, i| {
            if (column >= param.column and column < param.column + param.width) break i;
        } else return null;
        if (layout[index].entity != no_entity) part = column - layout[index].column;
    }
    if (index >= parameters.len) return null;
    var node = parameters[index];
    if (a.tree.nodeTag(node) == .key_binding) node = a.tree.nodeData(node).node;
    if (a.tree.nodeTag(node) == .typed_binding) node = a.tree.nodeData(node).binding.name;
    if (a.tree.nodeTag(node) != .identifier) return null;
    const name = a.tree.tokenSlice(a.tree.nodeMainToken(node));
    const p = part orelse return name;
    const e = a.entities.types.items[a.entities.layouts.get(id).?[index].entity];
    return std.fmt.allocPrint(a.gpa, "{s}.{s}", .{ name, entity_analysis.entityFields(a, entity_analysis.entityOf(a, e.relation).?)[e.key + p] }) catch name;
}

/// Reports why the brackets of a read of `width` columns fill no
/// columns of `id` (`readColumns`).
fn failRead(a: *Analyzer, id: RelationId, token: Ast.TokenIndex, width: usize) Error {
    const name = a.builder.relations.items[id].name;
    const count = a.inference.columns.items[id].len;
    if (try declaredKeys(a, id)) |declared| {
        const keys = declared.keys.len;
        const keys_plural = if (keys == 1) "" else "s";
        if (width < keys) {
            const failure = a.fail(.arity_mismatch, token, "'{s}' has {d} key column{s}, but {d} {s} given in the brackets; give every key", .{ name, keys, keys_plural, width, if (width == 1) "is" else "are" });
            // A key of an entity with a composite key, given as one
            // of its columns, is the likely cause.
            for (entity_analysis.groupsOf(a, id)) |group| {
                if (std.mem.indexOfScalar(u32, declared.keys, group.column) == null) continue;
                if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try entity_analysis.compositeHelp(a, id, group);
                break;
            }
            return failure;
        }
        if (keys == count)
            return a.fail(.invalid_declaration, token, "every column of '{s}' is a key, so it has no value to read; test membership with `{s}(...)`", .{ name, name });
        if (declared.decision)
            return a.fail(.arity_mismatch, token, "'{s}' has {d} key column{s}, but {d} {s} given in the brackets; the columns after its keys are decisions, which select no row", .{ name, keys, keys_plural, width, if (width == 1) "is" else "are" });
        if (width < count)
            return a.fail(.arity_mismatch, token, "'{s}' takes exactly {d} key column{s}, but {d} were given; select a result with `.field`", .{ name, keys, keys_plural, width });
    }
    return a.fail(.arity_mismatch, token, "'{s}' has {d} column{s}, and {d} {s} given in the brackets, which leaves no value to read; test membership with `{s}(...)`", .{ name, count, if (count == 1) "" else "s", width, if (width == 1) "is" else "are", name });
}

/// The column names of `id`, comma separated, in `scratch`, as the
/// arguments of a call that binds them.
fn callColumnNames(a: *Analyzer, id: RelationId) Allocator.Error![]const u8 {
    var names: std.Io.Writer.Allocating = .init(a.scratch);
    for (0..a.inference.columns.items[id].len) |c| {
        names.writer.print("{s}{s}", .{ if (c == 0) "" else ", ", columnName(a, id, c) orelse "_" }) catch return error.OutOfMemory;
    }
    return names.written();
}

/// The names of the value columns of `id` (the columns not in `keys`),
/// comma separated, in `scratch`.
fn valueColumnNames(a: *Analyzer, id: RelationId, keys: []const u32) Allocator.Error![]const u8 {
    var names: std.Io.Writer.Allocating = .init(a.scratch);
    for (0..a.inference.columns.items[id].len) |c| {
        if (std.mem.indexOfScalar(u32, keys, @intCast(c)) != null) continue;
        names.writer.print("{s}{s}", .{ if (names.written().len == 0) "" else ", ", columnName(a, id, c) orelse "?" }) catch return error.OutOfMemory;
    }
    return names.written();
}

/// `name[k, ...]`: a fresh result bound by the row of `name` with these
/// keys, the formula `exists _ { name(k, ..., result, ...) }` waiting in
/// `pending` like a field read, so it joins the formula around the term:
/// without a row there is no value, and that formula does not hold.
/// `name[k] orelse default` is the value where the row exists and
/// `default` where it does not, as for a field.
pub fn lowerRead(a: *Analyzer, index: Ast.Node.Index, default: ?Ast.Node.Index) Error!Ref {
    if (a.decls.constants.count() != 0) {
        const read = Names.readOf(a, index).?;
        const name = try Names.resolveName(a, read.name);
        if (a.names.relations.get(name)) |id| if (a.decls.constants.contains(id)) {
            if (read.arguments.len != 0 or default != null) return a.fail(.invalid_declaration, a.tree.nodeMainToken(index), "a constant has no keys or default", .{});
            const value = try a.constantValue(id);
            return a.emit(a.tree.nodeMainToken(index), .{ .constant = value }, a.inference.columns.items[id][0]);
        };
        if (a.lowering.evaluating_constant) return a.fail(.invalid_declaration, a.tree.nodeMainToken(index), "a module let may only reference constants", .{});
    }
    return (try readValues(a, index, default, null))[0];
}

/// The parameter of relation `id` holding a key of an entity with a
/// composite key that makes up all its value columns, so `id[k]` is
/// such a key (`next[j]`).
pub fn valueGroup(a: *const Analyzer, id: RelationId) ?Param {
    const target = describedBy(a, id);
    const signature = a.builder.relations.items[target];
    const width = a.inference.columns.items[id].len;
    const leading: usize = if (signature.kind == .variable) signature.kind.variable.key_count else a.decls.savedKeys(target) orelse 0;
    const layout = a.entities.layouts.get(target) orelse return null;
    for (layout) |param| {
        if (param.entity == no_entity or param.width + (if (leading != 0) leading else signature.key.declared().len) != width) continue;
        const keyed = for (param.column..param.column + param.width) |c| {
            if (leading != 0 and c < leading) break true;
            if (std.mem.indexOfScalar(u32, signature.key.declared(), @intCast(c)) != null) break true;
        } else false;
        if (!keyed and (leading != 0 or signature.key.declared().len != 0 or signature.key.readPrefix() == 0)) return param;
    }
    return null;
}

/// The values `name[k, ...]` reads: its one value column, or the
/// columns of `group` (`valueGroup`), each a fresh result.
pub fn readValues(a: *Analyzer, index: Ast.Node.Index, default: ?Ast.Node.Index, value_group: ?Param) Error![]const Ref {
    return readProjection(a, index, default, value_group, .scalar);
}

const Projection = union(enum) { scalar, all, field: []const u8, position: usize };

pub fn readProjection(a: *Analyzer, index: Ast.Node.Index, default: ?Ast.Node.Index, value_group: ?Param, projection: Projection) Error![]const Ref {
    const read = Names.readOf(a, index).?;
    const token = a.tree.nodeMainToken(index);
    const resolved = try Names.resolveName(a, read.name);
    const parens = a.tree.tokenTag(a.tree.lastToken(index)) == .paren_close;
    if (Names.isFunction(a, resolved)) {
        if (!parens) return a.fail(.invalid_declaration, token, "'{s}' is a function; call it with parentheses: `{s}(...)`", .{ resolved, resolved });
        if (a.names.relations.get(resolved)) |id| {
            const count = a.decls.heads.items[id].parameters.len - 1;
            if (read.arguments.len != count) return a.fail(.arity_mismatch, token, "function '{s}' takes {d} input{s}, found {d}; its result is returned, not passed as an argument", .{ resolved, count, if (count == 1) "" else "s", read.arguments.len });
        }
    } else if (parens and !isStandard(resolved) and a.names.relations.contains(resolved))
        return a.fail(.invalid_declaration, token, "'{s}' is a relation, not a function; use `{s}[...]` to read a value", .{ resolved, resolved });
    if (isStandard(resolved)) {
        if (default) |node| return a.fail(.invalid_declaration, a.tree.nodeMainToken(node), "'{s}' is a function and has a value for every input; `orelse` gives a default to a relation's missing row", .{resolved});
        return a.gpa.dupe(Ref, &.{try a.lowerStandardRead(token, resolved, read.arguments)});
    }
    const id = try Names.referencedValue(a, read.name);
    const name = a.builder.relations.items[id].name;
    const columns = a.inference.columns.items[id];
    if (Names.isBareRead(a, index)) {
        const text = a.tree.tokenSlice(token);
        if (entity_analysis.isEntity(a, id)) return a.fail(.entity, token, "'{s}' is an entity, not a value: range its keys with `x in {s}`, or read a field of a key, `x.field`", .{ text, text });
        if (try readKeys(a, id)) |keys| if (keys.len != 0)
            return a.fail(.arity_mismatch, token, "'{s}' has {d} key column{s}: read its value with `{s}[...]`; a name alone reads a relation without keys", .{ name, keys.len, if (keys.len == 1) "" else "s", text });
    }
    for (read.arguments) |node| if (a.tree.nodeTag(node) == .identifier and std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(node)), "_"))
        return a.fail(.unbound_variable, a.tree.nodeMainToken(node), "'_' (any value) cannot select the row of a read, which has at most one value; call '{s}' to take any row, e.g. `{s}(..., _, ...)`", .{ name, name });
    const width = readWidth(a, read);
    const declared = try declaredKeys(a, id);
    if (declared == null and width < columns.len and a.decls.isUserDefinition(describedBy(a, id)))
        return a.fail(.invalid_declaration, token, "'{s}' is a set; use a relational call or declare its value with `->`", .{name});
    const keys = (try readColumns(a, id, width)) orelse return failRead(a, id, token, width);
    // Generated solution tables carry their key width at the read site.
    if (declared == null and a.builder.relations.items[id].kind == .relation) {
        const prefix: u32 = @intCast(width);
        const old = a.builder.relations.items[id].key.readPrefix();
        a.builder.relations.items[id].key = .{ .prefix = if (old) |o| @min(o, prefix) else prefix };
    }
    // A key of an entity with a composite key fills its key columns.
    var key_nodes: std.ArrayList(Ast.Node.Index) = .empty;
    for (read.arguments) |node| {
        const column = keys[key_nodes.items.len];
        const entity = entity_analysis.compositeOf(a, node) orelse {
            try key_nodes.append(a.scratch, node);
            continue;
        };
        const group = for (entity_analysis.groupsOf(a, id)) |g| {
            if (g.column == column) break g;
        } else null;
        if (group == null or group.?.entity != entity)
            return a.fail(.type_mismatch, a.tree.firstToken(node), "this is a key of {s}, but column {d} of '{s}' does not hold keys of {s}", .{ a.entities.types.items[entity].name, column + 1, name, a.entities.types.items[entity].name });
        try key_nodes.appendNTimes(a.scratch, node, a.entities.types.items[entity].width);
    }
    assert(key_nodes.items.len == keys.len);
    if (value_group) |g| for (g.column..g.column + g.width) |c| {
        if (std.mem.indexOfScalar(u32, keys, @intCast(c)) != null)
            return a.fail(.entity, token, "'{s}[...]' with {d} column{s} in the brackets reads no key of {s}", .{ name, width, if (width == 1) "" else "s", a.entities.types.items[g.entity].name });
    };
    const value_columns: []const usize = if (projection != .scalar) projected: {
        var list: std.ArrayList(usize) = .empty;
        try list.ensureTotalCapacity(a.scratch, columns.len - keys.len);
        for (0..columns.len) |c| {
            if (std.mem.indexOfScalar(u32, keys, @intCast(c)) != null) continue;
            if (projection == .field and !std.mem.eql(u8, columnName(a, id, c) orelse continue, projection.field)) continue;
            list.appendAssumeCapacity(c);
        }
        if (list.items.len == 0) return a.fail(.invalid_declaration, token, "'{s}' has no such result field", .{name});
        if (projection == .position) break :projected list.items[projection.position..][0..1];
        break :projected list.items;
    } else if (value_group) |g| grouped: {
        if (default) |node| return a.fail(.entity, a.tree.nodeMainToken(node), "a key of {s} read from '{s}' takes no default", .{ a.entities.types.items[g.entity].name, name });
        const list = try a.scratch.alloc(usize, g.width);
        for (list, g.column..) |*c, column| c.* = column;
        break :grouped list;
    } else try a.scratch.dupe(usize, &.{column: {
        if (columns.len - keys.len != 1) {
            return a.fail(.invalid_declaration, token, "'{s}' has several value columns ({s}), and brackets read one value; bind them with a call, `{s}({s})`", .{ name, try valueColumnNames(a, id, keys), a.tree.tokenSlice(token), try callColumnNames(a, id) });
        }
        for (0..columns.len) |c| if (std.mem.indexOfScalar(u32, keys, @intCast(c)) == null) break :column c;
        unreachable;
    }});
    const results = try a.gpa.alloc(Ref, value_columns.len);
    for (results, value_columns) |*result, c| result.* = try a.emit(token, .{ .variable = "$read" }, columns[c]);
    const result = results[0];
    const arguments = try a.gpa.alloc(Ref, columns.len);
    const anything = try a.gpa.alloc(Ref, columns.len);
    var others: std.ArrayList(Ref) = .empty;
    var fresh: std.ArrayList(Ref) = .empty;
    var computed: std.ArrayList(Ref) = .empty;
    var temporaries: std.ArrayList(Ref) = .empty;
    var next: usize = 0;
    var composite: ?Composite = null;
    const argument_mark = a.lowering.pending.items.len;
    const previous_base = a.lowering.pending_base;
    if (default != null) a.lowering.pending_base = argument_mark;
    defer a.lowering.pending_base = previous_base;
    for (arguments, anything, columns, 0..) |*argument, *any, ty, c| {
        if (std.mem.indexOfScalar(u32, keys, @intCast(c)) != null) {
            const node = key_nodes.items[next];
            next += 1;
            if (entity_analysis.compositeOf(a, node) != null) {
                if (next == 1 or key_nodes.items[next - 2] != node) composite = .{ .entity = 0, .parts = (try entity_analysis.lowerComposite(a, node)).parts };
                const parts = composite.?.parts;
                const part = parts[parts.len - (std.mem.count(Ast.Node.Index, key_nodes.items[next..], &.{node})) - 1];
                try Types.unify(a, ty, a.inference.inst_types.items[part].?, a.tree.firstToken(node));
                argument.* = part;
                any.* = part;
                continue;
            }
            var key = try Lowering.lowerTerm(a, node);
            try entity_analysis.unifyColumn(a, id, c, a.inference.inst_types.items[key].?, a.tree.firstToken(node));
            // A function input can also be a group variable in its body.
            // Give even literal arguments a binding outside that aggregate.
            if (!safety.isVariable(a, key) and (a.builder.relations.items[id].metadata.properties.requires_binding or a.builder.instructions.items[key].data != .constant)) {
                // A computed key is a temporary equal to it, as for a
                // call's argument; the witness of `orelse` reuses it.
                const expression = key;
                key = try a.emit(token, .{ .variable = "$arithmetic" }, ty);
                try temporaries.append(a.gpa, key);
                try computed.append(a.scratch, try a.emit(token, .{ .equal = .{ .lhs = key, .rhs = expression } }, null));
            }
            argument.* = key;
            any.* = key;
            continue;
        }
        if (std.mem.indexOfScalar(usize, value_columns, c)) |position| {
            argument.* = results[position];
        } else {
            argument.* = try a.emit(token, .{ .variable = "_" }, ty);
            try others.append(a.gpa, argument.*);
        }
        any.* = try a.emit(token, .{ .variable = "_" }, ty);
        try fresh.append(a.gpa, any.*);
    }
    assert(next == key_nodes.items.len);
    // Negative, as for a field: a read needs the relation's rows
    // complete, and may stand under `not`.
    var formula = try choice_analysis.rowCall(a, id, arguments, true, token);
    if (others.items.len != 0) formula = try a.emit(token, .{ .exists = .{ .variables = try others.toOwnedSlice(a.gpa), .body = formula } }, null);
    var may_drop = default == null;
    if (default) |node| {
        // A missing argument means the whole read has no row. Scope
        // argument witnesses inside both the lookup and its absence test.
        const row = try a.emit(token, .{ .call = .{ .relation = id, .arguments = anything } }, null);
        var witness = try a.emit(token, .{ .exists = .{ .variables = try fresh.toOwnedSlice(a.gpa), .body = row } }, null);
        if (Lowering.mayDrop(a, argument_mark)) {
            for (computed.items) |eq| {
                formula = try a.emit(token, .{ .logical_and = .{ .lhs = eq, .rhs = formula } }, null);
                witness = try a.emit(token, .{ .logical_and = .{ .lhs = eq, .rhs = witness } }, null);
            }
            if (temporaries.items.len != 0) {
                formula = try a.emit(token, .{ .exists = .{ .variables = temporaries.items, .body = formula } }, null);
                witness = try a.emit(token, .{ .exists = .{ .variables = temporaries.items, .body = witness } }, null);
                computed.clearRetainingCapacity();
                temporaries = .empty;
            }
            witness = try Lowering.withPending(a, argument_mark, witness);
            formula = try Lowering.wrapPending(a, argument_mark, formula);
        }
        const base = Lowering.enterPending(a);
        defer a.lowering.pending_base = base;
        const mark = a.lowering.pending_base;
        const value = try Lowering.lowerTerm(a, node);
        may_drop = Lowering.mayDrop(a, mark);
        const none = try a.emit(token, .{ .logical_not = witness }, null);
        const missing = try Lowering.guardedValue(a, token, none, result, value, mark);
        formula = try a.emit(token, .{ .logical_or = .{ .lhs = formula, .rhs = missing } }, null);
    }
    for (computed.items) |equation| formula = try a.emit(token, .{ .logical_and = .{ .lhs = equation, .rhs = formula } }, null);
    if (temporaries.items.len != 0) formula = try a.emit(token, .{ .exists = .{ .variables = try temporaries.toOwnedSlice(a.gpa), .body = formula } }, null);
    try a.lowering.pending.append(a.scratch, .{ .formula = formula, .result = result, .extra = results[1..], .token = token, .floats = true, .may_drop = may_drop });
    return results;
}

pub fn fieldValue(a: *Analyzer, n: Ast.Node, default: ?Ast.Node.Index) Error!Ref {
    const token = n.main_token;
    const field = a.tree.tokenSlice(a.tree.nodeMainToken(n.data.node_and_node[1]));
    const base = n.data.node_and_node[0];
    if (try Lowering.recordRead(a, base) != null) return (try readProjection(a, base, default, null, .{ .field = field }))[0];
    // A single named scalar result can be selected just like one of
    // several. Entity-valued reads keep their entity field semantics.
    if (Names.readOf(a, base)) |read| {
        const name = try Names.resolveName(a, read.name);
        if (a.names.relations.get(name)) |id| if (try declaredKeys(a, id)) |declared| {
            const columns = a.inference.columns.items[id];
            if (columns.len == declared.keys.len + 1) for (columns, 0..) |ty, c| {
                if (std.mem.indexOfScalar(u32, declared.keys, @intCast(c)) != null) continue;
                if (a.inference.info(ty).entity == no_entity and std.mem.eql(u8, columnName(a, id, c) orelse "", field))
                    return lowerRead(a, base, default);
            };
        };
    }
    if (a.tree.nodeTag(base) == .identifier) if (Lowering.lookupBinding(a, a.tree.tokenSlice(a.tree.nodeMainToken(base)))) |binding| if (binding.record) |id| {
        if (default != null) return (try readProjection(a, binding.local.?.source, default, null, .{ .field = field }))[0];
        const keys = (try declaredKeys(a, id)).?.keys;
        var i: usize = 0;
        for (0..a.inference.columns.items[id].len) |c| {
            if (std.mem.indexOfScalar(u32, keys, @intCast(c)) != null) continue;
            if (std.mem.eql(u8, columnName(a, id, c) orelse "", field)) return (try binding.local.?.use(a)).map(binding.parts[i]);
            i += 1;
        }
        return a.fail(.invalid_declaration, token, "unknown result field '{s}'", .{field});
    };
    if (entity_analysis.compositeOf(a, n.data.node_and_node[0])) |_| {
        // `j.order`, `j.hours` of a key of an entity with a composite key.
        const key = try entity_analysis.lowerComposite(a, n.data.node_and_node[0]);
        const column = entity_analysis.fieldIndex(a, key.entity, field) orelse return entity_analysis.noField(a, token, key.entity, field);
        return entity_analysis.entityField(a, token, key.entity, key.parts, column, default);
    }
    const operand = try Lowering.lowerTerm(a, n.data.node_and_node[0]);
    const cell = a.inference.info(a.inference.inst_types.items[operand].?).*;
    const entity = cell.entity;
    if (entity == no_entity) {
        if (Names.readOf(a, n.data.node_and_node[0])) |read| if (!isStandard(try Names.resolveName(a, read.name))) {
            const id = try Names.referencedRelation(a, read.name);
            return a.fail(.entity, token, "'{s}[...]' is already its value, not a key of an entity: a dot reads a field of an entity's key", .{a.builder.relations.items[id].name});
        };
        if (cell.plain) {
            var name: [maskNameCapacity]u8 = undefined;
            return a.fail(.entity, token, "a dot reads a field of an entity's key, but this value is a {s}; state its entity type, or convert it with `as`", .{maskName(&name, cell.mask)});
        }
        return entity_analysis.unknownEntity(a, token, n.data.node_and_node[0], field);
    }
    const e = a.entities.types.items[entity];
    const column = entity_analysis.fieldIndex(a, entity, field) orelse return entity_analysis.noField(a, token, entity, field);
    try Types.unify(a, a.inference.columns.items[e.relation][e.key], a.inference.inst_types.items[operand].?, token);
    return entity_analysis.entityField(a, token, entity, &.{operand}, column, default);
}
