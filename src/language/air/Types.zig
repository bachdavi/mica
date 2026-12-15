//! Scalar and nominal type inference. Type variables and union-find cells live in scratch until AIR types are resolved.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const profile = @import("../../diagnostics/profile.zig");
const progress = @import("../../diagnostics/progress.zig");
const Catalog = @import("../Catalog.zig");
const conversion = @import("../../evaluation/conversion.zig");
const Analyzer = @import("Analyzer.zig");
const Names = @import("Names.zig");
const change_analysis = @import("changes.zig");
const entity_analysis = @import("entities.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const no_entity = Analyzer.no_entity;
const Location = Air.Location;
const Type = Air.Type;
const Value = Air.Value;
const Types = @This();

/// Provisional symbolic columns from syntax, before lowering and checking.
symbolic_heads: []const []const bool = &.{},
cells: std.ArrayList(Cell) = .empty,
/// Scratch schemas by relation and scalar type variables by instruction.
/// The latter grows in lockstep with the builder's instruction buffer.
columns: std.ArrayList([]const TypeVar) = .empty,
inst_types: std.ArrayList(?TypeVar) = .empty,
/// Every read external column, in lowering order; typed by
/// `typeExternalColumns` once all definitions are lowered.
external_columns: std.ArrayList(ExternalColumn) = .empty,
/// Delay the missing annotation diagnostic until the body has constrained it.
missing_head_type: ?struct { token: Ast.TokenIndex, ty: TypeVar } = null,

pub const TypeVar = u32;

/// Candidate scalar types of a type variable, one bit per `Type` tag.
pub const Mask = u16;

pub const all_types: Mask = (1 << @backingInt(Type.unknown)) - 1;

pub const integer_types: Mask = maskOf(&Type.integers);

const float_types: Mask = maskOf(&Type.floats);

pub const numeric_types: Mask = integer_types | float_types;

/// `entity` is the nominal type of an entity's key (an index into
/// `entities`, `no_entity` otherwise); `plain` marks a type a head states
/// as a scalar type, which never becomes an entity's.
const Cell = struct {
    parent: TypeVar,
    rank: u8 = 0,
    mask: Mask = all_types,
    integer_literal: bool = false,
    entity: u32 = no_entity,
    plain: bool = false,
    counted: bool = false,
    rows: bool = false,
};

/// A column an external reference reads. Its term carries no type; the
/// column takes the type inference gives the term. Strings borrow the
/// AIR-owned table name and the scratch-owned catalog columns.
const ExternalColumn = struct {
    type_var: TypeVar,
    /// The source column's own type; null for CSV text or without a catalog.
    source: ?Type,
    source_name: []const u8,
    source_type_name: []const u8,
    table: []const u8,
    column: u32,
    token: Ast.TokenIndex,
};

pub fn finishTypes(a: *Analyzer) Error!void {
    {
        const block = profile.beginBlock("air.type_external_columns");
        defer profile.endBlock(block);
        try typeExternalColumns(a);
    }
    if (a.inference.missing_head_type) |missing| {
        const name = a.tree.tokenSlice(missing.token);
        const cell = a.inference.info(missing.ty).*;
        if (!inferred(cell)) return a.fail(.syntax_error, missing.token, "head parameter '{s}' needs an explicit type; its type cannot be inferred", .{name});
        const ty = if (cell.entity != no_entity) a.entities.types.items[cell.entity].name else @tagName(try resolvedType(a, missing.ty, a.locations[missing.token]));
        return a.fail(.syntax_error, missing.token, "head parameter '{s}' needs a type; write `{s}: {s}` or run `mica fmt --add-types`", .{ name, name, ty });
    }
    try resolveTypes(a);
}

pub fn newType(a: *Analyzer) Allocator.Error!TypeVar {
    const id: TypeVar = @intCast(a.inference.cells.items.len);
    try a.inference.cells.append(a.scratch, .{ .parent = id });
    return id;
}

fn root(inference: *Types, id: TypeVar) TypeVar {
    assert(id < inference.cells.items.len);
    var current = id;
    while (inference.cells.items[current].parent != current) {
        const parent = inference.cells.items[current].parent;
        // Union by rank makes every parent strictly higher-ranked.
        assert(inference.cells.items[parent].rank > inference.cells.items[current].rank);
        inference.cells.items[current].parent = inference.cells.items[inference.cells.items[current].parent].parent;
        current = inference.cells.items[current].parent;
    }
    return current;
}

pub fn bit(ty: Type) Mask {
    return if (ty == .unknown) all_types else @as(Mask, 1) << @intCast(@backingInt(ty));
}

fn maskOf(comptime list: []const Type) Mask {
    var mask: Mask = 0;
    for (list) |ty| mask |= bit(ty);
    return mask;
}

/// The type mask a parameter annotation such as `x: u64` requires.
pub fn annotationMask(a: *Analyzer, type_node: Ast.Node.Index) Error!Mask {
    return typeMask(a, type_node, type_names);
}

fn typeMask(a: *Analyzer, type_node: Ast.Node.Index, comptime expected: []const u8) Error!Mask {
    const token = a.tree.nodeMainToken(type_node);
    const name = entity_analysis.typeText(a, type_node);
    if (a.tree.nodeTag(type_node) == .relation_name) return a.fail(.invalid_declaration, token, "'{s}' names no entity; a path in a type names an entity of another module, e.g. `data::Customer`", .{name});
    const ty = std.meta.stringToEnum(Type, name) orelse .unknown;
    if (ty == .unknown) return a.fail(.invalid_declaration, token, "unknown type '{s}'; expected {s}", .{ name, expected });
    return bit(ty);
}

const type_names = "u8, u32, u64, u128, i32, i64, f32, f64, string, or bool";

/// Types an integer literal may take: every integer type that holds the
/// value, and every float type that represents it exactly.
/// `value` is an i64 (negative literals) or a u128.
pub fn integerLiteralMask(value: anytype) Mask {
    var mask: Mask = 0;
    inline for (Type.numerics) |ty| {
        const T = Type.Native(ty);
        const fits = if (comptime ty.isFloat())
            !std.meta.isError(conversion.convert(T, value))
        else
            std.math.cast(T, value) != null;
        if (fits) mask |= bit(ty);
    }
    return mask;
}

/// Float literals round to the nearest value of the chosen type, so f32
/// is admitted whenever the value is in its finite range.
pub fn floatLiteralMask(value: f64) Mask {
    return bit(.f64) | if (@abs(value) <= std.math.floatMax(f32)) bit(.f32) else 0;
}

pub fn constrain(a: *Analyzer, id: TypeVar, mask: Mask, token: Ast.TokenIndex) Error!void {
    const r = a.inference.root(id);
    const intersection = a.inference.cells.items[r].mask & mask;
    if (intersection == 0) {
        const current = a.inference.cells.items[r].mask;
        const integer_and_float = (current & ~integer_types == 0 and mask & ~float_types == 0) or
            (mask & ~integer_types == 0 and current & ~float_types == 0);
        // Integer data meeting real values is the common case; name the
        // fix. In a definition computed from decisions the integer may
        // be its head's type instead.
        const marks: []const bool = if (a.lowering.relation < a.inference.symbolic_heads.len) a.inference.symbolic_heads[a.lowering.relation] else &.{};
        const computed = a.builder.relations.items[a.lowering.relation].kind == .relation and std.mem.indexOfScalar(bool, marks, true) != null;
        const hint = if (!integer_and_float)
            ""
        else if (computed)
            "; a decision value is an f64, and so is a column computed from one: declare that column f64, and convert integer data with `as f64` (`n as f64`)"
        else
            "; convert integer data with `as f64` (`n as f64`)";
        var left: [maskNameCapacity]u8 = undefined;
        var right: [maskNameCapacity]u8 = undefined;
        return a.fail(.type_mismatch, token, "incompatible scalar types: {s} and {s}{s}", .{ maskName(&left, current), maskName(&right, mask), hint });
    }
    a.inference.cells.items[r].mask = intersection;
}

pub const maskNameCapacity = blk: {
    var len: usize = 0;
    for (std.meta.fieldNames(Type)) |name| len += name.len + 1;
    break :blk len;
};

/// The candidate types of a mask, e.g. "i64/f64", written into `buffer`.
/// Complete groups are named: "integer", "float", or both as "numeric".
pub fn maskName(buffer: *[maskNameCapacity]u8, mask: Mask) []const u8 {
    assert(mask != 0);
    const groups = [_]struct { mask: Mask, name: []const u8 }{
        .{ .mask = numeric_types, .name = "numeric" },
        .{ .mask = integer_types, .name = "integer" },
        .{ .mask = float_types, .name = "float" },
    };
    var singles = mask;
    for (groups) |group| {
        if (singles & group.mask == group.mask) singles &= ~group.mask;
    }
    var len: usize = 0;
    for (std.enums.values(Type)) |ty| {
        if (ty != .unknown and singles & bit(ty) != 0) append(buffer, &len, @tagName(ty));
    }
    var named: Mask = 0;
    for (groups) |group| if (mask & group.mask == group.mask and named & group.mask == 0) {
        append(buffer, &len, group.name);
        named |= group.mask;
    };
    return buffer[0..len];
}

fn append(buffer: *[maskNameCapacity]u8, len: *usize, name: []const u8) void {
    if (len.* != 0) {
        buffer[len.*] = '/';
        len.* += 1;
    }
    @memcpy(buffer[len.*..][0..name.len], name);
    len.* += name.len;
}

pub fn unify(a: *Analyzer, left: TypeVar, right: TypeVar, token: Ast.TokenIndex) Error!void {
    var l = a.inference.root(left);
    var r = a.inference.root(right);
    if (l == r) return;
    try checkNominal(a, l, r, token);
    const entity = if (a.inference.cells.items[l].entity != no_entity) a.inference.cells.items[l].entity else a.inference.cells.items[r].entity;
    const plain = a.inference.cells.items[l].plain or a.inference.cells.items[r].plain;
    // The result of `count` (`counted`) is a u64 whatever reads it.
    const counted = a.inference.cells.items[l].counted or a.inference.cells.items[r].counted;
    if (counted and a.inference.cells.items[l].mask & a.inference.cells.items[r].mask == 0 and (a.inference.cells.items[l].mask | a.inference.cells.items[r].mask) & ~numeric_types == 0) {
        const other = if (a.inference.cells.items[l].counted) a.inference.cells.items[r] else a.inference.cells.items[l];
        var name: [maskNameCapacity]u8 = undefined;
        const failure = a.fail(.type_mismatch, token, "incompatible scalar types: count is a u64, and this is {s}", .{maskName(&name, other.mask)});
        if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = "Declare the column `u64`, or convert the count: `c = count { ... } as i64` (`as f64` for a real).";
        return failure;
    }
    // A column of a table of literal rows has the type its rows state.
    const rows = a.inference.cells.items[l].rows or a.inference.cells.items[r].rows;
    if (rows and a.inference.cells.items[l].mask & a.inference.cells.items[r].mask == 0 and (a.inference.cells.items[l].mask | a.inference.cells.items[r].mask) & ~numeric_types == 0) {
        var left_name: [maskNameCapacity]u8 = undefined;
        var right_name: [maskNameCapacity]u8 = undefined;
        const failure = a.fail(.type_mismatch, token, "incompatible scalar types: {s} and {s}", .{ maskName(&left_name, a.inference.cells.items[l].mask), maskName(&right_name, a.inference.cells.items[r].mask) });
        if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = "A table of literal rows without a head takes its columns' kinds from the rows: `2` is an integer and `2.0` a real, whatever reads them. Write the literals in the kind you need, give the table a head (`define cap(k: i64, c: f64) { ... }`), or convert with `as f64`.";
        return failure;
    }
    try constrain(a, l, a.inference.cells.items[r].mask, token);
    const mask = a.inference.cells.items[l].mask;
    const integer_literal = a.inference.cells.items[l].integer_literal or a.inference.cells.items[r].integer_literal;
    if (a.inference.cells.items[l].rank < a.inference.cells.items[r].rank) std.mem.swap(TypeVar, &l, &r);
    a.inference.cells.items[r].parent = l;
    a.inference.cells.items[l].mask = mask;
    a.inference.cells.items[l].integer_literal = integer_literal;
    a.inference.cells.items[l].entity = entity;
    a.inference.cells.items[l].plain = plain;
    a.inference.cells.items[l].counted = counted;
    a.inference.cells.items[l].rows = rows;
    if (a.inference.cells.items[l].rank == a.inference.cells.items[r].rank) a.inference.cells.items[l].rank += 1;
}

/// Fails when the roots `l` and `r` have different entity types, or one
/// an entity type and the other a stated scalar type.
fn checkNominal(a: *Analyzer, l: TypeVar, r: TypeVar, token: Ast.TokenIndex) Error!void {
    const left = a.inference.cells.items[l];
    const right = a.inference.cells.items[r];
    const clash = (left.entity != no_entity and right.entity != no_entity and left.entity != right.entity) or
        (left.entity != no_entity and right.plain) or (right.entity != no_entity and left.plain);
    if (!clash) return;
    var left_name: [maskNameCapacity]u8 = undefined;
    var right_name: [maskNameCapacity]u8 = undefined;
    const failure = a.fail(.type_mismatch, token, "incompatible types: {s} and {s}", .{ typeName(a, &left_name, left), typeName(a, &right_name, right) });
    if (failure != error.AnalysisFailed) return failure;
    if (left.entity != no_entity and right.entity == no_entity) try helpKeyType(a, left.entity, right.mask);
    if (right.entity != no_entity and left.entity == no_entity) try helpKeyType(a, right.entity, left.mask);
    return failure;
}

/// Helps the last diagnostic, a clash of a key of `entity` with a value
/// of a stated scalar type (`mask`): how the two meet.
fn helpKeyType(a: *Analyzer, entity: u32, mask: Mask) Allocator.Error!void {
    const name = a.entities.types.items[entity].name;
    var buffer: [maskNameCapacity]u8 = undefined;
    const scalar = maskName(&buffer, mask);
    a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "A {s} column never holds keys of '{s}', even with the same text. State '{s}' as the column's type where it is declared, e.g. `n: {s}` in a head, also for data read from a file (a run reports values that are no key); or convert where the two meet: `s as {s}`, or `n as {s}`.", .{ scalar, name, name, name, name, scalar });
}

fn typeName(a: *const Analyzer, buffer: *[maskNameCapacity]u8, cell: Cell) []const u8 {
    if (cell.entity != no_entity) return a.entities.types.items[cell.entity].name;
    return maskName(buffer, cell.mask);
}

/// Applies a head's `: type` to the column type `ty`: a scalar type is
/// stated, so it never becomes an entity's; an entity
/// name gives its key's type. `own_key` is the entity whose key column
/// this is, whose definitions may state the key's scalar type.
pub fn annotate(a: *Analyzer, ty: TypeVar, type_node: Ast.Node.Index, own_key: ?u32) Error!void {
    const token = a.tree.nodeMainToken(type_node);
    const text = entity_analysis.typeText(a, type_node);
    if (entity_analysis.findEntity(a, text)) |entity| {
        const key = a.entities.types.items[entity];
        return unify(a, ty, a.inference.columns.items[key.relation][key.key], token);
    }
    const mask = typeMask(a, type_node, type_names) catch |err| {
        if (err == error.AnalysisFailed) try Names.helpUse(a, text);
        return err;
    };
    try constrain(a, ty, mask, token);
    if (own_key != null or Names.inPrelude(a, token)) return;
    const r = a.inference.root(ty);
    if (a.inference.cells.items[r].entity != no_entity) {
        var name: [maskNameCapacity]u8 = undefined;
        const failure = a.fail(.type_mismatch, token, "incompatible types: {s} and {s}", .{ a.entities.types.items[a.inference.cells.items[r].entity].name, maskName(&name, a.inference.cells.items[r].mask) });
        if (failure == error.AnalysisFailed) try helpKeyType(a, a.inference.cells.items[r].entity, a.inference.cells.items[r].mask);
        return failure;
    }
    a.inference.cells.items[r].plain = true;
}

/// A relation declared only by literal rows without a head takes the
/// kind of its numeric columns from those rows, before anything that
/// reads it is lowered: a column with a decimal literal holds reals, one
/// of integers holds integers. So no use turns a table's `2` into `2.0`
/// (and a mismatch is reported at the use). Only the width is inferred
/// (`i64` and `f64` unless a use needs another). Columns that mix other
/// kinds are left to the usual checks. Entities and changed relations
/// have typed heads elsewhere.
pub fn pinRowTypes(a: *Analyzer) Error!void {
    const Seen = struct { integer: bool = false, float: bool = false, other: bool = false };
    const headless = try a.scratch.alloc(bool, a.builder.relations.items.len);
    @memset(headless, true);
    for (a.decls.entries.items) |entry| {
        a.names.scope = entry.scope;
        const def = a.tree.fullDefinition(entry.node).?;
        if (def.kind != .definition) continue;
        const id = try Names.relation(a, def.name);
        if (!def.headless or entity_analysis.isEntity(a, id) or change_analysis.findDelta(a, id) != null) headless[id] = false;
    }
    const seen = try a.scratch.alloc([]Seen, a.builder.relations.items.len);
    @memset(seen, &.{});
    const first = try a.scratch.alloc(Ast.TokenIndex, a.builder.relations.items.len);
    for (a.decls.entries.items) |entry| {
        a.names.scope = entry.scope;
        const def = a.tree.fullDefinition(entry.node).?;
        if (def.kind != .definition or !def.headless) continue;
        const id = try Names.relation(a, def.name);
        if (!headless[id]) continue;
        if (seen[id].len == 0) {
            seen[id] = try a.scratch.alloc(Seen, a.inference.columns.items[id].len);
            @memset(seen[id], .{});
            first[id] = a.tree.nodeMainToken(entry.node);
        }
        for (a.tree.listItems(def.body.?).?) |row| {
            const items: []const Ast.Node.Index = if (a.tree.nodeTag(row) == .range) &a.tree.nodeData(row).node_and_node else a.tree.listItems(row).?;
            // Arity mismatches are reported when the rows are lowered.
            if (a.tree.nodeTag(row) != .range and items.len != seen[id].len) continue;
            for (items, 0..) |item, i| {
                const column = &seen[id][if (a.tree.nodeTag(row) == .range) 0 else i];
                const literal = if (a.tree.nodeTag(item) == .negate) a.tree.nodeData(item).node else item;
                switch (a.tree.nodeTag(literal)) {
                    .integer => column.integer = true,
                    .float => column.float = true,
                    else => column.other = true,
                }
            }
        }
    }
    for (seen, 0..) |columns, id| for (columns, 0..) |column, index| {
        const ty = a.inference.columns.items[id][index];
        if (column.other or !(column.integer or column.float)) continue;
        try constrain(a, ty, if (column.float) float_types else integer_types, first[id]);
        a.inference.info(ty).rows = true;
    };
}

/// Defaults among several numeric candidates, most preferred first.
const numeric_preference = [_]Type{ .i64, .u64, .f64, .u128, .i32, .u32, .u8, .f32 };

/// A single candidate is the type. Several numeric candidates default by
/// `numeric_preference`, except that a variable only known to be numeric
/// (no literal narrowed it) stays uninferred.
pub fn resolvedType(a: *Analyzer, id: TypeVar, loc: Location) Error!Type {
    const cell = a.inference.info(id).*;
    if (@popCount(cell.mask) == 1) return @fromBackingInt(@intCast(@ctz(cell.mask)));
    if (!inferred(cell)) return a.failAt(.uninferred_type, loc, "cannot infer scalar type; add a type to the head, literal rows, or a constraining literal", .{});
    for (numeric_preference) |ty| if (cell.mask & bit(ty) != 0) return ty;
    unreachable;
}

/// A numeric literal constant in the type inference chose. The literal's
/// mask admitted `ty`, so integers fit and floats are in range.
pub fn coerceConstant(value: Value, ty: Type) Value {
    return switch (ty) {
        inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |target| blk: {
            const T = comptime Type.Native(target);
            const converted: T = switch (value) {
                inline .u8, .u32, .u64, .u128, .i32, .i64 => |v| if (comptime target.isFloat()) @floatFromInt(v) else @intCast(v),
                inline .f32, .f64 => |v| if (comptime target.isFloat()) @floatCast(v) else unreachable,
                .string, .bool => unreachable,
            };
            break :blk @unionInit(Value, @tagName(target), converted);
        },
        .string, .bool, .unknown => value,
    };
}

/// Whether `resolvedType` picks a type for a cell with `cell`'s mask.
pub fn inferred(cell: Cell) bool {
    if (@popCount(cell.mask) == 1) return true;
    return cell.mask != 0 and cell.mask & ~numeric_types == 0 and
        (cell.mask != numeric_types or cell.integer_literal);
}

/// Types every external column from inference over the whole program.
/// A typed source column (DuckDB) admits only the types that read every
/// value of it (`Catalog.accepts`) and is read as its own type when
/// inference would not pick one. Text columns (CSV) parse as any type, so
/// the model has to determine theirs.
fn typeExternalColumns(a: *Analyzer) Error!void {
    for (a.inference.external_columns.items) |column| {
        if (column.source) |source| {
            var accepted: Mask = 0;
            for (Type.numerics ++ [_]Type{ .string, .bool }) |ty| {
                if (Catalog.accepts(source, ty)) accepted |= bit(ty);
            }
            const current = a.inference.info(column.type_var).mask;
            if (current & accepted == 0) {
                var buffer: [maskNameCapacity]u8 = undefined;
                return a.fail(.type_mismatch, column.token, "column {d} of '{s}' ({s}) is {s}, which does not read as {s}", .{ column.column + 1, column.table, column.source_name, column.source_type_name, maskName(&buffer, current) });
            }
            try constrain(a, column.type_var, accepted, column.token);
            if (!inferred(a.inference.info(column.type_var).*) and current & bit(source) != 0)
                try constrain(a, column.type_var, bit(source), column.token);
        }
        if (!inferred(a.inference.info(column.type_var).*))
            return a.fail(.uninferred_type, column.token, "cannot infer the type of column {d} of '{s}'; bind it to a head parameter or compare it with a typed value", .{ column.column + 1, column.table });
    }
}

fn resolveTypes(a: *Analyzer) Error!void {
    assert(a.builder.instructions.items.len == a.inference.inst_types.items.len);
    assert(a.builder.relations.items.len == a.inference.columns.items.len);
    const status = progress.start("Resolving types", 0);
    defer status.end();
    const block = profile.beginBlock("air.resolve_types");
    defer profile.endBlock(block);
    for (a.builder.instructions.items, a.inference.inst_types.items) |*inst, ty| {
        if (ty) |id| {
            inst.result_kind = .{ .scalar = try resolvedType(a, id, inst.location) };
            if (inst.data == .constant) inst.data.constant = coerceConstant(inst.data.constant, inst.result_kind.scalar);
        }
    }
    // A constant `orelse` takes the type of its aggregate's result.
    for (a.builder.instructions.items) |inst| if (inst.data == .reduce) for (@constCast(inst.data.reduce.aggregates)) |*agg| {
        if (agg.default) |value| agg.default = coerceConstant(value, try resolvedType(a, a.inference.inst_types.items[agg.result].?, inst.location));
    };
    for (a.builder.relations.items, a.inference.columns.items) |*relation_item, cols| {
        const schema = try a.gpa.alloc(Type, cols.len);
        for (cols, schema) |col, *ty| ty.* = try resolvedType(a, col, a.locations[0]);
        relation_item.columns = schema;
    }
}

/// Borrow the representative only until the next allocation or unification.
pub fn info(inference: *Types, id: TypeVar) *Cell {
    return &inference.cells.items[inference.root(id)];
}
