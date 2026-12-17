//! Reducer binders, projected contributions, groups and aggregate results.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const RefMask = @import("../RefMask.zig");
const Analyzer = @import("Analyzer.zig");
const Lowering = @import("Lowering.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const choice_analysis = @import("choices.zig");
const entity_analysis = @import("entities.zig");
const lookups = @import("reads.zig");
const safety = @import("safety.zig");
const symbolic_analysis = @import("symbolic.zig");
const Error = Analyzer.Error;
const TypeVar = Types.TypeVar;
const all_types = Types.all_types;
const numeric_types = Types.numeric_types;
const isStandard = Names.isStandard;
const bit = Types.bit;
const maskNameCapacity = Types.maskNameCapacity;
const maskName = Types.maskName;
const Aggregate = Air.Aggregate;
const Coverage = Air.Coverage;
const Ref = Air.Ref;
const RelationId = Air.RelationId;
const Value = Air.Value;

/// An inline keyed definition `(groups, keys) -> (value, criterion)`.
/// The keys are exactly the `for` bindings. Extra locals implement the
/// projection (reads, lets, nested aggregates), never row identity.
/// All slices belong to AIR. No intermediate table is required.
const Contribution = struct {
    groups: []const Ref,
    keys: []const Ref,
    locals: []const Ref,
    input: Ref,
    /// The independent domain, when projection must preserve every key.
    /// Otherwise the projection itself can supply iteration keys.
    exact_binder: ?Ref,
    value: ?Ref,
    criterion: ?Ref,
};

pub fn projectionTerms(a: *const Analyzer, r: @FieldType(Ast.Node.Data, "reducer")) []const Ast.Node.Index {
    const value = if (a.tree.nodeTag(r.value) == .block) a.tree.nodeData(r.value).block.body else r.value;
    return a.tree.listItems(value).?;
}

/// Inline domains need their widths before their locals are lowered.
/// Follow aliases back to the key, read or cast that supplies the width.
pub fn projectionSource(a: *const Analyzer, r: @FieldType(Ast.Node.Data, "reducer"), term: Ast.Node.Index) Ast.Node.Index {
    var value = a.ungrouped(term);
    if (a.tree.nodeTag(r.value) != .block) return value;
    var items = a.tree.span(a.tree.nodeData(r.value).block.items);
    while (items.len != 0 and a.tree.nodeTag(value) == .identifier) {
        const b = a.tree.nodeData(items[items.len - 1]).binding;
        items = items[0 .. items.len - 1];
        const name = if (a.tree.nodeTag(b.name) == .typed_binding) a.tree.nodeData(b.name).binding.name else b.name;
        if (a.tree.nodeTag(name) == .identifier and std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(name)), a.tree.tokenSlice(a.tree.nodeMainToken(value))))
            value = a.ungrouped(b.value);
    }
    return value;
}

pub fn projectionDomain(a: *const Analyzer, r: @FieldType(Ast.Node.Data, "reducer")) ?Ast.Node.Index {
    const names = a.tree.listItems(r.variables).?;
    // Multiple domains already annotate their individual variables.
    return if (r.body == 0 or a.tree.nodeData(names[0]) == .binding) null else switch (a.tree.nodeTag(r.body)) {
        .range_binding => a.tree.nodeData(r.body).node_and_node[1],
        .logical_and => blk: {
            const first = a.tree.nodeData(r.body).node_and_node[0];
            break :blk if (a.tree.nodeTag(first) == .range_binding) a.tree.nodeData(first).node_and_node[1] else null;
        },
        else => null,
    };
}

pub fn projectionBinders(a: *Analyzer, r: @FieldType(Ast.Node.Data, "reducer")) Error![]Ref {
    const names = a.tree.listItems(r.variables).?;
    const scope = a.lowering.bindings.items.len;
    if (r.body != 0 or r.value == 0 or a.entities.layouts.count() == 0)
        return Lowering.declareBinders(a, names, projectionDomain(a, r), scope);
    // An inferred binder needs its physical width before declaration,
    // even when the read that determines it follows a field access.
    const layout = try a.scratch.alloc(entity_analysis.Param, names.len);
    for (layout) |*param| param.* = .{ .column = 0, .width = 1, .entity = Analyzer.no_entity };
    for (symbolic_analysis.nodesBetween(a, a.tree.firstToken(r.value), a.tree.lastToken(r.value))) |node| {
        const read = Names.readOf(a, node) orelse continue;
        if (read.arguments.len == 0) continue;
        const params = (try entity_analysis.binderParams(a, read.name, read.arguments.len)) orelse continue;
        for (read.arguments, params) |arg, param| {
            if (param.entity == Analyzer.no_entity or a.tree.nodeTag(arg) != .identifier) continue;
            for (names, layout) |name, *slot| {
                if (std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(name)), a.tree.tokenSlice(a.tree.nodeMainToken(arg)))) slot.* = param;
            }
        }
    }
    return Lowering.declareLayout(a, names, layout, scope);
}

// `for p in Product where active`: establish the entity of p before
// checking `let active = p.stock > 0`, then use it in the filter.
pub fn projectionFilter(a: *Analyzer, node: Ast.Node.Index, r: @FieldType(Ast.Node.Data, "reducer"), negative: bool) Error!?Ref {
    if (r.value == 0 or a.tree.nodeTag(r.value) != .block) {
        const predicate = if (node != 0) try Lowering.lowerPredicate(a, node, negative) else null;
        if (r.value != 0) try typeReadKeys(a, r.value);
        return predicate;
    }
    var domain: ?Ref = null;
    var filter = node;
    if (node != 0) {
        const n = a.tree.node(node);
        if (n.tag == .logical_and and a.tree.tokenTag(n.main_token) == .keyword_in) {
            const lhs = try Lowering.lowerPredicate(a, n.data.node_and_node[0], negative);
            const rhs = (try projectionFilter(a, n.data.node_and_node[1], r, negative)).?;
            return try a.emit(n.main_token, .{ .logical_and = .{ .lhs = lhs, .rhs = rhs } }, null);
        }
        if (n.tag == .range_binding) {
            const lhs = n.data.node_and_node[0];
            if (a.tree.nodeTag(lhs) == .variables or std.mem.indexOfScalar(Ast.Node.Index, a.tree.listItems(r.variables).?, lhs) != null) {
                domain = try Lowering.lowerPredicate(a, node, negative);
                filter = 0;
            }
        }
    }
    try typeReadKeys(a, r.value);
    try Lowering.lowerLocals(a, a.tree.nodeData(r.value).block.items);
    return if (filter == 0) domain else try Lowering.lowerPredicate(a, filter, negative);
}

/// Both kinds of projection join the binder with reads of the projected
/// expressions. Read results are private witnesses, never iteration keys.
pub fn projectionRows(a: *Analyzer, r: @FieldType(Ast.Node.Data, "reducer"), keys: []const Ref, binder: ?Ref, mark: usize) Error!struct { input: Ref, locals: std.ArrayList(Ref) } {
    const pending = a.lowering.pending.items[mark..];
    var width = keys.len;
    for (pending) |item| width += 1 + item.extra.len;
    var locals: std.ArrayList(Ref) = try .initCapacity(a.gpa, width);
    locals.appendSliceAssumeCapacity(keys);
    var projection: ?Ref = null;
    for (pending) |item| {
        locals.appendAssumeCapacity(item.result);
        locals.appendSliceAssumeCapacity(item.extra);
        projection = if (projection) |lhs| try a.emit(item.token, .{ .logical_and = .{ .lhs = lhs, .rhs = item.formula } }, null) else item.formula;
    }
    const input = if (binder) |lhs| if (projection) |rhs|
        try a.emit(a.tree.nodeMainToken(r.variables), .{ .logical_and = .{ .lhs = lhs, .rhs = rhs } }, null)
    else
        lhs else projection orelse return unranged(a, r);
    return .{ .input = input, .locals = locals };
}

fn lowerContribution(a: *Analyzer, r: @FieldType(Ast.Node.Data, "reducer"), value_node: Ast.Node.Index, criterion_node: Ast.Node.Index, sum: bool) Error!Contribution {
    const top = a.lowering.bindings.items.len;
    defer a.lowering.bindings.shrinkRetainingCapacity(top);
    const keys = try projectionBinders(a, r);
    const base = Lowering.enterPending(a);
    defer a.lowering.pending_base = base;
    const mark = a.lowering.pending_base;
    defer a.lowering.pending.shrinkRetainingCapacity(mark);
    const binder = try projectionFilter(a, r.body, r, false);
    var value: ?Ref = if (value_node != 0) try Lowering.lowerTerm(a, value_node) else null;
    const criterion = if (criterion_node != 0) try Lowering.lowerTerm(a, criterion_node) else null;
    const rows = try projectionRows(a, r, keys, binder, mark);
    const input = rows.input;
    var locals = rows.locals;
    if (sum and a.choices.declarations.items.len != 0) if (binder) |filter| {
        const mask = a.inference.info(a.inference.inst_types.items[value.?].?).mask;
        if (mask & bit(.f64) != 0 and choice_analysis.selectionCount(a, filter) == 1) if (try choice_analysis.weightSelection(a, filter, &locals)) |weight| {
            const token = a.tree.nodeMainToken(value_node);
            const ty = a.inference.inst_types.items[weight].?;
            try Types.unify(a, ty, a.inference.inst_types.items[value.?].?, token);
            value = try a.emit(token, .{ .multiply = .{ .lhs = value.?, .rhs = weight } }, ty);
        };
    };
    // With no relational projection the binder itself is the input.
    // Scalar operations report undefined results at evaluation time.
    const exact_binder = if (binder != null and Lowering.mayDrop(a, mark) and try rangesAll(a, binder.?, keys)) binder else null;
    const used = try RefMask.init(a.scratch, a.lowering.start, @intCast(a.builder.instructions.items.len));
    defer used.deinit(a.scratch);
    try Lowering.freeVariables(a, input, used);
    if (value) |v| try Lowering.freeVariables(a, v, used);
    if (criterion) |c| try Lowering.freeVariables(a, c, used);
    for (locals.items) |local| used.set(local, false);
    var groups: std.ArrayList(Ref) = .empty;
    var refs = used.bits.iterator(.{});
    while (refs.next()) |offset| try groups.append(a.gpa, used.start + @as(Ref, @intCast(offset)));
    return .{ .groups = groups.items, .keys = keys, .locals = locals.items, .input = input, .exact_binder = exact_binder, .value = value, .criterion = criterion };
}

/// A decision value bound in the binder is determined by its data
/// keys. It can be used in the value, but cannot identify a missing row.
fn decisionBinding(a: *Analyzer, binder: Ref, key: Ref) bool {
    switch (a.builder.instructions.items[binder].data) {
        .logical_and => |pair| return decisionBinding(a, pair.lhs, key) or decisionBinding(a, pair.rhs, key),
        .exists => |q| return decisionBinding(a, q.body, key),
        .call => |call| {
            const marks = a.provisional.columns(call.relation);
            if (marks.len != call.arguments.len) return false;
            for (call.arguments, marks) |arg, symbolic| if (arg == key and symbolic) return true;
        },
        else => {},
    }
    return false;
}

fn declareCoverage(a: *Analyzer, rows: Contribution, token: Ast.TokenIndex) Error!?*const Coverage {
    const binder = rows.exact_binder orelse return null;
    const id: RelationId = @intCast(a.builder.relations.items.len);
    var columns: std.ArrayList(TypeVar) = try .initCapacity(a.scratch, rows.groups.len + rows.keys.len);
    for (rows.groups) |group| columns.appendAssumeCapacity(a.inference.inst_types.items[group].?);
    var positions: std.ArrayList(usize) = try .initCapacity(a.scratch, rows.keys.len);
    for (rows.keys, 0..) |key, i| {
        if (decisionBinding(a, binder, key)) continue;
        positions.appendAssumeCapacity(i);
        columns.appendAssumeCapacity(a.inference.inst_types.items[key].?);
    }
    const name = try std.fmt.allocPrint(a.gpa, "{s}$contribution{d}", .{ a.builder.relations.items[a.lowering.relation].name, id });
    try a.addRelation(columns.items, .{ .name = name, .columns = &.{} });
    a.casts.has_coverage = true;
    // Keep site metadata out of the instruction union. Bound expansion
    // can share it: positions in the key list survive variable renaming.
    const site = try a.gpa.create(Coverage);
    site.* = .{ .report = id, .keys = rows.keys.len, .positions = try a.gpa.dupe(usize, positions.items), .token = token };
    return site;
}

/// Lower the reducer `index` (`sum { value for xs where body else default }`)
/// to a `reduce` over the assignments of `xs` that satisfy `body`. Its
/// groups are the variables bound outside it that it reads. With `into`,
/// the reducer defines that variable and the formula is returned;
/// otherwise a fresh result is returned and the formula waits in
/// `pending` for the formula around the term.
///
/// A constant `else default` (for groups without contributions) is the
/// aggregate's `default`. Any other is
/// `(exists xs { body } and reduce) or (not exists xs { body } and result = default)`,
/// so the core and the planner see only constructs they already have.
pub fn lowerReducer(a: *Analyzer, index: Ast.Node.Index, into: ?Ref, grouped_default: ?Ast.Node.Index) Error!Ref {
    const n = a.tree.node(index);
    var r = n.data.reducer;
    if (grouped_default) |fallback| r.default = fallback;
    const token = n.main_token;
    // Resolved ahead of lowering, as the names of reads are.
    const kind = a.names.aggregate_kinds[index].?;
    const name = @tagName(kind);
    if (kind == .count and r.value != 0) return a.fail(.invalid_aggregate, a.tree.nodeMainToken(r.value), "count takes no value; it counts the assignments: count {{ for x where ... }}", .{});
    if (kind != .count and r.value == 0) return a.fail(.invalid_aggregate, token, "{s} needs a value: {s} {{ value for x where ... }}", .{ name, name });
    // `argmin { result, criterion for ... }`, `quantile { value, p for ... }`,
    // `stringAgg { value, separator for ... }`.
    const block = if (r.value != 0 and a.tree.nodeTag(r.value) == .block) a.tree.nodeData(r.value).block else null;
    const expr = if (block) |b| b.body else r.value;
    const value_node: Ast.Node.Index, const second_node: Ast.Node.Index = if (expr != 0 and a.tree.nodeTag(expr) == .reducer_arguments)
        a.tree.nodeData(expr).node_and_node
    else
        .{ expr, 0 };
    const second_usage: ?[]const u8 = switch (kind) {
        .argmin => "argmin { result, criterion for x where ... }",
        .argmax => "argmax { result, criterion for x where ... }",
        .quantile => "quantile { value, p for x where ... }, p a constant between 0 and 1",
        .stringAgg => "stringAgg { value, separator for x where ... }, the separator a constant string",
        else => null,
    };
    if (second_usage) |usage| {
        if (second_node == 0) return a.fail(.invalid_aggregate, token, "{s} takes two arguments: " ++ "{s}", .{ name, usage });
    } else if (second_node != 0) {
        return a.fail(.invalid_aggregate, a.tree.nodeMainToken(r.value), "{s} takes one value before `for`", .{name});
    }
    var parameter: ?Value = null;
    if (kind == .quantile or kind == .stringAgg) {
        const literal = (try Lowering.literalValue(a, second_node)) orelse
            return a.fail(.invalid_aggregate, a.tree.firstToken(second_node), "the second argument of {s} must be a constant: {s}", .{ name, second_usage.? });
        parameter = switch (kind) {
            .quantile => blk: {
                const p = literal.toF64() orelse return a.fail(.type_mismatch, a.tree.firstToken(second_node), "the quantile of quantile must be a number between 0 and 1", .{});
                if (!(p >= 0 and p <= 1)) return a.fail(.invalid_literal, a.tree.firstToken(second_node), "the quantile of quantile must be between 0 and 1, found {d}", .{p});
                break :blk .{ .f64 = p };
            },
            .stringAgg => if (literal == .string) literal else return a.fail(.type_mismatch, a.tree.firstToken(second_node), "the separator of stringAgg must be a constant string", .{}),
            else => unreachable,
        };
    }
    // Every group has a value: `sum` and `count` are 0 without
    // contributions; the others say what they are with `orelse`.
    const zero = kind == .sum or kind == .count;
    if (zero and r.default != 0) return a.fail(.invalid_aggregate, a.tree.firstToken(r.default) - 1, "{s} of a group without contributions is 0, so it takes no `orelse`", .{name});
    if (!zero and r.default == 0) {
        const failure = a.fail(.invalid_aggregate, token, "{s} of a group without contributions has no value: give it one with `orelse`", .{name});
        if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "Write the value of an empty group after the braces, e.g. `{s} {{ ... }} orelse 0.0`.", .{name});
        return failure;
    }
    const result = into orelse try a.emit(token, .{ .variable = try std.fmt.allocPrint(a.gpa, "@{s}", .{name}) }, try Types.newType(a));
    const result_type = a.inference.inst_types.items[result].?;
    const rows = try lowerContribution(a, r, value_node, if (kind == .argmin or kind == .argmax) second_node else 0, kind == .sum);
    const value = rows.value;
    const criterion = rows.criterion;
    switch (kind) {
        .count => {
            // After the constraint, so a result declared otherwise fails
            // in `unify`'s terms, below.
            const cell = a.inference.info(result_type);
            if (cell.mask & bit(.u64) == 0 and cell.mask & ~numeric_types == 0) {
                var type_name: [maskNameCapacity]u8 = undefined;
                const failure = a.fail(.type_mismatch, token, "incompatible scalar types: count is a u64, and this is {s}", .{maskName(&type_name, cell.mask)});
                if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = "Declare the column `u64`, or convert the count: `c = count { ... } as i64` (`as f64` for a real).";
                return failure;
            }
            try Types.constrain(a, result_type, bit(.u64), token);
            a.inference.info(result_type).counted = true;
        },
        .sum, .min, .max => {
            const value_type = a.inference.inst_types.items[value.?].?;
            try Types.constrain(a, value_type, numeric_types, token);
            try Types.unify(a, value_type, result_type, token);
        },
        .avg, .median, .quantile, .stddev => {
            try Types.constrain(a, a.inference.inst_types.items[value.?].?, numeric_types, token);
            try Types.constrain(a, result_type, bit(.f64), token);
        },
        .argmin, .argmax => {
            try Types.unify(a, a.inference.inst_types.items[value.?].?, result_type, token);
            try Types.constrain(a, a.inference.inst_types.items[criterion.?].?, all_types & ~bit(.bool), token);
        },
        .stringAgg => {
            try Types.constrain(a, a.inference.inst_types.items[value.?].?, bit(.string), token);
            try Types.constrain(a, result_type, bit(.string), token);
        },
    }
    const arguments = try a.gpa.alloc(Ref, rows.keys.len + @intFromBool(value != null) + @intFromBool(criterion != null));
    @memcpy(arguments[0..rows.keys.len], rows.keys);
    if (value) |v| arguments[rows.keys.len] = v;
    if (criterion) |c| arguments[rows.keys.len + 1] = c;
    const aggregates = try a.gpa.alloc(Aggregate, 1);
    // Diagnostics about the aggregate point at `sum`.
    var location = a.locations[token];
    location.end = a.locations[token].end;
    aggregates[0] = .{ .kind = kind, .arguments = arguments, .result = result, .location = location, .parameter = parameter };
    const base = Lowering.enterPending(a);
    defer a.lowering.pending_base = base;
    const default_mark = a.lowering.pending_base;
    const default: ?Ref = if (r.default == 0) null else try Lowering.lowerTerm(a, r.default);
    const may_drop = Lowering.mayDrop(a, default_mark);
    if (default) |d| try Types.unify(a, a.inference.inst_types.items[d].?, result_type, a.tree.nodeMainToken(r.default));
    // A constant default is the reduce's own: it gives empty groups
    // their value as `sum` gives them 0.
    const constant = if (default) |d| a.builder.instructions.items[d].data == .constant else false;
    if (constant) aggregates[0].default = a.builder.instructions.items[default.?].data.constant;
    const reduce = try a.emit(token, .{ .reduce = .{
        .input = rows.input,
        .post = null,
        .groups = rows.groups,
        .locals = rows.locals,
        .aggregates = aggregates,
        .coverage = try declareCoverage(a, rows, token),
    } }, null);
    const formula = if (default == null or constant) reduce else blk: {
        // An exact group is empty only if its binder is empty. Testing
        // projected rows instead would hide the coverage failure when
        // every required contribution is missing. Inferred groups need
        // the reads too, since those can supply the iteration keys.
        const witness = try a.emit(token, .{ .exists = .{
            .variables = if (rows.exact_binder != null) rows.keys else rows.locals,
            .body = rows.exact_binder orelse rows.input,
        } }, null);
        const some = try a.emit(token, .{ .logical_and = .{ .lhs = witness, .rhs = reduce } }, null);
        const none = try a.emit(token, .{ .logical_not = witness }, null);
        const empty = try Lowering.guardedValue(a, token, none, result, default.?, default_mark);
        break :blk try a.emit(token, .{ .logical_or = .{ .lhs = some, .rhs = empty } }, null);
    };
    if (into != null) return formula;
    try a.lowering.pending.append(a.scratch, .{ .formula = formula, .result = result, .token = token, .may_drop = may_drop });
    return result;
}

pub fn projectionBounds(a: *Analyzer, binder: Ref, variables: []const Ref) Error!RefMask {
    const bound = try RefMask.init(a.scratch, a.lowering.start, @intCast(a.builder.instructions.items.len));
    errdefer bound.deinit(a.scratch);
    // The enclosing formula supplies the groups. `where i = group`
    // therefore states a singleton domain for each group.
    try Lowering.freeVariables(a, binder, bound);
    for (variables) |v| bound.set(v, false);
    try safety.init(a).saturate(binder, bound);
    return bound;
}

/// Whether formula `binder` binds every variable of `variables`.
fn rangesAll(a: *Analyzer, binder: Ref, variables: []const Ref) Error!bool {
    const bound = try projectionBounds(a, binder, variables);
    defer bound.deinit(a.scratch);
    for (variables) |v| if (!bound.get(v)) return false;
    return true;
}

/// An epigraph makes the iteration keys requirement parameters. Only
/// the private results of the value's reads are existential here.
pub fn valueRows(a: *Analyzer, r: @FieldType(Ast.Node.Data, "reducer")) Error!Ref {
    const token = a.tree.nodeMainToken(r.variables);
    const mark = a.lowering.pending.items.len;
    if (r.value != 0) {
        const value_node: Ast.Node.Index, const second_node: Ast.Node.Index = if (a.tree.nodeTag(r.value) == .reducer_arguments) a.tree.nodeData(r.value).node_and_node else .{ r.value, 0 };
        try typeReadKeys(a, r.value);
        _ = try Lowering.lowerTerm(a, value_node);
        if (second_node != 0) _ = try Lowering.lowerTerm(a, second_node);
    }
    const reads = a.lowering.pending.items[mark..];
    if (reads.len == 0) return unranged(a, r);
    var rows = reads[0].formula;
    var results: std.ArrayList(Ref) = .empty;
    for (reads) |read| {
        try results.append(a.gpa, read.result);
        try results.appendSlice(a.gpa, read.extra);
    }
    const bound = results.items;
    for (reads[1..]) |read| rows = try a.emit(read.token, .{ .logical_and = .{ .lhs = rows, .rhs = read.formula } }, null);
    a.lowering.pending.shrinkRetainingCapacity(mark);
    return a.emit(token, .{ .exists = .{ .variables = bound, .body = rows } }, null);
}

/// Gives the variables that are keys of a read in the term `index`
/// the types of those keys, ahead of lowering it. A term is lowered
/// left to right, and a field read needs the entity of its key: in
/// `sum { j.cpu * assign[j, m] for j }` the read after it says what `j`
/// is, as a `where` before the value would.
fn typeReadKeys(a: *Analyzer, index: Ast.Node.Index) Error!void {
    const first = a.tree.firstToken(index);
    const last = a.tree.lastToken(index);
    for (symbolic_analysis.nodesBetween(a, first, last)) |node| {
        const read = Names.readOf(a, node) orelse continue;
        if (read.arguments.len == 0) continue;
        const resolved = try Names.resolveName(a, read.name);
        if (isStandard(resolved)) continue;
        // What is wrong with a read, lowering it reports.
        const id = a.names.relations.get(resolved) orelse continue;
        const keys = (try lookups.readColumns(a, id, lookups.readWidth(a, read))) orelse continue;
        if (keys.len != read.arguments.len) continue;
        for (read.arguments, keys) |argument, key| {
            if (a.tree.nodeTag(argument) != .identifier) continue;
            const token = a.tree.nodeMainToken(argument);
            const variable = a.lookup(a.tree.tokenSlice(token)) orelse continue;
            try entity_analysis.unifyColumn(a, id, key, a.inference.inst_types.items[variable].?, token);
        }
    }
}

/// A reducer without `where` or `in` whose value reads no relation:
/// nothing ranges its `for` variables.
fn unranged(a: *Analyzer, r: @FieldType(Ast.Node.Data, "reducer")) Error {
    const variable = a.tree.listItems(r.variables).?[0];
    const token = a.tree.nodeMainToken(variable);
    return a.fail(.unbound_variable, token, "nothing ranges '{s}': give it a domain (`for {s} in relation`) or a formula (`for {s} where ...`), or read a relation with it in the value", .{ a.tree.tokenSlice(token), a.tree.tokenSlice(token), a.tree.tokenSlice(token) });
}
