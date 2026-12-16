//! Infer which head columns may carry symbolic decision values before lowering.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const Calls = @import("../Calls.zig");
const Analyzer = @import("Analyzer.zig");
const Names = @import("Names.zig");
const Error = Analyzer.Error;
const Declaration = Names.Declaration;
const RelationId = Air.RelationId;

/// Scratch facts for lowering only. Generated relations are added later
/// and have no syntax-level columns. Core computes the final dependencies.
pub const Facts = struct {
    heads: []const []const bool = &.{},

    pub fn columns(facts: Facts, id: RelationId) []const bool {
        return if (id < facts.heads.len) facts.heads[id] else &.{};
    }
};

/// The variable an argument or operand names, if it is one: `x`, `(x)`,
/// or the `x` of `x else 0.0`.
pub fn variableName(a: *const Analyzer, index: Ast.Node.Index) ?[]const u8 {
    const node = a.ungrouped(index);
    return switch (a.tree.nodeTag(node)) {
        .identifier => a.tree.tokenSlice(a.tree.nodeMainToken(node)),
        .defaulted => variableName(a, a.tree.nodeData(node).node_and_node[0]),
        else => null,
    };
}

/// A definition whose parameters can carry decisions. `held` is indexed
/// by variable declaration, shared across disjoint definition scopes.
const SymbolicBody = struct {
    relation: RelationId,
    parameters: []const Ast.Node.Index,
    calls: []const Call,
    equations: []const [2]Ast.Node.Index,
    held: []bool,

    const Call = struct { callee: RelationId, arguments: []const Ast.Node.Index };
    fn mark(body: *const SymbolicBody, variable: Ast.Node.Index) bool {
        if (variable == 0 or body.held[variable]) return false;
        body.held[variable] = true;
        return true;
    }
};

pub fn variableOf(a: *const Analyzer, index: Ast.Node.Index) Ast.Node.Index {
    const node = a.ungrouped(index);
    return switch (a.names.tags[node]) {
        .defaulted => variableOf(a, a.tree.nodeData(node).node_and_node[0]),
        .typed_binding => a.tree.nodeData(node).binding.name,
        .key_binding => variableOf(a, a.tree.nodeData(node).node),
        else => a.names.variables[node],
    };
}

/// Fills provisional heads from syntax, before any body is lowered, so it
/// does not depend on declaration order: the decision columns of a `choose`,
/// an objective's value, and the `define` columns computed from those. In a
/// body, a variable holds a decision value where
/// - a call binds it at a marked column,
/// - an equation relates it to a term that reads such a variable or
///   column (`t = 2.0 * x`, `t = sum { x for ... }`, `t = make[p]`), or
/// - a call passes such a variable at an unmarked column, which only a
///   helper expanded at the call accepts, and passes it too.
/// A head column is marked where a definition's parameter is such a
/// variable. Marks only grow, to a fixed point; they cover what
/// `decisions` infers from the lowered program (asserted there).
pub fn markSymbolicHeads(a: *Analyzer) Error!void {
    const heads = try a.scratch.alloc([]bool, a.builder.relations.items.len);
    for (heads, a.inference.columns.items, a.builder.relations.items) |*marks, columns, signature| {
        marks.* = try a.scratch.alloc(bool, columns.len);
        @memset(marks.*, false);
        switch (signature.kind) {
            .variable => |v| @memset(marks.*[v.key_count..], true),
            .minimize, .maximize => @memset(marks.*, true),
            .relation, .requirement => {},
        }
    }
    // A chosen entity is represented by guarded data columns, but a
    // numeric field read from it can become a symbolic weighted sum.
    for (a.builder.relations.items, heads) |signature, marks| if (signature.choiceBits() != null) {
        @memset(marks[signature.key.declared().len..], true);
    };
    a.provisional.heads = heads;
    for (heads) |marks| {
        if (std.mem.indexOfScalar(bool, marks, true) != null) break;
    } else return;
    const held = try a.scratch.alloc(bool, a.tree.nodes.len);
    @memset(held, false);
    var bodies: std.ArrayList(SymbolicBody) = try .initCapacity(a.scratch, a.decls.entries.items.len);
    // AIR calls do not exist yet. Index the resolved readers of each head
    // by definition, including scalar reads inside equations.
    const readers = try a.scratch.alloc(std.ArrayList(u32), heads.len);
    @memset(readers, .empty);
    for (a.decls.entries.items) |entry| {
        a.names.scope = entry.scope;
        const def = a.tree.fullDefinition(entry.node).?;
        if (def.headless) continue;
        const id = try Names.relation(a, def.name);
        if (a.builder.relations.items[id].kind != .relation or heads[id].len == 0) continue;
        const node = def.body orelse continue;
        const layout = a.entities.layouts.get(id);
        const expanded = layout != null and layout.?.len == def.parameters.len;
        if (!expanded and def.parameters.len != heads[id].len) continue;
        const first = a.tree.firstToken(node);
        const last = a.tree.lastToken(node);
        var calls: std.ArrayList(SymbolicBody.Call) = .empty;
        const nodes = nodesBetween(a, first, last);
        for (nodes) |site| {
            const access = resolvedAccess(a, site) orelse continue;
            const callee = access.callee;
            const reader: u32 = @intCast(bodies.items.len);
            if (readers[callee].getLastOrNull() != reader) try readers[callee].append(a.scratch, reader);
            if (a.names.tags[site] != .call) continue;
            const width = heads[callee].len;
            const arguments = access.arguments;
            if (arguments.len == width) {
                try calls.append(a.scratch, .{ .callee = callee, .arguments = arguments });
            } else if (a.entities.layouts.get(callee)) |callee_layout| {
                if (callee_layout.len != arguments.len) continue;
                const flattened = try a.scratch.alloc(Ast.Node.Index, width);
                for (arguments, callee_layout) |arg, param| @memset(flattened[param.column..][0..param.width], arg);
                try calls.append(a.scratch, .{ .callee = callee, .arguments = flattened });
            }
        }
        var equations: std.ArrayList([2]Ast.Node.Index) = .empty;
        for (nodes) |site| {
            if (a.names.tags[site] != .equal and a.names.tags[site] != .local_binding) continue;
            const data = a.tree.nodeData(site);
            if (data == .binding) {
                const binding = data.binding;
                if (a.tree.listItems(binding.name)) |names| {
                    for (names) |name| try equations.append(a.scratch, .{ name, binding.value });
                } else try equations.append(a.scratch, .{ binding.name, binding.value });
            } else try equations.append(a.scratch, data.node_and_node);
        }
        const parameters = try a.scratch.alloc(Ast.Node.Index, heads[id].len);
        for (def.parameters, 0..) |marked, i| {
            const name = variableOf(a, marked);
            if (expanded) {
                const p = layout.?[i];
                @memset(parameters[p.column..][0..p.width], name);
            } else parameters[i] = name;
        }
        bodies.appendAssumeCapacity(.{ .relation = id, .parameters = parameters, .calls = calls.items, .held = held, .equations = equations.items });
    }
    var pending = try Calls.Worklist.init(a.scratch, bodies.items.len);
    // Helpers last: by then a column still unmarked is one no definition
    // computes from decisions. Both rounds start only at symbolic heads.
    for ([_]bool{ false, true }) |helpers| {
        for (heads, readers) |marks, consumers| {
            if (std.mem.indexOfScalar(bool, marks, true) == null) continue;
            for (consumers.items) |reader| pending.add(reader);
        }
        while (pending.pop()) |index| {
            const body = &bodies.items[index];
            var grew = true;
            while (grew) {
                grew = false;
                for (body.calls) |call| {
                    const marks = heads[call.callee];
                    var passes = false;
                    for (call.arguments, marks) |argument, mark| {
                        const variable = variableOf(a, argument);
                        if (mark) {
                            if (body.mark(variable)) grew = true;
                        } else if (held[variable]) passes = true;
                    }
                    if (!helpers or !passes) continue;
                    for (call.arguments) |argument| {
                        if (body.mark(variableOf(a, argument))) grew = true;
                    }
                }
                for (body.equations) |sides| for ([_]usize{ 0, 1 }) |side| {
                    if (!readsHeld(a, body, sides[side])) continue;
                    if (markOperands(a, body, sides[1 - side])) grew = true;
                };
            }
            var changed = false;
            for (body.parameters, heads[body.relation]) |parameter, *mark| {
                if (mark.* or !held[parameter]) continue;
                mark.* = true;
                changed = true;
            }
            if (changed) for (readers[body.relation].items) |reader| pending.add(reader);
        }
    }
}

/// The declaration holding `node`: the first at or after it.
pub fn declarationOf(a: *const Analyzer, node: Ast.Node.Index) ?Declaration {
    const entries = a.decls.entries.items;
    var low: usize = 0;
    var high: usize = entries.len;
    while (low < high) {
        const mid = low + (high - low) / 2;
        if (entries[mid].node < node) low = mid + 1 else high = mid;
    }
    return if (low < entries.len) entries[low] else null;
}

/// The nodes whose main token is from `first` to `last`, by token.
pub fn nodesBetween(a: *const Analyzer, first: Ast.TokenIndex, last: Ast.TokenIndex) []const Ast.Node.Index {
    const tokens = a.tree.nodes.items(.main_token);
    const nodes = a.nodes_by_token;
    var low: usize = 0;
    var high: usize = nodes.len;
    while (low < high) {
        const mid = low + (high - low) / 2;
        if (tokens[nodes[mid]] < first) low = mid + 1 else high = mid;
    }
    var end = low;
    high = nodes.len;
    while (end < high) {
        const mid = end + (high - end) / 2;
        if (tokens[nodes[mid]] <= last) end = mid + 1 else high = mid;
    }
    return nodes[low..end];
}

/// A read uses the relation's value; a call can discard symbolic columns
/// with `_`. Consult the current head marks during fixed-point iteration.
pub fn readsDecisionValues(a: *const Analyzer, index: Ast.Node.Index) bool {
    for (nodesBetween(a, a.tree.firstToken(index), a.tree.lastToken(index))) |node| {
        if (readsDecisionAt(a, node)) return true;
    }
    return false;
}

pub fn resolvedAccess(a: *const Analyzer, node: Ast.Node.Index) ?SymbolicBody.Call {
    const call = switch (a.names.tags[node]) {
        .read => Names.readOf(a, node).?,
        .call => a.tree.fullCall(node).?,
        else => return null,
    };
    const name = a.names.resolved_names[call.name] orelse return null;
    const id = a.names.relations.get(name) orelse return null;
    if (id >= a.provisional.heads.len) return null;
    return .{ .callee = id, .arguments = call.arguments };
}

fn readsDecisionAt(a: *const Analyzer, node: Ast.Node.Index) bool {
    const call = resolvedAccess(a, node) orelse return false;
    const marks = a.provisional.heads[call.callee];
    if (a.names.tags[node] != .call) return std.mem.indexOfScalar(bool, marks, true) != null;
    if (call.arguments.len != marks.len) return false;
    for (call.arguments, marks) |arg, mark| {
        if (!mark) continue;
        if (a.tree.nodeTag(arg) != .identifier or !std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(arg)), "_")) return true;
    }
    return false;
}

fn readsHeld(a: *const Analyzer, body: *const SymbolicBody, index: Ast.Node.Index) bool {
    if (body.held[variableOf(a, index)]) return true;
    for (nodesBetween(a, a.tree.firstToken(index), a.tree.lastToken(index))) |node| {
        if (body.held[a.names.variables[node]] or readsDecisionAt(a, node)) return true;
    }
    return false;
}

/// Adds the variables the term `index` computes with to `body.held`:
/// its identifiers outside reducers and outside the brackets of a read
/// (keys are data), other than names of relations, the entity of a field
/// read (`j.cpu` is data) and the field.
fn markOperands(a: *const Analyzer, body: *const SymbolicBody, index: Ast.Node.Index) bool {
    const node = a.ungrouped(index);
    const data = a.tree.nodeData(node);
    switch (a.names.tags[node]) {
        .identifier, .typed_binding => return body.mark(variableOf(a, node)),
        .negate => return markOperands(a, body, data.node),
        .cast => return markOperands(a, body, data.node_and_node[0]),
        .add, .subtract, .multiply, .divide, .remainder, .field_default => {
            const left = markOperands(a, body, data.node_and_node[0]);
            return markOperands(a, body, data.node_and_node[1]) or left;
        },
        else => return false,
    }
}
