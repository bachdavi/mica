//! Infer which head columns may carry symbolic decision values before lowering.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const Analyzer = @import("Analyzer.zig");
const Names = @import("Names.zig");
const reducers = @import("aggregates.zig");
const requirements = @import("checks.zig");
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const Declaration = Names.Declaration;
const Ref = Air.Ref;
const RelationId = Air.RelationId;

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

/// A definition as `markSymbolicHeads` reads it. `parameters` are the
/// head's variables when its columns can hold decision values (a `define`,
/// not the keys of a `choose` or a requirement), else empty. `held` are the
/// body's variables that hold decision values so far.
const SymbolicBody = struct {
    relation: RelationId,
    parameters: []const ?[]const u8,
    calls: []const Call,
    /// The body's reads (`name[...]`): the relation and the name's token.
    reads: []const Read,
    equations: []const [2]Ast.Node.Index,
    held: std.ArrayList([]const u8) = .empty,

    const Call = struct { callee: RelationId, arguments: []const Ast.Node.Index };
    const Read = struct { callee: RelationId, token: Ast.TokenIndex };

    fn holds(body: *const SymbolicBody, name: []const u8) bool {
        for (body.held.items) |held| if (std.mem.eql(u8, held, name)) return true;
        return false;
    }
};

fn markHeld(a: *Analyzer, body: *SymbolicBody, name: []const u8) Allocator.Error!bool {
    if (std.mem.eql(u8, name, "_") or body.holds(name)) return false;
    try body.held.append(a.scratch, name);
    return true;
}

/// Fills `symbolic_heads` from syntax, before any body is lowered, so it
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
/// `decisions` infers from the lowered program (asserted there), and a
/// mark too many only makes `reducerEquation` compare.
pub fn markSymbolicHeads(a: *Analyzer) Error!void {
    const heads = try a.scratch.alloc([]bool, a.builder.relations.items.len);
    for (heads, a.inference.columns.items, a.builder.relations.items) |*marks, columns, signature| {
        marks.* = try a.scratch.alloc(bool, columns.len);
        @memset(marks.*, false);
        if (signature.kind == .variable) @memset(marks.*[signature.kind.variable.key_count..], true);
    }
    // A chosen entity is represented by guarded data columns, but a
    // numeric field read from it can become a symbolic weighted sum.
    for (a.builder.relations.items, heads) |signature, marks| if (signature.choiceBits() != null) {
        @memset(marks[signature.key.declared().len..], true);
    };
    const Site = struct { token: Ast.TokenIndex, node: Ast.Node.Index };
    var call_sites: std.ArrayList(Site) = .empty;
    var equation_sites: std.ArrayList(Site) = .empty;
    var read_sites: std.ArrayList(Site) = .empty;
    for (a.tree.nodes.items(.tag), a.tree.nodes.items(.main_token), 0..) |tag, main_token, index| switch (tag) {
        .call => try call_sites.append(a.scratch, .{ .token = main_token, .node = @intCast(index) }),
        .read => try read_sites.append(a.scratch, .{ .token = main_token, .node = @intCast(index) }),
        .identifier => if (a.names.bare_reads[index]) try read_sites.append(a.scratch, .{ .token = main_token, .node = @intCast(index) }),
        .equal, .local_binding => try equation_sites.append(a.scratch, .{ .token = main_token, .node = @intCast(index) }),
        else => {},
    };
    // By token, so a body finds its sites by its tokens (`siteRange`):
    // a scan of every site per body would be quadratic in the program.
    for ([_]*std.ArrayList(Site){ &call_sites, &equation_sites, &read_sites }) |sites| {
        std.mem.sort(Site, sites.items, {}, struct {
            fn less(_: void, l: Site, r: Site) bool {
                return l.token < r.token;
            }
        }.less);
    }
    var bodies: std.ArrayList(SymbolicBody) = try .initCapacity(a.scratch, a.decls.entries.items.len);
    for (a.decls.entries.items) |entry| {
        a.names.scope = entry.scope;
        const def = a.tree.fullDefinition(entry.node).?;
        if (def.headless) continue;
        const id = try Names.relation(a, def.name);
        if (def.kind == .minimize_decl or def.kind == .maximize_decl) @memset(heads[id], true);
        const node = def.body orelse continue;
        const first = a.tree.firstToken(node);
        const last = a.tree.lastToken(node);
        var calls: std.ArrayList(SymbolicBody.Call) = .empty;
        for (siteRange(Site, call_sites.items, first, last)) |site| {
            const call = a.tree.fullCall(site.node).?;
            const callee = a.names.relations.get(try Names.resolveName(a, call.name)) orelse continue;
            if (callee >= heads.len) continue;
            const width = heads[callee].len;
            const arguments = call.arguments;
            if (arguments.len == width) {
                try calls.append(a.scratch, .{ .callee = callee, .arguments = arguments });
            } else if (a.entities.layouts.get(callee)) |layout| {
                if (layout.len != arguments.len) continue;
                const expanded = try a.scratch.alloc(Ast.Node.Index, width);
                for (arguments, layout) |arg, param| @memset(expanded[param.column..][0..param.width], arg);
                try calls.append(a.scratch, .{ .callee = callee, .arguments = expanded });
            }
        }
        var reads: std.ArrayList(SymbolicBody.Read) = .empty;
        for (siteRange(Site, read_sites.items, first, last)) |site| {
            const callee = a.names.relations.get(try Names.resolveName(a, Names.readOf(a, site.node).?.name)) orelse continue;
            if (callee < heads.len) try reads.append(a.scratch, .{ .callee = callee, .token = site.token });
        }
        var equations: std.ArrayList([2]Ast.Node.Index) = .empty;
        for (siteRange(Site, equation_sites.items, first, last)) |site| {
            const data = a.tree.nodeData(site.node);
            if (data == .binding) {
                const binding = data.binding;
                if (a.tree.listItems(binding.name)) |names| {
                    for (names) |name| try equations.append(a.scratch, .{ name, binding.value });
                } else try equations.append(a.scratch, .{ binding.name, binding.value });
            } else try equations.append(a.scratch, data.node_and_node);
        }
        const keyed = def.kind == .choose_decl or def.kind == .require_decl or def.kind == .expect_decl;
        const layout = a.entities.layouts.get(id);
        const expanded = layout != null and layout.?.len == def.parameters.len;
        const parameters = try a.scratch.alloc(?[]const u8, if (keyed or (!expanded and def.parameters.len != heads[id].len)) 0 else heads[id].len);
        if (parameters.len != 0) for (def.parameters, 0..) |marked, i| {
            const param = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
            const name: ?[]const u8 = switch (a.tree.nodeTag(param)) {
                .typed_binding => a.tree.tokenSlice(a.tree.nodeMainToken(a.tree.nodeData(param).binding.name)),
                .identifier => a.tree.tokenSlice(a.tree.nodeMainToken(param)),
                else => null,
            };
            if (expanded) {
                const p = layout.?[i];
                @memset(parameters[p.column..][0..p.width], name);
            } else parameters[i] = name;
        };
        bodies.appendAssumeCapacity(.{ .relation = id, .parameters = parameters, .calls = calls.items, .reads = reads.items, .equations = equations.items });
    }
    var helpers = false;
    while (true) {
        var changed = false;
        for (bodies.items) |*body| {
            var grew = true;
            while (grew) {
                grew = false;
                for (body.calls) |call| {
                    const marks = heads[call.callee];
                    var passes = false;
                    for (call.arguments, marks) |argument, mark| {
                        const name = variableName(a, argument) orelse continue;
                        if (mark) {
                            if (try markHeld(a, body, name)) grew = true;
                        } else if (body.holds(name)) passes = true;
                    }
                    if (!helpers or !passes) continue;
                    for (call.arguments) |argument| {
                        if (try markHeld(a, body, variableName(a, argument) orelse continue)) grew = true;
                    }
                }
                for (body.equations) |sides| for ([_]usize{ 0, 1 }) |side| {
                    if (!readsHeld(a, body, heads, sides[side])) continue;
                    if (try markOperands(a, body, sides[1 - side])) grew = true;
                };
            }
            if (body.parameters.len == 0) continue;
            for (body.parameters, heads[body.relation]) |parameter, *mark| {
                if (mark.* or !body.holds(parameter orelse continue)) continue;
                mark.* = true;
                changed = true;
            }
        }
        // Helpers last: by then a column still unmarked is one no
        // definition computes from decisions.
        if (changed) continue;
        if (helpers) break;
        helpers = true;
    }
    a.inference.symbolic_heads = heads;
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

/// The sites of `sites` (ordered by `token`) from token `first` to
/// `last`.
fn siteRange(comptime Site: type, sites: []const Site, first: Ast.TokenIndex, last: Ast.TokenIndex) []const Site {
    var low: usize = 0;
    var high: usize = sites.len;
    while (low < high) {
        const mid = low + (high - low) / 2;
        if (sites[mid].token < first) low = mid + 1 else high = mid;
    }
    var end = low;
    while (end < sites.len and sites[end].token <= last) end += 1;
    return sites[low..end];
}

/// Whether the term `index` reads a variable of `body.held` or a
/// column marked in `heads` (`make[p]`), in a reducer too.
fn readsHeld(a: *const Analyzer, body: *const SymbolicBody, heads: []const []const bool, index: Ast.Node.Index) bool {
    const first = a.tree.firstToken(index);
    const last = a.tree.lastToken(index);
    for (body.reads) |read| {
        if (read.token < first or read.token > last) continue;
        if (std.mem.indexOfScalar(bool, heads[read.callee], true) != null) return true;
    }
    if (body.held.items.len == 0) return false;
    for (first..last + 1) |token| {
        if (a.tree.tokenTag(@intCast(token)) == .identifier and body.holds(a.tree.tokenSlice(@intCast(token)))) return true;
    }
    return false;
}

/// Adds the variables the term `index` computes with to `body.held`:
/// its identifiers outside reducers and outside the brackets of a read
/// (keys are data), other than names of relations, the entity of a field
/// read (`j.cpu` is data) and the field.
fn markOperands(a: *Analyzer, body: *SymbolicBody, index: Ast.Node.Index) Allocator.Error!bool {
    if (a.tree.nodeTag(index) == .identifier and a.tree.nodeData(index) == .node) return markHeld(a, body, a.tree.tokenSlice(a.tree.nodeMainToken(index)));
    var grew = false;
    var depth: usize = 0;
    const last = a.tree.lastToken(index);
    for (a.tree.firstToken(index)..last + 1) |i| {
        const token: Ast.TokenIndex = @intCast(i);
        switch (a.tree.tokenTag(token)) {
            .brace_open, .bracket_open => depth += 1,
            .brace_close, .bracket_close => depth -= 1,
            .identifier => {
                if (depth != 0) continue;
                if (token > 0 and (a.tree.tokenTag(token - 1) == .period or a.tree.tokenTag(token - 1) == .double_colon)) continue;
                if (token < last) switch (a.tree.tokenTag(token + 1)) {
                    .period, .brace_open, .bracket_open, .double_colon => continue,
                    else => {},
                };
                if (try markHeld(a, body, a.tree.tokenSlice(token))) grew = true;
            },
            else => {},
        }
    }
    return grew;
}

/// Whether the body being lowered passes the variable `name` to a call
/// at a column that holds decision values (`symbolic_heads`): the call
/// binds it, so `name = sum { ... }` compares the two and does not define
/// `name`. Names are unique along a scope chain (no shadowing); a
/// same-named variable of a sibling scope only costs the comparison.
fn boundSymbolically(a: *Analyzer, name: []const u8) Error!bool {
    const tags = a.tree.nodes.items(.tag);
    for (nodesBetween(a, a.lowering.body_tokens[0], a.lowering.body_tokens[1])) |index| {
        if (tags[index] != .call) continue;
        const call = a.tree.fullCall(index).?;
        const id = a.names.relations.get(try Names.resolveName(a, call.name)) orelse continue;
        if (id >= a.inference.symbolic_heads.len) continue;
        const marks = a.inference.symbolic_heads[id];
        const arguments = call.arguments;
        if (marks.len != arguments.len) continue;
        for (arguments, marks) |argument, symbolic| {
            if (!symbolic or a.tree.nodeTag(argument) != .identifier) continue;
            if (std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(argument)), name)) return true;
        }
    }
    return false;
}

/// `x = sum { ... }` with `x` a variable the reducer does not read and a
/// data value: the reducer defines `x` itself, as an aggregate result.
/// Wherever something else binds `x`, the planner then joins on it, which
/// for data is the same as comparing. Null otherwise: a reducer that reads
/// decisions, or an `x` a call binds to a decision value
/// (`boundSymbolically`), would join on a decision value, which selects no
/// row. The equation is then an ordinary one, and `Core` decides whether
/// it defines `x` or compares (`forall m, d where demand(m, d) { sum {
/// ... } = d }` compares).
pub fn reducerEquation(a: *Analyzer, n: Ast.Node, negative: bool) Error!?Ref {
    const operands = n.data.node_and_node;
    for ([_]usize{ 0, 1 }) |side| {
        const target = a.ungrouped(operands[side]);
        const other = a.ungrouped(operands[1 - side]);
        if (a.tree.nodeTag(target) != .reducer or a.tree.nodeTag(other) != .identifier or a.tree.nodeData(other) == .node) continue;
        const name = a.tree.tokenSlice(a.tree.nodeMainToken(other));
        if (std.mem.eql(u8, name, "_") or a.decisionOperand(other) != null) continue;
        const variable = a.lookup(name) orelse continue;
        const first = a.tree.nodeMainToken(target);
        const reads = for (first..a.tree.lastToken(target) + 1) |token| {
            if (a.tree.tokenTag(@intCast(token)) == .identifier and std.mem.eql(u8, a.tree.tokenSlice(@intCast(token)), name)) break true;
        } else false;
        if (reads) continue;
        if (requirements.readsDecisionValues(a, target) or try boundSymbolically(a, name)) continue;
        return try reducers.lowerReducer(a, target, variable, negative);
    }
    return null;
}
