//! Physical grounding DAG. The first nodes are the evaluator's SCCs, in
//! their original order. Matrix operators consume SCCs and the ordered
//! decision layout. The last operator fuses assembly and indicator lowering:
//! exact disjunctions are live until all unconditional rows are available.
//! All slices belong to the caller's scratch arena.
const std = @import("std");
const Plan = @import("Plan.zig");
const Air = @import("../language/Air.zig");
const GroundPlan = @This();
const Allocator = std.mem.Allocator;

nodes: []Node,
pub const Id = enum(u32) { _ };
pub const Op = union(enum) {
    evaluate: usize,
    layout,
    constraint_rows: Plan.RuleId,
    objective_terms: Plan.RuleId,
    assemble,
};
pub const Node = struct {
    op: Op,
    inputs: []const Id,
    needed: bool = false,
};

pub fn init(a: Allocator, plan: *const Plan, air: *const Air) !GroundPlan {
    const producer = try a.alloc(Id, plan.relations.len);
    const consumed = try a.alloc(bool, producer.len);
    @memset(consumed, false);
    var nodes: std.ArrayList(Node) = try .initCapacity(a, plan.stages.len * 2 + 2);
    var layout: std.ArrayList(Id) = .empty;
    var inputs: std.ArrayList(Id) = .empty;
    var rounds = false;
    for (plan.stages, 0..) |stage, i| {
        rounds = rounds or stage.round;
        const id: Id = @fromBackingInt(@intCast(i));
        for (stage.relations) |r| {
            producer[r] = id;
            if (plan.relations[r].kind == .variable) try layout.append(a, id);
        }
        var deps: std.ArrayList(Id) = .empty;
        for (stage.initial_rules) |rule_id| {
            const rule = plan.rules[rule_id];
            for (plan.graph.operators[rule.start..rule.end]) |op| {
                if (op.kind() != .scan) continue;
                const r = op.data.scan.source.relation;
                if (producer[r] == id) continue;
                consumed[r] = true;
                try deps.append(a, producer[r]);
            }
        }
        nodes.appendAssumeCapacity(.{ .op = .{ .evaluate = i }, .inputs = deps.items });
    }
    const columns: Id = @fromBackingInt(@intCast(nodes.items.len));
    nodes.appendAssumeCapacity(.{ .op = .layout, .inputs = layout.items });
    try inputs.append(a, columns);
    for (plan.stages, 0..) |stage, i| {
        const id: Id = @fromBackingInt(@intCast(i));
        if (!rounds and !stage.recursive and stage.initial_rules.len == 1 and stage.relations.len == 1) {
            const rule_id = stage.initial_rules[0];
            const rule = plan.rules[rule_id];
            const r = plan.relations[rule.target];
            if (rule.sink != null and !consumed[rule.target] and rule.changes.len == 0 and r.role != .expectation) {
                var deps: std.ArrayList(Id) = .empty;
                try deps.appendSlice(a, &.{ columns, id });
                for (r.entities.key_of) |entity| if (entity) |e| try deps.append(a, producer[e]);
                for (r.entities.key_groups) |group| try deps.append(a, producer[group.entity]);
                try inputs.append(a, @fromBackingInt(@intCast(nodes.items.len)));
                nodes.appendAssumeCapacity(.{
                    .op = if (rule.sink.? == .requirement) .{ .constraint_rows = rule_id } else .{ .objective_terms = rule_id },
                    .inputs = deps.items,
                });
                continue;
            }
        }
        // Diagnostics, explanation indexes and non-factored sinks are
        // consumers too. Do not prune a check just because a solver row hit.
        for (stage.relations) |r| {
            const def = plan.relations[r];
            if (rounds or !consumed[r] or def.kind != .relation or def.role != .ordinary or def.checked_key != null or
                def.entities.key_of.len != 0 or def.entities.key_groups.len != 0)
            {
                try inputs.append(a, id);
                break;
            }
        }
    }
    // These consumers are not scans in the lowered operator graph.
    for (air.integrity_checks) |check| try inputs.append(a, producer[check.report]);
    for (air.selections) |selection| try inputs.append(a, producer[selection.relation]);
    for (air.entity_literals) |literal| if (literal.output == null) try inputs.append(a, producer[literal.entity]);
    nodes.appendAssumeCapacity(.{ .op = .assemble, .inputs = inputs.items });
    return .{ .nodes = nodes.items };
}

/// Probe consumers before inputs. A hit cuts every incoming edge, but a
/// shared input remains live if any other consumer needs it.
pub fn demand(graph: GroundPlan, cache: anytype) !void {
    var i = graph.nodes.len;
    graph.nodes[i - 1].needed = true;
    while (i != 0) {
        i -= 1;
        const node = graph.nodes[i];
        if (try cache.lookup(i, node) or !node.needed) continue;
        for (node.inputs) |id| graph.nodes[@backingInt(id)].needed = true;
    }
}
