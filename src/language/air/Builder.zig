//! Buffers that become the returned AIR. All slices published by `publish`
//! belong to the result arena. Dependency edges are scratch-only.
const std = @import("std");
const Air = @import("../Air.zig");
const Ast = @import("../Ast.zig");
const Lowering = @import("Lowering.zig");
const Builder = @This();

relations: std.ArrayList(Air.Relation) = .empty,
definitions: std.ArrayList(Air.Definition) = .empty,
instructions: std.ArrayList(Air.Inst) = .empty,
diagnostics: std.ArrayList(Air.Diagnostic) = .empty,
outputs: std.ArrayList(Air.Output) = .empty,
after_solve: std.ArrayList([]const u8) = .empty,
entity_literals: std.ArrayList(Air.EntityLiteral) = .empty,
integrity_checks: std.ArrayList(Air.IntegrityCheck) = .empty,
edges: std.ArrayList(Edge) = .empty,

pub const Edge = struct { from: Air.RelationId, to: Air.RelationId, negative: bool, token: Ast.TokenIndex };

/// Capture the current instruction span and copy bounds from reusable scratch.
pub fn finishDefinition(b: *Builder, owned: std.mem.Allocator, l: *const Lowering, params: []const Air.Ref, domain_columns: []const u32, body: Air.Ref) std.mem.Allocator.Error!void {
    for (b.instructions.items[l.start..]) |inst| if (inst.data == .reduce) {
        for (b.edges.items[l.edges_start..]) |*edge| edge.negative = true;
        break;
    };
    try b.definitions.append(owned, .{
        .relation = l.relation,
        .parameters = params,
        .bounds = try owned.dupe(Air.Definition.Bound, l.decision_bounds.items),
        .start = l.start,
        .end = @intCast(b.instructions.items.len),
        .body = body,
        .domain_columns = domain_columns,
    });
}

pub fn publish(b: *const Builder, result: *Air, skipped_outputs: usize) std.mem.Allocator.Error!void {
    result.relations = b.relations.items;
    result.diagnostics = b.diagnostics.items;
    try result.setDefinitions(b.definitions.items, b.instructions.items);
    result.outputs = b.outputs.items;
    result.output_count = b.outputs.items.len + skipped_outputs;
    result.after_solve = b.after_solve.items;
    result.entity_literals = b.entity_literals.items;
    result.integrity_checks = b.integrity_checks.items;
}
