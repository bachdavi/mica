//! Scratch-owned source declarations and the first head of each relation.
//! Generated relations may have no source head. Parameters borrow the AST
//! or a synthesized parameter list in scratch.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const Names = @import("Names.zig");
const Declarations = @This();

entries: std.ArrayList(Names.Declaration) = .empty,
heads: std.ArrayList(Head) = .empty,
constants: std.AutoHashMapUnmanaged(Air.RelationId, Constant) = .empty,
range_domains: std.AutoHashMapUnmanaged(Ast.Node.Index, Air.RelationId) = .empty,

const Constant = struct {
    entry: Names.Declaration,
    evaluating: bool = false,
    value: ?Air.Value = null,
    literal: bool = false,
};
const Head = struct {
    parameters: []const Ast.Node.Index = &.{},
    /// A source `define` outside the prelude requires an explicit arrow for reads.
    user_definition: bool = false,
    /// Leading keys of a saved decision. Zero denotes a scalar decision.
    saved_keys: ?usize = null,
};

pub fn noteHead(d: *Declarations, scratch: std.mem.Allocator, id: Air.RelationId, parameters: []const Ast.Node.Index) std.mem.Allocator.Error!void {
    if (d.heads.items.len <= id) {
        try d.heads.ensureTotalCapacity(scratch, @as(usize, id) + 1);
        while (d.heads.items.len <= id) d.heads.appendAssumeCapacity(.{});
    }
    if (d.heads.items[id].parameters.len == 0) d.heads.items[id].parameters = parameters;
}

pub fn isUserDefinition(d: *const Declarations, id: Air.RelationId) bool {
    return id < d.heads.items.len and d.heads.items[id].user_definition;
}

pub fn savedKeys(d: *const Declarations, id: Air.RelationId) ?usize {
    return if (id < d.heads.items.len) d.heads.items[id].saved_keys else null;
}
