//! Labels for the diagnosis text: requirement and decision instances named
//! with their source parameters, and comparisons with every term. Source
//! labels belong to this arena; numerical data is borrowed from the model.
const std = @import("std");
const source_map = @import("../diagnostics/source_map.zig");
const Model = @import("Model.zig");
const types = @import("../types.zig");
const Inspection = @This();

arena: std.heap.ArenaAllocator,
out: *std.Io.Writer,
parameters: std.AutoHashMapUnmanaged(u32, []const std.json.Value) = .{},

/// `sources` (null for runs saved without them) supplies parameter names.
pub fn init(a: std.mem.Allocator, sources: ?[]const source_map.Entry, out: *std.Io.Writer) !Inspection {
    var self: Inspection = .{ .arena = .init(a), .out = out };
    errdefer self.deinit();
    const entries = sources orelse return self;
    const arena = self.arena.allocator();
    try self.parameters.ensureTotalCapacity(arena, @intCast(entries.len));
    for (entries) |entry| {
        const parsed = try std.json.parseFromSliceLeaky(std.json.Value, arena, entry.json, .{ .allocate = .alloc_always });
        if (parsed != .object) return error.InvalidArtifact;
        const parameters = parsed.object.get("parameters") orelse return error.InvalidArtifact;
        if (parameters != .array) return error.InvalidArtifact;
        for (parameters.array.items) |param| if (param != .string) return error.InvalidArtifact;
        self.parameters.putAssumeCapacity(entry.declaration, parameters.array.items);
    }
    return self;
}

pub fn deinit(self: *Inspection) void {
    self.arena.deinit();
}

pub fn identity(self: *Inspection, declaration: u32, name: []const u8, keys: []const types.Value) !void {
    try self.out.print("{s}(", .{name});
    const names = self.parameters.get(declaration);
    for (keys, 0..) |key, i| {
        if (i != 0) try self.out.writeAll(", ");
        if (names) |params| if (i < params.len) {
            try self.out.print("{s}=", .{params[i].string});
        };
        switch (key) {
            inline else => |value| try std.json.Stringify.value(value, .{}, self.out),
        }
    }
    try self.out.writeByte(')');
}

pub fn variable(self: *Inspection, v: Model.Variable) !void {
    try self.identity(v.declaration, v.name, v.keys);
    if (self.parameters.get(v.declaration)) |params| {
        const index = v.keys.len + v.column;
        if (index < params.len) {
            try self.out.print(".{s}", .{params[index].string});
            return;
        }
    }
    try self.out.print(".decision[{d}]", .{v.column});
}

/// Decision field without keys, e.g. `assign.v`, naming a group of decisions.
pub fn field(self: *Inspection, v: Model.Variable) !void {
    try self.out.writeAll(v.name);
    if (self.parameters.get(v.declaration)) |params| {
        const index = v.keys.len + v.column;
        if (index < params.len) {
            try self.out.print(".{s}", .{params[index].string});
            return;
        }
    }
    try self.out.print(".decision[{d}]", .{v.column});
}

pub fn conflictRow(self: *Inspection, model: *const Model, index: usize, bound: []const u8) !void {
    const m = model.matrix;
    const root = model.roots[m.roots[index]];
    try self.identity(root.declaration, root.name, root.keys);
    try self.out.print(" [{s}]: ", .{bound});
    try self.comparison(model, index);
}

fn comparison(self: *Inspection, model: *const Model, index: usize) !void {
    const m = model.matrix;
    if (std.math.isFinite(m.lower[index])) try self.out.print("{d} <= ", .{m.lower[index]});
    const start = m.starts[index];
    const end = m.starts[index + 1];
    if (start == end) try self.out.writeByte('0');
    for (m.columns[start..end], m.values[start..end], 0..) |col, coefficient, i| {
        if (i != 0) try self.out.writeAll(" + ");
        try self.out.print("({d} * ", .{coefficient});
        try self.variable(model.variables[col]);
        try self.out.writeByte(')');
    }
    if (std.math.isFinite(m.upper[index])) try self.out.print(" <= {d}", .{m.upper[index]});
    try self.out.writeByte('\n');
}
