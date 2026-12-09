//! Synthetic affine input for solver tests and microbenchmarks.
const std = @import("std");
const Model = @import("../solver/Model.zig");

pub fn create(gpa: std.mem.Allocator, columns: usize, rows: usize) !Model {
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    const variables = try a.alloc(Model.Variable, columns);
    for (variables, 0..) |*v, i| v.* = .{ .id = @intCast(i), .declaration = 0, .keys = &.{}, .column = 0, .name = "x", .kind = .continuous, .lower = 0, .upper = 100 };
    const roots = try a.alloc(Model.Root, rows);
    const lower = try a.alloc(f64, rows);
    const upper = try a.alloc(f64, rows);
    const starts = try a.alloc(u32, rows + 1);
    const indices = try a.alloc(u32, rows);
    const values = try a.alloc(f64, rows);
    const owners = try a.alloc(u32, rows);
    for (roots, 0..) |*r, i| {
        r.* = .{ .declaration = 1, .keys = &.{}, .name = "bound", .root = @intCast(i), .kind = .requirement };
        lower[i] = -std.math.inf(f64);
        upper[i] = 10;
        starts[i] = @intCast(i);
        indices[i] = @intCast(i % columns);
        values[i] = 1;
        owners[i] = @intCast(i);
    }
    starts[rows] = @intCast(rows);
    return .{ .arena = arena, .variables = variables, .roots = roots, .matrix = .{ .lower = lower, .upper = upper, .starts = starts, .columns = indices, .values = values, .roots = owners, .objectives = &.{}, .objective_columns = &.{}, .objective_values = &.{} } };
}
