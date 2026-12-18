//! A sink's materialized relations before bound propagation. Root and row
//! numbers are local to the family. Only decision columns are shared.
//! The grounding pass owns the tables until it has staged them.
const std = @import("std");
const Relation = @import("../storage/Relation.zig");
const Grounding = @import("Grounding.zig");
const Plan = @import("../planning/Plan.zig");
const Family = @This();
const Allocator = std.mem.Allocator;

tables: [3]?Relation = @splat(null),
/// Exact disjunctions are live inputs to global bound propagation. Their
/// row IDs borrow the current grounding and cannot cross a run boundary.
pending: std.ArrayList(Pending) = .empty,
arena: ?std.heap.ArenaAllocator = null,

pub const Pending = struct { declaration: Plan.RelationId, root: u32, alternatives: []const []const Grounding.RowId };

pub const roots = 0;
pub const rows = 1;
pub const terms = 2;

pub fn deinit(f: *Family, gpa: Allocator) void {
    for (&f.tables) |*table| if (table.*) |*r| r.deinit(gpa);
    f.pending.deinit(gpa);
    if (f.arena) |*arena| arena.deinit();
}

/// Materialize the builder's ordered column batches. An objective has one
/// root (its offset) and no rows. Bounds use bits because ordinary f64
/// relations exclude the infinities that represent open ends.
pub fn materialize(f: *Family, b: anytype, objective: bool) Relation.Error!void {
    const a = b.gpa;
    if (objective) {
        f.tables[roots] = try Relation.init(a, &.{.f64});
        try f.tables[roots].?.appendRow(a, &.{.{ .f64 = b.objectives.items[0].offset }});
    }

    f.tables[rows] = try Relation.init(a, &.{ .u32, .u32, .u32, .u64, .u64 });
    const bounds = &f.tables[rows].?;
    try bounds.ensureTotalCapacityPrecise(a, b.lower.items.len);
    var ids: [1024]u32 = undefined;
    while (bounds.row_count < b.lower.items.len) {
        const first = bounds.row_count;
        const end = @min(b.lower.items.len, first + ids.len);
        for (ids[0 .. end - first], first..) |*id, i| id.* = @intCast(i);
        try bounds.appendBatch(a, .{ .row_count = end - first, .columns = &.{
            .{ .u32 = ids[0 .. end - first] },
            .{ .u32 = b.row_roots.items[first..end] },
            .{ .u32 = b.starts.items[first..end] },
            .{ .u64 = @ptrCast(b.lower.items[first..end]) },
            .{ .u64 = @ptrCast(b.upper.items[first..end]) },
        } });
    }
    const columns = if (objective) b.objective_columns.items else b.columns.items;
    const values = if (objective) b.objective_values.items else b.values.items;
    f.tables[terms] = try Relation.init(a, &.{ .u32, .u32, .f64 });
    const coefficients = &f.tables[terms].?;
    try coefficients.ensureTotalCapacityPrecise(a, columns.len);
    while (coefficients.row_count < columns.len) {
        const first = coefficients.row_count;
        const end = @min(columns.len, first + ids.len);
        for (ids[0 .. end - first], first..) |*id, i| id.* = @intCast(i);
        try coefficients.appendBatch(a, .{ .row_count = end - first, .columns = &.{ .{ .u32 = ids[0 .. end - first] }, .{ .u32 = columns[first..end] }, .{ .f64 = values[first..end] } } });
    }
    // Domain order and strictly increasing row/term positions.
    for (&f.tables) |*table| table.*.?.sorted_unique = true;
}
