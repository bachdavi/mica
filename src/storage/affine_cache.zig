//! Optional saved-run index for explaining named linear calculations without
//! replaying joins. Never used as query data: coefficients are rounded just
//! as they are in the solver matrix. Each table is independently loadable.
const std = @import("std");
const DatabaseFile = @import("DatabaseFile.zig");
const Relation = @import("Relation.zig");
const Plan = @import("../planning/Plan.zig");
const Grounding = @import("../evaluation/Grounding.zig");
const Database = @import("../evaluation/Database.zig");
const types = @import("../types.zig");
const Allocator = std.mem.Allocator;

pub const prefix = "explain/form/";
pub const terms = "explain/terms/";

/// Only retain compact families, never a trace of every intermediate. Bound
/// both the number of keys and the total term count across the whole run.
pub fn stage(gpa: Allocator, db: *DatabaseFile, plan: *const Plan, state: *const Database, grounding: *const Grounding, fingerprint: ?DatabaseFile.Fingerprint) !void {
    var remaining: usize = 2_000_000;
    var keys: usize = 16_384;
    for (plan.relations, state.relations) |def, *data| {
        if (data.row_count == 0 or data.row_count > @min(keys, 4096) or def.kind != .relation or def.role != .ordinary or def.guarded or def.round or def.requires_binding) continue;
        const key = def.checked_key orelse continue;
        if (def.columns.len != key.len + 1 or def.columns[key.len] != .f64 or !def.symbolic[key.len]) continue;
        for (key, 0..) |k, i| {
            if (k != i or def.symbolic[i]) break;
        } else {
            const forms = data.column(key.len).u64;
            var count: usize = 0;
            for (forms) |form| {
                count += if (Grounding.asVariable(form) != null) 1 else grounding.termsOf(form).variables.len;
                if (count > remaining) break;
            }
            if (count == 0 or count > remaining) continue;
            try save(gpa, db, def.name, data, forms, grounding, count, fingerprint);
            remaining -= count;
            keys -= forms.len;
        }
    }
}

fn save(gpa: Allocator, db: *DatabaseFile, name: []const u8, data: *const Relation, forms: []const u64, g: *const Grounding, count: usize, fingerprint: ?DatabaseFile.Fingerprint) !void {
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const a = scratch.allocator();
    const width = data.schema.len - 1;
    const schema = try std.mem.concat(a, types.Type, &.{ data.schema[0..width], &.{ .f64, .u32, .u32 } });
    var index = try Relation.init(gpa, schema);
    defer index.deinit(gpa);
    try index.ensureTotalCapacityPrecise(gpa, forms.len);
    const row = try a.alloc(types.Value, schema.len);
    const cols = try a.alloc(u32, count);
    const coefficients = try a.alloc(f64, count);
    const positions = try a.alloc(u32, count);
    for (positions, 0..) |*pos, i| pos.* = @intCast(i);
    var end: usize = 0;
    for (forms, 0..) |form, i| {
        for (0..width) |j| row[j] = data.value(i, j);
        row[width] = .{ .f64 = g.rounded(g.offsetOf(form)) };
        row[width + 1] = .{ .u32 = @intCast(end) };
        if (Grounding.asVariable(form)) |id| {
            cols[end] = id;
            coefficients[end] = 1;
            end += 1;
        } else {
            const slice = g.termsOf(form);
            for (slice.variables, slice.coefficients) |id, c| {
                cols[end] = id;
                coefficients[end] = g.rounded(c);
                end += 1;
            }
        }
        row[width + 2] = .{ .u32 = @intCast(end) };
        try index.appendRow(gpa, row);
    }
    try index.sortAndDeduplicate(gpa);
    try index.freeze(gpa);
    try db.stage(try std.mem.concat(a, u8, &.{ prefix, name }), &index, fingerprint);
    var table = try Relation.init(gpa, &.{ .u32, .u32, .f64 });
    defer table.deinit(gpa);
    try table.appendBatch(gpa, .{ .columns = &.{ .{ .u32 = positions }, .{ .u32 = cols }, .{ .f64 = coefficients } }, .row_count = count });
    // The position column is strictly increasing by construction.
    table.sorted_unique = true;
    try table.freeze(gpa);
    try db.stage(try std.mem.concat(a, u8, &.{ terms, name }), &table, fingerprint);
}
