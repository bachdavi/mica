//! Ordered scalar projection. Pass through a proven lexicographic ordering;
//! otherwise materialize and sort the projected tuples once, deduplicated
//! unless the caller knows them distinct (`deduplicate`). Only the first
//! `ordering` keys need an order (the rest are payload): an input ordered
//! by them passes through. No hash state.
const std = @import("std");
const assert = std.debug.assert;
const Sort = @This();
const Plan = @import("../planning/Plan.zig");
const Relation = @import("../storage/Relation.zig");
const operators = @import("operators.zig");
const kernels = @import("kernels.zig");
const profile = @import("../diagnostics/profile.zig");
const Buffer = kernels.Buffer;

input: *operators.Operator,
keys: []const Plan.Scalar,
schema: []Relation.Type,
output: Buffer,
ordered: bool,
deduplicate: bool,
rows: ?Relation = null,
built: bool = false,
position: usize = 0,

pub fn init(a: std.mem.Allocator, input: *operators.Operator, keys: []const Plan.Scalar, size: usize, deduplicate: bool, ordering: usize) !Sort {
    // Deduplicating adjacent rows needs every key in order.
    assert(ordering <= keys.len and (!deduplicate or ordering == keys.len));
    const schema = try a.alloc(Relation.Type, keys.len);
    var required: std.ArrayList(u32) = .empty;
    for (keys, schema, 0..) |key, *ty, i| {
        ty.* = switch (key) {
            .column => |col| input.columns[col].type,
            .constant => |v| switch (v) {
                inline else => |_, tag| @field(Relation.Type, @tagName(tag)),
            },
        };
        if (i < ordering and key == .column and std.mem.indexOfScalar(u32, required.items, key.column) == null)
            try required.append(a, key.column);
    }
    const ordered = input.ordering.len >= required.items.len and
        std.mem.eql(u32, input.ordering[0..required.items.len], required.items);
    return .{ .input = input, .keys = keys, .schema = schema, .output = try Buffer.init(a, schema, size), .ordered = ordered, .deduplicate = deduplicate };
}

pub fn deinit(sort: *Sort, gpa: std.mem.Allocator) void {
    if (sort.rows) |*rows| rows.deinit(gpa);
}

fn project(sort: *Sort, graph: *operators.Graph) operators.Error!?Relation.Batch {
    const batch = (try sort.input.next(graph)) orelse return null;
    for (sort.keys, 0..) |key, i| switch (key) {
        .constant => |v| sort.output.fill(i, v, batch.row_count),
        .column => |col| kernels.copyColumn(sort.output.columns[i], batch.columns[col], batch.row_count),
    };
    return sort.output.batch(batch.row_count);
}

pub fn next(sort: *Sort, graph: *operators.Graph) operators.Error!?Relation.Batch {
    if (sort.ordered) return sort.project(graph);
    if (!sort.built) {
        const span = profile.beginBlock("eval.sort_build");
        defer profile.endBlock(span);
        sort.rows = try Relation.init(graph.gpa, sort.schema);
        while (try sort.project(graph)) |batch| try sort.rows.?.appendBatch(graph.gpa, batch);
        if (sort.deduplicate) try sort.rows.?.sortAndDeduplicate(graph.gpa) else try sort.rows.?.sort(graph.gpa);
        sort.built = true;
    }
    if (sort.position == sort.rows.?.row_count) return null;
    const end = sort.position + @min(graph.options.batch_size, sort.rows.?.row_count - sort.position);
    // Copy into reusable output so its descriptors are never overwritten by a
    // view of owned relation storage.
    for (sort.output.columns, 0..) |column, i|
        kernels.copyColumn(column, sort.rows.?.column(i).slice(sort.position, end), end - sort.position);
    const count = end - sort.position;
    sort.position = end;
    return sort.output.batch(count);
}
