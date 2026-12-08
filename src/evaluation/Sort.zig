//! Ordered scalar projection. Pass through a proven lexicographic ordering;
//! otherwise materialize and sort the projected tuples once, deduplicated
//! unless the caller knows them distinct (`deduplicate`). Only the first
//! `ordering` keys need an order (the rest are payload): an input ordered
//! by them passes through, without its repeated rows when deduplicating
//! (ordered by every key, repeats are adjacent). No hash state.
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
/// Passing through while deduplicating: the last row passed (`previous`,
/// one row, valid once `passed`), its text copied (`text`, one list per
/// column, owned by the graph's allocator: an input batch's text may not
/// outlive it), and per batch which rows differ from the row before them
/// (`changed`) and the rows kept (`kept`).
previous: ?Buffer = null,
text: []std.ArrayList(u8) = &.{},
passed: bool = false,
changed: []bool = &.{},
kept: []usize = &.{},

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
    var sort: Sort = .{ .input = input, .keys = keys, .schema = schema, .output = try Buffer.init(a, schema, size), .ordered = ordered, .deduplicate = deduplicate };
    if (ordered and deduplicate) {
        sort.previous = try Buffer.init(a, schema, 1);
        sort.text = try a.alloc(std.ArrayList(u8), keys.len);
        @memset(sort.text, .empty);
        sort.changed = try a.alloc(bool, size);
        sort.kept = try a.alloc(usize, size);
    }
    return sort;
}

pub fn deinit(sort: *Sort, gpa: std.mem.Allocator) void {
    if (sort.rows) |*rows| rows.deinit(gpa);
    for (sort.text) |*text| text.deinit(gpa);
}

fn project(sort: *Sort, graph: *operators.Graph) operators.Error!?Relation.Batch {
    const batch = (try sort.input.next(graph)) orelse return null;
    for (sort.keys, 0..) |key, i| switch (key) {
        .constant => |v| sort.output.fill(i, v, batch.row_count),
        .column => |col| kernels.copyColumn(sort.output.columns[i], batch.columns[col], batch.row_count),
    };
    return sort.output.batch(batch.row_count);
}

/// Keeps the rows of `batch` (rows of `output`) that differ from the row
/// before them, the last row passed before the batch included, moved to
/// the front of `output`; returns their number.
fn distinct(sort: *Sort, gpa: std.mem.Allocator, batch: Relation.Batch) std.mem.Allocator.Error!usize {
    const previous = &sort.previous.?;
    const changed = sort.changed[0..batch.row_count];
    @memset(changed, false);
    for (batch.columns) |column| kernels.markAdjacentChanges(column, changed);
    changed[0] = !sort.passed or for (batch.columns, previous.columns) |column, last| {
        if (kernels.compareCells(column, 0, last, 0) != .eq) break true;
    } else false;
    var count: usize = 0;
    for (changed, 0..) |different, row| if (different) {
        sort.kept[count] = row;
        count += 1;
    };
    // Rows move forward only, so gathering in place reads each before it
    // is overwritten.
    if (count != batch.row_count) for (batch.columns, 0..) |column, c| sort.output.gather(c, column, sort.kept[0..count]);
    const last = batch.row_count - 1;
    for (batch.columns, previous.columns, sort.text, 0..) |column, held, *text, c| {
        previous.gather(c, column, &.{last});
        if (held != .string) continue;
        text.clearRetainingCapacity();
        try text.appendSlice(gpa, held.string[0].text);
        @constCast(held.string)[0] = .{ .text = text.items };
    }
    sort.passed = true;
    return count;
}

pub fn next(sort: *Sort, graph: *operators.Graph) operators.Error!?Relation.Batch {
    if (sort.ordered) {
        if (sort.previous == null) return sort.project(graph);
        while (try sort.project(graph)) |batch| {
            const count = try sort.distinct(graph.gpa, batch);
            if (count != 0) return sort.output.batch(count);
        }
        return null;
    }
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
