//! Dense IDs for the distinct group keys of a stream, assigned as its
//! batches arrive: the grouping of a hash aggregation (`Reduce`), which
//! folds each row into the accumulator of its group's ID instead of sorting
//! the stream. IDs count up from 0 in order of first appearance; `sorted`
//! lists them in key order, the order a reduction emits its groups.
//!
//! Keys compare as `kernels.compareCells` does, so `-0.0` and `0.0` are one
//! key (stored as `0.0`), as when the stream is sorted.
//!
//! Lifetimes: the stored keys, their text included (copied into `text`),
//! live until `deinit`; views (`column`) borrow them.
const std = @import("std");
const assert = std.debug.assert;
const Relation = @import("../storage/Relation.zig");
const kernels = @import("kernels.zig");
const Allocator = std.mem.Allocator;
const Groups = @This();

/// The keys, one list per group column, indexed by ID.
columns: []Column,
/// The hash of each stored key, indexed by ID.
hashes: std.ArrayList(u64) = .empty,
/// IDs, hashed by their keys (`hashes`).
map: std.HashMapUnmanaged(u32, void, Context, std.hash_map.default_max_load_percentage) = .empty,
/// Copies of the keys' text.
text: std.heap.ArenaAllocator,
/// The hash of each row of the batch being assigned.
row_hashes: []u64,

/// Field names match `Relation.Type` tags (except `unknown`).
const Column = union(enum) {
    u8: std.ArrayList(u8),
    u32: std.ArrayList(u32),
    u64: std.ArrayList(u64),
    u128: std.ArrayList(u128),
    i32: std.ArrayList(i32),
    i64: std.ArrayList(i64),
    f32: std.ArrayList(f32),
    f64: std.ArrayList(f64),
    string: std.ArrayList(Relation.String),
    bool: std.ArrayList(bool),
};

/// Stored IDs hash by their stored hashes; two IDs are one key only when
/// they are the same ID (`assign` stores each key once).
const Context = struct {
    hashes: []const u64,

    pub fn hash(context: Context, id: u32) u64 {
        return context.hashes[id];
    }

    pub fn eql(_: Context, a: u32, b: u32) bool {
        return a == b;
    }
};

/// Looks up row `row` of a batch among the stored keys.
const RowAdapter = struct {
    groups: *const Groups,
    batch: Relation.Batch,
    keys: []const u32,

    pub fn hash(adapter: RowAdapter, row: u32) u64 {
        return adapter.groups.row_hashes[row];
    }

    pub fn eql(adapter: RowAdapter, row: u32, id: u32) bool {
        for (adapter.keys, 0..) |key, c| {
            if (kernels.compareCells(adapter.batch.columns[key], row, adapter.groups.column(c), id) != .eq) return false;
        }
        return true;
    }
};

/// Groups keyed by columns of types `schema`, for batches of at most
/// `batch_size` rows.
pub fn init(gpa: Allocator, schema: []const Relation.Type, batch_size: usize) Allocator.Error!Groups {
    const columns = try gpa.alloc(Column, schema.len);
    errdefer gpa.free(columns);
    for (schema, columns) |ty, *stored| stored.* = switch (ty) {
        .unknown => unreachable,
        inline else => |tag| @unionInit(Column, @tagName(tag), .empty),
    };
    const row_hashes = try gpa.alloc(u64, batch_size);
    return .{ .columns = columns, .text = .init(gpa), .row_hashes = row_hashes };
}

pub fn deinit(groups: *Groups, gpa: Allocator) void {
    for (groups.columns) |*stored| switch (stored.*) {
        inline else => |*list| list.deinit(gpa),
    };
    gpa.free(groups.columns);
    groups.hashes.deinit(gpa);
    groups.map.deinit(gpa);
    groups.text.deinit();
    gpa.free(groups.row_hashes);
    groups.* = undefined;
}

/// The number of groups.
pub fn count(groups: *const Groups) u32 {
    return @intCast(groups.hashes.items.len);
}

/// Group column `c` of every group, indexed by ID; valid until the next
/// `assign`.
pub fn column(groups: *const Groups, c: usize) Relation.ColumnSlice {
    return switch (groups.columns[c]) {
        inline else => |list, tag| @unionInit(Relation.ColumnSlice, @tagName(tag), list.items),
    };
}

/// The ID of the group of each row of `batch`, whose group columns are
/// `keys` (in the order of `init`'s schema), into `ids`; rows of a key not
/// seen before get the next IDs.
pub fn assign(groups: *Groups, gpa: Allocator, batch: Relation.Batch, keys: []const u32, ids: []u32) Allocator.Error!void {
    assert(keys.len == groups.columns.len and ids.len == batch.row_count);
    assert(batch.row_count <= groups.row_hashes.len);
    const hashes = groups.row_hashes[0..batch.row_count];
    hashRows(batch, keys, hashes);
    for (ids, 0..) |*id, row| {
        const entry = try groups.map.getOrPutContextAdapted(gpa, @as(u32, @intCast(row)), RowAdapter{ .groups = groups, .batch = batch, .keys = keys }, .{ .hashes = groups.hashes.items });
        if (!entry.found_existing) {
            entry.key_ptr.* = groups.count();
            try groups.store(gpa, batch, keys, row, hashes[row]);
        }
        id.* = entry.key_ptr.*;
    }
}

/// Appends the key of row `row` as the next group.
fn store(groups: *Groups, gpa: Allocator, batch: Relation.Batch, keys: []const u32, row: usize, hash: u64) Allocator.Error!void {
    for (groups.columns, keys) |*stored, key| switch (stored.*) {
        .string => |*list| try list.append(gpa, .{ .text = try groups.text.allocator().dupe(u8, batch.columns[key].stringAt(row)) }),
        inline else => |*list, tag| {
            const value = @field(batch.columns[key], @tagName(tag))[row];
            try list.append(gpa, if (@typeInfo(@TypeOf(value)) == .float and value == 0) 0 else value);
        },
    };
    try groups.hashes.append(gpa, hash);
}

/// A hash of each row's key that equal keys share (`-0.0` hashes as `0.0`,
/// text by its bytes, whatever its dictionary).
fn hashRows(batch: Relation.Batch, keys: []const u32, hashes: []u64) void {
    @memset(hashes, 0);
    for (keys) |key| switch (batch.columns[key]) {
        .string, .string_ids => for (hashes, 0..) |*hash, row| {
            hash.* = std.hash.Wyhash.hash(hash.*, batch.columns[key].stringAt(row));
        },
        inline else => |items| for (hashes, items[0..hashes.len]) |*hash, item| {
            const T = @TypeOf(item);
            const value = if (@typeInfo(T) == .float and item == 0) 0 else item;
            hash.* = std.hash.Wyhash.hash(hash.*, std.mem.asBytes(&value));
        },
    };
}

/// Adds the one group of a grouping without columns, whose key is empty.
pub fn addEmptyKey(groups: *Groups, gpa: Allocator) Allocator.Error!void {
    assert(groups.columns.len == 0 and groups.count() == 0);
    try groups.hashes.append(gpa, 0);
    try groups.map.putContext(gpa, 0, {}, .{ .hashes = groups.hashes.items });
}

/// The IDs in key order. Caller owns the slice.
pub fn sorted(groups: *const Groups, gpa: Allocator) Allocator.Error![]u32 {
    const order = try gpa.alloc(u32, groups.count());
    errdefer gpa.free(order);
    for (order, 0..) |*id, i| id.* = @intCast(i);
    const views = try gpa.alloc(Relation.ColumnSlice, groups.columns.len);
    defer gpa.free(views);
    for (views, 0..) |*view, c| view.* = groups.column(c);
    std.mem.sort(u32, order, views, struct {
        fn less(columns: []const Relation.ColumnSlice, a: u32, b: u32) bool {
            for (columns) |c| switch (kernels.compareCells(c, a, c, b)) {
                .lt => return true,
                .gt => return false,
                .eq => {},
            };
            return false;
        }
    }.less);
    return order;
}

test "groups get dense IDs in order of appearance and sort by key" {
    const gpa = std.testing.allocator;
    var groups = try Groups.init(gpa, &.{ .string, .f64 }, 8);
    defer groups.deinit(gpa);
    const texts = [_]Relation.String{ .{ .text = "b" }, .{ .text = "a" }, .{ .text = "b" }, .{ .text = "a" }, .{ .text = "a" } };
    const numbers = [_]f64{ 0, 1, -0.0, 1, 2 };
    const batch: Relation.Batch = .{ .columns = &.{ .{ .string = &texts }, .{ .f64 = &numbers } }, .row_count = 5 };
    var ids: [5]u32 = undefined;
    try groups.assign(gpa, batch, &.{ 0, 1 }, &ids);
    // `-0.0` is the key `0.0` of the first row.
    try std.testing.expectEqualSlices(u32, &.{ 0, 1, 0, 1, 2 }, &ids);
    // A second batch finds the stored keys; its text may be gone by then.
    const later = [_]Relation.String{.{ .text = "a" }};
    const two = [_]f64{2};
    var id: [1]u32 = undefined;
    try groups.assign(gpa, .{ .columns = &.{ .{ .string = &later }, .{ .f64 = &two } }, .row_count = 1 }, &.{ 0, 1 }, &id);
    try std.testing.expectEqual(2, id[0]);
    const order = try groups.sorted(gpa);
    defer gpa.free(order);
    // (a, 1), (a, 2), (b, 0)
    try std.testing.expectEqualSlices(u32, &.{ 1, 2, 0 }, order);
    try std.testing.expectEqual(@as(f64, 0), groups.column(1).f64[0]);
    try std.testing.expect(!std.math.signbit(groups.column(1).f64[0]));
}
