//! Shared typed batch buffers, comparison kernels, and hash-join indexing.
const std = @import("std");
const Plan = @import("../planning/Plan.zig");
const Relation = @import("../storage/Relation.zig");
const types = @import("../types.zig");
const profile = @import("../diagnostics/profile.zig");
const Allocator = std.mem.Allocator;

pub const Buffer = struct {
    columns: []Relation.ColumnSlice,
    views: []Relation.ColumnSlice,

    pub fn init(gpa: Allocator, schema: []const types.Type, capacity: usize) Allocator.Error!Buffer {
        const columns = try gpa.alloc(Relation.ColumnSlice, schema.len);
        var count: usize = 0;
        errdefer {
            for (columns[0..count]) |col| switch (col) {
                .string_ids => unreachable,
                inline else => |items| gpa.free(items),
            };
            gpa.free(columns);
        }
        for (schema, columns) |ty, *col| {
            col.* = switch (ty) {
                .string => .{ .string = try gpa.alloc(Relation.String, capacity) },
                // Database rejects unresolved schemas before any operator opens.
                .unknown => unreachable,
                inline else => |t| @unionInit(Relation.ColumnSlice, @tagName(t), try gpa.alloc(types.Type.Native(t), capacity)),
            };
            count += 1;
        }
        return .{ .columns = columns, .views = try gpa.alloc(Relation.ColumnSlice, schema.len) };
    }

    pub fn deinit(buffer: *Buffer, gpa: Allocator) void {
        for (buffer.columns) |col| switch (col) {
            .string_ids => unreachable,
            inline else => |items| gpa.free(items),
        };
        gpa.free(buffer.columns);
        gpa.free(buffer.views);
    }

    pub fn gather(buffer: *Buffer, dest: usize, source: Relation.ColumnSlice, selected: []const usize) void {
        switch (source) {
            // Plain strings are copied; dictionary ids are decoded, each in
            // its own loop.
            .string => |items| {
                const output = @constCast(buffer.columns[dest].string);
                for (selected, output[0..selected.len]) |row, *out| out.* = items[row];
            },
            .string_ids => |encoded| {
                const output = @constCast(buffer.columns[dest].string);
                for (selected, output[0..selected.len]) |row, *out| out.* = .{ .text = encoded.table.get(encoded.ids[row]) };
            },
            inline else => |items, tag| {
                const output = @constCast(@field(buffer.columns[dest], @tagName(tag)));
                for (selected, 0..) |row, i| output[i] = items[row];
            },
        }
    }

    pub fn fill(buffer: *Buffer, dest: usize, value: types.Value, count: usize) void {
        switch (buffer.columns[dest]) {
            .string_ids => unreachable,
            inline else => |items| @memset(@constCast(items[0..count]), constant(@typeInfo(@TypeOf(items)).pointer.child, value)),
        }
    }

    pub fn batch(buffer: *Buffer, count: usize) Relation.Batch {
        for (buffer.columns, buffer.views) |col, *view| view.* = col.slice(0, count);
        return .{ .columns = buffer.views, .row_count = count };
    }

    pub fn flush(buffer: *Buffer, gpa: Allocator, out: *Relation, count: usize) Relation.Error!void {
        if (count != 0) try out.appendBatch(gpa, buffer.batch(count));
    }
};

pub fn constant(comptime T: type, value: types.Value) T {
    if (T == Relation.String) return Relation.String.init(value.string) catch unreachable;
    if (T == bool) return value.bool;
    if (@typeInfo(T) == .float) {
        const number = @field(value, @typeName(T));
        return if (number == 0) 0 else number;
    }
    return @field(value, @typeName(T));
}

fn order(comptime T: type, a: T, b: T) std.math.Order {
    if (T == Relation.String) return std.mem.order(u8, a.slice(), b.slice());
    if (T == bool) return std.math.order(@intFromBool(a), @intFromBool(b));
    return std.math.order(a, b);
}

/// The value in `row` of `column`. A string borrows the column.
pub fn cellValue(column: Relation.ColumnSlice, row: usize) types.Value {
    return switch (column) {
        .string, .string_ids => .{ .string = column.stringAt(row) },
        inline else => |items, tag| @unionInit(types.Value, @tagName(tag), items[row]),
    };
}

pub const Operand = union(enum) { column: Relation.ColumnSlice, constant: types.Value };
pub fn operand(batch: Relation.Batch, scalar: Plan.Scalar) Operand {
    return switch (scalar) {
        .column => |col| .{ .column = batch.columns[col] },
        .constant => |value| .{ .constant = value },
    };
}

fn Vector(comptime T: type) type {
    return union(enum) {
        many: []const T,
        one: T,
        fn at(v: @This(), row: usize) T {
            return switch (v) {
                .many => |items| items[row],
                .one => |value| value,
            };
        }
    };
}

fn vector(comptime T: type, input: Operand) Vector(T) {
    return switch (input) {
        .constant => |value| .{ .one = constant(T, value) },
        .column => |col| .{ .many = @field(col, if (T == Relation.String) "string" else @typeName(T)) },
    };
}

pub fn applyComparison(comptime cmp: Plan.Comparison, lhs: Operand, rhs: Operand, mask: []bool) void {
    const is_string = switch (lhs) {
        .constant => |v| v == .string,
        .column => |c| c.columnType() == .string,
    };
    if (is_string) return compareText(cmp, Text.of(lhs), Text.of(rhs), mask);
    switch (lhs) {
        .column => |col| switch (col) {
            .string_ids => unreachable,
            inline else => |items| compareVector(@typeInfo(@TypeOf(items)).pointer.child, cmp, lhs, rhs, mask),
        },
        .constant => |value| switch (value) {
            .string => compareVector(Relation.String, cmp, lhs, rhs, mask),
            inline else => |v| compareVector(@TypeOf(v), cmp, lhs, rhs, mask),
        },
    }
}

/// A string operand bound once per batch: plain strings, dictionary ids,
/// or one constant. Loops dispatch on its shape with `inline else` and read
/// rows with `textAt`, so the shape is not switched on per row.
pub const Text = union(enum) {
    plain: []const Relation.String,
    ids: @FieldType(Relation.ColumnSlice, "string_ids"),
    one: []const u8,

    pub fn ofColumn(column: Relation.ColumnSlice) Text {
        return switch (column) {
            .string => |items| .{ .plain = items },
            .string_ids => |encoded| .{ .ids = encoded },
            else => unreachable,
        };
    }

    pub fn of(input: Operand) Text {
        return switch (input) {
            .constant => |value| .{ .one = value.string },
            .column => |column| switch (column) {
                .string => |items| .{ .plain = items },
                .string_ids => |encoded| .{ .ids = encoded },
                else => unreachable,
            },
        };
    }
};

/// Row `row` of a `Text` payload of shape `shape`.
pub inline fn textAt(comptime shape: std.meta.Tag(Text), payload: @FieldType(Text, @tagName(shape)), row: usize) []const u8 {
    return switch (shape) {
        .plain => payload[row].slice(),
        .ids => payload.table.get(payload.ids[row]),
        .one => payload,
    };
}

/// String comparison over a batch: shapes dispatched once, rows already
/// false stay false. Equality of dictionary ids with a constant compares
/// ids: the constant is looked up once (absent, no row is equal).
fn compareText(comptime cmp: Plan.Comparison, lhs: Text, rhs: Text, mask: []bool) void {
    if (cmp == .equal or cmp == .not_equal) {
        const pair: ?struct { ids: []const Relation.StringIndex, text: []const u8, table: *const Relation.StringTable } = switch (lhs) {
            .ids => |encoded| if (rhs == .one) .{ .ids = encoded.ids, .text = rhs.one, .table = encoded.table } else null,
            .one => |text| if (rhs == .ids) .{ .ids = rhs.ids.ids, .text = text, .table = rhs.ids.table } else null,
            else => null,
        };
        // A packed dictionary has no index: its strings compare as text.
        if (pair) |p| if (p.table.indexed()) {
            const id = p.table.getOffset(p.text) orelse {
                if (cmp == .equal) @memset(mask, false);
                return;
            };
            for (mask, p.ids[0..mask.len]) |*keep, row_id| {
                keep.* = @intFromBool(keep.*) & @intFromBool((row_id == id) == (cmp == .equal)) != 0;
            }
            return;
        };
    }
    switch (lhs) {
        inline else => |left, left_shape| switch (rhs) {
            inline else => |right, right_shape| for (mask, 0..) |*keep, row| {
                const result = std.mem.order(u8, textAt(left_shape, left, row), textAt(right_shape, right, row));
                keep.* = @intFromBool(keep.*) & @intFromBool(switch (cmp) {
                    .equal => result == .eq,
                    .not_equal => result != .eq,
                    .less => result == .lt,
                    .less_equal => result != .gt,
                    .greater => result == .gt,
                    .greater_equal => result != .lt,
                }) != 0;
            },
        },
    }
}

/// Scratch buffers keep borrowed text views; stored relations use u32 offsets.
pub fn copyColumn(dest: Relation.ColumnSlice, source: Relation.ColumnSlice, count: usize) void {
    switch (dest) {
        .string => |items| switch (source) {
            .string => |texts| @memcpy(@constCast(items[0..count]), texts[0..count]),
            .string_ids => |encoded| for (@constCast(items[0..count]), encoded.ids[0..count]) |*item, id| {
                item.* = .{ .text = encoded.table.get(id) };
            },
            else => unreachable,
        },
        .string_ids => unreachable,
        inline else => |items, tag| @memcpy(@constCast(items[0..count]), @field(source, @tagName(tag))[0..count]),
    }
}

/// The operand shapes (a column or a constant) are dispatched once, so the
/// loop has no branch per row: rows already false stay false.
fn compareVector(comptime T: type, comptime cmp: Plan.Comparison, lhs: Operand, rhs: Operand, mask: []bool) void {
    switch (vector(T, lhs)) {
        inline else => |left, left_shape| switch (vector(T, rhs)) {
            inline else => |right, right_shape| for (mask, 0..) |*keep, row| {
                const a = if (left_shape == .many) left[row] else left;
                const b = if (right_shape == .many) right[row] else right;
                keep.* = @intFromBool(keep.*) & @intFromBool(holds(T, cmp, a, b)) != 0;
            },
        },
    }
}

fn holds(comptime T: type, comptime cmp: Plan.Comparison, a: T, b: T) bool {
    if (T == Relation.String or T == bool) {
        const result = order(T, a, b);
        return switch (cmp) {
            .equal => result == .eq,
            .not_equal => result != .eq,
            .less => result == .lt,
            .less_equal => result != .gt,
            .greater => result == .gt,
            .greater_equal => result != .lt,
        };
    }
    return switch (cmp) {
        .equal => a == b,
        .not_equal => a != b,
        .less => a < b,
        .less_equal => a <= b,
        .greater => a > b,
        .greater_equal => a >= b,
    };
}

pub fn selection(mask: []const bool, selected: []usize) usize {
    var count: usize = 0;
    for (mask, 0..) |keep, row| if (keep) {
        selected[count] = row;
        count += 1;
    };
    return count;
}

pub fn compareRows(a: *const Relation, ar: usize, b: *const Relation, br: usize) std.math.Order {
    for (0..a.schema.len) |col| {
        const result = compareCells(a.column(col), ar, b.column(col), br);
        if (result != .eq) return result;
    }
    return .eq;
}

pub fn compareCells(a: Relation.ColumnSlice, ar: usize, b: Relation.ColumnSlice, br: usize) std.math.Order {
    return switch (a) {
        .string, .string_ids => std.mem.order(u8, a.stringAt(ar), b.stringAt(br)),
        inline else => |items, tag| order(@TypeOf(items[ar]), items[ar], @field(b, @tagName(tag))[br]),
    };
}

/// OR adjacent-row differences into a reusable mask. Row zero is handled by the
/// caller across batch boundaries. Type dispatch happens once per column; a
/// dictionary column compares ids (one dictionary has one id per text).
pub fn markAdjacentChanges(column: Relation.ColumnSlice, changed: []bool) void {
    if (changed.len < 2) return;
    switch (column) {
        // Within one dictionary equal text has one id.
        .string_ids => |encoded| for (encoded.ids[0 .. changed.len - 1], encoded.ids[1..changed.len], changed[1..]) |left, right, *different| {
            different.* = different.* or left != right;
        },
        inline else => |items| {
            const T = @typeInfo(@TypeOf(items)).pointer.child;
            for (items[0 .. changed.len - 1], items[1..changed.len], changed[1..]) |left, right, *different| {
                different.* = different.* or order(T, left, right) != .eq;
            }
        },
    }
}

pub fn hashColumns(batch: Relation.Batch, keys: []const u32, hashes: []u64) void {
    const block = profile.beginBlock("eval.hash_keys");
    defer profile.endBlock(block);
    @memset(hashes, 0);
    for (keys) |key| switch (batch.columns[key]) {
        // Text, so equal strings of different dictionaries hash alike.
        .string => |items| for (hashes, items[0..hashes.len]) |*hash, *item| {
            hash.* = std.hash.Wyhash.hash(hash.*, item.slice());
        },
        .string_ids => |encoded| for (hashes, encoded.ids[0..hashes.len]) |*hash, id| {
            hash.* = std.hash.Wyhash.hash(hash.*, encoded.table.get(id));
        },
        inline else => |items| for (items, hashes) |item, *hash| {
            hash.* = mix(hash.* ^ bits(@TypeOf(item), item));
        },
    };
}

/// The bits of a fixed-width value, widened to 64 (128-bit values folded).
/// Stored floats have no `-0.0` (`Relation.appendBatch`), so equal keys have
/// equal bits.
fn bits(comptime T: type, value: T) u64 {
    return switch (@typeInfo(T)) {
        .bool => @intFromBool(value),
        .float => @as(@Int(.unsigned, @bitSizeOf(T)), @bitCast(value)),
        .int => |info| if (info.bits > 64) blk: {
            const wide: u128 = @bitCast(@as(@Int(info.signedness, 128), value));
            break :blk @as(u64, @truncate(wide)) ^ mix(@as(u64, @truncate(wide >> 64)));
        } else @bitCast(@as(@Int(info.signedness, 64), value)),
        else => @compileError("no fixed-width bits for " ++ @typeName(T)),
    };
}

/// A 64-bit finalizer (MurmurHash3's fmix64): cheap, vectorizable, and it
/// spreads every input bit over the result.
fn mix(value: u64) u64 {
    var x = value;
    x ^= x >> 33;
    x *%= 0xff51afd7ed558ccd;
    x ^= x >> 33;
    x *%= 0xc4ceb9fe1a85ec53;
    x ^= x >> 33;
    return x;
}

/// Clears `matches[i]` where row `left_rows[i]` of `left` and row
/// `right_rows[i]` of `right` differ: one key column over many pairs, its
/// type dispatched once. Strings compare as text (the columns may have
/// different dictionaries).
pub fn keysMatch(left: Relation.ColumnSlice, right: Relation.ColumnSlice, left_rows: []const usize, right_rows: []const usize, matches: []bool) void {
    switch (left) {
        .string, .string_ids => switch (Text.ofColumn(left)) {
            inline else => |l, left_shape| switch (Text.ofColumn(right)) {
                inline else => |r, right_shape| for (matches, left_rows, right_rows) |*ok, a, b| {
                    ok.* = @intFromBool(ok.*) & @intFromBool(std.mem.eql(u8, textAt(left_shape, l, a), textAt(right_shape, r, b))) != 0;
                },
            },
        },
        inline else => |items, tag| {
            const other = @field(right, @tagName(tag));
            for (matches, left_rows, right_rows) |*ok, a, b| ok.* = @intFromBool(ok.*) & @intFromBool(items[a] == other[b]) != 0;
        },
    }
}

pub fn keysEqual(left: Relation.Batch, lrow: usize, right: Relation.Batch, rrow: usize, keys: []const Plan.Key) bool {
    for (keys) |key| if (compareCells(left.columns[key.left], lrow, right.columns[key.right], rrow) != .eq) return false;
    return true;
}

/// Hash map context for keys that are hashes already (`hashColumns`).
const Identity = struct {
    pub fn hash(_: Identity, key: u64) u64 {
        return key;
    }
    pub fn eql(_: Identity, a: u64, b: u64) bool {
        return a == b;
    }
};

pub const HashIndex = struct {
    pub const none = std.math.maxInt(usize);
    /// Keyed by `hashColumns` values, which are hashes already: the map
    /// uses them as they are.
    heads: std.HashMapUnmanaged(u64, usize, Identity, std.hash_map.default_max_load_percentage) = .empty,

    /// Allocated only when a hash bucket has multiple rows (duplicates or
    /// collisions). Unique hashes need no per-row chain storage.
    next: []usize = &.{},

    pub fn init(gpa: Allocator, batch: Relation.Batch, keys: []const u32) (Allocator.Error || error{TooManyRows})!HashIndex {
        const block = profile.beginBlock("eval.hash_build");
        defer profile.endBlock(block);
        var index: HashIndex = .{};
        errdefer index.deinit(gpa);
        const capacity = std.math.cast(u32, if (keys.len == 0) @min(batch.row_count, 1) else batch.row_count) orelse return error.TooManyRows;
        try index.heads.ensureTotalCapacity(gpa, capacity);
        const views = try gpa.alloc(Relation.ColumnSlice, batch.columns.len);
        defer gpa.free(views);
        var hashes: [1024]u64 = undefined;
        var start: usize = 0;
        while (start < batch.row_count) {
            const end = start + @min(hashes.len, batch.row_count - start);
            for (batch.columns, views) |col, *view| view.* = col.slice(start, end);
            hashColumns(.{ .columns = views, .row_count = end - start }, keys, hashes[0 .. end - start]);
            for (hashes[0 .. end - start], start..) |hash, row| {
                const entry = index.heads.getOrPutAssumeCapacity(hash);
                if (entry.found_existing) {
                    if (index.next.len == 0) {
                        index.next = try gpa.alloc(usize, batch.row_count);
                        @memset(index.next, none);
                    }
                    index.next[row] = entry.value_ptr.*;
                }
                entry.value_ptr.* = row;
            }
            start = end;
        }
        return index;
    }

    pub fn nextRow(index: *const HashIndex, row: usize) usize {
        return if (index.next.len == 0) none else index.next[row];
    }

    pub fn deinit(index: *HashIndex, gpa: Allocator) void {
        index.heads.deinit(gpa);
        gpa.free(index.next);
    }
};

test "encoded string comparison and hashing use text across independent tables" {
    const gpa = std.testing.allocator;
    var left = try Relation.init(gpa, &.{.string});
    defer left.deinit(gpa);
    var right = try Relation.init(gpa, &.{.string});
    defer right.deinit(gpa);
    try left.appendRow(gpa, &.{.{ .string = "z" }});
    try left.appendRow(gpa, &.{.{ .string = "a\x00b" }});
    try right.appendRow(gpa, &.{.{ .string = "a\x00b" }});
    try right.appendRow(gpa, &.{.{ .string = "z" }});
    try std.testing.expectEqual(left.column(0).string_ids.ids[0], right.column(0).string_ids.ids[0]);
    try std.testing.expectEqual(std.math.Order.gt, compareCells(left.column(0), 0, right.column(0), 0));
    try std.testing.expectEqual(std.math.Order.eq, compareCells(left.column(0), 0, right.column(0), 1));
    var lviews: [1]Relation.ColumnSlice = undefined;
    var rviews: [1]Relation.ColumnSlice = undefined;
    var lh: [2]u64 = undefined;
    var rh: [2]u64 = undefined;
    hashColumns(left.view(0, 2, &lviews), &.{0}, &lh);
    hashColumns(right.view(0, 2, &rviews), &.{0}, &rh);
    try std.testing.expectEqual(lh[0], rh[1]);
    try std.testing.expectEqual(lh[1], rh[0]);
    var mask = [_]bool{ true, true };
    applyComparison(.less, .{ .column = left.column(0) }, .{ .constant = .{ .string = "z" } }, &mask);
    try std.testing.expectEqualSlices(bool, &.{ false, true }, &mask);
}
