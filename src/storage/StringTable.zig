//! Contiguous, length-prefixed UTF-8 strings addressed by stable u32 offsets.
const std = @import("std");
const Self = @This();
const Allocator = std.mem.Allocator;
pub const Error = Allocator.Error || error{StringTableTooLarge};
pub const StringIndex = enum(u32) { _ };

buffer: std.ArrayList(u8) = .empty,
table: std.HashMapUnmanaged(StringIndex, void, Context, std.hash_map.default_max_load_percentage) = .empty,

pub fn deinit(self: *Self, gpa: Allocator) void {
    self.buffer.deinit(gpa);
    self.table.deinit(gpa);
}

fn text(bytes: []const u8, off: StringIndex) []const u8 {
    const start: usize = @backingInt(off);
    const len = std.mem.readInt(u32, bytes[start..][0..4], .little);
    return bytes[start + 4 ..][0..len];
}

pub fn get(self: *const Self, off: StringIndex) []const u8 {
    return text(self.buffer.items, off);
}

pub fn getOffset(self: *const Self, string: []const u8) ?StringIndex {
    return self.table.getKeyAdapted(string, Adapter{ .bytes = self.buffer.items });
}

/// Whether `getOffset` finds every string: true for a table built by
/// `insert`, false for one read whole from a packed relation, whose
/// strings are unique but not indexed.
pub fn indexed(self: *const Self) bool {
    return self.table.count() != 0 or self.buffer.items.len == 0;
}

pub fn count(self: *const Self) u32 {
    return self.table.count();
}

/// Strings not already present must not reference the table's buffer.
pub fn insert(self: *Self, gpa: Allocator, string: []const u8) Error!StringIndex {
    const gop = try self.table.getOrPutContextAdapted(gpa, string, Adapter{
        .bytes = self.buffer.items,
    }, Context{
        .bytes = self.buffer.items,
    });
    if (gop.found_existing) return gop.key_ptr.*;
    // Remove the uninitialized entry if the size check or allocation fails.
    errdefer self.table.removeByPtr(gop.key_ptr);

    const limit = std.math.maxInt(u32);
    if (string.len > limit - 4 or self.buffer.items.len > limit - 4 - string.len)
        return error.StringTableTooLarge;
    try self.buffer.ensureUnusedCapacity(gpa, string.len + 4);
    const off: StringIndex = @fromBackingInt(@intCast(self.buffer.items.len));
    var length: [4]u8 = undefined;
    std.mem.writeInt(u32, &length, @intCast(string.len), .little);
    self.buffer.appendSliceAssumeCapacity(&length);
    self.buffer.appendSliceAssumeCapacity(string);
    gop.key_ptr.* = off;
    return off;
}

pub fn storageBytes(self: *const Self) usize {
    return self.buffer.capacity + @as(usize, self.table.capacity()) * (@sizeOf(u32) + 1);
}

const Context = struct {
    bytes: []const u8,
    pub fn hash(ctx: Context, off: StringIndex) u64 {
        return std.hash.Wyhash.hash(0, text(ctx.bytes, off));
    }
    pub fn eql(ctx: Context, a: StringIndex, b: StringIndex) bool {
        return std.mem.eql(u8, text(ctx.bytes, a), text(ctx.bytes, b));
    }
};
const Adapter = struct {
    bytes: []const u8,
    pub fn hash(_: Adapter, string: []const u8) u64 {
        return std.hash.Wyhash.hash(0, string);
    }
    pub fn eql(ctx: Adapter, string: []const u8, off: StringIndex) bool {
        return std.mem.eql(u8, string, text(ctx.bytes, off));
    }
};

fn allocationCheck(gpa: Allocator) !void {
    var strings: Self = .{};
    defer strings.deinit(gpa);
    const a = try strings.insert(gpa, "a\x00b");
    try std.testing.expectEqual(a, try strings.insert(gpa, "a\x00b"));
    const long: [8192]u8 = @splat('x');
    _ = strings.insert(gpa, &long) catch |err| {
        try std.testing.expectEqual(@as(u32, 1), strings.count());
        try std.testing.expectEqualStrings("a\x00b", strings.get(a));
        try std.testing.expect(strings.getOffset(&long) == null);
        return err;
    };
    try std.testing.expectEqualStrings("a\x00b", strings.get(a));
    try std.testing.expectEqualStrings(&long, strings.get(strings.getOffset(&long).?));
    const empty = try strings.insert(gpa, "");
    try std.testing.expectEqualStrings("", strings.get(empty));
}

test "string table offsets survive growth, embedded NULs, and allocation failures" {
    var backing = std.testing.FailingAllocator.init(std.testing.allocator, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), allocationCheck, .{});
}
