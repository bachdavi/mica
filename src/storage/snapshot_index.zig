//! File allocation and publication. Only the two header slots are overwritten.
//! An index is a vector of page offsets; absent pages and slots read as zero.
//! Writers serialize reservations and publication on the file itself. All
//! offsets below a valid header are immutable, including for old readers.
const std = @import("std");
const assert = std.debug.assert;
const File = std.Io.File;
const Io = std.Io;
const page_size = 4096;
const slots = page_size / @sizeOf(u64);
const Page = [slots]u64;
pub const start = 2 * page_size;
const magic = 0x3142444143494d;

pub const Header = extern struct {
    signature: u64 = magic,
    format: u64 = 1,
    generation: u64 = 0,
    count: u64 = 0,
    root: u64 = 0,
    table: u64 = 0,
    checksum: u64 = 0,

    fn digest(h: *const Header) u64 {
        return std.hash.XxHash64.hash(0, std.mem.asBytes(h)[0..@offsetOf(Header, "checksum")]);
    }

    fn publish(h: *Header, file: File, io: Io) !void {
        h.generation = try std.math.add(u64, h.generation, 1);
        h.checksum = h.digest();
        try file.writePositionalAll(io, std.mem.asBytes(h), (h.generation % 2) * page_size);
        try file.sync(io);
    }

    fn pages(h: Header) usize {
        return @intCast(std.math.divCeil(u64, h.count, slots) catch unreachable);
    }

    /// The current table and one page per nonempty group of run slots.
    pub fn liveBytes(h: Header, catalogs: []const u64) u64 {
        var bytes = start + h.pages() * @sizeOf(u64);
        var groups = std.mem.window(u64, catalogs, slots, slots);
        while (groups.next()) |group| {
            if (!std.mem.allEqual(u64, group, 0)) bytes += page_size;
        }
        return bytes;
    }

    pub fn lookup(h: Header, file: File, io: Io, id: u64) !u64 {
        if (id == 0 or id > h.count) return 0;
        var page: u64 = undefined;
        try read(file, io, std.mem.asBytes(&page), h.table + (id - 1) / slots * 8);
        if (page == 0) return 0;
        var offset: u64 = undefined;
        try read(file, io, std.mem.asBytes(&offset), page + (id - 1) % slots * 8);
        return offset;
    }

    /// Listing is sequential. Read each populated page once, skipping
    /// entire pages of abandoned or removed runs.
    pub fn offsets(h: Header, a: std.mem.Allocator, file: File, io: Io) ![]u64 {
        const table = try a.alloc(u64, h.pages());
        defer a.free(table);
        try read(file, io, std.mem.sliceAsBytes(table), h.table);
        const result = try a.alloc(u64, @intCast(h.count));
        errdefer a.free(result);
        var remaining = result;
        for (table) |offset| {
            const page = remaining[0..@min(slots, remaining.len)];
            if (offset == 0) @memset(page, 0) else try read(file, io, std.mem.sliceAsBytes(page), offset);
            remaining = remaining[page.len..];
        }
        return result;
    }
};

pub fn read(file: File, io: Io, bytes: []u8, offset: u64) !void {
    if (try file.readPositionalAll(io, bytes, offset) != bytes.len) return error.InvalidDatabase;
}

pub fn current(file: File, io: Io) !Header {
    var best: Header = .{};
    for (0..2) |slot| {
        var h: Header = undefined;
        if (try file.readPositionalAll(io, std.mem.asBytes(&h), slot * page_size) != @sizeOf(Header)) continue;
        if (h.signature != magic or h.checksum != h.digest()) continue;
        if (h.generation > best.generation) best = h;
    }
    if (best.generation == 0) return error.InvalidDatabase;
    if (best.format != 1) return error.UnsupportedDatabaseFormat;
    const length = try file.length(io);
    if (best.root > best.count or best.count > std.math.maxInt(usize) or best.table > length or
        best.pages() > (length - best.table) / @sizeOf(u64)) return error.InvalidDatabase;
    return best;
}

/// The file length is the high-water mark. Extending under lock lets the
/// caller write the reserved range after releasing it, even across processes.
pub fn allocate(file: File, io: Io, length: usize) !u64 {
    try file.lock(io, .exclusive);
    defer file.unlock(io);
    const offset = std.mem.alignForward(u64, try file.length(io), 16);
    try file.setLength(io, try std.math.add(u64, offset, length));
    return offset;
}

fn appendLocked(file: File, io: Io, bytes: []const u8) !u64 {
    const offset = std.mem.alignForward(u64, try file.length(io), 16);
    try file.writePositionalAll(io, bytes, offset);
    return offset;
}

/// Build both header slots on a private replacement file. Keep the high
/// water mark even when the latest reservations were abandoned.
pub fn rebuild(a: std.mem.Allocator, file: File, io: Io, original: Header, offsets: []const u64) !void {
    assert(offsets.len == original.count);
    var h = original;
    const table = try a.alloc(u64, h.pages());
    defer a.free(table);
    var groups = std.mem.window(u64, offsets, slots, slots);
    for (table) |*entry| {
        const group = groups.next().?;
        entry.* = 0;
        if (std.mem.allEqual(u64, group, 0)) continue;
        var page: Page = @splat(0);
        @memcpy(page[0..group.len], group);
        entry.* = try appendLocked(file, io, std.mem.asBytes(&page));
    }
    h.table = try appendLocked(file, io, std.mem.sliceAsBytes(table));
    try h.publish(file, io);
    try h.publish(file, io);
}

// A short first write can leave a sparse zero page and only the prefix of
// generation one. Never reinitialize a file with other bytes or later data.
fn initializing(file: File, io: Io) !bool {
    const length = try file.length(io);
    if (length == 0) return true;
    if (length < page_size or length >= page_size + @sizeOf(Header)) return false;
    var expected: [page_size + @sizeOf(Header)]u8 = @splat(0);
    var empty: Header = .{ .generation = 1 };
    empty.checksum = empty.digest();
    @memcpy(expected[page_size..], std.mem.asBytes(&empty));
    var actual: [expected.len]u8 = undefined;
    try read(file, io, actual[0..@intCast(length)], 0);
    return std.mem.eql(u8, actual[0..@intCast(length)], expected[0..@intCast(length)]);
}

pub fn reserve(a: std.mem.Allocator, file: File, io: Io) !Header {
    try file.lock(io, .exclusive);
    defer file.unlock(io);
    if (try initializing(file, io)) {
        // Publish an empty generation before the first real reservation.
        var empty: Header = .{};
        try empty.publish(file, io);
    }
    var h = try current(file, io);
    if (try file.length(io) < start) try file.setLength(io, start);
    if (h.count % slots == 0) {
        const table = try a.alloc(u64, h.pages() + 1);
        defer a.free(table);
        if (h.count != 0) try read(file, io, std.mem.sliceAsBytes(table[0..h.pages()]), h.table);
        table[h.pages()] = 0;
        h.table = try appendLocked(file, io, std.mem.sliceAsBytes(table));
        try file.sync(io);
    }
    h.count += 1;
    try h.publish(file, io);
    return h;
}

/// Re-read the index under lock: another run may have committed since
/// reservation. Never move the root backwards when an older solve finishes.
pub fn commit(a: std.mem.Allocator, file: File, io: Io, id: u64, catalog: u64) !void {
    try file.lock(io, .exclusive);
    defer file.unlock(io);
    var h = try current(file, io);
    assert(id != 0 and id <= h.count);
    const table = try a.alloc(u64, h.pages());
    defer a.free(table);
    try read(file, io, std.mem.sliceAsBytes(table), h.table);
    const p = &table[@intCast((id - 1) / slots)];
    var page: Page = @splat(0);
    if (p.* != 0) try read(file, io, std.mem.asBytes(&page), p.*);
    const slot = &page[@intCast((id - 1) % slots)];
    if (slot.* != 0) return error.AlreadyPublished;
    slot.* = catalog;
    p.* = try appendLocked(file, io, std.mem.asBytes(&page));
    h.table = try appendLocked(file, io, std.mem.sliceAsBytes(table));
    h.root = @max(h.root, id);
    // All blocks, the catalog and both index levels precede the header.
    try file.sync(io);
    try h.publish(file, io);
}

/// Remove sorted published IDs in one generation. Reserved IDs are never
/// recycled; active readers and other catalogs may still use the old blocks.
pub fn remove(a: std.mem.Allocator, file: File, io: Io, ids: []const u64) !void {
    try file.lock(io, .exclusive);
    defer file.unlock(io);
    var h = try current(file, io);
    const table = try a.alloc(u64, h.pages());
    defer a.free(table);
    try read(file, io, std.mem.sliceAsBytes(table), h.table);
    var rest = ids;
    while (rest.len != 0) {
        const p = (rest[0] - 1) / slots;
        if (p >= table.len) return error.InvalidDatabase;
        var page: Page = @splat(0);
        if (table[@intCast(p)] != 0) try read(file, io, std.mem.asBytes(&page), table[@intCast(p)]);
        while (rest.len != 0 and (rest[0] - 1) / slots == p) : (rest = rest[1..]) {
            page[@intCast((rest[0] - 1) % slots)] = 0;
        }
        table[@intCast(p)] = if (std.mem.allEqual(u64, &page, 0)) 0 else try appendLocked(file, io, std.mem.asBytes(&page));
    }
    h.table = try appendLocked(file, io, std.mem.sliceAsBytes(table));
    while (h.root != 0) {
        const p = (h.root - 1) / slots;
        const offset = table[@intCast(p)];
        if (offset != 0) {
            var page: Page = undefined;
            try read(file, io, std.mem.asBytes(&page), offset);
            var end: usize = slots;
            while (end != 0 and page[end - 1] == 0) end -= 1;
            if (end != 0) {
                h.root = p * slots + end;
                break;
            }
        }
        h.root = p * slots;
    }
    try file.sync(io);
    try h.publish(file, io);
}
