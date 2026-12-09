//! Local native database: a name catalog followed by aligned relation snapshots.
//! Names are opaque, nonempty, unique byte strings chosen by the writer (input
//! snapshots and run results each define their own naming scheme).
//!
//! Lifetimes: `open` keeps the file open and owns names and schemas in its arena
//! until `deinit`. Relation bytes stay on disk; read them with
//! `Relation.DiskIterator.initAt(entry.offset, entry.length)`.
//!
//! Readers (`load`, `Relation.DiskIterator`) trust cell contents and check only
//! the layout.
//! TODO: detect corruption with per-block checksums, verified as blocks are
//! read, once storage goes through a buffer manager.
const std = @import("std");
const assert = std.debug.assert;
const Relation = @import("Relation.zig");
const Self = @This();

/// The catalog, fixed-width so a database moves between targets (wasm32
/// included).
const Header = extern struct {
    count: u64,
    catalog_len: u64,
};
const Record = extern struct {
    name_offset: u64,
    name_len: u64,
    offset: u64,
    length: u64,
};
pub const Entry = struct {
    name: []const u8,
    schema: []const Relation.Type,
    offset: usize,
    length: usize,
    rows: usize,
};

file: std.Io.File,
io: std.Io,
arena: std.heap.ArenaAllocator,
entries: []Entry,

/// A stored size or offset as `usize`; it may not fit on a 32-bit target.
fn native(value: u64) !usize {
    return std.math.cast(usize, value) orelse error.InvalidDatabase;
}
fn add(a: usize, b: usize) !usize {
    return std.math.add(usize, a, b) catch error.InvalidDatabase;
}
fn mul(a: usize, b: usize) !usize {
    return std.math.mul(usize, a, b) catch error.InvalidDatabase;
}
fn aligned(n: usize) !usize {
    return (try add(n, Relation.packed_alignment - 1)) & ~@as(usize, Relation.packed_alignment - 1);
}
fn read(file: std.Io.File, io: std.Io, bytes: []u8, offset: usize) !void {
    if (try file.readPositionalAll(io, bytes, offset) != bytes.len) return error.InvalidDatabase;
}

pub fn open(gpa: std.mem.Allocator, io: std.Io, path: []const u8) !Self {
    const file = try std.Io.Dir.cwd().openFile(io, path, .{});
    errdefer file.close(io);
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    var stored: Header = undefined;
    try read(file, io, std.mem.asBytes(&stored), 0);
    const h = .{ .count = try native(stored.count), .catalog_len = try native(stored.catalog_len) };
    const size = try native((try file.stat(io)).size);
    const names_start = try add(@sizeOf(Header), try mul(h.count, @sizeOf(Record)));
    if (names_start > h.catalog_len or h.catalog_len > size) return error.InvalidDatabase;
    const entries = try a.alloc(Entry, h.count);
    const names = try a.alloc(u8, h.catalog_len - names_start);
    try read(file, io, names, names_start);
    var seen: std.StringHashMapUnmanaged(void) = .empty;
    var data_end = try aligned(h.catalog_len);
    for (entries, 0..) |*entry, i| {
        var stored_record: Record = undefined;
        try read(file, io, std.mem.asBytes(&stored_record), @sizeOf(Header) + i * @sizeOf(Record));
        const record = .{
            .name_offset = try native(stored_record.name_offset),
            .name_len = try native(stored_record.name_len),
            .offset = try native(stored_record.offset),
            .length = try native(stored_record.length),
        };
        if (record.name_offset < names_start or try add(record.name_offset, record.name_len) > h.catalog_len or
            record.offset != data_end or try add(record.offset, record.length) > size) return error.InvalidDatabase;
        const name = names[record.name_offset - names_start ..][0..record.name_len];
        if (name.len == 0 or seen.contains(name)) return error.InvalidDatabase;
        try seen.put(a, name, {});
        const meta = try Relation.DiskIterator.readMetadata(gpa, file, io, record.offset, record.length);
        defer meta.deinit(gpa);
        const schema = try a.dupe(Relation.Type, meta.schema);
        entry.* = .{ .name = name, .schema = schema, .offset = record.offset, .length = record.length, .rows = meta.rows };
        data_end = try aligned(try add(record.offset, record.length));
    }
    if (data_end != try aligned(size)) return error.InvalidDatabase;
    return .{ .file = file, .io = io, .arena = arena, .entries = entries };
}

/// Entries are few (one per relation); a linear scan avoids a name map.
pub fn find(db: *const Self, name: []const u8) ?*const Entry {
    for (db.entries) |*entry| if (std.mem.eql(u8, entry.name, name)) return entry;
    return null;
}

/// Read a whole relation into memory, trusting cell contents like
/// `Relation.DiskIterator`. The caller owns the result.
pub fn load(db: *const Self, gpa: std.mem.Allocator, entry: *const Entry) !Relation {
    return Relation.readTrusted(gpa, db.file, db.io, entry.offset, entry.length);
}

/// Feeds the entry's stored bytes, which determine its rows, to `hasher`.
pub fn hashEntry(db: *const Self, hasher: *std.crypto.hash.sha2.Sha256, entry: *const Entry) !void {
    var buffer: [64 * 1024]u8 = undefined;
    var pos: usize = 0;
    while (pos < entry.length) {
        const n = @min(entry.length - pos, buffer.len);
        try read(db.file, db.io, buffer[0..n], entry.offset + pos);
        hasher.update(buffer[0..n]);
        pos += n;
    }
}

pub fn diskSource(db: *const Self, entry: *const Entry) Relation.DiskSource {
    return .{ .file = db.file, .io = db.io, .offset = entry.offset, .length = entry.length, .rows = entry.rows };
}

pub fn deinit(db: *Self) void {
    db.file.close(db.io);
    db.arena.deinit();
}

test "write, reopen, and stream relations by name" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var directory: [4096]u8 = undefined;
    const len = try tmp.dir.realPath(io, &directory);
    const path = try std.fmt.allocPrint(gpa, "{s}/inputs.db", .{directory[0..len]});
    defer gpa.free(path);
    var items = try Relation.init(gpa, &.{ .i64, .string });
    defer items.deinit(gpa);
    try items.appendRow(gpa, &.{ .{ .i64 = 2 }, .{ .string = "b" } });
    try items.appendRow(gpa, &.{ .{ .i64 = 1 }, .{ .string = "a" } });
    try items.sortAndDeduplicate(gpa);
    try items.freeze(gpa);
    var empty = try Relation.init(gpa, &.{.f64});
    defer empty.deinit(gpa);
    try empty.freeze(gpa);
    try write(gpa, io, path, &.{
        .{ .name = "main.items(id,label)", .source = .{ .relation = &items } },
        .{ .name = "main.empty(x)", .source = .{ .relation = &empty } },
    });
    try std.testing.expectError(error.DuplicateRelation, write(gpa, io, path, &.{
        .{ .name = "a", .source = .{ .relation = &items } },
        .{ .name = "a", .source = .{ .relation = &empty } },
    }));
    var db = try open(gpa, io, path);
    defer db.deinit();
    try std.testing.expectEqual(@as(usize, 2), db.entries.len);
    try std.testing.expect(db.find("missing") == null);
    const entry = db.find("main.items(id,label)").?;
    try std.testing.expectEqual(@as(usize, 2), entry.rows);
    try std.testing.expectEqualSlices(Relation.Type, &.{ .i64, .string }, entry.schema);
    try std.testing.expectEqual(@as(usize, 0), db.find("main.empty(x)").?.rows);
    const source = db.diskSource(entry);
    var scan = try Relation.DiskIterator.initAt(gpa, source.file, source.io, 16, source.offset, source.length);
    defer scan.deinit();
    const batch = (try scan.next()).?;
    try std.testing.expectEqual(@as(usize, 2), batch.row_count);
    try std.testing.expectEqualSlices(i64, &.{ 1, 2 }, batch.columns[0].i64);
    try std.testing.expectEqualStrings("b", batch.columns[1].stringAt(1));
    try std.testing.expect(try scan.next() == null);
}

pub const WriteEntry = struct {
    name: []const u8,
    source: union(enum) { relation: *const Relation, disk: Relation.DiskSource },
};

/// Shared atomic database writer for evaluated exports and data connectors.
pub fn write(gpa: std.mem.Allocator, io: std.Io, path: []const u8, entries: []const WriteEntry) !void {
    const records = try gpa.alloc(Record, entries.len);
    defer gpa.free(records);
    var names: std.StringHashMapUnmanaged(void) = .empty;
    defer names.deinit(gpa);
    var catalog_len = try add(@sizeOf(Header), try mul(entries.len, @sizeOf(Record)));
    for (entries, records) |entry, *record| {
        const name = entry.name;
        if (name.len == 0) return error.InvalidRelationName;
        const slot = try names.getOrPut(gpa, name);
        if (slot.found_existing) return error.DuplicateRelation;
        const length = switch (entry.source) {
            .disk => |source| source.length,
            .relation => |relation| (relation.packedBytes() orelse return error.NotFrozen).len,
        };
        record.* = .{ .name_offset = catalog_len, .name_len = name.len, .offset = 0, .length = length };
        catalog_len = try add(catalog_len, name.len);
    }
    var end = try aligned(catalog_len);
    for (records) |*record| {
        record.offset = end;
        end = try aligned(try add(end, @intCast(record.length)));
    }
    var atomic = try std.Io.Dir.cwd().createFileAtomic(io, path, .{ .replace = true });
    defer atomic.deinit(io);
    const h: Header = .{ .count = entries.len, .catalog_len = catalog_len };
    try atomic.file.writePositionalAll(io, std.mem.asBytes(&h), 0);
    try atomic.file.writePositionalAll(io, std.mem.sliceAsBytes(records), @sizeOf(Header));
    for (records, entries) |record, entry| try atomic.file.writePositionalAll(io, entry.name, record.name_offset);
    var buffer: [64 * 1024]u8 = undefined;
    for (entries, records) |entry, record| {
        if (entry.source == .disk) {
            const source = entry.source.disk;
            var pos: usize = 0;
            while (pos < source.length) {
                const count = @min(buffer.len, source.length - pos);
                try read(source.file, source.io, buffer[0..count], source.offset + pos);
                try atomic.file.writePositionalAll(io, buffer[0..count], record.offset + pos);
                pos += count;
            }
        } else {
            const bytes = entry.source.relation.packedBytes().?;
            var pos: usize = 0;
            while (pos < bytes.len) {
                const end_pos = pos + @min(bytes.len - pos, 16 * 1024 * 1024);
                try atomic.file.writePositionalAll(io, bytes[pos..end_pos], record.offset + pos);
                pos = end_pos;
            }
        }
    }
    // Include final alignment padding (also handles an empty catalog).
    const written: usize = if (records.len == 0) catalog_len else @intCast(records[records.len - 1].offset + records[records.len - 1].length);
    const zeros: [Relation.packed_alignment]u8 = @splat(0);
    if (end > written) try atomic.file.writePositionalAll(io, zeros[0 .. end - written], written);
    try atomic.replace(io);
}
