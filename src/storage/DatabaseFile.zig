//! One immutable catalog per published execution. `begin` pins the current
//! root by offset and builds a private catalog. `deinit` without `commit`
//! abandons its extents. All names, schemas and block references live in the
//! file's arena; scans borrow the file handle until `deinit`.
const std = @import("std");
const assert = std.debug.assert;
const index = @import("snapshot_index.zig");
const Relation = @import("Relation.zig");
const BlockSource = @import("BlockSource.zig");
const Self = @This();
const Allocator = std.mem.Allocator;
pub const path = ".mica/mica.db";
pub const Fingerprint = [4]u64;

pub const Block = BlockSource.Block;
pub const block_size = BlockSource.block_size;
pub const Summary = struct {
    relations: usize = 0,
    reused: usize = 0,
    logical_bytes: u64 = 0,
    reused_bytes: u64 = 0,
    written_bytes: u64 = 0,
    skipped_stages: usize = 0,
};

pub fn summary(db: *const Self) Summary {
    var result: Summary = .{ .relations = db.entries.len };
    for (db.entries) |entry| {
        result.logical_bytes += entry.length;
        if (entry.version != db.id) {
            result.reused += 1;
            result.reused_bytes += entry.length;
        } else result.written_bytes += entry.length;
    }
    return result;
}

pub const Usage = struct {
    snapshots: usize = 0,
    file_bytes: u64 = 0,
    logical_bytes: u64 = 0,
    unique_bytes: u64 = 0,
    shared_bytes: u64 = 0,
    metadata_bytes: u64 = 0,
    unreferenced_bytes: u64 = 0,
};

/// Pin the file length and index together. Unreferenced space includes
/// in-flight reservations, old generations, alignment gaps and abandoned data.
pub fn usage(gpa: Allocator, io: std.Io, dir: std.Io.Dir) !Usage {
    const file = dir.openFile(io, path, .{}) catch |e| switch (e) {
        error.FileNotFound => return .{},
        else => return e,
    };
    defer file.close(io);
    var result: Usage = .{};
    const h = blk: {
        try file.lock(io, .shared);
        defer file.unlock(io);
        result.file_bytes = try file.length(io);
        break :blk try index.current(file, io);
    };
    const offsets = try h.offsets(gpa, file, io);
    defer gpa.free(offsets);
    result.metadata_bytes = h.liveBytes(offsets);
    var shared: std.AutoHashMapUnmanaged(u64, bool) = .empty;
    defer shared.deinit(gpa);
    var scratch: Self = .{ .file = file, .io = io, .arena = .init(gpa), .id = 0 };
    defer scratch.arena.deinit();
    for (offsets, 1..) |offset, id| {
        if (offset == 0) continue;
        _ = scratch.arena.reset(.retain_capacity);
        const c = try catalog(file, io, id, offset);
        result.snapshots += 1;
        result.metadata_bytes += @sizeOf(Catalog) + c.metadata + c.model + c.entries;
        for (try scratch.readEntries(c, offset)) |entry| {
            result.logical_bytes += entry.length;
            for (entry.blocks) |block| {
                const seen = try shared.getOrPut(gpa, block.offset);
                if (!seen.found_existing) {
                    result.unique_bytes += block.length;
                } else if (!seen.value_ptr.*) result.shared_bytes += block.length;
                seen.value_ptr.* = seen.found_existing;
            }
        }
    }
    result.unreferenced_bytes = std.math.sub(u64, result.file_bytes, result.metadata_bytes + result.unique_bytes) catch return error.InvalidDatabase;
    return result;
}

pub const Entry = struct {
    name: []const u8,
    schema: []const Relation.Type,
    version: u64,
    fingerprint: ?Fingerprint,
    /// Maximum absolute floating value in a materialized data relation.
    max_abs: ?f64 = null,
    rows: usize,
    length: usize,
    blocks: []const Block,
};

const Catalog = extern struct {
    id: u64,
    metadata: u64,
    model: u64,
    entries: u64,
};

file: std.Io.File,
io: std.Io,
arena: std.heap.ArenaAllocator,
id: u64,
model: [:0]const u8 = "",
metadata: []const u8 = "",
entries: []const Entry = &.{},
base: []const Entry = &.{},
// The reserved generation pins immutable index pages, even across clean.
// Only a miss pays for older catalogs; slices stay valid for the writer.
generation: index.Header = .{},
older: [7]?[]const Entry = @splat(null),
pending: std.ArrayList(Entry) = .empty,
writable: bool = false,
// Stable across atomic replacement. Hold shared from before opening the
// database through publication; readers can keep using the old inode.
writer_lock: ?std.Io.File = null,

pub fn begin(gpa: Allocator, io: std.Io, filename: []const u8) !Self {
    const lock_name = try std.mem.concat(gpa, u8, &.{ filename, ".lock" });
    defer gpa.free(lock_name);
    const lock = try std.Io.Dir.cwd().createFile(io, lock_name, .{ .truncate = false, .read = true, .lock = .shared });
    errdefer lock.close(io);
    const file = try std.Io.Dir.cwd().createFile(io, filename, .{ .read = true, .truncate = false });
    errdefer file.close(io);
    const h = try index.reserve(gpa, file, io);
    var db: Self = .{ .file = file, .io = io, .arena = .init(gpa), .id = h.count, .writable = true };
    errdefer db.arena.deinit();
    db.generation = h;
    db.writer_lock = lock;
    if (h.root != 0) {
        const offset = try h.lookup(file, io, h.root);
        const c = try catalog(file, io, h.root, offset);
        db.base = try db.readEntries(c, offset);
    }
    return db;
}

pub fn open(gpa: Allocator, io: std.Io, filename: []const u8) !Self {
    return openRun(gpa, io, filename, null);
}

pub fn openRun(gpa: Allocator, io: std.Io, filename: []const u8, requested: ?u64) !Self {
    const file = try std.Io.Dir.cwd().openFile(io, filename, .{});
    errdefer file.close(io);
    const h = try index.current(file, io);
    const id = requested orelse h.root;
    const offset = try h.lookup(file, io, id);
    if (offset == 0) return if (requested == null) error.NoSavedRuns else error.UnknownRun;
    const c = try catalog(file, io, id, offset);
    var db: Self = .{ .file = file, .io = io, .arena = .init(gpa), .id = id };
    errdefer db.arena.deinit();
    const a = db.arena.allocator();
    db.metadata = try readMetadata(a, file, io, c, offset);
    const model = try a.allocSentinel(u8, @intCast(c.model), 0);
    try index.read(file, io, model, offset + @sizeOf(Catalog) + c.metadata);
    db.model = model;
    db.entries = try db.readEntries(c, offset);
    return db;
}

fn catalog(file: std.Io.File, io: std.Io, id: u64, offset: u64) !Catalog {
    var c: Catalog = undefined;
    try index.read(file, io, std.mem.asBytes(&c), offset);
    const end = @as(u128, offset) + @sizeOf(Catalog) + c.metadata + c.model + c.entries;
    if (offset < index.start or c.id != id or end > try file.length(io) or end > std.math.maxInt(usize)) return error.InvalidDatabase;
    return c;
}

fn readMetadata(a: Allocator, file: std.Io.File, io: std.Io, c: Catalog, offset: u64) ![]const u8 {
    const text = try a.alloc(u8, @intCast(c.metadata));
    try index.read(file, io, text, offset + @sizeOf(Catalog));
    return text;
}

/// Run listings read only the metadata prefix, never model text or relations.
pub fn history(a: Allocator, io: std.Io, dir: std.Io.Dir) ![]const []const u8 {
    const file = dir.openFile(io, path, .{}) catch |e| switch (e) {
        error.FileNotFound => return &.{},
        else => return e,
    };
    defer file.close(io);
    const h = try index.current(file, io);
    var list: std.ArrayList([]const u8) = .empty;
    try list.ensureTotalCapacity(a, @intCast(h.count));
    for (try h.offsets(a, file, io), 0..) |offset, i| {
        if (offset == 0) continue;
        const c = try catalog(file, io, i + 1, offset);
        list.appendAssumeCapacity(try readMetadata(a, file, io, c, offset));
    }
    return list.items;
}

pub fn remove(a: Allocator, io: std.Io, dir: std.Io.Dir, ids: []const u64) !void {
    if (ids.len == 0) return;
    const lock = try dir.createFile(io, path ++ ".lock", .{ .truncate = false, .read = true, .lock = .shared });
    defer lock.close(io);
    const file = try dir.openFile(io, path, .{ .mode = .read_write });
    defer file.close(io);
    try index.remove(a, file, io, ids);
}

/// Copy only reachable blocks, once per physical offset. A busy writer
/// defers compaction until a later cleanup. Never modify the live file.
pub fn compact(gpa: Allocator, io: std.Io, dir: std.Io.Dir) !bool {
    const lock = dir.createFile(io, path ++ ".lock", .{ .truncate = false, .lock = .exclusive, .lock_nonblocking = true }) catch |e| switch (e) {
        error.WouldBlock => return false,
        else => return e,
    };
    defer lock.close(io);
    const file = try dir.openFile(io, path, .{});
    defer file.close(io);
    const h = try index.current(file, io);
    const offsets = try h.offsets(gpa, file, io);
    defer gpa.free(offsets);
    var dest = try dir.createFileAtomic(io, path, .{ .replace = true, .permissions = (try file.stat(io)).permissions });
    defer dest.deinit(io);
    try dest.file.setLength(io, index.start);
    var moved: std.AutoHashMapUnmanaged(u64, Block) = .empty;
    defer moved.deinit(gpa);
    var scratch: Self = .{ .file = file, .io = io, .arena = .init(gpa), .id = 0 };
    defer scratch.arena.deinit();
    var buffer: [block_size]u8 = undefined;
    var pos: u64 = index.start;
    for (offsets, 1..) |*offset, id| {
        if (offset.* == 0) continue;
        _ = scratch.arena.reset(.retain_capacity);
        const a = scratch.arena.allocator();
        var c = try catalog(file, io, id, offset.*);
        const entries = try scratch.readEntries(c, offset.*);
        for (entries) |*entry| {
            const blocks = try a.alloc(Block, entry.blocks.len);
            for (entry.blocks, blocks) |old, *new| {
                const slot = try moved.getOrPut(gpa, old.offset);
                if (!slot.found_existing) {
                    const bytes = buffer[0..old.length];
                    try index.read(file, io, bytes, old.offset);
                    pos = std.mem.alignForward(u64, pos, Relation.packed_alignment);
                    try dest.file.writePositionalAll(io, bytes, pos);
                    slot.value_ptr.* = .{ .offset = @intCast(pos), .length = old.length };
                    pos += old.length;
                }
                new.* = slot.value_ptr.*;
                if (new.length != old.length) return error.InvalidDatabase;
            }
            entry.blocks = blocks;
        }
        const prefix = try a.alloc(u8, @intCast(c.metadata + c.model));
        try index.read(file, io, prefix, offset.* + @sizeOf(Catalog));
        const text = try std.json.Stringify.valueAlloc(a, entries, .{});
        c.entries = text.len;
        offset.* = pos;
        for ([_][]const u8{ std.mem.asBytes(&c), prefix, text }) |bytes| {
            try dest.file.writePositionalAll(io, bytes, pos);
            pos += bytes.len;
        }
    }
    try index.rebuild(gpa, dest.file, io, h, offsets);
    try dest.replace(io);
    return true;
}

fn readEntries(db: *Self, c: Catalog, offset: u64) ![]Entry {
    const a = db.arena.allocator();
    const bytes = try a.alloc(u8, @intCast(c.entries));
    try index.read(db.file, db.io, bytes, offset + @sizeOf(Catalog) + c.metadata + c.model);
    const entries = try std.json.parseFromSliceLeaky([]Entry, a, bytes, .{});
    for (entries) |entry| {
        if (entry.name.len == 0 or entry.length == 0 or entry.version == 0 or entry.version > c.id) return error.InvalidDatabase;
        if (std.mem.indexOfScalar(Relation.Type, entry.schema, .unknown) != null) return error.InvalidDatabase;
        if (entry.blocks.len != 1 + (entry.length - 1) / block_size) return error.InvalidDatabase;
        var length = entry.length;
        for (entry.blocks) |block| {
            if (block.offset < index.start or block.offset > offset or block.length > offset - block.offset or
                block.offset % Relation.packed_alignment != 0 or block.length != @min(length, block_size)) return error.InvalidDatabase;
            length -= block.length;
        }
        if (length != 0) return error.InvalidDatabase;
    }
    return entries;
}

pub fn deinit(db: *Self) void {
    if (db.writer_lock) |lock| lock.close(db.io);
    db.file.close(db.io);
    db.arena.deinit();
    db.* = undefined;
}

pub fn find(db: *const Self, name: []const u8) ?*const Entry {
    for (db.entries) |*entry| if (std.mem.eql(u8, entry.name, name)) return entry;
    return null;
}

pub fn match(entries: []const Entry, name: []const u8, fingerprint: Fingerprint) ?*const Entry {
    for (entries) |*entry| {
        const key = entry.fingerprint orelse continue;
        if (std.mem.eql(u64, &key, &fingerprint) and std.mem.eql(u8, entry.name, name)) return entry;
    }
    return null;
}

pub fn cached(db: *Self, name: []const u8, fingerprint: Fingerprint) !?*const Entry {
    const hit = try db.cachedWithCatalog(name, fingerprint) orelse return null;
    return hit.entry;
}

/// A downstream hit may come from any already inspected generation. Forward
/// its dependencies without opening another catalog or reading table data.
pub fn cachedInMemory(db: *const Self, name: []const u8, fingerprint: Fingerprint) ?*const Entry {
    if (match(db.base, name, fingerprint)) |entry| return entry;
    for (db.older) |slot| {
        const entries = slot orelse break;
        if (match(entries, name, fingerprint)) |entry| return entry;
    }
    return null;
}

pub const Hit = struct { entry: *const Entry, catalog: []const Entry };

/// A multi-output operator can produce a data-dependent set of tables.
/// Select one committed generation by its mandatory first output.
pub fn cachedWithCatalog(db: *Self, name: []const u8, fingerprint: Fingerprint) !?Hit {
    assert(db.writable);
    if (match(db.base, name, fingerprint)) |entry| return .{ .entry = entry, .catalog = db.base };
    for (&db.older, 1..) |*slot, distance| {
        if (distance >= db.generation.root) break;
        if (slot.* == null) {
            const id = db.generation.root - distance;
            const offset = try db.generation.lookup(db.file, db.io, id);
            slot.* = if (offset == 0) &.{} else try db.readEntries(try catalog(db.file, db.io, id, offset), offset);
        }
        if (match(slot.*.?, name, fingerprint)) |entry| return .{ .entry = entry, .catalog = slot.*.? };
    }
    return null;
}

pub fn diskSource(db: *const Self, entry: *const Entry) Relation.DiskSource {
    return .{
        .bytes = .{ .file = db.file, .io = db.io, .storage = .{ .blocks = entry.blocks }, .length = entry.length },
        .schema = entry.schema,
        .rows = entry.rows,
    };
}

pub fn load(db: *const Self, gpa: Allocator, entry: *const Entry) !Relation {
    return db.diskSource(entry).load(gpa);
}

/// `entry`'s slices must belong to this database. Appending may invalidate
/// pointers into `entries`, but never references into `base`.
pub fn reuse(db: *Self, entry: *const Entry) !void {
    assert(db.writable);
    if (db.find(entry.name) != null) return error.DuplicateRelation;
    try db.pending.append(db.arena.allocator(), entry.*);
    db.entries = db.pending.items;
}

/// Write the frozen bytes directly, reserving adjacent blocks under one lock.
/// The final block can be short. Boundaries have no relation to rows or columns.
fn writeBlocks(db: *Self, data: []const u8) ![]const Block {
    assert(data.len != 0);
    const blocks = try db.arena.allocator().alloc(Block, 1 + (data.len - 1) / block_size);
    const offset = try index.allocate(db.file, db.io, data.len);
    if (offset > std.math.maxInt(usize) - data.len) return error.InvalidDatabase;
    for (blocks, 0..) |*block, i| {
        const start = i * block_size;
        block.* = .{ .offset = @intCast(offset + start), .length = @min(data.len - start, block_size) };
    }
    var pos: usize = 0;
    while (pos < data.len) {
        const end = pos + @min(data.len - pos, 16 * 1024 * 1024);
        try db.file.writePositionalAll(db.io, data[pos..end], offset + pos);
        pos = end;
    }
    return blocks;
}

pub fn digest(bytes: []const u8) Fingerprint {
    var result: Fingerprint = undefined;
    std.crypto.hash.Blake3.hash(bytes, std.mem.asBytes(&result), .{});
    return result;
}

/// Borrow a frozen relation only for this call. Only the producer knows
/// whether its data is reusable. A null key writes fresh blocks without hashing.
pub fn stage(db: *Self, name: []const u8, relation: *const Relation, key: ?Fingerprint) !void {
    assert(db.writable);
    if (name.len == 0) return error.InvalidRelationName;
    const bytes = relation.packedBytes() orelse return error.NotFrozen;
    if (key) |fingerprint| {
        if (try db.cached(name, fingerprint)) |entry| return db.reuse(entry);
    }
    const a = db.arena.allocator();
    try db.reuse(&.{
        .name = try a.dupe(u8, name),
        .schema = try a.dupe(Relation.Type, relation.schema),
        .version = db.id,
        .fingerprint = key,
        .max_abs = if (std.mem.startsWith(u8, name, "derived/")) maxAbs(relation) else null,
        .rows = relation.row_count,
        .length = bytes.len,
        .blocks = try db.writeBlocks(bytes),
    });
}

pub fn maxAbs(relation: *const Relation) f64 {
    var largest: f64 = 0;
    for (relation.schema, 0..) |ty, i| {
        if (ty != .f64) continue;
        for (relation.column(i).f64) |v| largest = @max(largest, @abs(v));
    }
    return largest;
}

pub fn commit(db: *Self, model: []const u8, metadata: []const u8) !void {
    assert(db.writable);
    const a = db.arena.allocator();
    const text = try std.json.Stringify.valueAlloc(a, db.entries, .{});
    const c: Catalog = .{ .id = db.id, .metadata = metadata.len, .model = model.len, .entries = text.len };
    const offset = try index.allocate(db.file, db.io, @sizeOf(Catalog) + metadata.len + model.len + text.len);
    var pos = offset;
    for ([_][]const u8{ std.mem.asBytes(&c), metadata, model, text }) |bytes| {
        try db.file.writePositionalAll(db.io, bytes, pos);
        pos += bytes.len;
    }
    try index.commit(a, db.file, db.io, db.id, offset);
    db.writable = false;
    if (db.writer_lock) |lock| lock.close(db.io);
    db.writer_lock = null;
}

pub const WriteEntry = struct {
    name: []const u8,
    relation: *const Relation,
};

pub fn write(gpa: Allocator, io: std.Io, filename: []const u8, entries: []const WriteEntry) !void {
    var db = try begin(gpa, io, filename);
    defer db.deinit();
    for (entries) |entry| try db.stage(entry.name, entry.relation, null);
    try db.commit("", "");
}

test "write, reopen, and stream relations by name" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var directory: [4096]u8 = undefined;
    const len = try tmp.dir.realPath(io, &directory);
    const filename = try std.fmt.allocPrint(gpa, "{s}/mica.db", .{directory[0..len]});
    defer gpa.free(filename);
    var items = try Relation.init(gpa, &.{ .i64, .string });
    defer items.deinit(gpa);
    try items.appendRow(gpa, &.{ .{ .i64 = 2 }, .{ .string = "b" } });
    try items.appendRow(gpa, &.{ .{ .i64 = 1 }, .{ .string = "a" } });
    try items.sortAndDeduplicate(gpa);
    try items.freeze(gpa);
    var empty = try Relation.init(gpa, &.{.f64});
    defer empty.deinit(gpa);
    try empty.freeze(gpa);
    try write(gpa, io, filename, &.{
        .{ .name = "main.items(id,label)", .relation = &items },
        .{ .name = "main.empty(x)", .relation = &empty },
    });
    try std.testing.expectError(error.DuplicateRelation, write(gpa, io, filename, &.{
        .{ .name = "a", .relation = &items },
        .{ .name = "a", .relation = &empty },
    }));
    var db = try open(gpa, io, filename);
    defer db.deinit();
    try std.testing.expectEqual(@as(usize, 2), db.entries.len);
    try std.testing.expect(db.find("missing") == null);
    const entry = db.find("main.items(id,label)").?;
    try std.testing.expectEqual(@as(usize, 2), entry.rows);
    try std.testing.expectEqualSlices(Relation.Type, &.{ .i64, .string }, entry.schema);
    try std.testing.expectEqual(@as(usize, 0), db.find("main.empty(x)").?.rows);
    const source = db.diskSource(entry);
    var scan = try source.scan(gpa, 16, .{});
    defer scan.deinit();
    const batch = (try scan.next()).?;
    try std.testing.expectEqual(@as(usize, 2), batch.row_count);
    try std.testing.expectEqualSlices(i64, &.{ 1, 2 }, batch.columns[0].i64);
    try std.testing.expectEqualStrings("b", batch.columns[1].stringAt(1));
    try std.testing.expect(try scan.next() == null);
}

test "one columnar image supports random reads and scans over noncontiguous physical blocks" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const filename = try std.fs.path.join(gpa, &.{ root, "mica.db" });
    defer gpa.free(filename);
    var items = try Relation.init(gpa, &.{ .u64, .string });
    defer items.deinit(gpa);
    const stride = block_size / @sizeOf(u64);
    const labels = [_][]const u8{ "first", "second", "tail" };
    const rows = stride * 2 + 1;
    try items.ensureTotalCapacityPrecise(gpa, rows);
    for (0..rows) |i| try items.appendRow(gpa, &.{ .{ .u64 = i }, .{ .string = labels[i / stride] } });
    try items.sortAndDeduplicate(gpa);
    try items.freeze(gpa);
    // Relocate the second block beyond the tail to exercise both directions
    // of the logical-to-physical mapping, including reads spanning a boundary.
    {
        var writer = try begin(gpa, io, filename);
        defer writer.deinit();
        try writer.stage("items", &items, null);
        const directory = try writer.arena.allocator().dupe(Block, writer.entries[0].blocks);
        const image = items.packedBytes().?;
        try std.testing.expectEqual(image.len, writer.entries[0].length);
        directory[1] = (try writer.writeBlocks(image[block_size .. 2 * block_size]))[0];
        // Poison the abandoned copy so a reader assuming contiguity fails.
        const abandoned: [16]u8 = @splat(0xff);
        try writer.file.writePositionalAll(io, &abandoned, writer.entries[0].blocks[1].offset);
        writer.pending.items[0].blocks = directory;
        try writer.commit("", "{}");
    }
    var db = try open(gpa, io, filename);
    defer db.deinit();
    const entry = db.find("items").?;
    const source = db.diskSource(entry);
    try std.testing.expectEqual(4, entry.blocks.len);
    try std.testing.expect(entry.blocks[1].offset > entry.blocks[3].offset);
    var crossing: [32]u8 = undefined;
    try source.bytes.read(&crossing, block_size - 16);
    try std.testing.expectEqualSlices(u8, items.packedBytes().?[block_size - 16 .. block_size + 16], &crossing);
    var it = try source.scan(gpa, 1024, .{});
    defer it.deinit();
    var point = try source.scan(gpa, 1, .{ .column_bytes = 8 });
    defer point.deinit();
    for ([_]usize{ rows - 1, stride, stride + 1, stride - 1, 0 }) |i| {
        const batch = (try it.rowAt(i)).?;
        try std.testing.expectEqual(i, batch.columns[0].u64[0]);
        try std.testing.expectEqualStrings(labels[i / stride], batch.columns[1].stringAt(0));
        const single = (try point.rowAt(i)).?;
        try std.testing.expectEqual(i, single.columns[0].u64[0]);
        try std.testing.expectEqualStrings(labels[i / stride], single.columns[1].stringAt(0));
    }
    try std.testing.expect(try it.rowAt(rows) == null);
    try std.testing.expectEqual(0, it.position);
    var seen: usize = 0;
    while (try it.next()) |batch| {
        for (batch.columns[0].u64, 0..) |id, j| {
            try std.testing.expectEqual(seen, id);
            try std.testing.expectEqualStrings(labels[seen / stride], batch.columns[1].stringAt(j));
            seen += 1;
        }
    }
    try std.testing.expectEqual(rows, seen);
    var loaded = try db.load(gpa, entry);
    defer loaded.deinit(gpa);
    try std.testing.expectEqualSlices(u8, items.packedBytes().?, loaded.packedBytes().?);
    try std.testing.expectError(error.InvalidPackedRelation, source.bytes.read(&crossing, entry.length - 1));
}

test "concurrent reservations publish out of order; a torn header exposes only the preceding generation" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const filename = try std.fs.path.join(gpa, &.{ root, "mica.db" });
    defer gpa.free(filename);
    var slow = try begin(gpa, io, filename);
    defer slow.deinit();
    var fast = try begin(gpa, io, filename);
    defer fast.deinit();
    var values = try Relation.init(gpa, &.{.string});
    defer values.deinit(gpa);
    const repeated: [3072]u8 = @splat('a');
    try values.appendRow(gpa, &.{.{ .string = &repeated }});
    try values.sortAndDeduplicate(gpa);
    try values.freeze(gpa);
    try slow.stage("data", &values, null);
    try fast.commit("fast", "{}");
    try std.testing.expectError(error.UnknownRun, openRun(gpa, io, filename, slow.id));
    try slow.commit("slow", "{}");
    var latest = try open(gpa, io, filename);
    defer latest.deinit();
    try std.testing.expectEqualStrings("fast", latest.model);
    var old = try openRun(gpa, io, filename, slow.id);
    defer old.deinit();
    const entry = old.find("data").?;
    try std.testing.expectEqual(values.packedBytes().?.len, entry.length);
    const h = try index.current(slow.file, io);
    try slow.file.writePositionalAll(io, &.{0}, (h.generation % 2) * (index.start / 2));
    var recovered = try open(gpa, io, filename);
    defer recovered.deinit();
    try std.testing.expectEqual(fast.id, recovered.id);
    try std.testing.expectError(error.UnknownRun, openRun(gpa, io, filename, slow.id));
    // A reader already holding a catalog can still scan its block.
    var scan = try old.diskSource(entry).scan(gpa, 1024, .{});
    defer scan.deinit();
    try std.testing.expectEqualStrings(&repeated, (try scan.next()).?.columns[0].stringAt(0));
}

test "publication interrupted at each write and sync exposes only complete snapshots" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    const Fault = struct {
        threadlocal var remaining: usize = 0;

        fn writeAt(ctx: ?*anyopaque, file: std.Io.File, header: []const u8, data: []const []const u8, splat: usize, offset: u64) std.Io.File.WritePositionalError!usize {
            if (remaining == 0) return error.InputOutput;
            remaining -= 1;
            return std.testing.io.vtable.fileWritePositional(ctx, file, header, data, splat, offset);
        }

        fn sync(ctx: ?*anyopaque, file: std.Io.File) std.Io.File.SyncError!void {
            if (remaining == 0) return error.InputOutput;
            remaining -= 1;
            return std.testing.io.vtable.fileSync(ctx, file);
        }
    };
    var table = io.vtable.*;
    table.fileWritePositional = Fault.writeAt;
    table.fileSync = Fault.sync;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const filename = try std.fs.path.join(gpa, &.{ root, "mica.db" });
    defer gpa.free(filename);
    var values = try Relation.init(gpa, &.{.i64});
    defer values.deinit(gpa);
    try values.appendRow(gpa, &.{.{ .i64 = 42 }});
    try values.sortAndDeduplicate(gpa);
    try values.freeze(gpa);
    for (0..32) |step| {
        var before = try begin(gpa, io, filename);
        defer before.deinit();
        try before.commit("before", "{}");
        var writer = try begin(gpa, io, filename);
        defer writer.deinit();
        try writer.stage("answer", &values, null);
        Fault.remaining = step;
        writer.io.vtable = &table;
        const success = if (writer.commit("after", "new metadata")) true else |err| switch (err) {
            error.InputOutput => false,
            else => return err,
        };
        var reader = try open(gpa, io, filename);
        defer reader.deinit();
        // A failed final sync can still leave the new header visible.
        if (reader.id == before.id) {
            try std.testing.expect(!success);
            try std.testing.expectEqualStrings("before", reader.model);
            try std.testing.expectError(error.UnknownRun, openRun(gpa, io, filename, writer.id));
        } else {
            try std.testing.expectEqual(writer.id, reader.id);
            try std.testing.expectEqualStrings("after", reader.model);
            try std.testing.expectEqualStrings("new metadata", reader.metadata);
            var loaded = try reader.load(gpa, reader.find("answer").?);
            defer loaded.deinit(gpa);
            try std.testing.expectEqual(42, loaded.value(0, 0).i64);
        }
        if (success) return;
    }
    return error.PublicationNeverSucceeded;
}

test "first reservation recovers short initial writes but rejects unrelated bytes" {
    const io = std.testing.io;
    const gpa = std.testing.allocator;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const file = try tmp.dir.createFile(io, "db", .{ .read = true });
    defer file.close(io);
    _ = try index.reserve(gpa, file, io);
    // Recreate interruptions before the first header was fully written.
    for ([_]usize{ 0, 1, 24, @sizeOf(index.Header) - 1 }) |prefix| {
        try file.writePositionalAll(io, &@as([@sizeOf(index.Header)]u8, @splat(0)), 0);
        try file.setLength(io, index.start / 2 + prefix);
        try std.testing.expectEqual(1, (try index.reserve(gpa, file, io)).count);
    }
    try file.setLength(io, index.start / 2 + 1);
    try file.writePositionalAll(io, "?", index.start / 2);
    try std.testing.expectError(error.InvalidDatabase, index.reserve(gpa, file, io));
}

test "a pinned writer can reuse across cleanup; storage counts shared blocks once" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, ".mica");
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const filename = try std.fs.path.join(gpa, &.{ root, path });
    defer gpa.free(filename);
    var values = try Relation.init(gpa, &.{.i64});
    defer values.deinit(gpa);
    try values.appendRow(gpa, &.{.{ .i64 = 42 }});
    try values.sortAndDeduplicate(gpa);
    try values.freeze(gpa);
    const bytes = values.packedBytes().?;
    const key = digest(bytes);
    var first = try begin(gpa, io, filename);
    defer first.deinit();
    try first.stage("answer", &values, key);
    try first.commit("", "{}");
    var reader = try open(gpa, io, filename);
    defer reader.deinit();
    for (2..9) |_| try write(gpa, io, filename, &.{});
    var pinned = try begin(gpa, io, filename);
    defer pinned.deinit();
    try write(gpa, io, filename, &.{});
    {
        var outside = try begin(gpa, io, filename);
        defer outside.deinit();
        try std.testing.expect(try outside.cached("answer", key) == null);
    }
    try remove(gpa, io, tmp.dir, &.{1});
    try std.testing.expect(!try compact(gpa, io, tmp.dir));
    try pinned.stage("answer", &values, key);
    try pinned.commit("", "{}");
    try std.testing.expectEqual(1, pinned.find("answer").?.version);
    var loaded = try reader.load(gpa, reader.find("answer").?);
    defer loaded.deinit(gpa);
    try std.testing.expectEqual(42, loaded.value(0, 0).i64);
    for (0..2) |_| {
        var repeat = try begin(gpa, io, filename);
        defer repeat.deinit();
        try repeat.stage("answer", &values, key);
        try repeat.commit("", "{}");
    }
    const before = try usage(gpa, io, tmp.dir);
    try std.testing.expectEqual(3 * bytes.len, before.logical_bytes);
    try std.testing.expectEqual(bytes.len, before.unique_bytes);
    try std.testing.expectEqual(bytes.len, before.shared_bytes);
    try std.testing.expect(try compact(gpa, io, tmp.dir));
    const compacted = try usage(gpa, io, tmp.dir);
    try std.testing.expect(compacted.file_bytes < before.file_bytes);
    try std.testing.expectEqual(before.shared_bytes, compacted.shared_bytes);
    var reopened = try open(gpa, io, filename);
    defer reopened.deinit();
    try std.testing.expectEqual(13, reopened.id);
    for ([_]*Self{ &reader, &reopened }) |db| {
        var result = try db.load(gpa, db.find("answer").?);
        defer result.deinit(gpa);
        try std.testing.expectEqual(42, result.value(0, 0).i64);
    }
    try remove(gpa, io, tmp.dir, &.{ 9, 12, 13 });
    const after = try usage(gpa, io, tmp.dir);
    try std.testing.expectEqual(0, after.unique_bytes);
    try std.testing.expect(after.unreferenced_bytes >= compacted.unreferenced_bytes + bytes.len);
}

test "index grows beyond a page and retained blocks outlive their original snapshot" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.createDirPath(io, ".mica");
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const filename = try std.fs.path.join(gpa, &.{ root, path });
    defer gpa.free(filename);
    var first = try begin(gpa, io, filename);
    defer first.deinit();
    var values = try Relation.init(gpa, &.{.i64});
    defer values.deinit(gpa);
    try values.appendRow(gpa, &.{.{ .i64 = 42 }});
    try values.sortAndDeduplicate(gpa);
    try values.freeze(gpa);
    const key = digest(values.packedBytes().?);
    try first.stage("answer", &values, key);
    try first.commit("first", "{}");
    // Abandon the remaining slots on this page.
    for (1..512) |_| _ = try index.reserve(gpa, first.file, io);
    var next = try begin(gpa, io, filename);
    defer next.deinit();
    try next.stage("answer", &values, key);
    try next.commit("next", "{}");
    try std.testing.expectEqual(513, next.id);
    const both = try usage(gpa, io, tmp.dir);
    try remove(gpa, io, tmp.dir, &.{first.id});
    const retained = try usage(gpa, io, tmp.dir);
    try std.testing.expect(both.metadata_bytes > retained.metadata_bytes + index.start / 2);
    try std.testing.expectEqual(both.unique_bytes, retained.unique_bytes);
    try std.testing.expectEqual(0, retained.shared_bytes);
    try std.testing.expect(try compact(gpa, io, tmp.dir));
    try std.testing.expectError(error.UnknownRun, openRun(gpa, io, filename, first.id));
    var db = try open(gpa, io, filename);
    defer db.deinit();
    const entry = db.find("answer").?;
    try std.testing.expectEqual(first.id, entry.version);
    try std.testing.expectEqualStrings("next", db.model);
    try std.testing.expectEqual(513, db.id);
    var writer = try begin(gpa, io, filename);
    defer writer.deinit();
    try std.testing.expectEqual(514, writer.id);
    try std.testing.expectEqual(first.id, (try writer.cached("answer", key)).?.version);
    var loaded = try db.load(gpa, entry);
    defer loaded.deinit(gpa);
    try std.testing.expectEqual(42, loaded.value(0, 0).i64);
}
