//! Storage microbenchmarks: establishing set semantics on an unordered
//! relation, and the native database file every run writes (`inputs.db`,
//! `results.db`) and evaluation streams through `Relation.DiskIterator`.
//! Fixture generation is untimed; results are validated afterwards.
const std = @import("std");
const assert = std.debug.assert;
const Relation = @import("../storage/Relation.zig");
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const Bench = @import("Bench.zig");

/// `rows` unordered (i64, string, f64) tuples where every distinct tuple
/// appears twice; keys are scrambled so sorting does real work. Strings repeat
/// across `labels` distinct values, as categorical input columns do.
fn unordered(gpa: std.mem.Allocator, rows: usize, labels: usize) !Relation {
    assert(rows % 2 == 0);
    var relation = try Relation.init(gpa, &.{ .i64, .string, .f64 });
    errdefer relation.deinit(gpa);
    try relation.ensureTotalCapacityPrecise(gpa, rows);
    var label: [32]u8 = undefined;
    for (0..rows) |i| {
        const distinct = i % (rows / 2);
        // Multiplication by an odd constant permutes keys modulo 2^64.
        const key: i64 = @bitCast(@as(u64, distinct) *% 0x9E3779B97F4A7C15);
        const text = try std.fmt.bufPrint(&label, "label-{d}", .{distinct % labels});
        try relation.appendRow(gpa, &.{ .{ .i64 = key }, .{ .string = text }, .{ .f64 = @floatFromInt(distinct) } });
    }
    return relation;
}

// Reference (2026-11-23, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, commit 1500699 + uncommitted changes):
//     rows=4000000
//     sort and deduplicate: 526.338 ms
//     throughput: 7599685 input rows/s; checksum=6329767143167504280
test "benchmark: relation sort and deduplicate" {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(@src());
    defer bench.deinit();
    const rows = bench.parameter("rows", 64, 4_000_000);
    var relation = try unordered(gpa, rows, 1_000);
    defer relation.deinit(gpa);
    try std.testing.expect(!relation.sorted_unique);
    bench.start();
    try relation.sortAndDeduplicate(gpa);
    const elapsed = bench.stop();
    try std.testing.expectEqual(rows / 2, relation.row_count);
    const keys = relation.column(0).i64;
    for (keys[0 .. keys.len - 1], keys[1..]) |a, b| try std.testing.expect(a < b);
    bench.timing("sort and deduplicate", elapsed);
    const seconds = @as(f64, @floatFromInt(@max(elapsed, 1))) / std.time.ns_per_s;
    bench.report("throughput: {d:.0} input rows/s; checksum={d}", .{ @as(f64, @floatFromInt(rows)) / seconds, std.hash.Wyhash.hash(0, std.mem.sliceAsBytes(keys)) });
}

// Reference (2026-11-23, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, commit 1500699 + uncommitted changes):
//     rows=16000000
//     entries=4, rows=16000000, bytes=320051816, checksum=13376536043653750016
//     write: 188.736 ms
//     open: 0.066 ms
//     disk scan: 36.704 ms
//     throughput: write 1617 MiB/s, scan 8316 MiB/s
test "benchmark: database file write, open, and disk scan" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var bench: Bench = .init(@src());
    defer bench.deinit();
    const rows = bench.parameter("rows", 64, 16_000_000);
    const entries = 4;
    var relations: [entries]Relation = undefined;
    var initialized: usize = 0;
    defer for (relations[0..initialized]) |*relation| relation.deinit(gpa);
    var names: [entries][16]u8 = undefined;
    var write_entries: [entries]DatabaseFile.WriteEntry = undefined;
    for (&relations, &names, &write_entries, 0..) |*relation, *name, *entry, i| {
        relation.* = try unordered(gpa, rows / entries * 2, 1_000);
        initialized += 1;
        try relation.sortAndDeduplicate(gpa);
        try relation.freeze(gpa);
        entry.* = .{ .name = try std.fmt.bufPrint(name, "table{d}", .{i}), .source = .{ .relation = relation } };
    }
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var directory: [4096]u8 = undefined;
    const len = try tmp.dir.realPath(io, &directory);
    const path = try std.fmt.allocPrint(gpa, "{s}/inputs.db", .{directory[0..len]});
    defer gpa.free(path);

    bench.start();
    try DatabaseFile.write(gpa, io, path, &write_entries);
    const written = bench.stop();

    bench.start();
    var file = try DatabaseFile.open(gpa, io, path);
    defer file.deinit();
    const opened = bench.stop();

    // Stream every entry as a scan operator does, consuming every column.
    bench.start();
    var scanned: usize = 0;
    var checksum: u64 = 0;
    var bytes: usize = 0;
    for (file.entries) |*entry| {
        bytes += entry.length;
        const source = file.diskSource(entry);
        var scan = try Relation.DiskIterator.initAt(gpa, source.file, source.io, 1024, source.offset, source.length);
        defer scan.deinit();
        while (try scan.next()) |batch| {
            scanned += batch.row_count;
            for (batch.columns[0].i64, 0..) |key, i| {
                checksum +%= @as(u64, @bitCast(key)) +% batch.columns[1].stringAt(i).len +% @as(u64, @intFromFloat(batch.columns[2].f64[i]));
            }
        }
    }
    const streamed = bench.stop();

    try std.testing.expectEqual(@as(usize, entries), file.entries.len);
    try std.testing.expectEqual(rows, scanned);
    bench.report("entries={d}, rows={d}, bytes={d}, checksum={d}", .{ entries, scanned, bytes, checksum });
    bench.timing("write", written);
    bench.timing("open", opened);
    bench.timing("disk scan", streamed);
    const mib = @as(f64, @floatFromInt(bytes)) / (1024.0 * 1024.0);
    bench.report("throughput: write {d:.0} MiB/s, scan {d:.0} MiB/s", .{
        mib / (@as(f64, @floatFromInt(@max(written, 1))) / std.time.ns_per_s),
        mib / (@as(f64, @floatFromInt(@max(streamed, 1))) / std.time.ns_per_s),
    });
}

// Reference (2026-11-23, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, commit 1500699 + uncommitted changes):
//     rows=32000000
//     rows=32000000, bytes=256000048, checksum=511999984000000
//     disk scan: 20.187 ms
//     throughput: scan 12094 MiB/s
test "benchmark: u64 relation disk scan" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var bench: Bench = .init(@src());
    defer bench.deinit();
    const rows = bench.parameter("rows", 64, 32_000_000);
    const keys = try gpa.alloc(u64, rows);
    defer gpa.free(keys);
    for (keys, 0..) |*key, i| key.* = i;
    var relation = try Relation.init(gpa, &.{.u64});
    defer relation.deinit(gpa);
    try relation.ensureTotalCapacityPrecise(gpa, rows);
    try relation.appendBatch(gpa, .{ .columns = &.{.{ .u64 = keys }}, .row_count = rows });
    try relation.sortAndDeduplicate(gpa);
    try relation.freeze(gpa);
    const write_entries = [_]DatabaseFile.WriteEntry{.{ .name = "keys", .source = .{ .relation = &relation } }};
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var directory: [4096]u8 = undefined;
    const len = try tmp.dir.realPath(io, &directory);
    const path = try std.fmt.allocPrint(gpa, "{s}/inputs.db", .{directory[0..len]});
    defer gpa.free(path);
    try DatabaseFile.write(gpa, io, path, &write_entries);
    var file = try DatabaseFile.open(gpa, io, path);
    defer file.deinit();
    const entry = &file.entries[0];
    const source = file.diskSource(entry);

    bench.start();
    var scanned: usize = 0;
    var checksum: u64 = 0;
    var scan = try Relation.DiskIterator.initAt(gpa, source.file, source.io, 1024, source.offset, source.length);
    defer scan.deinit();
    while (try scan.next()) |batch| {
        scanned += batch.row_count;
        for (batch.columns[0].u64) |key| checksum +%= key;
    }
    const streamed = bench.stop();

    try std.testing.expectEqual(rows, scanned);
    try std.testing.expectEqual(@as(u64, rows) * (rows - 1) / 2, checksum);
    bench.report("rows={d}, bytes={d}, checksum={d}", .{ scanned, entry.length, checksum });
    bench.timing("disk scan", streamed);
    const mib = @as(f64, @floatFromInt(entry.length)) / (1024.0 * 1024.0);
    bench.report("throughput: scan {d:.0} MiB/s", .{mib / (@as(f64, @floatFromInt(@max(streamed, 1))) / std.time.ns_per_s)});
}
