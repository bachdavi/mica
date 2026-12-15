//! Storage microbenchmarks: establishing set semantics on an unordered
//! relation, and the independently addressable blocks in the project database.
//! Fixture generation is untimed; results are validated afterwards.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const Relation = mica.Relation;
const DatabaseFile = mica.DatabaseFile;
const Bench = mica.Bench;
const write_timing = @import("write_timing.zig");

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
        entry.* = .{ .name = try std.fmt.bufPrint(name, "table{d}", .{i}), .relation = relation };
    }
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var directory: [4096]u8 = undefined;
    const len = try tmp.dir.realPath(io, &directory);
    const path = try std.fmt.allocPrint(gpa, "{s}/mica.db", .{directory[0..len]});
    defer gpa.free(path);

    const timed = write_timing.start();
    bench.start();
    try DatabaseFile.write(gpa, timed, path, &write_entries);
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
    var unpacked: usize = 0;
    for (file.entries, &relations) |*entry, *original| {
        bytes += entry.length;
        unpacked += original.packedBytes().?.len;
        const source = file.diskSource(entry);
        var scan = try source.scan(gpa, 1024, .{});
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
    bench.report("entries={d}, rows={d}, packed={d}, stored={d}, checksum={d}", .{ entries, scanned, unpacked, bytes, checksum });
    bench.timing("write", written);
    write_timing.report(&bench, written);
    bench.timing("open", opened);
    bench.timing("disk scan", streamed);
    const mib = @as(f64, @floatFromInt(unpacked)) / (1024.0 * 1024.0);
    bench.report("logical throughput: write {d:.0} MiB/s, scan {d:.0} MiB/s", .{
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
    const write_entries = [_]DatabaseFile.WriteEntry{.{ .name = "keys", .relation = &relation }};
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var directory: [4096]u8 = undefined;
    const len = try tmp.dir.realPath(io, &directory);
    const path = try std.fmt.allocPrint(gpa, "{s}/mica.db", .{directory[0..len]});
    defer gpa.free(path);
    try DatabaseFile.write(gpa, io, path, &write_entries);
    var file = try DatabaseFile.open(gpa, io, path);
    defer file.deinit();
    const entry = &file.entries[0];
    // Same values and batch size. Both files have just been written;
    // this compares warm-cache scans, including initial reads.
    const raw = try tmp.dir.createFile(io, "keys.raw", .{ .read = true });
    defer raw.close(io);
    try relation.writeFile(raw, io);
    const logical_bytes = relation.packedBytes().?.len;
    const source = file.diskSource(entry);
    const expected = @as(u64, rows) * (rows - 1) / 2;
    try std.testing.expectEqual(logical_bytes, entry.length);
    bench.report("rows={d}, bytes={d}, blocks={d}, block bytes={d}, checksum={d}", .{ rows, entry.length, entry.blocks.len, DatabaseFile.block_size, expected });
    var samples: [2][3]Sample = undefined;
    for (0..3) |i| for (0..2) |j| {
        const k = (i + j) % 2;
        samples[k][i] = try scanKeys(&bench, source, if (k == 0) raw else null, expected);
    };
    for (&samples, [_][]const u8{ "raw", "database" }) |*runs, label| {
        std.mem.sort(Sample, runs, {}, Sample.less);
        const median = runs[1];
        const mib = @as(f64, @floatFromInt(logical_bytes)) / (1024 * 1024);
        bench.report("{s} median: setup {d:.3} ms, batches {d:.3} ms, total {d:.3} ms ({d:.0} logical MiB/s)", .{
            label,
            Bench.toMs(median.setup),
            Bench.toMs(median.total - median.setup),
            Bench.toMs(median.total),
            mib * std.time.ns_per_s / @as(f64, @floatFromInt(@max(median.total, 1))),
        });
    }

    // Compare against a direct 8-byte positional read, not a raw iterator
    // tuned for sequential read-ahead. Generate the same probes outside timing.
    const probes = try gpa.alloc(usize, bench.parameter("probes", 64, 50_000));
    defer gpa.free(probes);
    var prng = std.Random.DefaultPrng.init(42);
    const random = prng.random();
    const window = DatabaseFile.block_size / @sizeOf(u64);
    for ([_]usize{ rows, @min(rows, window) }, [_][]const u8{ "uniform", "clustered" }) |limit, pattern| {
        var sum: u64 = 0;
        for (probes) |*probe| {
            probe.* = random.uintLessThan(usize, limit);
            sum += probe.*;
        }
        const point: Relation.DiskIterator.BufferOptions = .{ .column_bytes = 8 };
        for ([_]enum { raw_file, database_point, database_window }{ .raw_file, .database_point, .database_window }) |mode| {
            var cursor = switch (mode) {
                .raw_file => try Relation.DiskIterator.initAtWithOptions(gpa, raw, io, 1, 0, logical_bytes, point),
                .database_point => try source.scan(gpa, 1, point),
                .database_window => try source.scan(gpa, 1, .{ .column_bytes = DatabaseFile.block_size }),
            };
            defer cursor.deinit();
            var checksum: u64 = 0;
            bench.start();
            for (probes) |row| checksum += (try cursor.rowAt(row)).?.columns[0].u64[0];
            const elapsed = bench.stop();
            try std.testing.expectEqual(sum, checksum);
            const ns = @as(f64, @floatFromInt(elapsed)) / @as(f64, @floatFromInt(probes.len));
            bench.report("{s} {t}: {d:.1} ns/lookup, {d} reads", .{ pattern, mode, ns, cursor.column_reads });
        }
    }
}

const Sample = struct {
    setup: u64,
    total: u64,

    fn less(_: void, x: Sample, y: Sample) bool {
        return x.total < y.total;
    }
};

fn scanKeys(bench: *Bench, source: Relation.DiskSource, raw: ?std.Io.File, expected: u64) !Sample {
    const gpa = std.testing.allocator;
    bench.start();
    var scan = if (raw) |file| try Relation.DiskIterator.init(gpa, file, std.testing.io, 1024) else try source.scan(gpa, 1024, .{});
    defer scan.deinit();
    const setup = bench.stop();
    var scanned: usize = 0;
    var checksum: u64 = 0;
    bench.start();
    while (try scan.next()) |batch| {
        scanned += batch.row_count;
        for (batch.columns[0].u64) |key| checksum +%= key;
    }
    const streamed = bench.stop();

    try std.testing.expectEqual(source.rows, scanned);
    try std.testing.expectEqual(expected, checksum);
    return .{ .setup = setup, .total = setup + streamed };
}
