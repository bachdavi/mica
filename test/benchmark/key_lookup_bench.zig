//! Reading one field of an entity row through a reference: the lookup a join
//! on an entity's key performs, measured at the kernel level in three ways.
//!
//! - hash join: what `operators.Join` does today. Build a `HashIndex` over
//!   the entity's key column, then hash each reference, probe, and compare
//!   the keys. The build is part of the cost: every join builds its own.
//! - binary search: the entity is stored sorted by its key, so a lower bound
//!   over the key column finds the row without any build.
//! - dense position: the reference column stores the row's position in the
//!   entity (a dense entity ID) instead of the key, so the field is one
//!   indexed read.
//!
//! The entity is `(key, value: f64)` with `rows` rows; `references` keys in a
//! scattered order read `value`. Every way sums the values it reads, and the
//! sums must agree. Building the relations is untimed.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const Relation = mica.Relation;
const kernels = mica.kernels;
const Plan = mica.Plan;
const types = mica.types;
const Bench = mica.Bench;

const batch_size = 1024;

fn KeyBuffer(comptime key: types.Type) type {
    return if (key == .string) [16]u8 else void;
}

/// The key of entity row `row`; keys ascend with `row`, so `row` is also
/// the position in the sorted entity. Text keys borrow `buffer`.
fn keyValue(comptime key: types.Type, buffer: *KeyBuffer(key), row: usize) types.Value {
    return switch (key) {
        // Sparse, so no key is its own position.
        .i64 => .{ .i64 = @intCast(row * 3 + 17) },
        .string => .{ .string = std.fmt.bufPrint(buffer, "plant-{d:0>9}", .{row}) catch unreachable },
        else => comptime unreachable,
    };
}

fn nsPerRow(elapsed_ns: u64, rows: usize) f64 {
    return @as(f64, @floatFromInt(elapsed_ns)) / @as(f64, @floatFromInt(rows));
}

fn lookups(bench: *Bench, comptime key: types.Type) !void {
    const gpa = std.testing.allocator;
    const rows: usize = @intCast(bench.parameter("rows", 2_000, 500_000));
    const count: usize = @intCast(bench.parameter("references", 3_000, 2_000_000));

    var buffer: KeyBuffer(key) = undefined;
    var entity = try Relation.init(gpa, &.{ key, .f64 });
    defer entity.deinit(gpa);
    try entity.ensureTotalCapacityPrecise(gpa, rows);
    for (0..rows) |row| try entity.appendRow(gpa, &.{ keyValue(key, &buffer, row), .{ .f64 = @floatFromInt(row % 1000) } });
    try entity.sortAndDeduplicate(gpa);
    assert(entity.row_count == rows);

    // The referencing column, as keys (in its own relation, as a stored
    // relation holds them) and as positions in the entity.
    var references = try Relation.init(gpa, &.{key});
    defer references.deinit(gpa);
    try references.ensureTotalCapacityPrecise(gpa, count);
    const positions = try gpa.alloc(u32, count);
    defer gpa.free(positions);
    for (positions, 0..) |*position, i| {
        position.* = @intCast((i * 7919 + 13) % rows);
        try references.appendRow(gpa, &.{keyValue(key, &buffer, position.*)});
    }

    var entity_columns: [2]Relation.ColumnSlice = undefined;
    const build = entity.view(0, rows, &entity_columns);
    const values = build.columns[1].f64;
    var reference_columns: [1]Relation.ColumnSlice = undefined;

    // Hash join.
    bench.start();
    var hashed: f64 = 0;
    {
        var index = try kernels.HashIndex.init(gpa, build, &.{0});
        defer index.deinit(gpa);
        var hashes: [batch_size]u64 = undefined;
        var start: usize = 0;
        while (start < count) : (start += batch_size) {
            const batch = references.view(start, @min(start + batch_size, count), &reference_columns);
            kernels.hashColumns(batch, &.{0}, hashes[0..batch.row_count]);
            for (hashes[0..batch.row_count], 0..) |hash, row| {
                var match = index.heads.get(hash) orelse kernels.HashIndex.none;
                while (match != kernels.HashIndex.none) : (match = index.nextRow(match)) {
                    if (!kernels.keysEqual(batch, row, build, match, &.{.{ .left = 0, .right = 0 }})) continue;
                    hashed += values[match];
                    break;
                }
            }
        }
    }
    const hash_ns = bench.stop();

    // Binary search of the sorted key column.
    bench.start();
    var searched: f64 = 0;
    {
        var start: usize = 0;
        while (start < count) : (start += batch_size) {
            const batch = references.view(start, @min(start + batch_size, count), &reference_columns);
            for (0..batch.row_count) |row| {
                var low: usize = 0;
                var high: usize = rows;
                while (low < high) {
                    const middle = low + (high - low) / 2;
                    if (kernels.compareCells(build.columns[0], middle, batch.columns[0], row) == .lt) low = middle + 1 else high = middle;
                }
                assert(low < rows);
                searched += values[low];
            }
        }
    }
    const search_ns = bench.stop();

    // Dense position.
    bench.start();
    var gathered: f64 = 0;
    for (positions) |position| gathered += values[position];
    const dense_ns = bench.stop();

    try std.testing.expectEqual(gathered, hashed);
    try std.testing.expectEqual(gathered, searched);
    bench.report("hash: {d}", .{gathered});
    bench.timing("hash join (build + probe)", hash_ns);
    bench.timing("binary search", search_ns);
    bench.timing("dense position", dense_ns);
    bench.info("ns per reference: hash join {d:.1}, binary search {d:.1}, dense position {d:.1}", .{ nsPerRow(hash_ns, count), nsPerRow(search_ns, count), nsPerRow(dense_ns, count) });
}

test "benchmark: key lookup of an integer entity key" {
    try Bench.expect(@src(), benchKeyLookupOfAnIntegerEntityKey,
        \\rows=500000
        \\references=2000000
        \\hash: 999000000
        \\hash join (build + probe): 32.446 ms
        \\binary search: 133.614 ms
        \\dense position: 1.879 ms
    );
}

fn benchKeyLookupOfAnIntegerEntityKey(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    try lookups(&bench, .i64);
}

test "benchmark: key lookup of a string entity key" {
    try Bench.expect(@src(), benchKeyLookupOfAStringEntityKey,
        \\rows=500000
        \\references=2000000
        \\hash: 999000000
        \\hash join (build + probe): 123.883 ms
        \\binary search: 611.417 ms
        \\dense position: 1.978 ms
    );
}

fn benchKeyLookupOfAStringEntityKey(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    try lookups(&bench, .string);
}
