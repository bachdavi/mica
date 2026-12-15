//! CSV parsing and snapshot reuse over the same generated input.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const Bench = mica.Bench;
const csv = mica.csv_connector;
const external = mica.external;

const source: external.Source = .{ .table = "csv://bench", .width = 4, .columns = &.{ 0, 1, 2 }, .types = &.{ .i64, .string, .f64 } };

fn generate(writer: *std.Io.Writer, rows: usize) !void {
    try writer.writeAll("id,label,quantity,note\n");
    for (0..rows) |i| try writer.print("{d},\"label {d}\",{d}.5,unused\n", .{ i, i % 1000, i % 97 });
}

// Reference (2026-11-24, Apple M2 Max (Mac14,5, 12 cores, 64 GiB), macOS 26.7.1, Zig 0.17.0, ReleaseFast, commit de241aa + uncommitted changes):
//     rows=1000000
//     rows=1000000 bytes=30675813
//     parse: 102.809 ms
test "benchmark: csv parse" {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(@src());
    defer bench.deinit();
    const rows = bench.parameter("rows", 64, 1_000_000);
    var text: std.Io.Writer.Allocating = .init(gpa);
    defer text.deinit();
    try generate(&text.writer, rows);
    var diagnostic: external.Diagnostic = .{};
    bench.start();
    var relation = try csv.parse(gpa, text.written(), source, &diagnostic);
    const elapsed = bench.stop();
    defer relation.deinit(gpa);
    assert(relation.row_count == rows);
    bench.report("rows={d} bytes={d}", .{ relation.row_count, text.written().len });
    bench.timing("parse", elapsed);
}

test "benchmark: csv snapshot reuse" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var bench: Bench = .init(@src());
    defer bench.deinit();
    const rows = bench.parameter("rows", 64, 1_000_000);
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var text: std.Io.Writer.Allocating = .init(gpa);
    defer text.deinit();
    try generate(&text.writer, rows);
    try tmp.dir.writeFile(io, .{ .sub_path = "bench.csv", .data = text.written() });
    const root = try tmp.dir.realPathFileAlloc(io, ".", gpa);
    defer gpa.free(root);
    const path = try std.fs.path.join(gpa, &.{ root, "mica.db" });
    defer gpa.free(path);
    const inputs: mica.Inputs = .{ .io = io, .dir = tmp.dir, .csv_files = &.{.{ .name = "bench", .path = "bench.csv" }} };
    var diagnostic: external.Diagnostic = .{};
    var previous: u64 = 0;
    var offset: ?usize = null;
    for ([_][]const u8{ "initial", "unchanged" }, 1..) |label, id| {
        bench.start();
        try inputs.snapshot(gpa, &.{source}, path, &diagnostic);
        const elapsed = bench.stop();
        var db = try mica.DatabaseFile.open(gpa, io, path);
        defer db.deinit();
        try std.testing.expectEqual(id, db.id);
        try std.testing.expectEqual(1, db.entries.len);
        const entry = db.entries[0];
        try std.testing.expectEqual(rows, entry.rows);
        try std.testing.expectEqual(1, entry.version);
        if (offset) |first| try std.testing.expectEqual(first, entry.blocks[0].offset);
        offset = entry.blocks[0].offset;
        const size = try db.file.length(io);
        bench.report("{s}: {d:.3} ms, database growth={d} bytes", .{ label, Bench.toMs(elapsed), size - previous });
        previous = size;
    }
}
