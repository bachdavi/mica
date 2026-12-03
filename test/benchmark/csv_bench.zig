//! Benchmarks CSV parsing of a generated file.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const Bench = mica.Bench;
const csv = mica.csv_connector;
const external = mica.external;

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
    try text.writer.writeAll("id,label,quantity,note\n");
    for (0..rows) |i| try text.writer.print("{d},\"label {d}\",{d}.5,unused\n", .{ i, i % 1000, i % 97 });
    var diagnostic: external.Diagnostic = .{};
    bench.start();
    var relation = try csv.parse(gpa, text.written(), .{ .table = "csv://bench", .width = 4, .columns = &.{ 0, 1, 2 }, .types = &.{ .i64, .string, .f64 } }, &diagnostic);
    const elapsed = bench.stop();
    defer relation.deinit(gpa);
    assert(relation.row_count == rows);
    bench.report("rows={d} bytes={d}", .{ relation.row_count, text.written().len });
    bench.timing("parse", elapsed);
}
