//! DuckDB import connector: reads the columns of a `duckdb://` source as a
//! set (sorted and deduplicated), matching the set semantics of a Neon scan.
//! References are positional: column i of the source is selected by position,
//! whatever its name, and DuckDB casts it to the declared type. Constant
//! arguments are matched later by the scan, so one load serves every scan of
//! that source (see `Inputs.snapshot`).
//!
//! Lifetimes: `load` borrows the connection and allocates only transient
//! memory from `gpa` besides the returned relation.
const std = @import("std");
const builtin = @import("builtin");
const assert = std.debug.assert;
const DuckDbLibrary = @import("DuckDbLibrary.zig");
const Relation = @import("../storage/Relation.zig");
const qualified_name = @import("qualified_name.zig");
const types = @import("../types.zig");
const profile = @import("../diagnostics/profile.zig");
const snaptest = @import("../testing/snaptest.zig");
const external = @import("external.zig");
const Allocator = std.mem.Allocator;

pub const Source = external.Source;
pub const Diagnostic = external.Diagnostic;

pub const Error = Allocator.Error || Relation.Error || error{ QueryFailed, InvalidSourceValue, InvalidIdentifier };

/// Load one source as a frozen set. DuckDB performs the casts; NULLs and
/// non-finite floats are rejected.
pub fn load(gpa: Allocator, connection: DuckDbLibrary.Connection, source: Source, diagnostic: ?*Diagnostic) Error!Relation {
    assert(source.columns.len == source.types.len);
    const block = profile.beginBlock("connector.duckdb_load");
    defer profile.endBlock(block);
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const a = scratch.allocator();
    const sql = try selectSql(a, source);
    const duck = DuckDbLibrary.loaded();
    var result: DuckDbLibrary.Result = undefined;
    defer duck.destroy_result(&result);
    if (duck.query(connection, sql, &result) != .success) {
        if (diagnostic) |d| {
            d.* = .{ .table = source.table };
            d.setMessage(std.mem.span(duck.result_error(&result) orelse "unknown DuckDB error"));
        }
        return error.QueryFailed;
    }
    var relation = try Relation.init(gpa, source.types);
    errdefer relation.deinit(gpa);
    const rows: usize = @intCast(duck.row_count(&result));
    try relation.ensureTotalCapacityPrecise(gpa, rows);
    const capacity: usize = @intCast(duck.vector_size());
    // Per-chunk views: fixed-width columns borrow DuckDB's vectors directly;
    // strings need a slice of borrowed handles.
    const columns = try a.alloc(Relation.ColumnSlice, source.types.len);
    const strings = try a.alloc([]Relation.String, source.types.len);
    for (source.types, strings) |ty, *buffer| buffer.* = if (ty == .string) try a.alloc(Relation.String, capacity) else &.{};
    // DuckDB vectors need not be 16-byte aligned, so u128 cells are copied.
    const wide = try a.alloc([]u128, source.types.len);
    for (source.types, wide) |ty, *buffer| buffer.* = if (ty == .u128) try a.alloc(u128, capacity) else &.{};
    while (true) {
        var chunk = duck.fetch_chunk(result);
        if (chunk == null) break;
        defer duck.destroy_data_chunk(&chunk);
        const count: usize = @intCast(duck.data_chunk_get_size(chunk));
        assert(count <= capacity);
        for (source.types, columns, strings, wide, 0..) |ty, *column, buffer, wide_buffer, i| {
            const vector = duck.data_chunk_get_vector(chunk, i);
            const data = duck.vector_get_data(vector);
            if (duck.vector_get_validity(vector)) |validity| for (0..count) |row| {
                if (!DuckDbLibrary.rowIsValid(validity, row)) return invalid(diagnostic, source, i, "NULL values are not supported");
            };
            column.* = switch (ty) {
                .u128 => blk: {
                    // `duckdb_uhugeint` is { lower, upper }: a little-endian u128.
                    comptime assert(builtin.cpu.arch.endian() == .little);
                    @memcpy(std.mem.sliceAsBytes(wide_buffer[0..count]), @as([*]const u8, @ptrCast(data))[0 .. count * @sizeOf(u128)]);
                    break :blk .{ .u128 = wide_buffer[0..count] };
                },
                inline .f32, .f64 => |t| blk: {
                    const values = @as([*]const types.Type.Native(t), @ptrCast(@alignCast(data)))[0..count];
                    for (values) |value| if (!std.math.isFinite(value)) return invalid(diagnostic, source, i, "non-finite values are not supported");
                    break :blk @unionInit(Relation.ColumnSlice, @tagName(t), values);
                },
                inline .u8, .u32, .u64, .i32, .i64, .bool => |t| @unionInit(Relation.ColumnSlice, @tagName(t), @as([*]const types.Type.Native(t), @ptrCast(@alignCast(data)))[0..count]),
                .string => blk: {
                    const raw: [*]const DuckDbLibrary.String = @ptrCast(@alignCast(data));
                    for (buffer[0..count], raw[0..count]) |*handle, *value| {
                        handle.* = Relation.String.init(value.slice()) catch return invalid(diagnostic, source, i, "text is not valid UTF-8");
                    }
                    break :blk .{ .string = buffer[0..count] };
                },
                .unknown => unreachable,
            };
        }
        try relation.appendBatch(gpa, .{ .columns = columns, .row_count = count });
    }
    assert(relation.row_count == rows);
    try relation.sortAndDeduplicate(gpa);
    try relation.freeze(gpa);
    return relation;
}

fn invalid(diagnostic: ?*Diagnostic, source: Source, column: usize, message: []const u8) error{InvalidSourceValue} {
    assert(column < source.columns.len);
    if (diagnostic) |d| d.* = .{ .table = source.table, .column = source.columns[column], .message = message };
    return error.InvalidSourceValue;
}

/// `SELECT CAST("c2" AS BIGINT), ... FROM "schema"."table" AS "s"("c0", "c1", "c2")`:
/// the alias list renames the leading columns by position (DuckDB rejects it
/// when the table has fewer columns), so names never matter.
/// Fails with `InvalidSourceValue` when the table of `table`
/// (`duckdb://...`) holds a row that repeats another exactly: relations are
/// sets, so the repeats would count once without a word, whatever columns a
/// model reads.
pub fn rejectRepeatedRows(gpa: Allocator, connection: DuckDbLibrary.Connection, table: []const u8, diagnostic: *Diagnostic) Error!void {
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const a = scratch.allocator();
    const location = external.locate(table) orelse return error.InvalidIdentifier;
    if (location.scheme != .duckdb) return error.InvalidIdentifier;
    const name = qualified_name.quote(a, location.name) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.InvalidName => return error.InvalidIdentifier,
    };
    const sql = try std.fmt.allocPrintSentinel(a, "SELECT * FROM {s} GROUP BY ALL HAVING COUNT(*) > 1 LIMIT 1", .{name}, 0);
    const duck = DuckDbLibrary.loaded();
    var result: DuckDbLibrary.Result = undefined;
    defer duck.destroy_result(&result);
    if (duck.query(connection, sql, &result) != .success) {
        diagnostic.* = .{ .table = table };
        diagnostic.setMessage(std.mem.span(duck.result_error(&result) orelse "unknown DuckDB error"));
        return error.QueryFailed;
    }
    if (duck.row_count(&result) == 0) return;
    diagnostic.* = .{ .table = table, .message = "the table has rows that repeat another exactly; relations are sets, so they would count once. Add a column that tells them apart, or read a view that combines them" };
    return error.InvalidSourceValue;
}

fn selectSql(a: Allocator, source: Source) Error![:0]const u8 {
    const location = external.locate(source.table) orelse return error.InvalidIdentifier;
    if (location.scheme != .duckdb) return error.InvalidIdentifier;
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    w.writeAll("SELECT ") catch return error.OutOfMemory;
    for (source.columns, source.types, 0..) |column, ty, i| {
        w.print("{s}CAST(\"c{d}\" AS {s})", .{ if (i == 0) "" else ", ", column, sqlType(ty) }) catch return error.OutOfMemory;
    }
    // A zero-column read still has one row per table row (then deduplicated).
    if (source.columns.len == 0) w.writeAll("1") catch return error.OutOfMemory;
    const table = qualified_name.quote(a, location.name) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.InvalidName => return error.InvalidIdentifier,
    };
    w.print(" FROM {s} AS \"s\"(", .{table}) catch return error.OutOfMemory;
    for (0..source.width) |position| w.print("{s}\"c{d}\"", .{ if (position == 0) "" else ", ", position }) catch return error.OutOfMemory;
    w.writeByte(')') catch return error.OutOfMemory;
    return out.toOwnedSliceSentinel(0) catch error.OutOfMemory;
}

fn sqlType(ty: types.Type) []const u8 {
    return switch (ty) {
        .u8 => "UTINYINT",
        .u32 => "UINTEGER",
        .u64 => "UBIGINT",
        .u128 => "UHUGEINT",
        .i32 => "INTEGER",
        .i64 => "BIGINT",
        .f32 => "FLOAT",
        .f64 => "DOUBLE",
        .string => "VARCHAR",
        .bool => "BOOLEAN",
        .unknown => unreachable,
    };
}

test "duckdb tables with rows that repeat another exactly are rejected" {
    var db = try TestDb.init(
        \\CREATE TABLE lines (item VARCHAR, qty BIGINT);
        \\INSERT INTO lines VALUES ('a', 1), ('b', 2), ('a', 1);
        \\CREATE TABLE distinct_lines (line BIGINT, item VARCHAR, qty BIGINT);
        \\INSERT INTO distinct_lines VALUES (1, 'a', 1), (2, 'b', 2), (3, 'a', 1);
    );
    defer db.deinit();
    const gpa = std.testing.allocator;
    var diagnostic: Diagnostic = .{};
    try std.testing.expectError(error.InvalidSourceValue, rejectRepeatedRows(gpa, db.connection, "duckdb://lines", &diagnostic));
    try snaptest.snap(@src(),
        \\the table has rows that repeat another exactly; relations are sets, so they would count once. Add a column that tells them apart, or read a view that combines them
    ).diff(diagnostic.message);
    try rejectRepeatedRows(gpa, db.connection, "duckdb://distinct_lines", &diagnostic);
}

const TestDb = struct {
    db: DuckDbLibrary.Database = null,
    connection: DuckDbLibrary.Connection = null,

    fn init(setup: [:0]const u8) !TestDb {
        const duck = try DuckDbLibrary.load();
        var self: TestDb = .{};
        if (duck.open(null, &self.db) != .success) return error.QueryFailed;
        errdefer duck.close(&self.db);
        if (duck.connect(self.db, &self.connection) != .success) return error.QueryFailed;
        var result: DuckDbLibrary.Result = undefined;
        defer duck.destroy_result(&result);
        if (duck.query(self.connection, setup, &result) != .success) return error.QueryFailed;
        return self;
    }

    fn deinit(self: *TestDb) void {
        const duck = DuckDbLibrary.loaded();
        duck.disconnect(&self.connection);
        duck.close(&self.db);
    }
};

fn render(writer: *std.Io.Writer, relation: *const Relation) !void {
    for (0..relation.row_count) |row| {
        for (0..relation.schema.len) |col| {
            if (col != 0) try writer.writeAll(" ");
            switch (relation.value(row, col)) {
                .string => |text| try writer.print("\"{s}\"", .{text}),
                inline else => |value| try writer.print("{}", .{value}),
            }
        }
        try writer.writeAll("\n");
    }
}

test "duckdb load casts by position, deduplicates, sorts, and spans chunks" {
    const gpa = std.testing.allocator;
    var db = try TestDb.init(
        \\CREATE SCHEMA s;
        \\CREATE TABLE s."my items" (id INTEGER, label VARCHAR, skipped VARCHAR, cost FLOAT, active BOOLEAN, big UTINYINT);
        \\INSERT INTO s."my items" VALUES (2, 'b', 'p', 1.5, true, 7), (1, 'a', 'q', -0.0, false, 3), (2, 'b', 'r', 1.5, true, 7);
        \\CREATE TABLE wide AS SELECT range % 3000 AS k FROM range(10000);
    );
    defer db.deinit();
    var relation = try load(gpa, db.connection, .{
        .table = "duckdb://s.\"my items\"",
        .width = 6,
        .columns = &.{ 0, 1, 3, 4, 5 },
        .types = &.{ .i64, .string, .f64, .bool, .u64 },
    }, null);
    defer relation.deinit(gpa);
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    try render(&out.writer, &relation);
    try snaptest.snap(@src(),
        \\1 "a" 0 false 3
        \\2 "b" 1.5 true 7
        \\
    ).diff(out.written());
    var wide = try load(gpa, db.connection, .{ .table = "duckdb://wide", .width = 1, .columns = &.{0}, .types = &.{.i64} }, null);
    defer wide.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 3000), wide.row_count);
    try std.testing.expectEqual(@as(i64, 2999), wide.value(2999, 0).i64);
}

test "duckdb load rejects NULL, non-finite values, unknown tables, and narrower tables" {
    const gpa = std.testing.allocator;
    var db = try TestDb.init(
        \\CREATE TABLE t (x DOUBLE, y BIGINT);
        \\INSERT INTO t VALUES ('inf'::DOUBLE, 1);
        \\CREATE TABLE n (x DOUBLE, y BIGINT);
        \\INSERT INTO n VALUES (1.0, NULL);
    );
    defer db.deinit();
    var diagnostic: Diagnostic = .{};
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    try std.testing.expectError(error.InvalidSourceValue, load(gpa, db.connection, .{ .table = "duckdb://t", .width = 2, .columns = &.{0}, .types = &.{.f64} }, &diagnostic));
    try out.writer.print("{f}\n", .{diagnostic});
    try std.testing.expectError(error.InvalidSourceValue, load(gpa, db.connection, .{ .table = "duckdb://n", .width = 2, .columns = &.{ 0, 1 }, .types = &.{ .f64, .i64 } }, &diagnostic));
    try out.writer.print("{f}\n", .{diagnostic});
    try std.testing.expectError(error.QueryFailed, load(gpa, db.connection, .{ .table = "duckdb://t", .width = 3, .columns = &.{0}, .types = &.{.f64} }, &diagnostic));
    try out.writer.print("{f}\n", .{diagnostic});
    try snaptest.snap(@src(),
        \\duckdb://t column 1: non-finite values are not supported
        \\duckdb://n column 2: NULL values are not supported
        \\duckdb://t: Binder Error: table "t" has 2 columns available but 3 columns specified
        \\
    ).diff(out.written());
    try std.testing.expectError(error.QueryFailed, load(gpa, db.connection, .{ .table = "duckdb://absent", .width = 1, .columns = &.{0}, .types = &.{.f64} }, null));
    try std.testing.expectError(error.InvalidIdentifier, load(gpa, db.connection, .{ .table = "csv://t", .width = 1, .columns = &.{0}, .types = &.{.f64} }, null));
}
