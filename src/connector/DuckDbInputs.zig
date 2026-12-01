//! The project's input databases, attached read-only to one in-memory DuckDB
//! under their configured names, so a model reads `@"duckdb://<name>.<table>"`
//! from any of them through a single connection. With exactly one database it
//! is also the default catalog, so `@"duckdb://<table>"` reads from it; with
//! several, unqualified names resolve against the empty in-memory catalog and
//! fail, so every reference says which database it reads.
//!
//! Lifetimes: `open` returns a value that owns the database and connection
//! until `close`; it must not be copied after the catalog borrows the
//! connection. Diagnostic strings live in the caller's scratch allocator.
const std = @import("std");
const assert = std.debug.assert;
const DuckDbLibrary = @import("DuckDbLibrary.zig");
const ProjectConfig = @import("../ProjectConfig.zig");
const DuckDbCatalog = @import("DuckDbCatalog.zig");
const snaptest = @import("../testing/snaptest.zig");
const Allocator = std.mem.Allocator;
const DuckDbInputs = @This();

database: DuckDbLibrary.Database = null,
connection: DuckDbLibrary.Connection = null,

/// Which database failed to attach and DuckDB's explanation.
pub const Diagnostic = struct {
    name: []const u8 = "",
    path: []const u8 = "",
    message: []const u8 = "",
};

pub const Error = Allocator.Error || DuckDbLibrary.Error || error{ DuckDbFailed, AttachFailed };

/// Names must already be validated identifiers (see `ProjectConfig`), so
/// quoting them needs no escaping.
pub fn open(scratch: Allocator, databases: []const ProjectConfig.Database, diagnostic: *Diagnostic) Error!DuckDbInputs {
    assert(databases.len != 0);
    const duck = try DuckDbLibrary.load();
    var self: DuckDbInputs = .{};
    errdefer self.close();
    if (duck.open(null, &self.database) != .success) return error.DuckDbFailed;
    if (duck.connect(self.database, &self.connection) != .success) return error.DuckDbFailed;
    for (databases) |database| {
        var sql: std.Io.Writer.Allocating = .init(scratch);
        sql.writer.writeAll("ATTACH '") catch return error.OutOfMemory;
        for (database.path) |byte| {
            if (byte == 0) {
                diagnostic.* = .{ .name = database.name, .path = database.path, .message = "path contains a NUL byte" };
                return error.AttachFailed;
            }
            (if (byte == '\'') sql.writer.writeAll("''") else sql.writer.writeByte(byte)) catch return error.OutOfMemory;
        }
        sql.writer.print("' AS \"{s}\" (READ_ONLY)", .{database.name}) catch return error.OutOfMemory;
        if (try self.execute(scratch, sql.toOwnedSliceSentinel(0) catch return error.OutOfMemory)) |message| {
            diagnostic.* = .{ .name = database.name, .path = database.path, .message = message };
            return error.AttachFailed;
        }
    }
    if (databases.len == 1) {
        const use = try std.fmt.allocPrintSentinel(scratch, "USE \"{s}\"", .{databases[0].name}, 0);
        if (try self.execute(scratch, use)) |message| {
            diagnostic.* = .{ .name = databases[0].name, .path = databases[0].path, .message = message };
            return error.AttachFailed;
        }
    }
    return self;
}

/// Disconnects before closing; safe on a partially opened value.
pub fn close(self: *DuckDbInputs) void {
    if (self.database == null) return;
    const duck = DuckDbLibrary.loaded();
    if (self.connection != null) duck.disconnect(&self.connection);
    if (self.database != null) duck.close(&self.database);
    self.* = .{};
}

/// DuckDB's error message on failure, copied into scratch.
fn execute(self: *DuckDbInputs, scratch: Allocator, sql: [:0]const u8) Allocator.Error!?[]const u8 {
    const duck = DuckDbLibrary.loaded();
    var result: DuckDbLibrary.Result = undefined;
    defer duck.destroy_result(&result);
    if (duck.query(self.connection, sql, &result) == .success) return null;
    return try scratch.dupe(u8, if (duck.result_error(&result)) |raw| std.mem.span(raw) else "unknown DuckDB error");
}

/// Creates a DuckDB file at `path` holding the tables `setup` creates.
fn createFixture(path: [:0]const u8, setup: [:0]const u8) !void {
    const duck = try DuckDbLibrary.load();
    var database: DuckDbLibrary.Database = null;
    if (duck.open(path, &database) != .success) return error.DuckDbFailed;
    defer duck.close(&database);
    var connection: DuckDbLibrary.Connection = null;
    if (duck.connect(database, &connection) != .success) return error.DuckDbFailed;
    defer duck.disconnect(&connection);
    var result: DuckDbLibrary.Result = undefined;
    defer duck.destroy_result(&result);
    if (duck.query(connection, setup, &result) != .success) return error.DuckDbFailed;
}

test "input databases attach read-only under their names" {
    const io = std.testing.io;
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const directory = try tmp.dir.realPathFileAlloc(io, ".", a);
    const inputs = try std.fmt.allocPrintSentinel(a, "{s}/inputs.duckdb", .{directory}, 0);
    const prices = try std.fmt.allocPrintSentinel(a, "{s}/it's prices.duckdb", .{directory}, 0);
    try createFixture(inputs, "CREATE TABLE items (id BIGINT); INSERT INTO items VALUES (1), (2);");
    try createFixture(prices, "CREATE SCHEMA market; CREATE TABLE market.items (id BIGINT, price DOUBLE);");

    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    var diagnostic: Diagnostic = .{};
    var both = try open(a, &.{ .{ .name = "inputs", .path = inputs }, .{ .name = "prices", .path = prices } }, &diagnostic);
    defer both.close();
    var catalog = DuckDbCatalog.init(both.connection);
    for ([_][]const u8{ "duckdb://inputs.items", "duckdb://inputs.main.items", "duckdb://prices.market.items", "duckdb://items" }) |table| {
        switch (try catalog.catalog().resolve(a, table)) {
            .columns => |columns| try out.writer.print("{s}: {d} columns\n", .{ table, columns.len }),
            .failure => |failure| try out.writer.print("{s}: {t}: {s}\n", .{ table, failure.kind, failure.message }),
        }
    }
    try std.testing.expect(try both.execute(a, "CREATE TABLE inputs.extra (x BIGINT)") != null);

    var single = try open(a, &.{.{ .name = "inputs", .path = inputs }}, &diagnostic);
    defer single.close();
    catalog = DuckDbCatalog.init(single.connection);
    for ([_][]const u8{ "duckdb://items", "duckdb://main.items" }) |table| {
        switch (try catalog.catalog().resolve(a, table)) {
            .columns => |columns| try out.writer.print("single {s}: {d} columns\n", .{ table, columns.len }),
            .failure => |failure| try out.writer.print("single {s}: {s}\n", .{ table, failure.message }),
        }
    }

    try std.testing.expectError(error.AttachFailed, open(a, &.{ .{ .name = "inputs", .path = inputs }, .{ .name = "absent", .path = "absent.duckdb" } }, &diagnostic));
    try out.writer.print("{s} ({s}) failed\n", .{ diagnostic.name, diagnostic.path });
    try snaptest.snap(@src(),
        \\duckdb://inputs.items: 1 columns
        \\duckdb://inputs.main.items: 1 columns
        \\duckdb://prices.market.items: 2 columns
        \\duckdb://items: unknown_table: Catalog Error: Table with name items does not exist!
        \\Did you mean "inputs.items or prices.market.items"?
        \\single duckdb://items: 1 columns
        \\single duckdb://main.items: 1 columns
        \\absent (absent.duckdb) failed
        \\
    ).diff(out.written());
}
