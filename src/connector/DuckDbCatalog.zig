//! Read-only DuckDB schema adapter for `duckdb://[database.][schema.]table`
//! names. Borrows a live connection; neither closes it nor executes user SQL.
//! Binding prepares a generated SELECT without executing it, copying metadata
//! into the caller's scratch arena before destroying it.
const std = @import("std");
const assert = std.debug.assert;
const DuckDbLibrary = @import("DuckDbLibrary.zig");
const Catalog = @import("../language/Catalog.zig");
const Ast = @import("../language/Ast.zig");
const Air = @import("../language/Air.zig");
const qualified_name = @import("qualified_name.zig");
const external = @import("external.zig");
const DuckDbCatalog = @This();
connection: DuckDbLibrary.Connection,

pub fn init(connection: DuckDbLibrary.Connection) DuckDbCatalog {
    assert(connection != null);
    return .{ .connection = connection };
}

/// The adapter must remain at a stable address throughout analyzeWithCatalog.
pub fn catalog(self: *DuckDbCatalog) Catalog {
    return .{ .context = self, .lookup = lookup };
}

fn lookup(context: *anyopaque, scratch: std.mem.Allocator, table: []const u8) std.mem.Allocator.Error!Catalog.Result {
    const self: *DuckDbCatalog = @ptrCast(@alignCast(context));
    const location = external.locate(table);
    if (location == null or location.?.scheme != .duckdb)
        return .{ .failure = .{ .kind = .invalid_name, .message = try std.fmt.allocPrint(scratch, "'{s}' is not a DuckDB table; write duckdb://<database>.<table>", .{table}) } };
    const name = qualified_name.quote(scratch, location.?.name) catch |err| switch (err) {
        error.OutOfMemory => return error.OutOfMemory,
        error.InvalidName => return .{ .failure = .{ .kind = .invalid_name, .message = try std.fmt.allocPrint(scratch, "invalid qualified table name '{s}' (expected duckdb://table, duckdb://schema.table, or duckdb://database.schema.table)", .{table}) } },
    };
    const sql = try std.fmt.allocPrintSentinel(scratch, "SELECT * FROM {s} LIMIT 0", .{name}, 0);
    const duck = DuckDbLibrary.loaded();
    var statement: DuckDbLibrary.PreparedStatement = null;
    defer duck.destroy_prepare(&statement);
    if (duck.prepare(self.connection, sql, &statement) != .success) {
        const message = if (duck.prepare_error(statement)) |raw| std.mem.span(raw) else "DuckDB schema lookup failed";
        return .{
            .failure = .{
                .kind = if (std.mem.indexOf(u8, message, "does not exist") != null or std.mem.indexOf(u8, message, "not found") != null) .unknown_table else .catalog_error,
                // DuckDB's generated SELECT is an implementation detail; the CLI
                // underlines the corresponding external reference in Mica instead.
                .message = try scratch.dupe(u8, std.mem.trimEnd(u8, message[0 .. std.mem.indexOf(u8, message, "\nLINE ") orelse message.len], "\r\n")),
            },
        };
    }
    const columns = try scratch.alloc(Catalog.Column, @intCast(duck.prepared_statement_column_count(statement)));
    for (columns, 0..) |*column, i| {
        const raw_name = duck.prepared_statement_column_name(statement, i).?;
        defer duck.free(@constCast(raw_name));
        const id = duck.prepared_statement_column_type(statement, i);
        column.* = .{
            .name = try scratch.dupe(u8, std.mem.span(raw_name)),
            .kind = if (scalarType(id)) |ty| .{ .typed = ty } else .unsupported,
            .type_name = typeName(id),
        };
    }
    return .{ .columns = columns };
}

fn scalarType(id: DuckDbLibrary.Type) ?Catalog.Type {
    return switch (id) {
        .boolean => .bool,
        // No i8/i16/u16: those widen to the smallest type that holds them.
        .tinyint, .smallint, .integer => .i32,
        .bigint => .i64,
        .utinyint => .u8,
        .usmallint, .uinteger => .u32,
        .ubigint => .u64,
        .uhugeint => .u128,
        .float => .f32,
        .double => .f64,
        .varchar => .string,
        else => null,
    };
}

fn typeName(id: DuckDbLibrary.Type) []const u8 {
    const index: usize = @intCast(@backingInt(id));
    return if (index < DuckDbLibrary.type_names.len) DuckDbLibrary.type_names[index] else "UNKNOWN";
}

test "DuckDB catalog binds real schemas into AIR" {
    const duck = try DuckDbLibrary.load();
    var db: DuckDbLibrary.Database = null;
    try std.testing.expect(duck.open(null, &db) == .success);
    defer duck.close(&db);
    var connection: DuckDbLibrary.Connection = null;
    try std.testing.expect(duck.connect(db, &connection) == .success);
    defer duck.disconnect(&connection);
    // Fixture writes are confined to this fresh in-memory test database.
    var result: DuckDbLibrary.Result = undefined;
    try std.testing.expect(duck.query(
        connection,
        "CREATE TABLE workers (id INTEGER, \"full name\" VARCHAR, cost DOUBLE, enabled BOOLEAN, unsigned UBIGINT, unsupported DECIMAL(10,2)); " ++
            "ATTACH ':memory:' AS other; CREATE SCHEMA other.hr; " ++
            "CREATE TABLE other.hr.\"staff.list\" (\"a\"\"b\" SMALLINT);",
        &result,
    ) == .success);
    duck.destroy_result(&result);
    var adapter = init(connection);
    const cases = [_]struct { source: [:0]const u8, tag: ?Air.Diagnostic.Tag = null, ty: Catalog.Type = .i32 }{
        .{ .source = "define R(x: i32) { @\"duckdb://memory.main.workers\"(x, _, _, _, _, _) }" },
        .{ .source = "define R(x: string) { @\"duckdb://main.workers\"(_, x, _, _, _, _) }", .ty = .string },
        .{ .source = "define R(x: u64) { @\"duckdb://workers\"(_, _, _, _, x, _) }", .ty = .u64 },
        .{ .source = "define R(x: f64) { @\"duckdb://workers\"(_, _, x, _, _, _) }", .ty = .f64 },
        .{ .source = "define R(x: bool) { @\"duckdb://workers\"(_, _, _, x, _, _) }", .ty = .bool },
        .{ .source = "define R(x: i64) { @\"duckdb://WORKERS\"(x, _, _, _, _, _) }", .ty = .i64 },
        .{ .source = "define R(x: i32) { @\"duckdb://other.hr.\\\"staff.list\\\"\"(x) }" },
        .{ .source = "define R(x: i32) { exists c { @\"duckdb://workers\"(x, _, c, _, _, _) and c > 1 } }" },
        .{ .source = "define R(x: i32) { @\"duckdb://workers\"(x) }", .tag = .arity_mismatch },
        .{ .source = "define R(x: i32) { @\"duckdb://workers\"(x, _, \"a\", _, _, _) }", .tag = .type_mismatch },
        .{ .source = "define R(x: i32) { @\"duckdb://absent\"(x) }", .tag = .unknown_table },
        .{ .source = "define R(x: i32) { @\"workers\"(x) }", .tag = .invalid_literal },
        .{ .source = "define R(x: i32) { @\"duckdb://workers; DROP TABLE workers;--\"(x) }", .tag = .unknown_table },
        .{ .source = "define R(x: f64) { @\"duckdb://workers\"(_, _, _, _, _, x) }", .tag = .unsupported_column_type },
        .{ .source = "define R(x: string) { @\"duckdb://workers\"(x, _, _, _, _, _) }", .tag = .type_mismatch },
        .{ .source = "define R(x: i32) { @\"duckdb://workers\"(_, _, x, _, _, _) }", .tag = .type_mismatch },
        .{ .source = "define R(x: u8) { @\"duckdb://workers\"(x, _, _, _, _, _) }", .tag = .type_mismatch },
        // A variable named after another column reads the wrong one.
        .{ .source = "define R(cost: f64) { exists id { @\"duckdb://workers\"(cost, _, id, _, _, _) } }", .tag = .unknown_column },
        .{ .source = "define R(full_name: string) { @\"duckdb://workers\"(_, full_name, _, _, _, _) }", .ty = .string },
    };
    for (cases) |case| {
        var tree = try Ast.parse(std.testing.allocator, case.source);
        defer tree.deinit(std.testing.allocator);
        var air = try Air.analyzeWithCatalog(std.testing.allocator, &tree, adapter.catalog());
        defer air.deinit();
        if (case.tag) |tag| {
            try std.testing.expect(air.diagnostics.len != 0);
            try std.testing.expectEqual(tag, air.diagnostics[0].tag);
        } else {
            try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
            try std.testing.expectEqual(case.ty, air.relations[0].columns[0]);
        }
    }
}
