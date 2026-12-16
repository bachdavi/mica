//! The project's external sources, as `mica.zon` lists them: DuckDB
//! databases (`.databases`, read as `duckdb://<database>.<table>`) and CSV
//! files (`.csv`, read as `csv://<name>`). Serves as the catalog for analysis,
//! routing each reference by its scheme, and snapshots every source a plan
//! reads into one native database file, so evaluation only ever reads through
//! `Relation.DiskIterator` and every run keeps the exact inputs it used.
//!
//! Lifetimes: borrows the DuckDB connection (null without databases; see
//! `DuckDbInputs`) and the CSV list; both must outlive analysis and
//! snapshots. Must not move while a `catalog()` is in use. CSV paths are
//! relative to the working directory, the project directory.
const std = @import("std");
const assert = std.debug.assert;
const Catalog = @import("../language/Catalog.zig");
const ProjectConfig = @import("../ProjectConfig.zig");
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const Relation = @import("../storage/Relation.zig");
const progress = @import("../diagnostics/progress.zig");
const profile = @import("../diagnostics/profile.zig");
const snaptest = @import("../testing/snaptest.zig");
const Ast = @import("../language/Ast.zig");
const Air = @import("../language/Air.zig");
const Plan = @import("../planning/Plan.zig");
const DuckDbLibrary = @import("DuckDbLibrary.zig");
const DuckDbCatalog = @import("DuckDbCatalog.zig");
const duckdb = @import("duckdb.zig");
const csv = @import("csv.zig");
const external = @import("external.zig");
const Allocator = std.mem.Allocator;
const Inputs = @This();

io: std.Io,
connection: DuckDbLibrary.Connection = null,
/// The directory relative CSV paths are read from: the project's.
dir: std.Io.Dir = .cwd(),
csv_files: []const ProjectConfig.CsvFile = &.{},

pub fn catalog(self: *Inputs) Catalog {
    return .{ .context = self, .lookup = lookup };
}

fn lookup(context: *anyopaque, scratch: Allocator, table: []const u8) Allocator.Error!Catalog.Result {
    const self: *Inputs = @ptrCast(@alignCast(context));
    const location = external.locate(table) orelse return .{ .failure = .{
        .kind = .invalid_name,
        .message = try std.fmt.allocPrint(scratch, "external source '{s}' needs a scheme: duckdb://<database>.<table> or csv://<name>", .{table}),
    } };
    switch (location.scheme) {
        .duckdb => {
            if (self.connection == null) return .{ .failure = .{
                .kind = .unknown_table,
                .message = try std.fmt.allocPrint(scratch, "'{s}' reads a DuckDB table, but {s} lists no databases", .{ table, ProjectConfig.filename }),
            } };
            var adapter = DuckDbCatalog.init(self.connection);
            return adapter.catalog().resolve(scratch, table);
        },
        .csv => {
            const file = self.csvFile(location.name) orelse return .{ .failure = .{
                .kind = .unknown_table,
                .message = try std.fmt.allocPrint(scratch, "no CSV source '{s}'; list it under .csv in {s}", .{ location.name, ProjectConfig.filename }),
            } };
            var diagnostic: external.Diagnostic = .{};
            const names = if (file.columns.len != 0) file.columns else csv.header(scratch, self.io, self.dir, file.path, &diagnostic) catch |e| switch (e) {
                error.OutOfMemory => return error.OutOfMemory,
                else => return .{ .failure = .{
                    .kind = .catalog_error,
                    .message = try std.fmt.allocPrint(scratch, "CSV source '{s}' ({s}): {s}", .{ location.name, file.path, diagnostic.message }),
                } },
            };
            const columns = try scratch.alloc(Catalog.Column, names.len);
            for (columns, names) |*column, name| column.* = .{ .name = name, .kind = .text, .type_name = "text" };
            return .{ .columns = columns };
        },
        .run => return .{ .failure = .{
            .kind = .invalid_name,
            .message = try std.fmt.allocPrint(scratch, "'{s}' names a view of a saved run, which only `mica query` expressions read", .{table}),
        } },
    }
}

fn csvFile(self: *const Inputs, name: []const u8) ?ProjectConfig.CsvFile {
    for (self.csv_files) |file| if (std.mem.eql(u8, file.name, name)) return file;
    return null;
}

fn csvText(self: *const Inputs, gpa: Allocator, file: ProjectConfig.CsvFile, diagnostic: *external.Diagnostic) !?[]u8 {
    return self.dir.readFileAlloc(self.io, file.path, gpa, .unlimited) catch |e| {
        if (e == error.OutOfMemory) return error.OutOfMemory;
        if (e == error.FileNotFound and file.optional) return null;
        var buffer: [512]u8 = undefined;
        diagnostic.setMessage(std.fmt.bufPrint(&buffer, "cannot read {s}: {s}", .{ file.path, @errorName(e) }) catch @errorName(e));
        return error.ReadFailed;
    };
}

/// Read every source and atomically write them to `path`, one entry per
/// source named by `external.entryName`.
pub fn snapshot(self: *const Inputs, gpa: Allocator, list: []const external.Source, path: []const u8, diagnostic: *external.Diagnostic) anyerror!void {
    var db = try DatabaseFile.begin(gpa, self.io, path);
    defer db.deinit();
    try self.stage(gpa, list, &db, diagnostic);
    try db.commit("", "");
}

pub fn stage(self: *const Inputs, gpa: Allocator, list: []const external.Source, db: *DatabaseFile, diagnostic: *external.Diagnostic) anyerror!void {
    const status = progress.start("Snapshotting inputs", list.len);
    defer status.end();
    const block = profile.beginBlock("connector.snapshot");
    defer profile.endBlock(block);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    // DuckDB tables already checked for repeated rows (CSV files are checked
    // as they are parsed).
    var checked: std.ArrayList([]const u8) = .empty;
    for (list, 0..) |source, i| {
        defer status.update(i + 1);
        const name = try external.entryName(arena.allocator(), source);
        diagnostic.* = .{ .table = source.table };
        if (external.locate(source.table)) |location| if (location.scheme == .duckdb and self.connection != null) {
            const seen = for (checked.items) |table| {
                if (std.mem.eql(u8, table, source.table)) break true;
            } else false;
            if (!seen) {
                try duckdb.rejectRepeatedRows(gpa, self.connection, source.table, diagnostic);
                try checked.append(arena.allocator(), source.table);
            }
        };
        // Hash and parse the very same bytes. The name includes the typed
        // projection; bump the domain tag when CSV parsing semantics change.
        var key: ?DatabaseFile.Fingerprint = null;
        var relation = csv_input: {
            const location = external.locate(source.table) orelse break :csv_input try self.load(gpa, source, diagnostic);
            if (location.scheme != .csv) break :csv_input try self.load(gpa, source, diagnostic);
            const file = self.csvFile(location.name) orelse break :csv_input try self.load(gpa, source, diagnostic);
            const text = try self.csvText(gpa, file, diagnostic);
            defer if (text) |bytes| gpa.free(bytes);
            var hash = std.crypto.hash.Blake3.init(.{});
            hash.update("mica.csv.2");
            hash.update(&.{ @intFromBool(text != null), @intFromBool(file.skip_nulls), @intFromBool(file.missing_as_empty) });
            hash.update(std.mem.asBytes(&file.columns.len));
            for (file.columns) |column| {
                hash.update(std.mem.asBytes(&column.len));
                hash.update(column);
            }
            hash.update(text orelse "");
            var fingerprint: DatabaseFile.Fingerprint = undefined;
            hash.final(std.mem.asBytes(&fingerprint));
            if (try db.cached(name, fingerprint)) |entry| {
                try db.reuse(entry);
                continue;
            }
            key = fingerprint;
            break :csv_input try csv.parseFile(gpa, text, source, diagnostic, file);
        };
        defer relation.deinit(gpa);
        // DuckDB exposes no durable table revision across opens. Hash the
        // typed projection we actually read, even for a view or a WAL replay.
        try db.stage(name, &relation, key orelse DatabaseFile.digest(relation.packedBytes().?));
    }
    diagnostic.* = .{};
}

pub fn load(self: *const Inputs, gpa: Allocator, source: external.Source, diagnostic: *external.Diagnostic) anyerror!Relation {
    const location = external.locate(source.table) orelse {
        diagnostic.message = "unknown scheme";
        return error.UnknownSource;
    };
    switch (location.scheme) {
        .duckdb => {
            if (self.connection == null) {
                diagnostic.message = "no DuckDB databases are configured";
                return error.UnknownSource;
            }
            return duckdb.load(gpa, self.connection, source, diagnostic);
        },
        .csv => {
            const file = self.csvFile(location.name) orelse {
                diagnostic.message = "not listed under .csv in " ++ ProjectConfig.filename;
                return error.UnknownSource;
            };
            const text = try self.csvText(gpa, file, diagnostic);
            defer if (text) |bytes| gpa.free(bytes);
            return csv.parseFile(gpa, text, source, diagnostic, file);
        },
        .run => {
            diagnostic.message = "views of a saved run are not inputs";
            return error.UnknownSource;
        },
    }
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

/// A temporary directory holding `files`, and absolute paths into it.
const Fixture = struct {
    tmp: std.testing.TmpDir,
    directory: []const u8,

    fn init(a: Allocator, io: std.Io, files: []const struct { []const u8, []const u8 }) !Fixture {
        var tmp = std.testing.tmpDir(.{});
        errdefer tmp.cleanup();
        for (files) |file| try tmp.dir.writeFile(io, .{ .sub_path = file[0], .data = file[1] });
        return .{ .tmp = tmp, .directory = try tmp.dir.realPathFileAlloc(io, ".", a) };
    }

    fn path(self: Fixture, a: Allocator, name: []const u8) ![]const u8 {
        return std.fs.path.join(a, &.{ self.directory, name });
    }
};

test "inputs route references by scheme and check arity and types" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var arena: std.heap.ArenaAllocator = .init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var fixture = try Fixture.init(a, io, &.{.{ "demand.csv", "store,qty\nnorth,3\n" }});
    defer fixture.tmp.cleanup();
    var db = try TestDb.init("CREATE TABLE items (id INTEGER, name VARCHAR, price DOUBLE, unsupported DECIMAL(10,2));");
    defer db.deinit();
    var inputs: Inputs = .{ .io = io, .connection = db.connection, .csv_files = &.{
        .{ .name = "demand", .path = try fixture.path(a, "demand.csv") },
        .{ .name = "missing", .path = try fixture.path(a, "missing.csv") },
    } };
    var no_databases: Inputs = .{ .io = io };
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    const cases = [_]struct { source: [:0]const u8, no_databases: bool = false }{
        .{ .source = "define r(i: i64, n: string) { @\"duckdb://items\"(i, n, _, _) }" },
        .{ .source = "define r(i: i32, p: f64) { @\"duckdb://main.items\"(i, _, p, _) }" },
        .{ .source = "define r(s: string, q: f64) { @\"csv://demand\"(s, q) }" },
        .{ .source = "define r(q: u8) { @\"csv://demand\"(_, q) }" },
        .{ .source = "define r(i: i64) { @\"duckdb://items\"(i, _, _) }" },
        .{ .source = "define r(i: u8) { @\"duckdb://items\"(i, _, _, _) }" },
        .{ .source = "define r(d: f64) { @\"duckdb://items\"(_, _, _, d) }" },
        .{ .source = "define r(s: string) { exists q { @\"csv://demand\"(s, q) } }" },
        .{ .source = "define r(s: string) { @\"csv://absent\"(s) }" },
        .{ .source = "define r(s: string) { @\"csv://missing\"(s) }" },
        .{ .source = "define r(s: string) { @\"items\"(s) }" },
        .{ .source = "define r(s: string) { @\"run://summary\"(s) }" },
        .{ .source = "define r(s: string) { @\"duckdb://items\"(s, _, _, _) }", .no_databases = true },
    };
    for (cases) |case| {
        var tree = try Ast.parse(gpa, case.source);
        defer tree.deinit(gpa);
        const target = if (case.no_databases) &no_databases else &inputs;
        var air = try Air.analyzeWithCatalog(gpa, &tree, target.catalog());
        defer air.deinit();
        if (air.diagnostics.len == 0) {
            try out.writer.writeAll("ok\n");
        } else {
            // Paths differ per run; keep the message's last part.
            const message = air.diagnostics[0].message;
            const shown = if (std.mem.indexOf(u8, message, fixture.directory)) |i| message[i + fixture.directory.len ..] else message;
            try out.writer.print("{t}: {s}\n", .{ air.diagnostics[0].tag, shown });
        }
    }
    try snaptest.snap(@src(),
        \\ok
        \\ok
        \\ok
        \\ok
        \\arity_mismatch: 'duckdb://items' has 4 columns; the reference lists 3
        \\type_mismatch: column 1 of 'duckdb://items' (id) is INTEGER, which does not read as u8
        \\unsupported_column_type: column 4 of 'duckdb://items' (unsupported) has unsupported source type DECIMAL
        \\uninferred_type: cannot infer the type of column 2 of 'csv://demand'; bind it to a head parameter or compare it with a typed value
        \\unknown_table: no CSV source 'absent'; list it under .csv in mica.zon
        \\catalog_error: /missing.csv): FileNotFound
        \\invalid_literal: external source 'items' needs a scheme: duckdb://<database>.<table> or csv://<name>
        \\invalid_literal: 'run://summary' names a view of a saved run, which only `mica query` expressions read
        \\unknown_table: 'duckdb://items' reads a DuckDB table, but mica.zon lists no databases
        \\
    ).diff(out.written());
}

test "snapshots read DuckDB and CSV sources positionally, one entry per distinct read" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var arena: std.heap.ArenaAllocator = .init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var fixture = try Fixture.init(a, io, &.{.{ "demand.csv", "store,qty\nnorth,3\nsouth,4.5\n" }});
    defer fixture.tmp.cleanup();
    var db = try TestDb.init(
        \\CREATE TABLE items (label VARCHAR, id INTEGER);
        \\INSERT INTO items VALUES ('x', 2), ('y', 1);
    );
    defer db.deinit();
    var inputs: Inputs = .{ .io = io, .connection = db.connection, .csv_files = &.{.{ .name = "demand", .path = try fixture.path(a, "demand.csv") }} };
    var tree = try Ast.parse(gpa,
        \\define a(i: i64, n: string) { @"duckdb://items"(n, i) }
        \\define b(n: string) { @"duckdb://items"(n, _) }
        \\define c(n: string) { @"duckdb://items"(n, 2) }
        \\define d(s: string, q: f64) { @"csv://demand"(s, q) }
        \\define e -> bool { @"csv://demand"(_, _) }
    );
    defer tree.deinit(gpa);
    var air = try Air.analyzeWithCatalog(gpa, &tree, inputs.catalog());
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    const list = try external.sources(gpa, &plan);
    defer external.freeSources(gpa, list);
    const path = try fixture.path(a, "inputs.db");
    var diagnostic: external.Diagnostic = .{};
    try inputs.snapshot(gpa, list, path, &diagnostic);
    var file = try DatabaseFile.open(gpa, io, path);
    defer file.deinit();
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    for (file.entries) |entry| try out.writer.print("{s} rows={d}\n", .{ entry.name, entry.rows });
    try snaptest.snap(@src(),
        \\@"duckdb://items"(string,i64) rows=2
        \\@"duckdb://items"(string,_) rows=2
        \\@"csv://demand"(string,f64) rows=2
        \\@"csv://demand"(_,_) rows=1
        \\
    ).diff(out.written());

    // Same table, same row count. Only the projection reading id changes.
    const duck = DuckDbLibrary.loaded();
    var update: DuckDbLibrary.Result = undefined;
    defer duck.destroy_result(&update);
    try std.testing.expect(duck.query(db.connection, "UPDATE items SET id = 3 WHERE id = 2", &update) == .success);
    try inputs.snapshot(gpa, list, path, &diagnostic);
    var changed = try DatabaseFile.open(gpa, io, path);
    defer changed.deinit();
    try std.testing.expectEqual(changed.id, changed.entries[0].version);
    try std.testing.expectEqual(file.id, changed.entries[1].version);
    try std.testing.expectEqual(file.entries[1].blocks[0].offset, changed.entries[1].blocks[0].offset);
    var projected = try changed.load(gpa, &changed.entries[0]);
    defer projected.deinit(gpa);
    try std.testing.expectEqual(3, projected.value(0, 1).i64);

    try fixture.tmp.dir.writeFile(io, .{ .sub_path = "demand.csv", .data = "store,qty\nnorth,many\n" });
    try std.testing.expectError(error.InvalidSourceValue, inputs.snapshot(gpa, list, path, &diagnostic));
    out.clearRetainingCapacity();
    try out.writer.print("{f}\n", .{diagnostic});
    try fixture.tmp.dir.deleteFile(io, "demand.csv");
    try std.testing.expectError(error.ReadFailed, inputs.snapshot(gpa, list, path, &diagnostic));
    try out.writer.print("{s}\n", .{diagnostic.message["cannot read ".len + fixture.directory.len ..]});
    try snaptest.snap(@src(),
        \\csv://demand line 2 column 2: not a finite number
        \\/demand.csv: FileNotFound
        \\
    ).diff(out.written());
}

test "an optimized plan still snapshots every source the unoptimized program reads" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var arena: std.heap.ArenaAllocator = .init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    var fixture = try Fixture.init(a, io, &.{});
    defer fixture.tmp.cleanup();
    var db = try TestDb.init(
        \\CREATE TABLE items (id BIGINT, name VARCHAR);
        \\CREATE TABLE other (label VARCHAR);
        \\INSERT INTO items VALUES (1, 'x'), (2, 'y');
        \\INSERT INTO other VALUES ('z');
    );
    defer db.deinit();
    var inputs: Inputs = .{ .io = io, .connection = db.connection };
    // `dead` is not observable and `folded` folds its scan away; a query
    // over the run compiles both, unoptimized.
    var tree = try Ast.parse(gpa,
        \\define live(i: i64) { @"duckdb://items"(i, _) }
        \\define dead(n: string) { @"duckdb://other"(n) }
        \\define folded(i: i64) { @"duckdb://items"(i, _) and 1 > 2 }
        \\choose pick(i: i64) -> (v: binary) { i in live or i in folded }
        \\require used { forall i where (i, _) in pick { exists v { (i, v) in pick and v >= 1 } } }
    );
    defer tree.deinit(gpa);
    var optimized = try Air.analyzeWithOptions(gpa, &tree, .{ .catalog = inputs.catalog(), .optimize = true });
    defer optimized.deinit();
    try std.testing.expectEqual(@as(usize, 0), optimized.diagnostics.len);
    var plan = try Plan.init(gpa, &optimized);
    defer plan.deinit();
    for (plan.graph.operators) |op| if (op.data == .scan and op.data.scan.source == .external) {
        try std.testing.expectEqualStrings("duckdb://items", op.data.scan.source.external.table);
    };
    const list = try external.sources(gpa, &plan);
    defer external.freeSources(gpa, list);
    const path = try fixture.path(a, "inputs.db");
    var diagnostic: external.Diagnostic = .{};
    try inputs.snapshot(gpa, list, path, &diagnostic);
    var file = try DatabaseFile.open(gpa, io, path);
    defer file.deinit();

    var unoptimized = try Air.analyzeWithOptions(gpa, &tree, .{ .catalog = inputs.catalog(), .optimize = false });
    defer unoptimized.deinit();
    var full = try Plan.init(gpa, &unoptimized);
    defer full.deinit();
    const needed = try external.sources(gpa, &full);
    defer external.freeSources(gpa, needed);
    try std.testing.expectEqual(@as(usize, 2), needed.len);
    for (needed) |source| {
        const name = try external.entryName(gpa, source);
        defer gpa.free(name);
        const found = for (file.entries) |entry| {
            if (std.mem.eql(u8, entry.name, name)) break true;
        } else false;
        if (!found) std.debug.print("snapshot lacks {s}\n", .{name});
        try std.testing.expect(found);
    }
}
