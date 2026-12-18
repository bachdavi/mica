//! The stages of `mica run` and `mica query` around grounding and
//! solving, over one sparse transportation model read from DuckDB tables:
//! the input snapshot, grounding from the snapshot on disk, saving and
//! loading `mica.db`, and a query over the saved run. The solve itself is
//! replaced by a synthetic assignment (every shipment = 1), so the saved run
//! and the query result are known exactly. Table generation and the stages
//! before the timed one are untimed.
const std = @import("std");
const write_timing = @import("write_timing.zig");
const mica = @import("mica");
const c = mica.c;
const DuckDbLibrary = mica.DuckDbLibrary;
const Ast = mica.Ast;
const Air = mica.Air;
const Plan = mica.Plan;
const SolverModel = mica.SolverModel;
const DuckDbCatalog = mica.DuckDbCatalog;
const Inputs = mica.Inputs;
const external_sources = mica.external;
const DatabaseFile = mica.DatabaseFile;
const run_results = mica.run_results;
const Database = mica.Database;
const Evaluator = mica.evaluator;
const Grounding = mica.Grounding;
const model_builder = mica.model_builder;
const source_map = mica.source_map;
const query = mica.query;
const Bench = mica.Bench;

/// Each store is served by `routes_per_store` consecutive warehouses.
const routes_per_store = 5;

const model_source =
    \\use std::{sum};
    \\define warehouse(w: i64) -> (supply: f64) { @"duckdb://warehouse"(w, supply) }
    \\define store(s: i64) -> (demand: f64) { @"duckdb://store"(s, demand) }
    \\define route(w: i64, s: i64, cost: f64) { @"duckdb://route"(w, s, cost) }
    \\choose shipment(w: i64, s: i64) -> (n: continuous) { exists cost { (w, s, cost) in route and n >= 0.0 } }
    \\define sent(w: i64, total: f64) {
    \\    (exists supply { (w, supply) in warehouse }) and
    \\    total = sum { n for s, n where (w, s, n) in shipment }
    \\}
    \\define received(s: i64, total: f64) {
    \\    (exists demand { (s, demand) in store }) and
    \\    total = sum { n for w, n where (w, s, n) in shipment }
    \\}
    \\require supplyLimit { forall w where (w, _) in warehouse { exists supply, total { (w, supply) in warehouse and (w, total) in sent and total <= supply } } }
    \\require demandMet { forall s where (s, _) in store { exists demand, total { (s, demand) in store and (s, total) in received and total >= demand } } }
    \\minimize cost { sum { cost * n for w, s, cost, n where (w, s, cost) in route and (w, s, n) in shipment } }
;

/// An in-memory DuckDB with the input tables, the model compiled against it,
/// and a temporary run directory. Not movable: the plan points into the AIR,
/// which points into the tree.
const Workload = struct {
    db: DuckDbLibrary.Database = null,
    connection: DuckDbLibrary.Connection = null,
    tree: Ast,
    air: Air,
    plan: Plan,
    tmp: std.testing.TmpDir,
    /// Owned by `std.testing.allocator`.
    database_path: []const u8,
    stores: usize,
    warehouses: usize,

    fn init(self: *Workload, stores: usize) !void {
        const duck = try DuckDbLibrary.load();
        const gpa = std.testing.allocator;
        self.stores = stores;
        self.warehouses = @max(routes_per_store, stores / 100);
        try std.testing.expect(duck.open(null, &self.db) == .success);
        errdefer duck.close(&self.db);
        try std.testing.expect(duck.connect(self.db, &self.connection) == .success);
        errdefer duck.disconnect(&self.connection);
        var sql: [1024]u8 = undefined;
        try self.exec(try std.fmt.bufPrintSentinel(&sql,
            \\CREATE TABLE warehouse AS SELECT range AS w, 1e12::DOUBLE AS supply FROM range({d});
            \\CREATE TABLE store AS SELECT range AS s, 1.0::DOUBLE AS demand FROM range({d});
            \\CREATE TABLE route AS SELECT (a.range + b.range) % {d} AS w, a.range AS s, ((a.range * 31 + b.range * 17) % 100)::DOUBLE AS cost
            \\FROM range({d}) a, range({d}) b;
        , .{ self.warehouses, stores, self.warehouses, stores, routes_per_store }, 0));
        self.tree = try Ast.parse(gpa, model_source);
        errdefer self.tree.deinit(gpa);
        var adapter = DuckDbCatalog.init(self.connection);
        self.air = try Air.analyzeWithCatalog(gpa, &self.tree, adapter.catalog());
        errdefer self.air.deinit();
        try std.testing.expectEqual(@as(usize, 0), self.air.diagnostics.len);
        self.plan = try Plan.init(gpa, &self.air);
        errdefer self.plan.deinit();
        self.tmp = std.testing.tmpDir(.{});
        errdefer self.tmp.cleanup();
        const directory = try self.tmp.dir.realPathFileAlloc(std.testing.io, ".", gpa);
        defer gpa.free(directory);
        self.database_path = try std.fs.path.join(gpa, &.{ directory, "mica.db" });
    }

    fn deinit(self: *Workload) void {
        const duck = DuckDbLibrary.loaded();
        const gpa = std.testing.allocator;
        gpa.free(self.database_path);
        self.tmp.cleanup();
        self.plan.deinit();
        self.air.deinit();
        self.tree.deinit(gpa);
        duck.disconnect(&self.connection);
        duck.close(&self.db);
        self.* = undefined;
    }

    fn exec(self: *Workload, sql: [:0]const u8) !void {
        const duck = DuckDbLibrary.loaded();
        var result: DuckDbLibrary.Result = undefined;
        defer duck.destroy_result(&result);
        if (duck.query(self.connection, sql, &result) != .success) {
            std.debug.print("DuckDB: {?s}\n", .{duck.result_error(&result)});
            return error.QueryFailed;
        }
    }

    fn routes(self: *const Workload) usize {
        return self.stores * routes_per_store;
    }

    /// Writes `mica.db` from the tables the plan reads.
    fn snapshot(self: *const Workload) !void {
        const gpa = std.testing.allocator;
        const sources = try external_sources.sources(gpa, &self.plan);
        defer external_sources.freeSources(gpa, sources);
        try std.testing.expectEqual(@as(usize, 3), sources.len);
        const inputs: Inputs = .{ .io = std.testing.io, .connection = self.connection };
        var diagnostic: external_sources.Diagnostic = .{};
        try inputs.snapshot(gpa, sources, self.database_path, &diagnostic);
    }

    /// Grounds from `mica.db`, as `mica run` does. Caller owns the model.
    fn ground(self: *const Workload) !SolverModel {
        const gpa = std.testing.allocator;
        var inputs = try DatabaseFile.open(gpa, std.testing.io, self.database_path);
        defer inputs.deinit();
        var state = try Database.init(gpa, &self.plan);
        defer state.deinit(gpa);
        try state.attach(gpa, &self.plan, &inputs, null);
        var grounding = try Grounding.init(gpa);
        defer grounding.deinit();
        try Evaluator.execute(gpa, &self.plan, &state, .{ .grounding = &grounding });
        return model_builder.build(gpa, &self.plan, &state, &grounding, .{});
    }

    /// Saves `model` with every shipment at 1 as the run's results.
    fn save(self: *const Workload, model: *const SolverModel, io: std.Io) !void {
        const gpa = std.testing.allocator;
        const values = try gpa.alloc(f64, model.variables.len);
        defer gpa.free(values);
        @memset(values, 1);
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        var db = try DatabaseFile.begin(gpa, io, self.database_path);
        defer db.deinit();
        for (db.base) |*entry| if (entry.name[0] == '@') try db.reuse(entry);
        try run_results.stage(gpa, &db, .{
            .model = model,
            .selected = objective(model),
            .result = .{ .status = c.kHighsModelStatusOptimal, .has_primal = true, .objective = 0 },
            .values = values,
            .sources = try source_map.entries(arena.allocator(), .{ .path = "model.mica", .tree = &self.tree, .air = &self.air }),
        });
        try db.commit(model_source, "");
    }

    fn expectModel(self: *const Workload, model: *const SolverModel) !void {
        try std.testing.expectEqual(self.routes(), model.variables.len);
        try std.testing.expectEqual(self.warehouses + self.stores + 1, model.roots.len);
        try std.testing.expectEqual(self.warehouses + self.stores, model.matrix.lower.len);
        try std.testing.expectEqual(2 * self.routes(), model.matrix.values.len);
    }
};

fn objective(model: *const SolverModel) ?SolverModel.RootIndex {
    for (model.roots, 0..) |root, i| if (root.kind != .requirement) return @fromBackingInt(@as(u32, @intCast(i)));
    return null;
}

fn throughput(rows: usize, elapsed: u64) f64 {
    return @as(f64, @floatFromInt(rows)) / (@as(f64, @floatFromInt(@max(elapsed, 1))) / std.time.ns_per_s);
}

test "benchmark: duckdb input snapshot" {
    try Bench.expect(@src(), benchDuckdbInputSnapshot,
        \\stores=1000000
        \\entries=3, rows=6010000, bytes=136160176
        \\snapshot (DuckDB scan + sort + write): 522.528 ms
    );
}

fn benchDuckdbInputSnapshot(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    var workload: Workload = undefined;
    try workload.init(bench.parameter("stores", 20, 1_000_000));
    defer workload.deinit();
    bench.start();
    try workload.snapshot();
    const elapsed = bench.stop();
    var inputs = try DatabaseFile.open(std.testing.allocator, std.testing.io, workload.database_path);
    defer inputs.deinit();
    var rows: usize = 0;
    var bytes: usize = 0;
    for (inputs.entries) |entry| {
        rows += entry.rows;
        bytes += entry.length;
    }
    try std.testing.expectEqual(workload.warehouses + workload.stores + workload.routes(), rows);
    bench.report("entries={d}, rows={d}, bytes={d}", .{ inputs.entries.len, rows, bytes });
    bench.timing("snapshot (DuckDB scan + sort + write)", elapsed);
    bench.info("throughput: {d:.0} rows/s", .{throughput(rows, elapsed)});
}

test "benchmark: grounding from a disk input snapshot" {
    try Bench.expect(@src(), benchGroundingFromADiskInputSnapshot,
        \\stores=100000
        \\variables=500000, rows=101000, coefficients=1000000
        \\open + attach + evaluation + model build: 286.542 ms
    );
}

fn benchGroundingFromADiskInputSnapshot(comptime benchmark_site: std.builtin.SourceLocation) !void {
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    var workload: Workload = undefined;
    try workload.init(bench.parameter("stores", 20, 100_000));
    defer workload.deinit();
    try workload.snapshot();
    bench.start();
    var model = try workload.ground();
    const elapsed = bench.stop();
    defer model.deinit();
    try workload.expectModel(&model);
    bench.report("variables={d}, rows={d}, coefficients={d}", .{ model.variables.len, model.matrix.lower.len, model.matrix.values.len });
    bench.timing("open + attach + evaluation + model build", elapsed);
    bench.info("throughput: {d:.0} variables/s", .{throughput(model.variables.len, elapsed)});
}

test "benchmark: run results save and load" {
    try Bench.expect(@src(), benchRunResultsSaveAndLoad,
        \\stores=200000
        \\variables=1000000, rows=202000, results bytes=148069152
        \\save: 304.560 ms
        \\load: 61.520 ms
    );
}

fn benchRunResultsSaveAndLoad(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    var workload: Workload = undefined;
    try workload.init(bench.parameter("stores", 20, 200_000));
    defer workload.deinit();
    try workload.snapshot();
    var model = try workload.ground();
    defer model.deinit();
    const before = (try std.Io.Dir.cwd().statFile(std.testing.io, workload.database_path, .{})).size;
    const timed = write_timing.start();
    bench.start();
    try workload.save(&model, timed);
    const saved = bench.stop();
    bench.start();
    var loaded = try run_results.load(gpa, std.testing.io, workload.database_path);
    const elapsed = bench.stop();
    defer loaded.deinit();
    try workload.expectModel(&loaded.results.model);
    try std.testing.expectEqual(model.variables.len, loaded.results.values.len);
    for (loaded.results.values) |value| try std.testing.expectEqual(@as(f64, 1), value);
    const bytes = (try std.Io.Dir.cwd().statFile(std.testing.io, workload.database_path, .{})).size;
    bench.report("variables={d}, rows={d}, results bytes={d}", .{ model.variables.len, model.matrix.lower.len, bytes - before });
    bench.timing("save", saved);
    write_timing.report(&bench, saved);
    bench.timing("load", elapsed);
}

test "benchmark: query over a saved run" {
    try Bench.expect(@src(), benchQueryOverASavedRun,
        \\stores=100000
        \\assignments=500000, output=total
        \\500000
        \\query (load + analyze + plan + evaluate + print): 144.469 ms
    );
}

fn benchQueryOverASavedRun(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    var workload: Workload = undefined;
    try workload.init(bench.parameter("stores", 20, 100_000));
    defer workload.deinit();
    try workload.snapshot();
    {
        var model = try workload.ground();
        defer model.deinit();
        try workload.save(&model, std.testing.io);
    }
    // Joins the saved assignment with an input table and aggregates it, so
    // the query reads the saved snapshot.
    const text = "use std::{sum}; output result { total: sum { n for w, s, cost, n where (w, s, cost) in model::route and (w, s, n) in model::shipment } }";
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    bench.start();
    const ok = try query.run(gpa, std.testing.io, .{ .results = workload.database_path }, .{ .model = model_source, .query = text, .format = .csv }, &out.writer, &err.writer);
    const elapsed = bench.stop();
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    var expected: [64]u8 = undefined;
    const total = try std.fmt.bufPrint(&expected, "{d}\n", .{workload.routes()});
    try std.testing.expect(std.mem.endsWith(u8, out.written(), total));
    bench.report("assignments={d}, output={s}", .{ workload.routes(), std.mem.trimEnd(u8, out.written(), "\n") });
    bench.timing("query (load + analyze + plan + evaluate + print)", elapsed);
}

test "benchmark: post-solve summary with exact domains" {
    try Bench.expect(@src(), benchPostSolveSummaryWithExactDomains,
        \\stores=100000
        \\post-solve summary: 98.892 ms
    );
}

fn benchPostSolveSummaryWithExactDomains(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    var workload: Workload = undefined;
    try workload.init(bench.parameter("stores", 20, 100_000));
    defer workload.deinit();
    try workload.snapshot();
    var model = try workload.ground();
    defer model.deinit();
    const values = try gpa.alloc(f64, model.variables.len);
    defer gpa.free(values);
    @memset(values, 1);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const results = try run_results.fromRun(arena.allocator(), .{
        .model = &model,
        .selected = objective(&model),
        .result = .{ .status = c.kHighsModelStatusOptimal, .has_primal = true, .objective = 0 },
        .values = values,
    });
    var db = try DatabaseFile.open(gpa, std.testing.io, workload.database_path);
    defer db.deinit();
    const source = model_source ++ "\n" ++
        \\define sites(s: i64) { s in store }
        \\define periods { 1; 2 }
        \\define volume(s in sites, t in periods) -> f64 { sum { shipment[w,s] for w where (w,s) in shipment and w > t } }
        \\define doubled(s in sites, t in periods) -> f64 { volume[s,t] + volume[s,t] }
        \\output summary { shipments: std::count { for (w,s) in shipment } }
    ;
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    bench.start();
    const ok = try query.evaluate(gpa, std.testing.io, .{ .results = &results, .inputs = &db }, .{ .model = source, .mode = .outputs, .format = .csv }, &out.writer, &err.writer);
    const elapsed = bench.stop();
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    var expected: [64]u8 = undefined;
    try std.testing.expectEqualStrings(try std.fmt.bufPrint(&expected, "shipments\n{d}\n", .{workload.routes()}), out.written());
    bench.timing("post-solve summary", elapsed);
}

test "benchmark: saved query with equated lookup keys" {
    try Bench.expect(@src(), benchSavedQueryWithEquatedLookupKeys,
        \\stores=50000
        \\saved lookup: 67.763 ms
    );
}

fn benchSavedQueryWithEquatedLookupKeys(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    var workload: Workload = undefined;
    try workload.init(bench.parameter("stores", 20, 50_000));
    defer workload.deinit();
    try workload.snapshot();
    {
        var model = try workload.ground();
        defer model.deinit();
        try workload.save(&model, std.testing.io);
    }
    // Equality propagation must connect the lookup before enumerating
    // stores × shipments. Count each (warehouse, store) exactly once.
    const text =
        \\define delivered(w: i64, s: i64) -> (v: f64) {
        \\    exists k { (w, s, v) in model::shipment and k = s and (k, _) in model::store }
        \\}
        \\output result { total: std::sum { delivered[w, s] for w, s } }
    ;
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    bench.start();
    const ok = try query.run(gpa, std.testing.io, .{ .results = workload.database_path }, .{ .model = model_source, .query = text, .format = .csv }, &out.writer, &err.writer);
    const elapsed = bench.stop();
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    var buffer: [64]u8 = undefined;
    try std.testing.expect(std.mem.endsWith(u8, out.written(), try std.fmt.bufPrint(&buffer, "{d}\n", .{workload.routes()})));
    bench.timing("saved lookup", elapsed);
}

// Evaluating every model definition and building every `run://` view up
// front instead took 646.858 ms.
test "benchmark: status query over a saved run" {
    try Bench.expect(@src(), benchStatusQueryOverASavedRun,
        \\stores=100000
        \\assignments=500000
        \\results load (floor): 31.161 ms
        \\status query (load + analyze + plan + evaluate + print): 31.290 ms
    );
}

fn benchStatusQueryOverASavedRun(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    var workload: Workload = undefined;
    try workload.init(bench.parameter("stores", 20, 100_000));
    defer workload.deinit();
    try workload.snapshot();
    {
        var model = try workload.ground();
        defer model.deinit();
        try workload.save(&model, std.testing.io);
    }
    // Reads no model relation: only the definitions the output reaches are
    // evaluated, so the model's aggregates over every shipment (`sent`,
    // `received`, `cost`) must not run. Loading `mica.db` is the floor.
    bench.start();
    {
        var loaded = try run_results.load(gpa, std.testing.io, workload.database_path);
        loaded.deinit();
    }
    const load = bench.stop();
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    bench.start();
    const ok = try query.run(gpa, std.testing.io, .{ .results = workload.database_path }, .{ .model = model_source, .query = "output result { for status where status in solution::status { status } }", .format = .csv }, &out.writer, &err.writer);
    const elapsed = bench.stop();
    try std.testing.expectEqualStrings("", err.written());
    try std.testing.expect(ok);
    try std.testing.expectEqualStrings("status\noptimal\n", out.written());
    bench.report("assignments={d}", .{workload.routes()});
    bench.timing("results load (floor)", load);
    bench.timing("status query (load + analyze + plan + evaluate + print)", elapsed);
}
