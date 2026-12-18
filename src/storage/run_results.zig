//! A snapshot's result relations: the solver model, the solve
//! outcome, and what explains it, as typed relations in one DatabaseFile.
//!
//! Relations have set semantics and no NULLs, so a missing value is a missing
//! row: `objective_value` is empty without an objective value, and infinite
//! bounds have no row in `variable_lower`/`variable_upper`/`row_lower`/
//! `row_upper`. Keys are typed per declaration: `variable_keys/<declaration>`
//! and `root_keys/<declaration>` have an `id` column and one column per key.
//! IDs are the solver's dense indices, so `load` restores the exact model.
//!
//! Lifetimes: `save` borrows its input. `load` returns a Loaded whose model
//! and strings are owned by its arena. `fromRun` returns the same Results
//! without the file, borrowing the run's data.
const std = @import("std");
const assert = std.debug.assert;
const Relation = @import("Relation.zig");
const DatabaseFile = @import("DatabaseFile.zig");
const SolverModel = @import("../solver/Model.zig");
const Solver = @import("../solver/Solver.zig");
const Conflict = @import("../solver/Conflict.zig");
const Air = @import("../language/Air.zig");
const types = @import("../types.zig");
const source_map = @import("../diagnostics/source_map.zig");
const Ast = @import("../language/Ast.zig");
const Plan = @import("../planning/Plan.zig");
const Database = @import("../evaluation/Database.zig");
const Evaluator = @import("../evaluation/evaluator.zig");
const Grounding = @import("../evaluation/Grounding.zig");
const model_builder = @import("../evaluation/model.zig");
const snaptest = @import("../testing/snaptest.zig");
const Allocator = std.mem.Allocator;

pub const format_version: u64 = 5;

/// What an infeasible run saves besides its status (see `Conflict`).
pub const Diagnosis = struct {
    /// `Conflict.Method` name.
    method: []const u8,
    /// Per root: part of the conflict.
    affected: []const bool,
    /// Per row: the LP certificate's multiplier.
    certificate: ?[]const f64 = null,
    /// Why no conflict was found.
    note: ?[]const u8 = null,
};

/// The saved form of a conflict analysis. Borrows from `conflict`.
pub fn diagnosis(conflict: *const Conflict) Diagnosis {
    return .{
        .method = @tagName(conflict.method),
        .affected = conflict.affected,
        .certificate = if (conflict.method == .lp_certificate) conflict.certificate else null,
        .note = conflict.note,
    };
}

pub const Run = struct {
    model: *const SolverModel,
    selected: ?SolverModel.RootIndex,
    result: Solver.Result,
    /// One per variable; read only when `result.has_primal`.
    values: []const f64,
    start_layout: ?DatabaseFile.Fingerprint = null,
    diagnosis: ?Diagnosis = null,
    sources: []const source_map.Entry = &.{},
    /// Further named metrics, saved with the solver's (`solve_quality`).
    metrics: []const Results.Metric = &.{},
    warnings: []const Solver.Warnings.Entry = &.{},
};

/// Dense primal vectors are interchangeable only if the ordered identities
/// match, including generated indicator columns. Bounds, objective and
/// constraints may change: the backend still checks the candidate.
pub fn startLayout(model: *const SolverModel) DatabaseFile.Fingerprint {
    var hash = std.crypto.hash.Blake3.init(.{});
    hash.update("mica.primal.1");
    var previous: ?Air.RelationId = null;
    for (model.variables) |v| {
        if (previous != v.declaration) {
            hash.update(&.{1});
            hash.update(std.mem.asBytes(&v.name.len));
            hash.update(v.name);
            previous = v.declaration;
        } else hash.update(&.{0});
        hash.update(&.{ @backingInt(v.kind), @backingInt(v.origin) });
        hash.update(std.mem.asBytes(&v.column));
        hash.update(std.mem.asBytes(&v.keys.len));
        for (v.keys) |key| {
            hash.update(&.{@backingInt(key.ty())});
            switch (key) {
                .string => |text| {
                    hash.update(std.mem.asBytes(&text.len));
                    hash.update(text);
                },
                .bool => |b| hash.update(&.{@intFromBool(b)}),
                inline else => |number| hash.update(std.mem.asBytes(&number)),
            }
        }
    }
    var key: DatabaseFile.Fingerprint = undefined;
    hash.final(std.mem.asBytes(&key));
    return key;
}

/// Read only the primal table from the newest compatible catalog. The
/// layout marker can share blocks, but each solution belongs to its run.
pub fn warmStart(gpa: Allocator, db: *DatabaseFile, layout: DatabaseFile.Fingerprint, values: []f64) !?u64 {
    const hit = try db.cachedWithCatalog("solution_layout", layout) orelse return null;
    for (hit.catalog) |*entry| {
        if (!std.mem.eql(u8, entry.name, "solution")) continue;
        if (entry.rows != values.len or !std.mem.eql(types.Type, entry.schema, &.{ .u64, .f64 })) return null;
        var table = try db.load(gpa, entry);
        defer table.deinit(gpa);
        for (table.column(0).u64, table.column(1).f64, values, 0..) |id, x, *dest, i| {
            if (id != i or !std.math.isFinite(x)) return null;
            dest.* = x;
        }
        return entry.version;
    }
    return null;
}

pub fn save(gpa: Allocator, io: std.Io, path: []const u8, run: Run) !void {
    var db = try DatabaseFile.begin(gpa, io, path);
    defer db.deinit();
    try stage(gpa, &db, run);
    try db.commit("", "");
}

pub fn stageModel(gpa: Allocator, db: *DatabaseFile, model: *const SolverModel, key: ?DatabaseFile.Fingerprint) !void {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    var w: Writer = .{ .gpa = gpa, .a = arena.allocator(), .db = db, .key = key };
    try saveModel(&w, model);
}

pub fn stage(gpa: Allocator, db: *DatabaseFile, run: Run) !void {
    const model = run.model;
    const result = run.result;
    if (result.has_primal and run.values.len != model.variables.len) return error.InvalidSolutionBuffer;
    if (run.diagnosis) |d| if (result.has_primal or d.affected.len != model.roots.len or (d.certificate != null and d.certificate.?.len != model.matrix.lower.len)) return error.InvalidDiagnosis;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    var w: Writer = .{ .gpa = gpa, .a = arena.allocator(), .db = db };

    try w.table("run", &.{ .u64, .string, .string, .i64, .bool }, &.{&.{ .{ .u64 = format_version }, .{ .string = result.backend.name }, .{ .string = result.backend.version }, .{ .i64 = result.status }, .{ .bool = result.has_primal } }});
    try w.optional("objective_value", .f64, if (result.objective) |v| .{ .f64 = v } else null);
    try w.optional("selected", .u64, if (run.selected) |root| .{ .u64 = @backingInt(root) } else null);
    try w.optional("conflict_method", .string, if (run.diagnosis) |d| .{ .string = d.method } else null);
    try w.optional("diagnosis_note", .string, if (run.diagnosis) |d| if (d.note) |note| .{ .string = note } else null else null);
    {
        var rows: std.ArrayList([]const types.Value) = .empty;
        if (run.diagnosis) |d| for (d.affected, 0..) |yes, root| if (yes) try rows.append(w.a, try w.row(&.{.{ .u64 = root }}));
        try w.table("conflict_root", &.{.u64}, rows.items);
        rows = .empty;
        if (run.diagnosis) |d| if (d.certificate) |multipliers| for (multipliers, 0..) |y, row| if (y != 0) try rows.append(w.a, try w.row(&.{ .{ .u64 = row }, .{ .f64 = y } }));
        try w.table("certificate", &.{ .u64, .f64 }, rows.items);
        rows = .empty;
        inline for (@typeInfo(Solver.Work).@"struct".field_names) |field| if (@field(result.work, field)) |number| {
            try rows.append(w.a, try w.row(&.{ .{ .string = field }, .{ .i64 = number } }));
        };
        try w.table("solver_work", &.{ .string, .i64 }, rows.items);
        rows = .empty;
        inline for (.{ "best_bound", "mip_gap", "solve_seconds" }) |field| if (@field(result, field)) |number| {
            try rows.append(w.a, try w.row(&.{ .{ .string = field }, .{ .f64 = number } }));
        };
        for (run.metrics) |metric| try rows.append(w.a, try w.row(&.{ .{ .string = metric.name }, .{ .f64 = metric.value } }));
        try w.table("solve_quality", &.{ .string, .f64 }, rows.items);
        if (run.warnings.len != 0) {
            rows = .empty;
            for (run.warnings, 0..) |entry, i| try rows.append(w.a, try w.row(&.{ .{ .u64 = i }, .{ .u64 = entry.round }, .{ .string = entry.category }, .{ .string = entry.message }, .{ .u64 = entry.occurrences } }));
            try w.table("solver_warning", &.{ .u64, .u64, .string, .string, .u64 }, rows.items);
        }
        rows = .empty;
        for (run.sources) |entry| try rows.append(w.a, try w.row(&.{ .{ .u64 = entry.declaration }, .{ .string = entry.json } }));
        try w.table("source_map", &.{ .u64, .string }, rows.items);
    }
    if (db.find("declaration") == null) try saveModel(&w, model);
    {
        const count = if (result.has_primal) model.variables.len else 0;
        const ids = try w.a.alloc(u64, count);
        for (ids, 0..) |*id, i| id.* = i;
        try w.columns("solution", &.{ .{ .u64 = ids }, .{ .f64 = run.values[0..count] } });
        if (count != 0) if (run.start_layout) |layout| {
            var marker = w;
            marker.key = layout;
            try marker.optional("solution_layout", .u64, .{ .u64 = count });
        };
    }
    if (result.sensitivity) |s| {
        if (!result.has_primal or s.reduced_costs.len != model.variables.len or s.shadow_prices.len != model.matrix.lower.len) return error.InvalidSensitivity;
        var rows: std.ArrayList([]const types.Value) = .empty;
        for ([_][]const u8{ "reduced_cost", "shadow_price" }, [_][]const f64{ s.reduced_costs, s.shadow_prices }) |kind, numbers| {
            for (numbers, 0..) |number, id| try rows.append(w.a, try w.row(&.{ .{ .string = kind }, .{ .u64 = id }, .{ .f64 = number } }));
        }
        try w.table("sensitivity", &.{ .string, .u64, .f64 }, rows.items);
    }
}

fn saveModel(w: *Writer, model: *const SolverModel) !void {
    const a = w.a;
    // Declarations and their names, for variables and roots alike.
    var declarations: std.AutoArrayHashMapUnmanaged(Air.RelationId, []const u8) = .empty;
    for (model.variables) |v| try declarations.put(a, v.declaration, v.name);
    for (model.roots) |r| try declarations.put(a, r.declaration, r.name);
    var rows: std.ArrayList([]const types.Value) = .empty;
    for (declarations.keys(), declarations.values()) |id, name| try rows.append(a, try w.row(&.{ .{ .u64 = id }, .{ .string = name } }));
    try w.table("declaration", &.{ .u64, .string }, rows.items);

    rows = .empty;
    var lower: std.ArrayList([]const types.Value) = .empty;
    var upper: std.ArrayList([]const types.Value) = .empty;
    for (model.variables, 0..) |v, id| {
        assert(v.id == id);
        try rows.append(a, try w.row(&.{ .{ .u64 = id }, .{ .u64 = v.declaration }, .{ .u64 = v.column }, .{ .string = @tagName(v.kind) }, .{ .string = @tagName(v.origin) } }));
        if (std.math.isFinite(v.lower)) try lower.append(a, try w.row(&.{ .{ .u64 = id }, .{ .f64 = v.lower } }));
        if (std.math.isFinite(v.upper)) try upper.append(a, try w.row(&.{ .{ .u64 = id }, .{ .f64 = v.upper } }));
    }
    try w.table("variable", &.{ .u64, .u64, .u64, .string, .string }, rows.items);
    try w.table("variable_lower", &.{ .u64, .f64 }, lower.items);
    try w.table("variable_upper", &.{ .u64, .f64 }, upper.items);
    for (declarations.keys()) |declaration| {
        try w.keys("variable_keys", declaration, model.variables.len, struct {
            fn get(m: *const SolverModel, d: Air.RelationId, i: usize) ?[]const types.Value {
                const v = m.variables[i];
                return if (v.declaration == d) v.keys else null;
            }
        }.get, model);
        try w.keys("root_keys", declaration, model.roots.len, struct {
            fn get(m: *const SolverModel, d: Air.RelationId, i: usize) ?[]const types.Value {
                const r = m.roots[i];
                return if (r.declaration == d) r.keys else null;
            }
        }.get, model);
    }

    rows = .empty;
    for (model.roots, 0..) |r, id| try rows.append(a, try w.row(&.{ .{ .u64 = id }, .{ .u64 = r.declaration }, .{ .string = @tagName(r.kind) } }));
    try w.table("root", &.{ .u64, .u64, .string }, rows.items);

    const m = model.matrix;
    // The matrix's indices are u32 (`SolverModel.Matrix`).
    const row_ids = try a.alloc(u32, m.lower.len);
    for (row_ids, 0..) |*id, i| id.* = @intCast(i);
    try w.columns("row", &.{ .{ .u32 = row_ids }, .{ .u32 = m.roots } });
    lower = .empty;
    upper = .empty;
    for (m.lower, m.upper, 0..) |lo, hi, id| {
        if (std.math.isFinite(lo)) try lower.append(a, try w.row(&.{ .{ .u64 = id }, .{ .f64 = lo } }));
        if (std.math.isFinite(hi)) try upper.append(a, try w.row(&.{ .{ .u64 = id }, .{ .f64 = hi } }));
    }
    try w.table("row_lower", &.{ .u64, .f64 }, lower.items);
    try w.table("row_upper", &.{ .u64, .f64 }, upper.items);
    const owners = try a.alloc(u32, m.columns.len);
    for (0..m.lower.len) |row| @memset(owners[m.starts[row]..m.starts[row + 1]], @intCast(row));
    try w.columns("coefficient", &.{ .{ .u32 = owners }, .{ .u32 = m.columns }, .{ .f64 = m.values } });

    rows = .empty;
    const objective_owners = try a.alloc(u32, m.objective_columns.len);
    for (m.objectives) |o| {
        try rows.append(a, try w.row(&.{ .{ .u64 = o.root }, .{ .bool = o.maximize }, .{ .f64 = o.offset } }));
        @memset(objective_owners[o.start..o.end], o.root);
    }
    try w.table("objective", &.{ .u64, .bool, .f64 }, rows.items);

    rows = .empty;
    for (model.alternatives) |alt| try rows.append(a, try w.row(&.{ .{ .u64 = alt.root }, .{ .u64 = alt.indicator }, .{ .bool = alt.active }, .{ .bool = alt.literal }, .{ .u64 = alt.start }, .{ .u64 = alt.end } }));
    try w.table("alternative", &.{ .u64, .u64, .bool, .bool, .u64, .u64 }, rows.items);
    rows = .empty;
    for (model.alternatives) |alt| {
        for (alt.start..alt.end, alt.comparisons) |row, cmp| {
            try rows.append(a, try w.row(&.{ .{ .u64 = row }, .{ .f64 = cmp.bound }, .{ .bool = cmp.upper }, .{ .bool = cmp.encoding == .native } }));
        }
    }
    try w.table("indicator_comparison", &.{ .u64, .f64, .bool, .bool }, rows.items);
    rows = .empty;
    if (model.largest_big_m.value > 0) try rows.append(a, try w.row(&.{ .{ .f64 = model.largest_big_m.value }, .{ .u64 = model.largest_big_m.root } }));
    try w.table("largest_big_m", &.{ .f64, .u64 }, rows.items);
    try w.columns("objective_coefficient", &.{ .{ .u32 = objective_owners }, .{ .u32 = m.objective_columns }, .{ .f64 = m.objective_values } });
}

const Writer = struct {
    gpa: Allocator,
    a: Allocator,
    db: *DatabaseFile,
    key: ?DatabaseFile.Fingerprint = null,

    fn row(w: *Writer, values: []const types.Value) Allocator.Error![]const types.Value {
        return w.a.dupe(types.Value, values);
    }

    fn commit(w: *Writer, name: []const u8, relation: *Relation) !void {
        try relation.sortAndDeduplicate(w.gpa);
        try relation.freeze(w.gpa);
        try w.db.stage(name, relation, w.key);
    }

    fn table(w: *Writer, name: []const u8, schema: []const types.Type, rows: []const []const types.Value) !void {
        var relation = try Relation.init(w.gpa, schema);
        defer relation.deinit(w.gpa);
        try relation.ensureTotalCapacityPrecise(w.gpa, rows.len);
        for (rows) |values| try relation.appendRow(w.gpa, values);
        try w.commit(name, &relation);
    }

    fn optional(w: *Writer, name: []const u8, ty: types.Type, value: ?types.Value) !void {
        try w.table(name, &.{ty}, if (value) |v| &.{try w.row(&.{v})} else &.{});
    }

    /// A relation from equally long numeric columns, without per-row values.
    fn columns(w: *Writer, name: []const u8, data: []const Relation.ColumnSlice) !void {
        const schema = try w.a.alloc(types.Type, data.len);
        for (schema, data) |*ty, column| ty.* = column.columnType();
        var relation = try Relation.init(w.gpa, schema);
        defer relation.deinit(w.gpa);
        const count = if (data.len == 0) 0 else data[0].len();
        try relation.appendBatch(w.gpa, .{ .columns = data, .row_count = count });
        try w.commit(name, &relation);
    }

    /// `<prefix>/<declaration>(id, keys...)`; omitted when no owner has keys
    /// for the declaration.
    fn keys(w: *Writer, comptime prefix: []const u8, declaration: Air.RelationId, count: usize, comptime get: fn (*const SolverModel, Air.RelationId, usize) ?[]const types.Value, model: *const SolverModel) !void {
        var rows: std.ArrayList([]const types.Value) = .empty;
        var schema: ?[]types.Type = null;
        for (0..count) |i| {
            const values = get(model, declaration, i) orelse continue;
            if (schema == null) {
                schema = try w.a.alloc(types.Type, values.len + 1);
                schema.?[0] = .u64;
                for (schema.?[1..], values) |*ty, value| ty.* = switch (value) {
                    inline else => |_, tag| @field(types.Type, @tagName(tag)),
                };
            }
            const tuple = try w.a.alloc(types.Value, values.len + 1);
            tuple[0] = .{ .u64 = i };
            @memcpy(tuple[1..], values);
            try rows.append(w.a, tuple);
        }
        const found = schema orelse return;
        try w.table(try std.fmt.allocPrint(w.a, prefix ++ "/{d}", .{declaration}), found, rows.items);
    }
};

/// A run's results, as the views of a run read them. Never frees anything:
/// a `Loaded` owns what `load` read, and the solve owns what `fromRun`
/// borrows (`model` is then a shallow copy of the solve's model).
pub const Results = struct {
    model: SolverModel,
    solver: []const u8,
    solver_version: []const u8,
    status: i32,
    has_primal: bool,
    objective: ?f64,
    selected: ?SolverModel.RootIndex,
    conflict_method: ?[]const u8,
    diagnosis_note: ?[]const u8,
    /// Ascending.
    conflict_roots: []const u64,
    /// Sparse LP certificate: nonzero multipliers by ascending row.
    certificate: []const Multiplier,
    /// One per variable when `has_primal`, else empty.
    values: []const f64,
    reduced_costs: ?[]const f64,
    shadow_prices: ?[]const f64,
    /// Ascending by declaration, then JSON.
    sources: []const source_map.Entry,
    /// Solver metrics (`solve_quality`, then `solver_work`), each part
    /// ascending by name, then value.
    metrics: []const Metric,
    warnings: []const Solver.Warnings.Entry = &.{},

    pub const Metric = struct { name: []const u8, value: f64 };
    pub const Multiplier = struct { row: u64, multiplier: f64 };
};

/// A saved run, read back. `results` and `results.model` are owned by
/// `arena` and the model's own arena.
pub const Loaded = struct {
    arena: std.heap.ArenaAllocator,
    results: Results,

    pub fn deinit(self: *Loaded) void {
        self.results.model.deinit();
        self.arena.deinit();
        self.* = undefined;
    }
};

/// The Results `load` would read back after `save(run)`, without a file.
/// Borrows `run.model`, `run.values`, `run.result`'s sensitivity, and strings;
/// lists are allocated in `a`.
pub fn fromRun(a: Allocator, run: Run) !Results {
    const model = run.model;
    const result = run.result;
    if (result.has_primal and run.values.len != model.variables.len) return error.InvalidSolutionBuffer;
    if (run.diagnosis) |d| if (result.has_primal or d.affected.len != model.roots.len or (d.certificate != null and d.certificate.?.len != model.matrix.lower.len)) return error.InvalidDiagnosis;
    var roots: std.ArrayList(u64) = .empty;
    var certificate: std.ArrayList(Results.Multiplier) = .empty;
    if (run.diagnosis) |d| {
        for (d.affected, 0..) |yes, root| if (yes) try roots.append(a, root);
        if (d.certificate) |multipliers| for (multipliers, 0..) |y, row| if (y != 0) try certificate.append(a, .{ .row = row, .multiplier = y });
    }
    var reduced_costs: ?[]const f64 = null;
    var shadow_prices: ?[]const f64 = null;
    if (result.sensitivity) |sensitivity| {
        if (!result.has_primal or sensitivity.reduced_costs.len != model.variables.len or sensitivity.shadow_prices.len != model.matrix.lower.len) return error.InvalidSensitivity;
        reduced_costs = sensitivity.reduced_costs;
        shadow_prices = sensitivity.shadow_prices;
    }
    const sources = sortedSet(source_map.Entry, try a.dupe(source_map.Entry, run.sources), struct {
        fn order(l: source_map.Entry, r: source_map.Entry) std.math.Order {
            const by_declaration = std.math.order(l.declaration, r.declaration);
            return if (by_declaration != .eq) by_declaration else std.mem.order(u8, l.json, r.json);
        }
    }.order);
    var quality: std.ArrayList(Results.Metric) = .empty;
    inline for (.{ "best_bound", "mip_gap", "solve_seconds" }) |field| if (@field(result, field)) |number| {
        try quality.append(a, .{ .name = field, .value = number });
    };
    try quality.appendSlice(a, run.metrics);
    var work: std.ArrayList(Results.Metric) = .empty;
    inline for (@typeInfo(Solver.Work).@"struct".field_names) |field| if (@field(result.work, field)) |number| {
        try work.append(a, .{ .name = field, .value = @floatFromInt(number) });
    };
    const metrics = try a.alloc(Results.Metric, quality.items.len + work.items.len);
    const sorted_quality = sortedSet(Results.Metric, quality.items, orderMetric);
    const sorted_work = sortedSet(Results.Metric, work.items, orderMetric);
    @memcpy(metrics[0..sorted_quality.len], sorted_quality);
    @memcpy(metrics[sorted_quality.len..][0..sorted_work.len], sorted_work);
    return .{
        .model = model.*,
        .solver = result.backend.name,
        .solver_version = result.backend.version,
        .status = result.status,
        .has_primal = result.has_primal,
        .objective = result.objective,
        .selected = run.selected,
        .conflict_method = if (run.diagnosis) |d| d.method else null,
        .diagnosis_note = if (run.diagnosis) |d| d.note else null,
        .conflict_roots = roots.items,
        .certificate = certificate.items,
        .values = if (result.has_primal) run.values else &.{},
        .reduced_costs = reduced_costs,
        .shadow_prices = shadow_prices,
        .sources = sources,
        .metrics = metrics[0 .. sorted_quality.len + sorted_work.len],
        .warnings = run.warnings,
    };
}

fn orderMetric(l: Results.Metric, r: Results.Metric) std.math.Order {
    const by_name = std.mem.order(u8, l.name, r.name);
    return if (by_name != .eq) by_name else std.math.order(l.value, r.value);
}

/// Sorts `items` and drops repeated ones in place, as a relation stores its
/// rows; returns the prefix kept.
fn sortedSet(comptime T: type, items: []T, comptime order: fn (T, T) std.math.Order) []T {
    std.mem.sortUnstable(T, items, {}, struct {
        fn lessThan(_: void, l: T, r: T) bool {
            return order(l, r) == .lt;
        }
    }.lessThan);
    var kept: usize = 0;
    for (items) |item| {
        if (kept != 0 and order(items[kept - 1], item) == .eq) continue;
        items[kept] = item;
        kept += 1;
    }
    return items[0..kept];
}

pub fn load(gpa: Allocator, io: std.Io, path: []const u8) !Loaded {
    var db = try DatabaseFile.open(gpa, io, path);
    defer db.deinit();
    return fromSnapshot(gpa, &db);
}

pub fn readModel(gpa: Allocator, db: *const DatabaseFile) !SolverModel {
    var model_arena = std.heap.ArenaAllocator.init(gpa);
    errdefer model_arena.deinit();
    const r: Reader = .{ .gpa = gpa, .db = db };
    const ma = model_arena.allocator();
    const found = try identities(r, ma);
    const variables = found.variables;
    const roots = found.roots;
    var matrix: SolverModel.Matrix = undefined;
    {
        var rows = try r.relation("row");
        defer rows.deinit(gpa);
        const count = rows.row_count;
        matrix.lower = try ma.alloc(f64, count);
        matrix.upper = try ma.alloc(f64, count);
        matrix.roots = try ma.alloc(u32, count);
        @memset(matrix.lower, -std.math.inf(f64));
        @memset(matrix.upper, std.math.inf(f64));
        for (matrix.roots, 0..) |*root, i| {
            if (rows.value(i, 0).u32 != i) return error.InvalidResults;
            root.* = rows.value(i, 1).u32;
        }
        try r.values("row_lower", matrix.lower);
        try r.values("row_upper", matrix.upper);
        var coefficients = try r.relation("coefficient");
        defer coefficients.deinit(gpa);
        matrix.starts = try ma.alloc(u32, count + 1);
        matrix.columns = try ma.dupe(u32, coefficients.column(1).u32);
        matrix.values = try ma.dupe(f64, coefficients.column(2).f64);
        // Sorted by (row, variable): row starts follow from the owners.
        const owners = coefficients.column(0).u32;
        var position: u32 = 0;
        for (0..count + 1) |row| {
            while (position < owners.len and owners[position] < row) position += 1;
            matrix.starts[row] = position;
        }
        if (owners.len != 0 and owners[owners.len - 1] >= count) return error.InvalidResults;
    }
    {
        var objectives = try r.relation("objective");
        defer objectives.deinit(gpa);
        var coefficients = try r.relation("objective_coefficient");
        defer coefficients.deinit(gpa);
        matrix.objectives = try ma.alloc(SolverModel.Matrix.Objective, objectives.row_count);
        matrix.objective_columns = try ma.dupe(u32, coefficients.column(1).u32);
        matrix.objective_values = try ma.dupe(f64, coefficients.column(2).f64);
        const owners = coefficients.column(0).u32;
        var position: u32 = 0;
        for (matrix.objectives, 0..) |*objective, i| {
            const root = std.math.cast(u32, objectives.value(i, 0).u64) orelse return error.InvalidResults;
            const start = position;
            while (position < owners.len and owners[position] == root) position += 1;
            objective.* = .{ .root = root, .maximize = objectives.value(i, 1).bool, .offset = objectives.value(i, 2).f64, .start = start, .end = position };
        }
        if (position != owners.len) return error.InvalidResults;
    }
    try matrix.validate(variables.len, roots.len);
    var alternatives: []SolverModel.Alternative = &.{};
    {
        var table = try r.relation("alternative");
        defer table.deinit(gpa);
        var stated = try r.relation("indicator_comparison");
        defer stated.deinit(gpa);
        // Stored relations are sorted by row ID, independently of the
        // alternative order (root, indicator, polarity).
        const comparisons = try ma.alloc(SolverModel.Alternative.Comparison, stated.row_count);
        const offsets = try gpa.alloc(?usize, if (stated.row_count == 0) 0 else matrix.lower.len);
        defer gpa.free(offsets);
        @memset(offsets, null);
        for (comparisons, 0..) |*cmp, i| {
            const row = std.math.cast(u32, stated.value(i, 0).u64) orelse return error.InvalidResults;
            if (row >= offsets.len or offsets[row] != null) return error.InvalidResults;
            offsets[row] = i;
            cmp.* = .{ .bound = stated.value(i, 1).f64, .upper = stated.value(i, 2).bool, .encoding = if (stated.value(i, 3).bool) .native else .big_m };
        }
        alternatives = try ma.alloc(SolverModel.Alternative, table.row_count);
        for (alternatives, 0..) |*alt, i| {
            alt.* = .{
                .root = std.math.cast(u32, table.value(i, 0).u64) orelse return error.InvalidResults,
                .indicator = std.math.cast(u32, table.value(i, 1).u64) orelse return error.InvalidResults,
                .active = table.value(i, 2).bool,
                .literal = table.value(i, 3).bool,
                .start = std.math.cast(u32, table.value(i, 4).u64) orelse return error.InvalidResults,
                .end = std.math.cast(u32, table.value(i, 5).u64) orelse return error.InvalidResults,
            };
            if (alt.root >= roots.len or alt.indicator >= variables.len or alt.start > alt.end or alt.end > matrix.lower.len) return error.InvalidResults;
            if (alt.literal != (alt.start == alt.end)) return error.InvalidResults;
            if (alt.literal) continue;
            if (alt.end > offsets.len) return error.InvalidResults;
            const start = offsets[alt.start] orelse return error.InvalidResults;
            for (alt.start..alt.end, start..) |row, offset| {
                if (offsets[row] != offset) return error.InvalidResults;
                offsets[row] = null;
            }
            alt.comparisons = comparisons[start..][0 .. alt.end - alt.start];
        }
    }
    var largest_big_m: @FieldType(SolverModel, "largest_big_m") = .{};
    {
        var table = try r.relation("largest_big_m");
        defer table.deinit(gpa);
        if (table.row_count == 1) largest_big_m = .{ .value = table.value(0, 0).f64, .root = std.math.cast(u32, table.value(0, 1).u64) orelse return error.InvalidResults };
    }
    return .{ .arena = model_arena, .variables = variables, .roots = roots, .matrix = matrix, .alternatives = alternatives, .largest_big_m = largest_big_m };
}

pub fn fromSnapshot(gpa: Allocator, db: *const DatabaseFile) !Loaded {
    var loaded: Loaded = undefined;
    loaded.arena = .init(gpa);
    errdefer loaded.arena.deinit();
    const a = loaded.arena.allocator();
    const result = &loaded.results;
    const r: Reader = .{ .gpa = gpa, .db = db };
    {
        var run = try r.relation("run");
        defer run.deinit(gpa);
        if (run.row_count != 1 or run.value(0, 0).u64 != format_version) return error.UnsupportedResultsFormat;
        result.solver = try a.dupe(u8, run.value(0, 1).string);
        result.solver_version = try a.dupe(u8, run.value(0, 2).string);
        result.status = std.math.cast(i32, run.value(0, 3).i64) orelse return error.InvalidResults;
        result.has_primal = run.value(0, 4).bool;
    }
    result.objective = if (try r.single(a, "objective_value")) |v| v.f64 else null;
    result.selected = if (try r.single(a, "selected")) |v| @fromBackingInt(std.math.cast(u32, v.u64) orelse return error.InvalidResults) else null;
    result.conflict_method = if (try r.single(a, "conflict_method")) |v| v.string else null;
    result.diagnosis_note = if (try r.single(a, "diagnosis_note")) |v| v.string else null;
    result.model = try readModel(gpa, db);
    errdefer result.model.deinit();
    const variables = result.model.variables;
    const matrix = result.model.matrix;

    {
        var table = try r.relation("conflict_root");
        defer table.deinit(gpa);
        result.conflict_roots = try a.dupe(u64, table.column(0).u64);
    }
    {
        var table = try r.relation("certificate");
        defer table.deinit(gpa);
        const pairs = try a.alloc(Results.Multiplier, table.row_count);
        for (pairs, 0..) |*pair, i| pair.* = .{ .row = table.value(i, 0).u64, .multiplier = table.value(i, 1).f64 };
        result.certificate = pairs;
    }
    {
        var table = try r.relation("solution");
        defer table.deinit(gpa);
        if (table.row_count != 0 and table.row_count != variables.len) return error.InvalidResults;
        result.values = try a.dupe(f64, table.column(1).f64);
    }
    result.reduced_costs = null;
    result.shadow_prices = null;
    if (db.find("sensitivity")) |entry| {
        var table = try db.load(gpa, entry);
        defer table.deinit(gpa);
        const reduced = try a.alloc(f64, variables.len);
        const prices = try a.alloc(f64, matrix.lower.len);
        for (0..table.row_count) |i| {
            const id: usize = @intCast(table.value(i, 1).u64);
            const target = if (std.mem.eql(u8, table.value(i, 0).string, "reduced_cost")) reduced else prices;
            if (id >= target.len) return error.InvalidResults;
            target[id] = table.value(i, 2).f64;
        }
        result.reduced_costs = reduced;
        result.shadow_prices = prices;
    }
    {
        var table = try r.relation("source_map");
        defer table.deinit(gpa);
        const entries = try a.alloc(source_map.Entry, table.row_count);
        for (entries, 0..) |*entry, i| entry.* = .{ .declaration = @intCast(table.value(i, 0).u64), .json = try a.dupe(u8, table.value(i, 1).string) };
        result.sources = entries;
    }
    {
        result.warnings = &.{};
        if (db.find("solver_warning") != null) {
            var table = try r.relation("solver_warning");
            defer table.deinit(gpa);
            if (!std.mem.eql(types.Type, table.schema, &.{ .u64, .u64, .string, .string, .u64 })) return error.InvalidResults;
            const warnings = try a.alloc(Solver.Warnings.Entry, table.row_count);
            for (warnings, 0..) |*entry, i| {
                if (table.value(i, 0).u64 != i) return error.InvalidResults;
                entry.* = .{
                    .round = std.math.cast(u32, table.value(i, 1).u64) orelse return error.InvalidResults,
                    .category = try a.dupe(u8, table.value(i, 2).string),
                    .message = try a.dupe(u8, table.value(i, 3).string),
                    .occurrences = table.value(i, 4).u64,
                };
            }
            result.warnings = warnings;
        }
        var metrics: std.ArrayList(Results.Metric) = .empty;
        var quality = try r.relation("solve_quality");
        defer quality.deinit(gpa);
        for (0..quality.row_count) |i| try metrics.append(a, .{ .name = try a.dupe(u8, quality.value(i, 0).string), .value = quality.value(i, 1).f64 });
        var work = try r.relation("solver_work");
        defer work.deinit(gpa);
        for (0..work.row_count) |i| try metrics.append(a, .{ .name = try a.dupe(u8, work.value(i, 0).string), .value = @floatFromInt(work.value(i, 1).i64) });
        result.metrics = metrics.items;
    }
    return loaded;
}

/// Decision and root identities (declaration names and typed keys), owned by
/// `ma`, with variable bounds.
fn identities(r: Reader, ma: Allocator) !struct { variables: []SolverModel.Variable, roots: []SolverModel.Root } {
    const gpa = r.gpa;
    const db = r.db;
    var names: std.AutoHashMapUnmanaged(u64, []const u8) = .empty;
    defer names.deinit(gpa);
    {
        var declarations = try r.relation("declaration");
        defer declarations.deinit(gpa);
        for (0..declarations.row_count) |i| try names.put(gpa, declarations.value(i, 0).u64, try ma.dupe(u8, declarations.value(i, 1).string));
    }
    var variables: []SolverModel.Variable = undefined;
    {
        var table = try r.relation("variable");
        defer table.deinit(gpa);
        variables = try ma.alloc(SolverModel.Variable, table.row_count);
        for (variables, 0..) |*v, i| {
            if (table.value(i, 0).u64 != i) return error.InvalidResults;
            const declaration = std.math.cast(Air.RelationId, table.value(i, 1).u64) orelse return error.InvalidResults;
            v.* = .{
                .id = std.math.cast(u32, i) orelse return error.InvalidResults,
                .declaration = declaration,
                .keys = &.{},
                .column = std.math.cast(u32, table.value(i, 2).u64) orelse return error.InvalidResults,
                .name = names.get(declaration) orelse return error.InvalidResults,
                .kind = std.meta.stringToEnum(Air.DecisionType, table.value(i, 3).string) orelse return error.InvalidResults,
                .lower = -std.math.inf(f64),
                .upper = std.math.inf(f64),
                .origin = std.meta.stringToEnum(@FieldType(SolverModel.Variable, "origin"), table.value(i, 4).string) orelse return error.InvalidResults,
            };
        }
        try r.bounds("variable_lower", variables, "lower");
        try r.bounds("variable_upper", variables, "upper");
    }
    var roots: []SolverModel.Root = undefined;
    {
        var table = try r.relation("root");
        defer table.deinit(gpa);
        roots = try ma.alloc(SolverModel.Root, table.row_count);
        for (roots, 0..) |*root, i| {
            if (table.value(i, 0).u64 != i) return error.InvalidResults;
            const declaration = std.math.cast(Air.RelationId, table.value(i, 1).u64) orelse return error.InvalidResults;
            root.* = .{
                .declaration = declaration,
                .keys = &.{},
                .name = names.get(declaration) orelse return error.InvalidResults,
                .root = std.math.cast(u32, i) orelse return error.InvalidResults,
                .kind = std.meta.stringToEnum(@FieldType(SolverModel.Root, "kind"), table.value(i, 2).string) orelse return error.InvalidResults,
            };
        }
    }
    for (db.entries) |*entry| {
        const variable_keys = std.mem.startsWith(u8, entry.name, "variable_keys/");
        if (!variable_keys and !std.mem.startsWith(u8, entry.name, "root_keys/")) continue;
        var table = try db.load(gpa, entry);
        defer table.deinit(gpa);
        const width = table.schema.len - 1;
        for (0..table.row_count) |i| {
            const id = table.value(i, 0).u64;
            const values = try ma.alloc(types.Value, width);
            for (values, 1..) |*value, col| value.* = switch (table.value(i, col)) {
                .string => |text| .{ .string = try ma.dupe(u8, text) },
                else => |v| v,
            };
            if (variable_keys) {
                if (id >= variables.len) return error.InvalidResults;
                variables[@intCast(id)].keys = values;
            } else {
                if (id >= roots.len) return error.InvalidResults;
                roots[@intCast(id)].keys = values;
            }
        }
    }
    return .{ .variables = variables, .roots = roots };
}

const Reader = struct {
    gpa: Allocator,
    db: *const DatabaseFile,

    fn relation(r: Reader, name: []const u8) !Relation {
        const entry = r.db.find(name) orelse return error.InvalidResults;
        return r.db.load(r.gpa, entry);
    }

    /// The value of a zero-or-one-row, one-column relation. Strings are copied.
    fn single(r: Reader, a: Allocator, name: []const u8) !?types.Value {
        var table = try r.relation(name);
        defer table.deinit(r.gpa);
        if (table.row_count > 1) return error.InvalidResults;
        if (table.row_count == 0) return null;
        return switch (table.value(0, 0)) {
            .string => |text| .{ .string = try a.dupe(u8, text) },
            else => |v| v,
        };
    }

    fn bounds(r: Reader, name: []const u8, variables: []SolverModel.Variable, comptime field: []const u8) !void {
        var table = try r.relation(name);
        defer table.deinit(r.gpa);
        for (0..table.row_count) |i| {
            const id = table.value(i, 0).u64;
            if (id >= variables.len) return error.InvalidResults;
            @field(variables[@intCast(id)], field) = table.value(i, 1).f64;
        }
    }

    fn values(r: Reader, name: []const u8, target: []f64) !void {
        var table = try r.relation(name);
        defer table.deinit(r.gpa);
        for (0..table.row_count) |i| {
            const id = table.value(i, 0).u64;
            if (id >= target.len) return error.InvalidResults;
            target[@intCast(id)] = table.value(i, 1).f64;
        }
    }
};

test "results round-trip the solver model and the solve, as fromRun gives them" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tree = try Ast.parse(gpa,
        \\use std::{sum};
        \\define route { ("a", 1, 2.5); ("a", 2, 4.0); ("b", 1, 1.0) }
        \\define source { "a"; "b" }
        \\choose ship(s: string, t: i64) -> (n: integer, on: binary) { (s, t, _) in route and n >= 0 }
        \\require cap { forall s in source { exists total { total = sum { n for t, n where (s, t, n, _) in ship } and total <= 10 } } }
        \\require link { forall s, t where (s, t, _) in route { exists n, o { (s, t, n, o) in ship and n <= 10.0 * o } } }
        \\require batch { forall s, t where (s, t, _) in route { exists n, o { (s, t, n, o) in ship and (o <= 0 or (n >= 2 and n <= 4)) } } }
        \\minimize cost { sum { p * n + o for s, t, p, n, o where (s, t, p) in route and (s, t, n, o) in ship } }
    );
    defer tree.deinit(gpa);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    var state = try Database.init(gpa, &plan);
    defer state.deinit(gpa);
    var grounding = try Grounding.init(gpa);
    defer grounding.deinit();
    try Evaluator.execute(gpa, &plan, &state, .{ .grounding = &grounding });
    var model = try model_builder.buildFor(gpa, &plan, &state, &grounding, .{}, .{ .native_from = 5 });
    defer model.deinit();

    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var directory: [4096]u8 = undefined;
    const len = try tmp.dir.realPath(io, &directory);
    const path = try std.fmt.allocPrint(gpa, "{s}/results.db", .{directory[0..len]});
    defer gpa.free(path);
    const values = try gpa.alloc(f64, model.variables.len);
    defer gpa.free(values);
    for (values, 0..) |*v, i| v.* = @floatFromInt(i);
    const affected = try gpa.alloc(bool, model.roots.len);
    defer gpa.free(affected);
    @memset(affected, false);
    affected[0] = true;
    try save(gpa, io, path, .{
        .model = &model,
        .selected = @fromBackingInt(@as(u32, @intCast(model.roots.len - 1))),
        .result = .{ .status = 7, .has_primal = true, .objective = 12.5, .best_bound = 12.0, .work = .{ .simplex_iterations = 3 } },
        .values = values,
        .sources = &.{.{ .declaration = 1, .json = "{}" }},
        .metrics = &.{.{ .name = "verification_violations", .value = 0.5 }},
    });
    var loaded = try load(gpa, io, path);
    defer loaded.deinit();
    var found_metric = false;
    for (loaded.results.metrics) |metric| found_metric = found_metric or (std.mem.eql(u8, metric.name, "verification_violations") and metric.value == 0.5);
    try std.testing.expect(found_metric);

    try std.testing.expectEqual(@as(i32, 7), loaded.results.status);
    try std.testing.expectEqual(@as(?f64, 12.5), loaded.results.objective);
    try std.testing.expectEqual(@as(u64, model.roots.len - 1), @backingInt(loaded.results.selected.?));
    try std.testing.expectEqualSlices(f64, values, loaded.results.values);
    try std.testing.expectEqual(@as(usize, 1), loaded.results.sources.len);
    const m = model.matrix;
    const l = loaded.results.model.matrix;
    try std.testing.expectEqual(model.variables.len, loaded.results.model.variables.len);
    for (model.variables, loaded.results.model.variables) |expected, actual| {
        try std.testing.expectEqualDeep(expected.keys, actual.keys);
        try std.testing.expectEqualStrings(expected.name, actual.name);
        try std.testing.expectEqual(expected.kind, actual.kind);
        try std.testing.expectEqual(expected.lower, actual.lower);
        try std.testing.expectEqual(expected.upper, actual.upper);
        try std.testing.expectEqual(expected.column, actual.column);
    }
    for (model.roots, loaded.results.model.roots) |expected, actual| {
        try std.testing.expectEqualDeep(expected.keys, actual.keys);
        try std.testing.expectEqual(expected.kind, actual.kind);
    }
    inline for (.{ "lower", "upper", "values", "objective_values" }) |field| try std.testing.expectEqualSlices(f64, @field(m, field), @field(l, field));
    inline for (.{ "starts", "columns", "roots", "objective_columns" }) |field| try std.testing.expectEqualSlices(u32, @field(m, field), @field(l, field));
    try std.testing.expectEqualDeep(m.objectives, l.objectives);
    var native = false;
    var big_m = false;
    for (model.alternatives) |alt| for (alt.comparisons) |cmp| {
        native = native or cmp.encoding == .native;
        big_m = big_m or cmp.encoding == .big_m;
    };
    try std.testing.expect(native and big_m);
    try std.testing.expectEqualDeep(model.alternatives, loaded.results.model.alternatives);

    // `fromRun` gives what `load` reads back, for a solved run and for an
    // infeasible one with a diagnosis.
    var arena: std.heap.ArenaAllocator = .init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const certificate = try a.alloc(f64, model.matrix.lower.len);
    @memset(certificate, 0);
    certificate[certificate.len - 1] = -2.5;
    const runs = [_]Run{
        .{
            .model = &model,
            .selected = @fromBackingInt(@as(u32, @intCast(model.roots.len - 1))),
            .result = .{ .status = 7, .has_primal = true, .objective = 12.5, .best_bound = 12.0, .work = .{ .simplex_iterations = 3 } },
            .values = values,
            .sources = &.{ .{ .declaration = 2, .json = "{}" }, .{ .declaration = 1, .json = "{}" } },
            .metrics = &.{ .{ .name = "verification_violations", .value = 0.5 }, .{ .name = "a", .value = 1 }, .{ .name = "a", .value = 1 } },
        },
        .{
            .model = &model,
            .selected = null,
            .result = .{ .status = 8, .has_primal = false, .objective = null, .backend = .{ .name = "HiGHS", .version = "1" } },
            .values = &.{},
            .diagnosis = .{ .method = "lp_certificate", .affected = affected, .certificate = certificate, .note = "why" },
        },
    };
    var rendered: std.Io.Writer.Allocating = .init(a);
    for (runs) |run| {
        try save(gpa, io, path, run);
        var reread = try load(gpa, io, path);
        defer reread.deinit();
        var expected: std.Io.Writer.Allocating = .init(a);
        try renderResults(&expected.writer, &reread.results);
        const direct = try fromRun(a, run);
        try renderResults(&rendered.writer, &direct);
        try std.testing.expectEqualStrings(expected.written(), rendered.written()[rendered.written().len - expected.written().len ..]);
    }
    try snaptest.snap(@src(),
        \\solver unknown , status 7, primal true, objective 12.5, selected 8
        \\conflict null (null), roots {  }
        \\values { 0, 1, 2, 3, 4, 5 }, duals false
        \\source 1: {}
        \\source 2: {}
        \\metric a = 1
        \\metric best_bound = 12
        \\metric verification_violations = 0.5
        \\metric simplex_iterations = 3
        \\model: 6 variables, 9 roots, 11 rows
        \\solver HiGHS 1, status 8, primal false, objective null, selected null
        \\conflict lp_certificate (why), roots { 0 }
        \\multiplier row 10: -2.5
        \\values {  }, duals false
        \\model: 6 variables, 9 roots, 11 rows
        \\
    ).diff(rendered.written());
}

/// What a Results holds besides the model's rows, for comparing `fromRun`
/// with `load`.
fn renderResults(w: *std.Io.Writer, r: *const Results) !void {
    try w.print("solver {s} {s}, status {d}, primal {}, objective {?d}, selected {?d}\n", .{ r.solver, r.solver_version, r.status, r.has_primal, r.objective, if (r.selected) |root| @backingInt(root) else null });
    try w.print("conflict {?s} ({?s}), roots {any}\n", .{ r.conflict_method, r.diagnosis_note, r.conflict_roots });
    for (r.certificate) |pair| try w.print("multiplier row {d}: {d}\n", .{ pair.row, pair.multiplier });
    try w.print("values {any}, duals {}\n", .{ r.values, r.reduced_costs != null and r.shadow_prices != null });
    for (r.sources) |entry| try w.print("source {d}: {s}\n", .{ entry.declaration, entry.json });
    for (r.metrics) |metric| try w.print("metric {s} = {d}\n", .{ metric.name, metric.value });
    try w.print("model: {d} variables, {d} roots, {d} rows\n", .{ r.model.variables.len, r.model.roots.len, r.model.matrix.lower.len });
}
