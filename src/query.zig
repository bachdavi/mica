//! Evaluate Mica over a run: its results (see `storage/run_results.zig`) and
//! input snapshot, read from the project database
//! (`run`) or held in memory (`evaluate`): the model's `output`
//! declarations after `mica run`, and `mica query`.
//!
//! The saved model is analyzed inside `module model { ... }` together
//! with a generated Mica prelude and the query. The prelude defines
//! decision relations and `solution::` relations over typed views of the run:
//! relations computed from the loaded results, scanned as external tables
//! named `mica.run.<view>`. The combined program is planned and
//! evaluated like a model; the model's external tables are read from the
//! input snapshot.
//!
//! Lifetimes: everything lives in one arena released on return, except the
//! evaluation state, owned by `Grounded` until its `deinit`.
const std = @import("std");
const assert = std.debug.assert;
const Ast = @import("language/Ast.zig");
const Air = @import("language/Air.zig");
const Catalog = @import("language/Catalog.zig");
const Plan = @import("planning/Plan.zig");
const types = @import("types.zig");
const Relation = @import("storage/Relation.zig");
const DatabaseFile = @import("storage/DatabaseFile.zig");
const run_results = @import("storage/run_results.zig");
const external = @import("connector/external.zig");
const SolverModel = @import("solver/Model.zig");
const optimize = @import("language/optimize.zig");
const Solver = @import("solver/Solver.zig");
const backend = @import("solver/backend.zig");
const diagnosis = @import("solver/diagnosis.zig");
const Iis = @import("solver/Iis.zig");
const verify = @import("solver/verify.zig");
const Database = @import("evaluation/Database.zig");
const Evaluator = @import("evaluation/evaluator.zig");
const undefined_rows = @import("evaluation/undefined.zig");
const Grounding = @import("evaluation/Grounding.zig");
const model_build = @import("evaluation/model.zig");
const SourceDiagnostic = @import("diagnostics/source.zig");
const saved_names = @import("diagnostics/saved_names.zig");
const Report = @import("diagnostics/Report.zig");
const progress = @import("diagnostics/progress.zig");
const text_table = @import("text_table.zig");
const Allocator = std.mem.Allocator;
const Value = types.Value;

pub const Request = struct {
    /// Evaluate only these model outputs for a saved-run explanation. Unlike
    /// normal post-solve reporting this must not run unrelated expectations.
    probe_outputs: ?[]const []const u8 = null,
    /// Allows a probe to distinguish undefined operations from missing facts.
    undefined_count: ?*u64 = null,
    relation_sink: ?RelationSink = null,
    /// On-demand solver diagnostics (`solution::iis`); null uses the backend
    /// that solved the run.
    diagnostics: ?Solver.Diagnostics = null,
    /// Model source saved with the run, and the path used in its diagnostics.
    model: [:0]const u8,
    model_path: []const u8 = "model.mica",
    query: []const u8 = "",
    query_path: []const u8 = "query",
    format: Format = .table,
    color: bool = false,
    mode: Mode = .query,
    /// Continue exploring after the overview, borrowing the prepared catalog.
    interactive: ?struct {
        context: *const anyopaque,
        run: *const fn (*const anyopaque, Explorer) anyerror!void,
    } = null,
    /// `.outputs` mode also writes each output to `<dir>/<title>.csv`, with
    /// `.` for `::` in the title.
    output_dir: ?[]const u8 = null,
    /// Renders diagnostics located in the model; null renders them against
    /// `model` as one file named `model_path`.
    model_diagnostics: ?ModelDiagnostics = null,
    /// Model-relative start offsets of the operations grounding already
    /// reported for this run, which are not reported again.
    reported: []const usize = &.{},
};

/// Model-relative byte offsets; `note` marks a secondary location.
pub const ModelDiagnostics = struct {
    context: *const anyopaque,
    render: *const fn (context: *const anyopaque, err: *std.Io.Writer, start: usize, end: usize, message: []const u8, kind: Kind, color: bool) anyerror!void,
    pub const Kind = enum { err, note, warning };
};

const view_prefix = "run://";

/// Select a snapshot by ID, or use the latest published run in the file.
pub const Saved = struct {
    results: []const u8,
    id: ?u64 = null,
    baseline: ?[]const u8 = null,
    baseline_id: ?u64 = null,
};

/// A run to evaluate; everything is borrowed for the evaluation.
pub const Run = struct {
    results: *const run_results.Results,
    /// Null for a run without external sources, whose model reads none.
    inputs: ?*const DatabaseFile,
    /// An earlier run for `solution::domainChange`.
    baseline: ?*const run_results.Results = null,
};

/// `evaluate` over the saved run `saved`.
pub fn run(gpa: Allocator, io: std.Io, saved: Saved, request: Request, out: *std.Io.Writer, err: *std.Io.Writer) !bool {
    var db = try DatabaseFile.openRun(gpa, io, saved.results, saved.id);
    defer db.deinit();
    var earlier = if (saved.baseline != null or saved.baseline_id != null)
        try DatabaseFile.openRun(gpa, io, saved.baseline orelse saved.results, saved.baseline_id)
    else
        null;
    defer if (earlier) |*file| file.deinit();
    return runSnapshot(gpa, io, &db, if (earlier) |*file| file else null, request, out, err);
}

/// Both inputs and results belong to the selected immutable catalog.
pub fn runSnapshot(gpa: Allocator, io: std.Io, db: *const DatabaseFile, earlier: ?*const DatabaseFile, request: Request, out: *std.Io.Writer, err: *std.Io.Writer) !bool {
    var loaded = try run_results.fromSnapshot(gpa, db);
    defer loaded.deinit();
    var baseline: ?run_results.Loaded = if (earlier) |file| try run_results.fromSnapshot(gpa, file) else null;
    defer if (baseline) |*b| b.deinit();
    return evaluate(gpa, io, .{
        .results = &loaded.results,
        .inputs = db,
        .baseline = if (baseline) |*b| &b.results else null,
    }, request, out, err);
}

/// Returns false after printing diagnostics for an invalid model or query.
pub fn evaluate(gpa: Allocator, io: std.Io, evaluated: Run, request: Request, out: *std.Io.Writer, err: *std.Io.Writer) !bool {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    const loaded = evaluated.results;
    var views: Views = .{ .a = a };
    var catalog_state: QueryCatalog = .{ .inputs = .{ .snapshot = evaluated.inputs }, .views = &views };

    // Phase 1: the saved model alone names the decision and requirement views.
    var model_tree = try Ast.parse(gpa, request.model);
    defer model_tree.deinit(gpa);
    var bounded: std.StringHashMapUnmanaged(void) = .empty;
    // Reuse grounding's domain proofs, with tighter arithmetic bounds now
    // that the actual assignment and materialized inputs are available.
    const bounded_solution = request.mode == .outputs and loaded.has_primal and for (loaded.values) |value| {
        if (!(@abs(value) <= Air.input_limit)) break false;
    } else true;
    if (bounded_solution) {
        if (evaluated.inputs) |db| for (db.entries) |entry| {
            const name = std.mem.cutPrefix(u8, entry.name, "derived/") orelse continue;
            if ((entry.max_abs orelse continue) <= Air.input_limit) try bounded.put(a, name, {});
        };
    }
    var model_air = try Air.analyzeWithOptions(gpa, &model_tree, .{
        .catalog = catalog_state.catalog(),
        .optimize = request.mode == .outputs,
        .bounded_inputs = if (bounded_solution) &bounded else null,
    });
    defer model_air.deinit();
    if (model_tree.errors.items.len != 0 or model_air.diagnostics.len != 0) {
        try err.print("{s}: the saved model no longer analyzes against its input snapshot:\n", .{request.model_path});
        for (model_air.diagnostics) |diagnostic| try SourceDiagnostic.renderDiagnostic(err, request.model_path, request.model, diagnostic, request.color);
        return false;
    }

    var builder: Builder = .{ .a = a, .views = &views, .loaded = loaded, .model = &model_air, .source = request.model };
    try builder.build(evaluated.baseline);
    const session: Session = .{
        .gpa = gpa,
        .model_tree = &model_tree,
        .a = a,
        .request = request,
        .catalog = catalog_state.catalog(),
        .views = &views,
        .builder = &builder,
        .inputs = evaluated.inputs,
        .prelude = builder.prelude.written(),
        .loaded = loaded,
        .after_solve = if (request.mode == .outputs) model_air.after_solve else &.{},
    };

    var info = runInfo(loaded);
    info.has_baseline = evaluated.baseline != null;
    var explorer: Explorer = .{ .session = session, .info = info, .io = io, .out = out, .err = err };
    switch (request.mode) {
        .query, .outputs, .projection, .value => return explorer.submit(a, request.mode, request.query),
        else => {},
    }
    var base = (try session.analyze("", request.query_path, err)) orelse return false;
    defer base.deinit(gpa);
    explorer.relations = try catalog(a, &base.air, &model_air, builder.entries.items);
    if (!try explorer.submit(a, request.mode, "")) return false;
    if (request.interactive) |editor| {
        try out.flush();
        try editor.run(editor.context, explorer);
    }
    return true;
}

/// The analyzed model, prelude, catalog and lazily populated views live for
/// the whole exploration. Each submission owns its analysis and row buffers.
pub const Explorer = struct {
    session: Session,
    info: RunInfo,
    relations: []const Listed = &.{},
    io: std.Io,
    out: *std.Io.Writer,
    err: *std.Io.Writer,

    pub fn submit(self: Explorer, scratch: Allocator, mode: Mode, text: []const u8) !bool {
        var session = self.session;
        session.a = scratch;
        session.request.mode = mode;
        session.request.query = text;
        return switch (mode) {
            .projection, .value => self.read(scratch, "", text, if (mode == .projection) .projection else .value),
            .query, .outputs => executeQuery(session, self.io, self.out, self.err, null),
            .overview => overview(session, session.builder, self.info, self.relations, self.out),
            .show => |names| show(session, self.info, self.relations, names, self.out, self.err),
            .list => |prefixes| listRelations(session, self.info, self.relations, prefixes, self.out, self.err),
            .describe => |name| describe(session, self.info, self.relations, name, self.out, self.err),
        };
    }

    /// Validate the whole proposed session before the editor commits an edit.
    /// No planning, grounding or evaluation is needed to check definitions.
    pub fn check(self: Explorer, scratch: Allocator, source: []const u8) !bool {
        var session = self.session;
        session.a = scratch;
        var analyzed = (try session.analyze(source, "query", self.err)) orelse return false;
        analyzed.deinit(session.gpa);
        return true;
    }

    /// A bare `for` already supplies the output's columns. A scalar or
    /// predicate occupies one column named `value`.
    pub fn read(self: Explorer, scratch: Allocator, definitions: []const u8, text: []const u8, kind: enum { table, projection, value }) !bool {
        var session = self.session;
        session.a = scratch;
        session.request.mode = .query;
        if (kind == .table) {
            session.request.query = definitions;
            return executeQuery(session, self.io, self.out, self.err, text);
        }
        const name = try freshName(scratch, try std.mem.concat(scratch, u8, &.{ definitions, text }), "micaResult");
        const source = try std.fmt.allocPrint(scratch, "{s}output {s} {{ {s}{s}\n}}", .{ definitions, name, if (kind == .value) "value: " else "", text });
        session.expression = .{ .start = source.len - text.len - 2, .text = text, .name = name };
        session.request.query = source;
        return executeQuery(session, self.io, self.out, self.err, null);
    }
};

fn executeQuery(session: Session, io: std.Io, out: *std.Io.Writer, err: *std.Io.Writer, local: ?[]const u8) !bool {
    const a = session.a;
    const gpa = session.gpa;
    const request = session.request;
    const loaded = session.loaded;
    const in_query = request.mode == .query;
    var analyzed = (try session.analyze(if (in_query) request.query else "", request.query_path, err)) orelse return false;
    defer analyzed.deinit(gpa);
    const available: []const Output = if (local) |name| blk: {
        for (analyzed.air.relations, 0..) |relation, i| {
            if (!std.mem.eql(u8, name, relation.name)) continue;
            const id: Air.RelationId = @intCast(i);
            break :blk &.{.{ .relation = id, .title = name, .columns = try analyzed.air.columnNames(a, id), .types = relation.columns }};
        }
        try err.print("No session relation named `{s}`.\n", .{name});
        return false;
    } else blk: {
        const declared = try outputRelations(a, &analyzed.air, in_query);
        if (session.expression != null and declared.len == 1) declared[0].title = "result";
        break :blk declared;
    };
    const outputs = if (request.probe_outputs) |names| blk: {
        const selected = try a.alloc(Output, names.len);
        for (names, selected) |name, *slot| {
            for (available) |candidate| {
                if (!std.mem.eql(u8, candidate.title, name)) continue;
                slot.* = candidate;
                break;
            } else return error.UnknownProbe;
        }
        break :blk selected;
    } else available;
    if (request.probe_outputs != null and !loaded.has_primal) {
        const reads = try decisionReaders(a, &analyzed.air, session.builder.model);
        for (outputs) |output| if (reads[output.relation]) return error.NoAssignment;
    }
    const expectations = if (request.probe_outputs != null) &.{} else try expectationRelations(a, &analyzed.air, session.builder.model, loaded.has_primal);
    if (outputs.len == 0 and expectations.len == 0) {
        if (!in_query) return true;
        try err.writeAll("The expression must declare an output, e.g. `output shipped { for (w, s) in model::ship { w, s, units: model::ship[w, s] } }`.\n");
        return false;
    }
    if (request.format == .csv and outputs.len > 1) {
        try err.writeAll("--csv prints a single table; declare one output.\n");
        return false;
    }
    // Errors of the evaluation are collected here and written after the
    // tables, the last thing a reader sees.
    var errors: std.Io.Writer.Allocating = .init(a);
    var grounded = (try session.ground(&analyzed, outputs, expectations, &errors.writer)) orelse {
        try err.writeAll(errors.written());
        return false;
    };
    defer grounded.deinit(gpa);
    for (outputs, 0..) |output, i| {
        if (request.relation_sink) |sink| {
            try sink.accept(sink.context, output, grounded.relation(output));
        } else _ = try print(a, out, request.format, output, grounded.relation(output), i, !in_query or outputs.len > 1, null);
    }
    // Operations without a result for some rows
    // (`evaluation/undefined.zig`) are errors that fail `.query` and
    // `.outputs` after their tables are printed.
    const complete = grounded.undefined_rows == 0;
    if (request.undefined_count) |count| count.* = grounded.undefined_rows;
    if (!complete and request.undefined_count == null) try errors.writer.writeAll("Rows are missing above: operations without a result are errors; guard them (e.g. `c != 0.0 and r = l / c`).\n");
    const held = try session.reportExpectations(&analyzed, &grounded, expectations, &errors.writer);
    if (errors.written().len != 0) {
        // A blank line ends the tables; CSV and JSON lines have none.
        if (request.relation_sink == null and outputs.len != 0 and request.format == .table) try out.writeByte('\n');
        try out.flush();
        try err.writeAll(errors.written());
    }
    if (request.output_dir) |path| if (outputs.len != 0) {
        var dir = try std.Io.Dir.cwd().createDirPathOpen(io, path, .{});
        defer dir.close(io);
        for (outputs) |output| {
            var csv: std.Io.Writer.Allocating = .init(a);
            _ = try print(a, &csv.writer, .csv, output, grounded.relation(output), 0, false, null);
            const file = try std.mem.replaceOwned(u8, a, output.title, "::", ".");
            try dir.writeFile(io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}.csv", .{file}), .data = csv.written() });
        }
    };
    return complete and held;
}

/// Analyzes the model's outputs, and its expectations that hold after
/// solving, before a run exists, against the project's sources (`live`) and
/// a run without rows. Returns the external sources the
/// outputs read, allocated in `owned`, for the run to snapshot; null after
/// printing diagnostics. Only `model`, `model_path`, `model_diagnostics`,
/// and `color` of `request` are used.
pub fn checkOutputs(gpa: Allocator, owned: Allocator, request: Request, live: Catalog, err: *std.Io.Writer) !?[]const Air.ExternalSource {
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    const a = arena_state.allocator();
    var views: Views = .{ .a = a };
    var catalog_state: QueryCatalog = .{ .inputs = .{ .live = live }, .views = &views };
    var model_tree = try Ast.parse(gpa, request.model);
    defer model_tree.deinit(gpa);
    var model_air = try Air.analyzeWithOptions(gpa, &model_tree, .{ .catalog = catalog_state.catalog(), .optimize = true });
    defer model_air.deinit();
    // The caller analyzed the model against the same sources.
    assert(model_tree.errors.items.len == 0 and model_air.diagnostics.len == 0);
    var empty = emptyRun();
    var builder: Builder = .{ .a = a, .views = &views, .loaded = &empty, .model = &model_air, .source = request.model };
    try builder.build(null);
    const session: Session = .{ .gpa = gpa, .a = a, .request = request, .model_tree = &model_tree, .catalog = catalog_state.catalog(), .views = &views, .builder = &builder, .inputs = null, .prelude = builder.prelude.written(), .loaded = &empty, .after_solve = model_air.after_solve };
    var analyzed = (try session.analyze("", request.query_path, err)) orelse return null;
    defer analyzed.deinit(gpa);
    const outputs = try outputRelations(a, &analyzed.air, false);
    // Snapshot inputs for either solve outcome.
    const expectations = try expectationRelations(a, &analyzed.air, &model_air, true);
    if (outputs.len == 0 and expectations.len == 0) return &.{};
    try analyzed.air.retainReachable(gpa, try groundedRoots(a, &analyzed.air, outputs, expectations));
    var sources: std.ArrayList(Air.ExternalSource) = .empty;
    // Table names and columns point into `analyzed`, freed on return.
    for (try optimize.externalSources(owned, &analyzed.air)) |source| {
        if (std.mem.startsWith(u8, source.table, view_prefix)) continue;
        try sources.append(owned, .{ .table = try owned.dupe(u8, source.table), .width = source.width, .columns = try owned.dupe(u32, source.columns), .types = source.types });
    }
    return sources.items;
}

/// A run without a model, solution, or diagnosis, so `Builder.build` can
/// declare every view before solving. Only its slices and scalars are read:
/// `model.arena` and `model.matrix` stay undefined.
fn emptyRun() run_results.Results {
    return .{
        .model = .{ .arena = undefined, .variables = &.{}, .roots = &.{}, .matrix = undefined },
        .solver = "",
        .solver_version = "",
        .status = 0,
        .has_primal = false,
        .objective = null,
        .selected = null,
        .conflict_method = null,
        .diagnosis_note = null,
        .conflict_roots = &.{},
        .certificate = &.{},
        .values = &.{},
        .reduced_costs = null,
        .shadow_prices = null,
        .sources = &.{},
        .metrics = &.{},
    };
}

fn runInfo(loaded: *const run_results.Results) RunInfo {
    const name: ?[]const u8 = if (loaded.selected) |root| loaded.model.getRoot(root).name else null;
    return .{
        .status = Solver.statusName(loaded.status),
        .has_primal = loaded.has_primal,
        .has_duals = loaded.reduced_costs != null,
        .objective = if (loaded.objective) |v| if (std.math.isFinite(v)) v else null else null,
        .objective_name = name,
        .conflict_method = loaded.conflict_method,
        .diagnosis_note = loaded.diagnosis_note,
    };
}

// ---- views ---------------------------------------------------------------

/// A typed, named table the prelude scans as `@"run://<name>"`, by position.
const View = struct {
    name: []const u8,
    columns: []const []const u8,
    types: []const types.Type,
    /// Read through `Builder.rows`, which computes them first unless `fill`
    /// is `.given`.
    rows: std.ArrayList([]const Value) = .empty,
    fill: Fill,
    filled: bool = false,
};

/// How `Builder.rows` computes a view's rows on first use.
const Fill = union(enum) {
    /// Rows are added when the view is declared, or by
    /// `Session.fillComputed`.
    given,
    constant,
    empty_requirement,
    invalid_decision,
    violations,
    verification_failures,
    indicators,
    checks,
    source,
    domain_change,
    declared: Declared,
};

/// One view of a decision or requirement declaration (`Builder.declarations`).
const Declared = struct {
    relation: Air.RelationId,
    part: enum { value, reduced_cost, contribution, bound, status, comparison, term, limit, shadow_price, in_conflict },
};

const Views = struct {
    a: Allocator,
    list: std.ArrayList(*View) = .empty,

    fn add(views: *Views, name: []const u8, columns: []const []const u8, column_types: []const types.Type, fill: Fill) !*View {
        assert(columns.len == column_types.len);
        const view = try views.a.create(View);
        view.* = .{ .name = name, .columns = columns, .types = column_types, .fill = fill };
        try views.list.append(views.a, view);
        return view;
    }

    fn find(views: *const Views, name: []const u8) ?*View {
        for (views.list.items) |view| if (std.mem.eql(u8, view.name, name)) return view;
        return null;
    }

    fn row(views: *Views, view: *View, values: []const Value) !void {
        assert(values.len == view.columns.len);
        try view.rows.append(views.a, try views.a.dupe(Value, values));
    }

    /// Appends the leading value, keys and values of each row; a missing
    /// value (null) drops the row, as the prelude's scan would reject it.
    fn keyedRows(views: *Views, view: *View, keyed: []const KeyedRow) !void {
        try view.rows.ensureUnusedCapacity(views.a, keyed.len);
        const tuple = try views.a.alloc(Value, view.columns.len);
        rows: for (keyed) |keyed_row| {
            var width: usize = 0;
            if (keyed_row.leading) |l| {
                tuple[width] = l;
                width += 1;
            }
            @memcpy(tuple[width..][0..keyed_row.keys.len], keyed_row.keys);
            width += keyed_row.keys.len;
            for (keyed_row.values) |value| {
                tuple[width] = value orelse continue :rows;
                width += 1;
            }
            assert(width == tuple.len);
            try views.row(view, tuple);
        }
    }
};

/// A prefix for generated declarations that cannot shadow a model name.
pub fn freshName(a: Allocator, source: []const u8, base: []const u8) ![]const u8 {
    var name = base;
    var i: usize = 0;
    while (std.mem.indexOf(u8, source, name) != null) : (i += 1)
        name = try std.fmt.allocPrint(a, "{s}{d}_", .{ base, i });
    return name;
}

pub fn snapshotCatalog(a: Allocator, db: *const DatabaseFile) !Catalog {
    const views = try a.create(Views);
    views.* = .{ .a = a };
    const state = try a.create(QueryCatalog);
    state.* = .{ .inputs = .{ .snapshot = db }, .views = views };
    return state.catalog();
}

/// Shapes of the input snapshot's sources (entries named by
/// `external.entryName`) and of the views. A snapshot holds only the columns
/// the model read; other columns are `missing`.
const QueryCatalog = struct {
    inputs: union(enum) {
        /// The run's input snapshot; null for a run without external sources.
        snapshot: ?*const DatabaseFile,
        /// The project's sources, before a run exists (`checkOutputs`).
        live: Catalog,
    },
    views: *const Views,

    fn catalog(self: *QueryCatalog) Catalog {
        return .{ .context = self, .lookup = lookup };
    }

    fn lookup(context: *anyopaque, scratch: Allocator, table: []const u8) Allocator.Error!Catalog.Result {
        const self: *QueryCatalog = @ptrCast(@alignCast(context));
        if (std.mem.startsWith(u8, table, view_prefix)) {
            const view = self.views.find(table[view_prefix.len..]) orelse return .{ .failure = .{ .kind = .unknown_table, .message = try std.fmt.allocPrint(scratch, "no run view '{s}'", .{table}) } };
            const columns = try scratch.alloc(Catalog.Column, view.columns.len);
            for (columns, view.columns, view.types) |*column, name, ty| column.* = .{ .name = name, .kind = .{ .typed = ty }, .type_name = @tagName(ty) };
            return .{ .columns = columns };
        }
        const snapshot = switch (self.inputs) {
            .live => |live| return live.lookup(live.context, scratch, table),
            .snapshot => |snapshot| snapshot,
        };
        const entries = if (snapshot) |file| file.entries else &.{};
        var columns: ?[]Catalog.Column = null;
        for (entries) |entry| {
            const parsed = try external.parseEntryName(scratch, entry.name) orelse continue;
            if (!std.mem.eql(u8, parsed.table, table)) continue;
            const list = columns orelse blk: {
                const fresh = try scratch.alloc(Catalog.Column, parsed.columns.len);
                for (fresh, 0..) |*column, i| column.* = .{ .name = try std.fmt.allocPrint(scratch, "column {d}", .{i + 1}), .kind = .missing, .type_name = "" };
                columns = fresh;
                break :blk fresh;
            };
            if (list.len != parsed.columns.len) continue;
            for (list, parsed.columns) |*column, ty| if (ty) |t| if (column.kind == .missing) {
                column.kind = .{ .typed = t };
                column.type_name = @tagName(t);
            };
        }
        return if (columns) |list| .{ .columns = list } else .{ .failure = .{ .kind = .unknown_table, .message = try std.fmt.allocPrint(scratch, "'{s}' is not in this run's input snapshot (expressions read the sources and columns the model read)", .{table}) } };
    }
};

/// Builds the views and the prelude naming them, with their descriptions.
/// `build` declares every view and writes the prelude; the rows of the
/// larger views are computed by `rows` when a query first scans them, and so
/// are the per-run tables they share (`statuses`, `variableKeys`, ...).
/// Everything lives in the query arena `a`.
const Builder = struct {
    a: Allocator,
    views: *Views,
    loaded: *const run_results.Results,
    model: *const Air,
    source: []const u8,
    /// The `--baseline` run for `solution::domainChange`.
    baseline: ?*const run_results.Results = null,
    prelude: std.Io.Writer.Allocating = undefined,
    entries: std.ArrayList(Entry) = .empty,
    /// Per root, set by `statuses`.
    status_cache: ?[]const ?Status = null,
    /// Per row: activity at the saved assignment (empty without one); set
    /// by `statuses`.
    activity: []const f64 = &.{},
    variable_keys: ?[]const []const u8 = null,
    root_keys: ?[]const []const u8 = null,
    lookup_cache: ?Lookup = null,
    /// Per relation of `model`: its decision variables grouped by key tuple,
    /// set by `groups`.
    group_cache: []?[]const Group = &.{},

    const Status = struct { slack: f64, status: []const u8 };

    fn build(b: *Builder, baseline: ?*const run_results.Results) !void {
        const a = b.a;
        b.baseline = baseline;
        b.prelude = .init(a);
        b.group_cache = try a.alloc(?[]const Group, b.model.relations.len);
        @memset(b.group_cache, null);
        const w = &b.prelude.writer;
        const loaded = b.loaded;
        const model = &loaded.model;

        const summary = try b.views.add("summary", &.{"status"}, &.{.string}, .given);
        try b.views.row(summary, &.{.{ .string = Solver.statusName(loaded.status) }});
        const objective = try b.views.add("objective", &.{"objective"}, &.{.f64}, .given);
        if (loaded.objective) |v| if (std.math.isFinite(v)) try b.views.row(objective, &.{.{ .f64 = v }});
        const metric = try b.views.add("metric", &.{ "name", "value" }, &.{ .string, .f64 }, .given);
        for (loaded.metrics) |m| if (std.math.isFinite(m.value)) try b.views.row(metric, &.{ .{ .string = m.name }, .{ .f64 = m.value } });
        // The solves of the run: several when lazy requirements added
        // instances between them.
        const round = try b.views.add("round", &.{"round"}, &.{.i64}, .given);
        var solves: i64 = 1;
        for (loaded.metrics) |m| if (std.mem.eql(u8, m.name, "rounds") and std.math.isFinite(m.value)) {
            solves = @intFromFloat(m.value);
        };
        try b.views.row(round, &.{.{ .i64 = solves }});
        try w.writeAll("define solution::status(status: string) { @\"run://summary\"(status) }\n" ++
            "define solution::round(round: i64) { @\"run://round\"(round) }\n" ++
            "define solution::objective(value: f64) { @\"run://objective\"(value) }\n" ++
            "define solution::metric(name: string, value: f64) { @\"run://metric\"(name, value) }\n");
        try b.entries.appendSlice(a, &.{
            .{ .name = "solution::status", .description = "solver status, e.g. \"optimal\"" },
            .{ .name = "solution::round", .description = "number of solves of the run" },
            .{ .name = "solution::objective", .description = "saved value of the selected objective", .needs = .assignment },
            .{ .name = "solution::metric", .description = "solver metrics: best_bound, mip_gap, solve_seconds, grounding_seconds, iterations, mip_nodes" },
        });

        // The certificate is small: a few rows of an infeasible run.
        const certificate = try b.views.add("certificate", &.{ "name", "keys", "bound", "bound_limit", "multiplier" }, &.{ .string, .string, .string, .f64, .f64 }, .given);
        for (loaded.certificate) |pair| {
            const row: usize = @intCast(pair.row);
            const root: usize = @intCast(model.matrix.roots[row]);
            const lower = pair.multiplier > 0;
            const limit = if (lower) model.matrix.lower[row] else model.matrix.upper[row];
            if (!std.math.isFinite(limit)) continue;
            try b.views.row(certificate, &.{ .{ .string = model.roots[root].name }, .{ .string = try keyText(a, model.roots[root].keys) }, .{ .string = if (lower) "lower" else "upper" }, .{ .f64 = limit }, .{ .f64 = pair.multiplier } });
        }
        try w.writeAll("define solution::certificate(name: string, keys: string, bound: string, limit: f64, multiplier: f64) { @\"run://certificate\"(name, keys, bound, limit, multiplier) }\n");
        try b.entries.append(a, .{ .name = "solution::certificate", .description = "LP infeasibility proof: comparison bounds whose weighted sum is contradictory", .needs = .diagnosis });
        try b.structure();
        try b.domainChanges();
        try b.declarations();
    }

    /// The rows of `view`, computed on first use for views that are not
    /// `.given`. Owned by the query arena.
    fn rows(b: *Builder, view: *View) ![]const []const Value {
        if (view.fill == .given or view.filled) return view.rows.items;
        assert(view.rows.items.len == 0);
        switch (view.fill) {
            .given => unreachable,
            .constant => try b.fillConstant(view),
            .empty_requirement => try b.fillEmptyRequirement(view),
            .invalid_decision => try b.fillInvalidDecision(view),
            .violations => try b.fillViolations(view),
            .verification_failures => try b.fillFailures(view),
            .indicators => try b.fillIndicators(view),
            .checks => try b.fillChecks(view),
            .source => try b.fillSource(view),
            .domain_change => try b.fillDomainChange(view),
            .declared => |declared| try b.fillDeclared(view, declared),
        }
        view.filled = true;
        return view.rows.items;
    }

    /// Per root: tightest slack and status, when it has finite bounds; all
    /// null without a saved assignment. Uses the assignment checks of
    /// `verify`. Also sets `activity`.
    fn statuses(b: *Builder) ![]const ?Status {
        if (b.status_cache) |cached| return cached;
        const loaded = b.loaded;
        const m = loaded.model.matrix;
        const status = try b.a.alloc(?Status, loaded.model.roots.len);
        @memset(status, null);
        b.status_cache = status;
        if (!loaded.has_primal) return status;
        const activity = try b.a.alloc(f64, m.lower.len);
        for (activity, 0..) |*value, row| value.* = m.activity(row, loaded.values);
        b.activity = activity;
        const ranks = try b.a.alloc(u8, loaded.model.roots.len);
        @memset(ranks, 0);
        const slacks = try b.a.alloc(f64, loaded.model.roots.len);
        @memset(slacks, std.math.inf(f64));
        const has_rows = try b.a.alloc(bool, loaded.model.roots.len);
        @memset(has_rows, false);
        const inactive = try verify.inactiveRows(b.a, &loaded.model, loaded.values);
        for (m.roots, m.lower, m.upper, activity, 0..) |root, lo, hi, value, row| {
            if (inactive.isSet(row)) continue;
            const r: usize = @intCast(root);
            has_rows[r] = true;
            const comparison = verify.Comparison.at(value, lo, hi);
            slacks[r] = @min(slacks[r], comparison.slack);
            ranks[r] = @max(ranks[r], @backingInt(comparison.rank));
        }
        // Even an integral-within-tolerance switch can relax a big-M row
        // enough that none of the original alternatives hold.
        var first: usize = 0;
        while (first < loaded.model.alternatives.len) {
            const root = loaded.model.alternatives[first].root;
            const start = first;
            while (first < loaded.model.alternatives.len and loaded.model.alternatives[first].root == root) first += 1;
            const group = verify.groupPosition(&m, loaded.model.alternatives[start..first], loaded.values);
            if (group.excess > 0) {
                ranks[root] = 2;
                slacks[root] = @min(slacks[root], group.slack);
                has_rows[root] = true;
            }
        }
        for (status, slacks, ranks, has_rows) |*s, slack, rank, has| {
            if (!has or !std.math.isFinite(slack)) continue;
            s.* = .{ .slack = slack, .status = switch (rank) {
                2 => "violated",
                1 => "binding",
                else => "slack",
            } };
        }
        return status;
    }

    fn variableKeys(b: *Builder) ![]const []const u8 {
        if (b.variable_keys) |cached| return cached;
        const variables = b.loaded.model.variables;
        const keys = try b.a.alloc([]const u8, variables.len);
        for (keys, variables) |*text, v| text.* = try keyText(b.a, v.keys);
        b.variable_keys = keys;
        return keys;
    }

    fn rootKeys(b: *Builder) ![]const []const u8 {
        if (b.root_keys) |cached| return cached;
        const roots = b.loaded.model.roots;
        const keys = try b.a.alloc([]const u8, roots.len);
        for (keys, roots) |*text, r| text.* = try keyText(b.a, r.keys);
        b.root_keys = keys;
        return keys;
    }

    fn lookup(b: *Builder) !Lookup {
        if (b.lookup_cache) |cached| return cached;
        const result = try Lookup.init(b.a, b.loaded);
        b.lookup_cache = result;
        return result;
    }

    /// The variables of decision relation `id` grouped by key tuple, in ID order.
    fn groups(b: *Builder, id: Air.RelationId) ![]const Group {
        if (b.group_cache[id]) |cached| return cached;
        const a = b.a;
        const relation = b.model.relations[id];
        assert(relation.kind == .variable);
        const columns = relation.kind.variable.decisions.len;
        const variables = b.loaded.model.variables;
        const name = b.model.relations[relation.choiceView() orelse id].name;
        var matching: u32 = 0;
        for (variables) |v| matching += @intFromBool(std.mem.eql(u8, v.name, name));
        var result: std.ArrayList(Group) = try .initCapacity(a, matching);
        var group_of: std.HashMapUnmanaged([]const Value, usize, KeysContext, std.hash_map.default_max_load_percentage) = .empty;
        try group_of.ensureTotalCapacity(a, matching);
        for (variables, 0..) |v, index| {
            if (!std.mem.eql(u8, v.name, name)) continue;
            const slot = group_of.getOrPutAssumeCapacity(v.keys);
            if (!slot.found_existing) {
                const ids = try a.alloc(?usize, columns);
                @memset(ids, null);
                slot.value_ptr.* = result.items.len;
                result.appendAssumeCapacity(.{ .keys = v.keys, .ids = ids });
            }
            const group = &result.items[slot.value_ptr.*];
            if (v.column < columns) group.ids[v.column] = index;
        }
        b.group_cache[id] = result.items;
        return result.items;
    }

    fn fillConstant(b: *Builder, view: *View) !void {
        const model = &b.loaded.model;
        const m = model.matrix;
        const keys = try b.rootKeys();
        for (m.roots, 0..) |root, row| {
            if (m.starts[row] != m.starts[row + 1]) continue;
            const r: usize = @intCast(root);
            try b.views.row(view, &.{ .{ .string = model.roots[r].name }, .{ .string = keys[r] }, .{ .bool = m.lower[row] <= 0 and m.upper[row] >= 0 } });
        }
    }

    fn fillEmptyRequirement(b: *Builder, view: *View) !void {
        const model = &b.loaded.model;
        const rows_per_root = try b.a.alloc(usize, model.roots.len);
        @memset(rows_per_root, 0);
        for (model.matrix.roots) |root| rows_per_root[@intCast(root)] += 1;
        const keys = try b.rootKeys();
        for (model.roots, rows_per_root, keys) |root, count, text| if (root.kind == .requirement and count == 0) try b.views.row(view, &.{ .{ .string = root.name }, .{ .string = text } });
    }

    fn fillInvalidDecision(b: *Builder, view: *View) !void {
        const loaded = b.loaded;
        if (!loaded.has_primal) return;
        const keys = try b.variableKeys();
        for (loaded.model.variables, loaded.values, keys) |v, value, text| {
            const problem = verify.column(v, value).problem() orelse continue;
            try b.views.row(view, &.{ .{ .string = v.name }, .{ .string = text }, .{ .i64 = v.column }, .{ .f64 = value }, .{ .string = @tagName(problem) } });
        }
    }

    fn fillViolations(b: *Builder, view: *View) !void {
        if (!b.loaded.has_primal) return;
        for (try b.statuses(), b.loaded.model.roots) |status, root| {
            const s = status orelse continue;
            if (root.kind != .requirement or !std.mem.eql(u8, s.status, "violated")) continue;
            try b.views.row(view, &.{ .{ .string = root.name }, .{ .string = try keyText(b.a, root.keys) }, .{ .f64 = s.slack } });
        }
    }

    fn fillFailures(b: *Builder, view: *View) !void {
        const r = b.loaded;
        if (!r.has_primal) return;
        const model = &r.model;
        const failures = try verify.failures(b.a, model, r.values);
        try view.rows.ensureTotalCapacity(b.a, failures.len);
        for (failures, 0..) |failure, id| {
            const i = failure.index;
            const name, const keys = switch (failure.kind) {
                .constraint, .alternative => blk: {
                    const root = model.roots[if (failure.kind == .constraint) model.matrix.roots[i] else i];
                    break :blk .{ root.name, root.keys };
                },
                else => .{ model.variables[i].name, model.variables[i].keys },
            };
            try b.views.row(view, &.{ .{ .i64 = @intCast(id) }, .{ .string = @tagName(failure.kind) }, .{ .string = name }, .{ .string = try keyText(b.a, keys) }, .{ .i64 = i }, .{ .f64 = failure.excess } });
        }
    }

    fn fillIndicators(b: *Builder, view: *View) !void {
        const r = b.loaded;
        if (!r.has_primal) return;
        try view.rows.ensureTotalCapacity(b.a, r.model.alternatives.len);
        for (r.model.alternatives, 0..) |alt, id| {
            const root = r.model.roots[alt.root];
            const v = r.model.variables[alt.indicator];
            const value = r.values[alt.indicator];
            try b.views.row(view, &.{
                .{ .string = root.name },                  .{ .string = try keyText(b.a, root.keys) },                           .{ .i64 = @intCast(id) },
                .{ .i64 = alt.indicator },                 .{ .string = @tagName(v.origin) },                                    .{ .string = v.name },
                .{ .string = try keyText(b.a, v.keys) },   .{ .bool = alt.active },                                              .{ .f64 = value },
                .{ .bool = (value >= 0.5) == alt.active }, .{ .f64 = verify.alternativeExcess(&r.model.matrix, alt, r.values) },
            });
        }
    }

    fn fillChecks(b: *Builder, view: *View) !void {
        const loaded = b.loaded;
        if (!loaded.has_primal) return;
        const m = loaded.model.matrix;
        var invalid: i64 = 0;
        for (loaded.model.variables, loaded.values) |v, value| invalid += @intFromBool(verify.column(v, value).problem() != null);
        try b.views.row(view, &.{ .{ .string = "decisions" }, .{ .i64 = invalid } });
        var violated: i64 = 0;
        for (try b.statuses()) |status| if (status) |s| {
            if (std.mem.eql(u8, s.status, "violated")) violated += 1;
        };
        try b.views.row(view, &.{ .{ .string = "requirements" }, .{ .i64 = violated } });
        if (loaded.selected) |selected| for (m.objectives) |objective| if (objective.root == @backingInt(selected)) {
            const ok = if (loaded.objective) |saved| !verify.objectiveMismatch(&m, objective, loaded.values, saved) else false;
            try b.views.row(view, &.{ .{ .string = "objective" }, .{ .i64 = if (ok) 0 else 1 } });
        };
    }

    fn fillSource(b: *Builder, view: *View) !void {
        // Definitions need not occur in relation order. Index the source
        // once rather than walking from its beginning for every relation.
        const lines = try b.a.alloc([]const u8, 1 + std.mem.count(u8, b.source, "\n"));
        defer b.a.free(lines);
        var it = std.mem.splitScalar(u8, b.source, '\n');
        for (lines) |*text| text.* = it.next().?;
        for (b.model.relations, 0..) |relation, id| {
            if (!nameable(relation.name) or relation.choiceView() != null) continue;
            const line = definitionLine(b.model, @intCast(id)) orelse continue;
            const kind: []const u8 = switch (relation.kind) {
                .variable => "decision",
                else => if (relation.choiceBits() != null) "decision" else @tagName(relation.kind),
            };
            const text = if (line < lines.len) lines[line] else "";
            try b.views.row(view, &.{ .{ .string = relation.name }, .{ .string = kind }, .{ .i64 = @intCast(line + 1) }, .{ .string = std.mem.trim(u8, text, " \t\r") } });
        }
    }

    /// Instances matched by kind, name, keys as text, and decision column
    /// (0 for roots).
    fn fillDomainChange(b: *Builder, view: *View) !void {
        const before = b.baseline orelse return;
        const current = try instances(b.a, &b.loaded.model);
        const previous = try instances(b.a, &before.model);
        for ([_][]const []const Value{ current, previous }, [_][]const []const Value{ previous, current }, [_][]const u8{ "added", "removed" }) |from, other, change| {
            // The other run's instances as a set: one lookup per instance.
            var others: std.HashMapUnmanaged([]const Value, void, KeysContext, std.hash_map.default_max_load_percentage) = .empty;
            try others.ensureTotalCapacity(b.a, @intCast(other.len));
            for (other) |instance| others.putAssumeCapacity(instance, {});
            for (from) |instance| {
                if (others.contains(instance)) continue;
                try b.views.row(view, &.{ .{ .string = change }, instance[0], instance[1], instance[2], instance[3] });
            }
        }
    }

    fn fillDeclared(b: *Builder, view: *View, declared: Declared) !void {
        const a = b.a;
        const loaded = b.loaded;
        const model = &loaded.model;
        const m = model.matrix;
        const relation = b.model.relations[declared.relation];
        var keyed: std.ArrayList(KeyedRow) = .empty;
        switch (declared.part) {
            .bound => {
                assert(relation.kind == .variable);
                for (try b.groups(declared.relation)) |g| for (g.ids, 0..) |id, column| {
                    const v = model.variables[id orelse continue];
                    if (std.math.isFinite(v.lower)) try keyed.append(a, .{ .keys = g.keys, .values = try a.dupe(?Value, &.{ .{ .i64 = @intCast(column) }, .{ .string = "lower" }, .{ .f64 = v.lower } }) });
                    if (std.math.isFinite(v.upper)) try keyed.append(a, .{ .keys = g.keys, .values = try a.dupe(?Value, &.{ .{ .i64 = @intCast(column) }, .{ .string = "upper" }, .{ .f64 = v.upper } }) });
                };
            },
            .value, .reduced_cost, .contribution => {
                assert(relation.kind == .variable);
                const columns = relation.kind.variable.decisions.len;
                const found = try b.groups(declared.relation);
                try keyed.ensureTotalCapacity(a, found.len);
                switch (declared.part) {
                    .value => if (loaded.has_primal) for (found) |g| {
                        if (relation.choiceView() != null) {
                            // A choice's full tuple is the key of its selected bit.
                            if (loaded.values[g.ids[0] orelse continue] < 0.5) continue;
                            keyed.appendAssumeCapacity(.{ .keys = g.keys, .values = &.{} });
                        } else keyed.appendAssumeCapacity(.{ .keys = g.keys, .values = try g.collect(a, loaded.values) });
                    },
                    .reduced_cost => if (loaded.reduced_costs) |costs| for (found) |g| keyed.appendAssumeCapacity(.{ .keys = g.keys, .values = try g.collect(a, costs) }),
                    .contribution => if (loaded.has_primal) {
                        const coefficients_per_objective = (try b.lookup()).coefficients;
                        for (m.objectives, coefficients_per_objective) |objective, coefficients| {
                            for (found) |g| {
                                var any = false;
                                const values = try a.alloc(?Value, columns);
                                for (values, g.ids) |*value, index| {
                                    var sum: f64 = 0;
                                    if (index) |i| if (coefficients[i]) |coefficient| {
                                        any = true;
                                        sum = coefficient * loaded.values[i];
                                    };
                                    value.* = .{ .f64 = sum };
                                }
                                if (any) try keyed.append(a, .{ .leading = .{ .string = model.roots[@intCast(objective.root)].name }, .keys = g.keys, .values = values });
                            }
                        }
                    },
                    else => unreachable,
                }
            },
            .status, .comparison, .term, .limit, .shadow_price, .in_conflict => {
                assert(relation.kind == .requirement);
                const status = try b.statuses();
                const found = try b.lookup();
                for (model.roots, 0..) |root, r| {
                    if (!std.mem.eql(u8, root.name, relation.name)) continue;
                    const keys = root.keys;
                    const rows_of_root = found.rowsOf(r);
                    switch (declared.part) {
                        .status => if (status[r]) |s| try keyed.append(a, .{ .keys = keys, .values = try a.dupe(?Value, &.{ .{ .f64 = s.slack }, .{ .string = s.status } }) }),
                        .comparison => if (b.activity.len != 0) for (rows_of_root, 0..) |row, index| {
                            const activity = b.activity[row];
                            if (std.math.isFinite(m.lower[row])) try keyed.append(a, .{ .keys = keys, .values = try a.dupe(?Value, &.{ .{ .i64 = @intCast(index) }, .{ .f64 = activity }, .{ .string = "lower" }, .{ .f64 = m.lower[row] } }) });
                            if (std.math.isFinite(m.upper[row])) try keyed.append(a, .{ .keys = keys, .values = try a.dupe(?Value, &.{ .{ .i64 = @intCast(index) }, .{ .f64 = activity }, .{ .string = "upper" }, .{ .f64 = m.upper[row] } }) });
                        },
                        .term => for (rows_of_root, 0..) |row, index| {
                            for (m.columns[m.starts[row]..m.starts[row + 1]], m.values[m.starts[row]..m.starts[row + 1]]) |col, coefficient| {
                                const v = model.variables[@intCast(col)];
                                try keyed.append(a, .{ .keys = keys, .values = try a.dupe(?Value, &.{ .{ .i64 = @intCast(index) }, .{ .string = @tagName(v.origin) }, .{ .string = v.name }, .{ .string = try keyText(a, v.keys) }, .{ .i64 = v.column }, .{ .f64 = coefficient } }) });
                            }
                        },
                        .limit => for (rows_of_root, 0..) |row, index| {
                            if (std.math.isFinite(m.lower[row])) try keyed.append(a, .{ .keys = keys, .values = try a.dupe(?Value, &.{ .{ .i64 = @intCast(index) }, .{ .string = "lower" }, .{ .f64 = m.lower[row] } }) });
                            if (std.math.isFinite(m.upper[row])) try keyed.append(a, .{ .keys = keys, .values = try a.dupe(?Value, &.{ .{ .i64 = @intCast(index) }, .{ .string = "upper" }, .{ .f64 = m.upper[row] } }) });
                        },
                        .shadow_price => if (loaded.shadow_prices) |prices| if (rows_of_root.len == 1)
                            try keyed.append(a, .{ .keys = keys, .values = try a.dupe(?Value, &.{.{ .f64 = prices[rows_of_root[0]] }}) }),
                        .in_conflict => if (found.in_conflict[r]) try keyed.append(a, .{ .keys = keys, .values = try a.dupe(?Value, &.{.{ .bool = true }}) }),
                        else => unreachable,
                    }
                }
            },
        }
        try b.views.keyedRows(view, keyed.items);
    }

    fn structure(b: *Builder) !void {
        const a = b.a;
        const w = &b.prelude.writer;
        _ = try b.views.add("constant", &.{ "name", "keys", "satisfied" }, &.{ .string, .string, .bool }, .constant);
        _ = try b.views.add("empty_requirement", &.{ "name", "keys" }, &.{ .string, .string }, .empty_requirement);
        _ = try b.views.add("invalid_decision", &.{ "name", "keys", "col", "value", "problem" }, &.{ .string, .string, .i64, .f64, .string }, .invalid_decision);
        _ = try b.views.add("checks", &.{ "name", "failures" }, &.{ .string, .i64 }, .checks);
        _ = try b.views.add("violations", &.{ "name", "keys", "slack" }, &.{ .string, .string, .f64 }, .violations);
        _ = try b.views.add("verification_failures", &.{ "id", "kind", "name", "keys", "index", "excess" }, &.{ .i64, .string, .string, .string, .i64, .f64 }, .verification_failures);
        _ = try b.views.add("indicators", &.{ "requirement", "keys", "alternative", "column", "origin", "controller", "controllerKeys", "activeWhen", "value", "active", "excess" }, &.{ .string, .string, .i64, .i64, .string, .string, .string, .bool, .f64, .bool, .f64 }, .indicators);
        const warnings = try b.views.add("solver_warnings", &.{ "id", "round", "category", "message", "occurrences" }, &.{ .i64, .i64, .string, .string, .i64 }, .given);
        for (b.loaded.warnings, 0..) |entry, i| try b.views.row(warnings, &.{ .{ .i64 = @intCast(i) }, .{ .i64 = entry.round }, .{ .string = entry.category }, .{ .string = entry.message }, .{ .i64 = @intCast(entry.occurrences) } });
        _ = try b.views.add("source", &.{ "name", "kind", "line", "text" }, &.{ .string, .string, .i64, .string }, .source);
        _ = try b.views.add("disconnected", &.{ "name", "keys", "col" }, &.{ .string, .string, .i64 }, .given);
        _ = try b.views.add("diagnosis_lines", &.{ "line", "text" }, &.{ .i64, .string }, .given);
        _ = try b.views.add("iis", &.{ "kind", "name", "keys", "bound" }, &.{ .string, .string, .string, .string }, .given);
        try w.writeAll("define solution::source(name: string, kind: string, line: i64, text: string) { @\"run://source\"(name, kind, line, text) }\n" ++
            "define solution::disconnected(name: string, keys: string, column: i64) { @\"run://disconnected\"(name, keys, column) }\n" ++
            "define solution::constant(name: string, keys: string, satisfied: bool) { @\"run://constant\"(name, keys, satisfied) }\n" ++
            "define solution::emptyRequirement(name: string, keys: string) { @\"run://empty_requirement\"(name, keys) }\n" ++
            "define solution::checks(name: string, failures: i64) { @\"run://checks\"(name, failures) }\n" ++
            "define solution::violations(name: string, keys: string, slack: f64) { @\"run://violations\"(name, keys, slack) }\n" ++
            "define solution::verificationFailures(id: i64, kind: string, name: string, keys: string, index: i64, excess: f64) { @\"run://verification_failures\"(id, kind, name, keys, index, excess) }\n" ++
            "define solution::indicators(requirement: string, keys: string, alternative: i64, column: i64, origin: string, controller: string, controllerKeys: string, activeWhen: bool, value: f64, active: bool, excess: f64) { @\"run://indicators\"(requirement, keys, alternative, column, origin, controller, controllerKeys, activeWhen, value, active, excess) }\n" ++
            "define solution::solverWarnings(id: i64, round: i64, category: string, message: string, occurrences: i64) { @\"run://solver_warnings\"(id, round, category, message, occurrences) }\n" ++
            "define solution::invalidDecision(name: string, keys: string, column: i64, value: f64, problem: string) { @\"run://invalid_decision\"(name, keys, column, value, problem) }\n" ++
            "define solution::diagnosis(line: i64, text: string) { @\"run://diagnosis_lines\"(line, text) }\n" ++
            "define solution::iis(kind: string, name: string, keys: string, bound: string) { @\"run://iis\"(kind, name, keys, bound) }\n");
        try b.entries.appendSlice(a, &.{
            .{ .name = "solution::source", .description = "first source line of every declaration in the saved model" },
            .{ .name = "solution::disconnected", .description = "decision columns the solve cannot depend on: no constraint path to the selected objective, or in no comparison when there is none", .needs = .computed },
            .{ .name = "solution::constant", .description = "comparisons without decisions, and whether they hold" },
            .{ .name = "solution::emptyRequirement", .description = "requirement instances without comparisons" },
            .{ .name = "solution::checks", .description = "assignment check failures: decisions (invalid or missing values), violated requirements, objective mismatch", .needs = .assignment },
            .{ .name = "solution::invalidDecision", .description = "decision values outside their bounds or not integral", .needs = .assignment },
            .{ .name = "solution::violations", .description = "violated requirement instances and signed slack", .needs = .assignment },
            .{ .name = "solution::verificationFailures", .description = "one row per primal verification failure; index is column, row or alternative root", .needs = .computed },
            .{ .name = "solution::indicators", .description = "logical alternatives, controlling binaries and excess as stated", .needs = .computed },
            .{ .name = "solution::solverWarnings", .description = "solver warnings captured during optimization, grouped by round and message" },
            .{ .name = "solution::diagnosis", .description = "the infeasibility diagnosis as text: derivation or certificate, sources, next steps", .needs = .computed },
            .{ .name = "solution::iis", .description = "a minimal conflicting set of the LP relaxation; computed when queried, can take seconds", .needs = .computed },
        });
    }

    /// `solution::domainChange` relative to `baseline` (`fillDomainChange`).
    fn domainChanges(b: *Builder) !void {
        _ = try b.views.add("domain_change", &.{ "change", "kind", "name", "keys", "col" }, &.{ .string, .string, .string, .string, .i64 }, .domain_change);
        try b.prelude.writer.writeAll("define solution::domainChange(change: string, kind: string, name: string, keys: string, column: i64) { @\"run://domain_change\"(change, kind, name, keys, column) }\n");
        try b.entries.append(b.a, .{ .name = "solution::domainChange", .description = "instances added or removed relative to the --baseline run", .needs = .baseline });
    }

    /// Per decision declaration: its saved values, reduced costs, and
    /// objective contributions; per requirement: slack/status, comparisons,
    /// shadow prices, and conflict membership. Keyed by the model's key
    /// types; rows by `fillDeclared`.
    fn declarations(b: *Builder) !void {
        const a = b.a;
        for (b.model.relations, 0..) |relation, index| {
            if (relation.kind != .variable and relation.kind != .requirement) continue;
            // An expectation constrains nothing: it has no solver rows.
            if (relation.metadata.role == .expectation or (relation.kind == .requirement and relation.choiceView() != null)) continue;
            const id: Air.RelationId = @intCast(index);
            const names = try parameterNames(a, b.model, id);
            if (relation.kind == .variable) {
                const keyed: Keyed = .{ .b = b, .keys = relation.columns[0..relation.kind.variable.key_count], .key_names = names[0..relation.kind.variable.key_count] };
                if (relation.choiceView()) |view| {
                    try keyed.view(try std.fmt.allocPrint(a, "decision_{d}", .{id}), null, &.{}, &.{}, &.{}, .{ .relation = id, .part = .value }, &.{.{
                        .name = try std.fmt.allocPrint(a, "model::{s}", .{b.model.relations[view].name}),
                        .description = "entity choice at its saved value",
                        .needs = .assignment,
                    }}, &.{});
                    continue;
                }
                const columns = relation.kind.variable.decisions.len;
                const params = names[relation.kind.variable.key_count..];
                var kinds: std.Io.Writer.Allocating = .init(a);
                for (relation.kind.variable.decisions, 0..) |kind, d| try kinds.writer.print("{s}{t}", .{ if (d == 0) "" else ", ", kind });
                const value_columns = try a.alloc([]const u8, columns);
                for (value_columns, 0..) |*column, d| column.* = try std.fmt.allocPrint(a, "d{d}", .{d});
                const f64s = try a.alloc(types.Type, columns);
                @memset(f64s, .f64);
                try keyed.view(try std.fmt.allocPrint(a, "decision_{d}", .{id}), null, value_columns, params, f64s, .{ .relation = id, .part = .value }, &.{.{
                    .name = try std.fmt.allocPrint(a, "model::{s}", .{relation.name}),
                    .description = try std.fmt.allocPrint(a, "decision ({s}) at its saved value", .{kinds.written()}),
                    .needs = .assignment,
                }}, &.{});
                // The same values among the run's results, as the model
                // itself reads them between solves (`Air.results_scheme`).
                try keyed.view(try std.fmt.allocPrint(a, "value_{d}", .{id}), null, value_columns, params, f64s, .{ .relation = id, .part = .value }, &.{.{
                    .name = try std.fmt.allocPrint(a, "solution::{s}::value", .{relation.name}),
                    .description = "saved value of each decision column",
                    .needs = .assignment,
                }}, &.{});
                try keyed.view(try std.fmt.allocPrint(a, "reduced_cost_{d}", .{id}), null, value_columns, params, f64s, .{ .relation = id, .part = .reduced_cost }, &.{.{
                    .name = try std.fmt.allocPrint(a, "solution::{s}::reducedCost", .{relation.name}),
                    .description = "LP reduced cost of each decision column",
                    .needs = .duals,
                }}, &.{});
                try keyed.view(try std.fmt.allocPrint(a, "contribution_{d}", .{id}), .{ .column = "objective", .param = "objective", .type = .string }, value_columns, params, f64s, .{ .relation = id, .part = .contribution }, &.{.{
                    .name = try std.fmt.allocPrint(a, "solution::{s}::contribution", .{relation.name}),
                    .description = "coefficient times saved value of each decision column, per objective",
                    .needs = .assignment,
                }}, &.{});
                try keyed.view(try std.fmt.allocPrint(a, "bound_{d}", .{id}), null, &.{ "col", "bound", "bound_limit" }, &.{ "column", "bound", "limit" }, &.{ .i64, .string, .f64 }, .{ .relation = id, .part = .bound }, &.{.{
                    .name = try std.fmt.allocPrint(a, "solution::{s}::bound", .{relation.name}),
                    .description = "finite bounds of each decision column in the solver model",
                }}, &.{});
                continue;
            }
            const keyed: Keyed = .{ .b = b, .keys = relation.columns, .key_names = names };
            try keyed.view(try std.fmt.allocPrint(a, "requirement_{d}", .{id}), null, &.{ "slack", "status" }, &.{ "slack", "status" }, &.{ .f64, .string }, .{ .relation = id, .part = .status }, &.{
                .{ .name = try std.fmt.allocPrint(a, "solution::{s}::slack", .{relation.name}), .description = "tightest normalized slack; negative when violated", .needs = .assignment },
                .{ .name = try std.fmt.allocPrint(a, "solution::{s}::status", .{relation.name}), .description = "\"binding\", \"slack\", or \"violated\"", .needs = .assignment },
            }, &.{});
            try keyed.view(try std.fmt.allocPrint(a, "comparison_{d}", .{id}), null, &.{ "idx", "activity", "bound", "bound_limit" }, &.{ "index", "activity", "bound", "limit" }, &.{ .i64, .f64, .string, .f64 }, .{ .relation = id, .part = .comparison }, &.{.{ .name = try std.fmt.allocPrint(a, "solution::{s}::comparison", .{relation.name}), .description = "each grounded comparison's activity and finite bounds (normalized units)", .needs = .assignment }}, &.{});
            try keyed.view(try std.fmt.allocPrint(a, "term_{d}", .{id}), null, &.{ "idx", "kind", "decision", "decision_keys", "col", "coefficient" }, &.{ "index", "kind", "decision", "decisionKeys", "column", "coefficient" }, &.{ .i64, .string, .string, .string, .i64, .f64 }, .{ .relation = id, .part = .term }, &.{.{ .name = try std.fmt.allocPrint(a, "solution::{s}::term", .{relation.name}), .description = "each grounded comparison's terms: coefficient times a decision column (kind \"decision\") or the indicator of an alternative (kind \"indicator\")" }}, &.{});
            try keyed.view(try std.fmt.allocPrint(a, "limit_{d}", .{id}), null, &.{ "idx", "bound", "bound_limit" }, &.{ "index", "bound", "limit" }, &.{ .i64, .string, .f64 }, .{ .relation = id, .part = .limit }, &.{.{ .name = try std.fmt.allocPrint(a, "solution::{s}::limit", .{relation.name}), .description = "each grounded comparison's finite bounds, as the solver model has them" }}, &.{});
            try keyed.view(try std.fmt.allocPrint(a, "shadow_price_{d}", .{id}), null, &.{"price"}, &.{"price"}, &.{.f64}, .{ .relation = id, .part = .shadow_price }, &.{.{ .name = try std.fmt.allocPrint(a, "solution::{s}::shadowPrice", .{relation.name}), .description = "LP dual of single-comparison instances", .needs = .duals }}, &.{});
            try keyed.view(try std.fmt.allocPrint(a, "in_conflict_{d}", .{id}), null, &.{"present"}, &.{"present"}, &.{.bool}, .{ .relation = id, .part = .in_conflict }, &.{.{ .name = try std.fmt.allocPrint(a, "solution::{s}::inConflict", .{relation.name}), .description = "instance takes part in the diagnosed conflict", .needs = .diagnosis }}, &.{0});
        }
    }
};

const Group = struct {
    keys: []const Value,
    /// Variable index per decision column.
    ids: []?usize,

    fn collect(g: Group, a: Allocator, values: []const f64) ![]?Value {
        const result = try a.alloc(?Value, g.ids.len);
        for (result, g.ids) |*value, index| value.* = if (index) |i| .{ .f64 = values[i] } else null;
        return result;
    }
};

/// Per-root and per-variable indexes over a loaded run, so building each
/// declaration's views is linear in the model size. Owned by the query arena.
const Lookup = struct {
    /// Matrix rows of root `r`, ascending: `rows[row_starts[r]..row_starts[r + 1]]`.
    row_starts: []usize,
    rows: []usize,
    /// Per root: part of the saved conflict.
    in_conflict: []bool,
    /// Per objective, per variable: its objective coefficient, if any.
    coefficients: []const []const ?f64,

    fn init(a: Allocator, loaded: *const run_results.Results) !Lookup {
        const model = &loaded.model;
        const m = model.matrix;
        const roots = model.roots.len;
        const row_starts = try a.alloc(usize, roots + 1);
        @memset(row_starts, 0);
        for (m.roots) |owner| row_starts[owner + 1] += 1;
        for (1..row_starts.len) |r| row_starts[r] += row_starts[r - 1];
        const rows = try a.alloc(usize, m.roots.len);
        const cursor = try a.dupe(usize, row_starts[0..roots]);
        // Rows are visited in order, so each root's rows end up ascending.
        for (m.roots, 0..) |owner, row| {
            rows[cursor[owner]] = row;
            cursor[owner] += 1;
        }
        const in_conflict = try a.alloc(bool, roots);
        @memset(in_conflict, false);
        for (loaded.conflict_roots) |r| if (r < roots) {
            in_conflict[@intCast(r)] = true;
        };
        const coefficients = try a.alloc([]?f64, m.objectives.len);
        for (coefficients, m.objectives) |*dense, objective| {
            dense.* = try a.alloc(?f64, model.variables.len);
            @memset(dense.*, null);
            for (m.objective_columns[objective.start..objective.end], m.objective_values[objective.start..objective.end]) |column, value| dense.*[@intCast(column)] = value;
        }
        return .{ .row_starts = row_starts, .rows = rows, .in_conflict = in_conflict, .coefficients = coefficients };
    }

    fn rowsOf(self: Lookup, root: usize) []const usize {
        return self.rows[self.row_starts[root]..self.row_starts[root + 1]];
    }
};

/// Hashes key tuples consistently with `keysEqual`: 0.0 and -0.0 are equal.
const KeysContext = struct {
    pub fn hash(_: KeysContext, keys: []const Value) u64 {
        var hasher = std.hash.Wyhash.init(keys.len);
        for (keys) |key| {
            const tag: u8 = @backingInt(std.meta.activeTag(key));
            hasher.update(&.{tag});
            switch (key) {
                .string => |text| {
                    hasher.update(std.mem.asBytes(&text.len));
                    hasher.update(text);
                },
                inline .f32, .f64 => |value| {
                    const normalized: @TypeOf(value) = if (value == 0) 0 else value;
                    hasher.update(std.mem.asBytes(&normalized));
                },
                inline .u8, .u32, .u64, .u128, .i32, .i64, .bool => |value| hasher.update(std.mem.asBytes(&value)),
            }
        }
        return hasher.final();
    }

    pub fn eql(_: KeysContext, a: []const Value, b: []const Value) bool {
        return keysEqual(a, b);
    }
};

const KeyedRow = struct { leading: ?Value = null, keys: []const Value, values: []const ?Value };

/// One declaration's views: typed key columns, then value columns; a missing
/// value (null) drops the row, as the prelude's scan would reject it.
const Keyed = struct {
    b: *Builder,
    keys: []const types.Type,
    key_names: []const []const u8,

    const Leading = struct { column: []const u8, param: []const u8, type: types.Type };

    /// Declares the view, filled by `Builder.fillDeclared`. With one
    /// relation, it has every visible value column; otherwise relation i has
    /// value i. `hidden` value columns exist only in the view.
    fn view(self: Keyed, name: []const u8, leading: ?Leading, columns: []const []const u8, params: []const []const u8, value_types: []const types.Type, declared: Declared, relations: []const Entry, hidden: []const usize) !void {
        const a = self.b.a;
        assert(relations.len == 1 or relations.len == columns.len);
        var names: std.ArrayList([]const u8) = .empty;
        var column_types: std.ArrayList(types.Type) = .empty;
        if (leading) |l| {
            try names.append(a, l.column);
            try column_types.append(a, l.type);
        }
        for (self.keys, 0..) |ty, k| {
            try names.append(a, try std.fmt.allocPrint(a, "k{d}", .{k}));
            try column_types.append(a, ty);
        }
        try names.appendSlice(a, columns);
        try column_types.appendSlice(a, value_types);
        _ = try self.b.views.add(name, names.items, column_types.items, .{ .declared = declared });
        const w = &self.b.prelude.writer;
        for (relations, 0..) |relation, r| {
            var selected: std.ArrayList(usize) = .empty;
            if (relations.len == 1) {
                for (0..columns.len) |i| if (std.mem.indexOfScalar(usize, hidden, i) == null) try selected.append(a, i);
            } else if (std.mem.indexOfScalar(usize, hidden, r) == null) try selected.append(a, r);
            // One argument per view column, by position: `param`, `_`
            // for columns this relation does not read, or `true` to
            // test whether a scalar flag holds.
            const Pair = struct { param: []const u8, type: types.Type };
            const arguments = try a.alloc(?Pair, names.items.len);
            @memset(arguments, null);
            const values = @intFromBool(leading != null) + self.keys.len;
            if (leading) |l| arguments[0] = .{ .param = try self.unique(l.param), .type = l.type };
            for (self.key_names, self.keys, 0..) |key, ty, k| arguments[@intFromBool(leading != null) + k] = .{ .param = key, .type = ty };
            for (selected.items) |i| arguments[values + i] = .{ .param = try self.unique(params[i]), .type = value_types[i] };
            try w.print("define {s}", .{relation.name});
            var empty = true;
            for (arguments) |argument| if (argument) |pair| {
                try w.print("{s}{s}: {t}", .{ if (empty) "(" else ", ", pair.param, pair.type });
                empty = false;
            };
            try w.print("{s} {{ @\"run://{s}\"(", .{ if (empty) " -> bool" else ")", name });
            const flag = values + if (relations.len == 1) 0 else r;
            for (arguments, 0..) |argument, i| {
                if (i != 0) try w.writeAll(", ");
                if (argument) |pair| {
                    try w.writeAll(pair.param);
                } else if (empty and i == flag) {
                    assert(column_types.items[i] == .bool);
                    try w.writeAll("true");
                } else try w.writeAll("_");
            }
            try w.writeAll(") }\n");
            try self.b.entries.append(a, relation);
        }
    }

    fn unique(self: Keyed, param: []const u8) ![]const u8 {
        var name = param;
        while (indexOf(self.key_names, name) != null) name = try std.fmt.allocPrint(self.b.a, "{s}_", .{name});
        return name;
    }
};

/// Instances of a run: (kind, name, keys as text, decision column).
fn instances(a: Allocator, model: *const SolverModel) ![]const []const Value {
    var result: std.ArrayList([]const Value) = .empty;
    for (model.variables) |v| try result.append(a, try a.dupe(Value, &.{ .{ .string = if (v.origin == .indicator) "indicator" else "decision" }, .{ .string = v.name }, .{ .string = try keyText(a, v.keys) }, .{ .i64 = v.column } }));
    for (model.roots) |r| try result.append(a, try a.dupe(Value, &.{ .{ .string = @tagName(r.kind) }, .{ .string = r.name }, .{ .string = try keyText(a, r.keys) }, .{ .i64 = 0 } }));
    return result.items;
}

/// Both `solution::diagnosis` and `explain` render the saved proof.
/// The iterator and its lines borrow the caller's arena.
pub fn diagnosisLines(a: Allocator, loaded: *const run_results.Results) !std.mem.SplitIterator(u8, .scalar) {
    const method = loaded.conflict_method orelse "";
    const certificate = if (std.mem.eql(u8, method, "lp_certificate")) blk: {
        const multipliers = try a.alloc(f64, loaded.model.matrix.lower.len);
        @memset(multipliers, 0);
        for (loaded.certificate) |pair| {
            if (pair.row >= multipliers.len) return error.InvalidResults;
            multipliers[@intCast(pair.row)] = pair.multiplier;
        }
        break :blk multipliers;
    } else null;
    var text: std.Io.Writer.Allocating = .init(a);
    try diagnosis.write(a, loaded.sources, &text.writer, &loaded.model, .{
        .certificate = certificate,
        .integrality = std.mem.eql(u8, method, "integrality"),
        .note = loaded.diagnosis_note,
    });
    return std.mem.splitScalar(u8, std.mem.trim(u8, text.written(), "\n"), '\n');
}

/// Keys as text, as DuckDB casts them: strings quoted, numbers and Booleans
/// plain, separated by ", ".
fn keyText(a: Allocator, keys: []const Value) ![]const u8 {
    var out: std.Io.Writer.Allocating = .init(a);
    for (keys, 0..) |key, i| {
        if (i != 0) try out.writer.writeAll(", ");
        switch (key) {
            .string => |text| try out.writer.print("\"{s}\"", .{text}),
            inline .f32, .f64 => |v| try duckDouble(&out.writer, v),
            .bool => |v| try out.writer.writeAll(if (v) "true" else "false"),
            inline .u8, .u32, .u64, .u128, .i32, .i64 => |v| try out.writer.print("{d}", .{v}),
        }
    }
    return out.written();
}

/// DuckDB's DOUBLE (or FLOAT) to VARCHAR: shortest digits for the value's
/// type, `.0` for integral values, scientific (`1e+20`, `1e-07`) outside [1e-4, 1e16).
fn duckDouble(w: *std.Io.Writer, v: anytype) !void {
    const magnitude = @abs(v);
    if (v != 0 and (magnitude >= 1e16 or magnitude < 1e-4)) {
        var buffer: [64]u8 = undefined;
        const text = try std.fmt.bufPrint(&buffer, "{e}", .{v});
        const e = std.mem.indexOfScalar(u8, text, 'e').?;
        const exponent = std.fmt.parseInt(i32, text[e + 1 ..], 10) catch 0;
        return w.print("{s}e{s}{d:0>2}", .{ text[0..e], if (exponent < 0) "-" else "+", @abs(exponent) });
    }
    if (v == @floor(v)) return w.print("{d}.0", .{if (v == 0) 0 else v});
    try w.print("{d}", .{v});
}

pub fn indexOf(list: []const []const u8, name: []const u8) ?usize {
    for (list, 0..) |item, i| if (std.mem.eql(u8, item, name)) return i;
    return null;
}

pub fn keysEqual(a: []const Value, b: []const Value) bool {
    if (a.len != b.len) return false;
    for (a, b) |x, y| if (!valueEqual(x, y)) return false;
    return true;
}

fn valueEqual(x: Value, y: Value) bool {
    if (std.meta.activeTag(x) != std.meta.activeTag(y)) return false;
    return switch (x) {
        .string => |s| std.mem.eql(u8, s, y.string),
        inline else => |v, tag| v == @field(y, @tagName(tag)),
    };
}

// ---- analysis and evaluation ---------------------------------------------

const Analyzed = struct {
    tree: Ast,
    air: Air,
    located: Located,

    fn deinit(self: *Analyzed, gpa: Allocator) void {
        self.air.deinit();
        self.tree.deinit(gpa);
    }
};

/// Evaluated outputs; owns the plan and evaluation state.
const Grounded = struct {
    plan: Plan,
    state: Database,
    grounding: Grounding,
    /// Projected external relations served from memory.
    projections: std.ArrayList(*Relation),
    /// Rows without a result that `Session.ground` reported.
    undefined_rows: u64 = 0,

    fn deinit(self: *Grounded, gpa: Allocator) void {
        for (self.projections.items) |projected| {
            projected.deinit(gpa);
            gpa.destroy(projected);
        }
        self.projections.deinit(gpa);
        self.grounding.deinit();
        self.state.deinit(gpa);
        self.plan.deinit();
    }

    fn relation(self: *const Grounded, output: Output) *const Relation {
        return &self.state.relations[output.relation];
    }
};

const Session = struct {
    expression: ?Expression = null,
    gpa: Allocator,
    model_tree: *const Ast,
    a: Allocator,
    request: Request,
    catalog: Catalog,
    views: *Views,
    /// Computes view rows on first use (`Builder.rows`).
    builder: *Builder,
    /// Null when checking outputs before a run exists (`checkOutputs`), and
    /// for a run without external sources (`Run.inputs`).
    inputs: ?*const DatabaseFile,
    prelude: []const u8,
    loaded: *const run_results.Results,
    /// The saved model's expectations to analyze with its outputs
    /// (`Air.Options.after_solve`); empty for a query.
    after_solve: []const []const u8 = &.{},

    /// Analyzes model, prelude, and `query` as one source. Returns null after
    /// printing diagnostics.
    fn analyze(self: Session, query: []const u8, query_path: []const u8, err: *std.Io.Writer) !?Analyzed {
        const prelude_start = model_prefix.len + self.request.model.len + model_suffix.len;
        const query_start = prelude_start + self.prelude.len + 1;
        const combined = try std.mem.concatWithSentinel(self.a, u8, &.{ model_prefix, self.request.model, model_suffix, self.prelude, "\n", query }, 0);
        var tree = try Ast.parse(self.gpa, combined);
        errdefer tree.deinit(self.gpa);
        const located: Located = .{ .a = self.a, .request = self.request, .query = query, .query_path = query_path, .combined = combined, .prelude_start = prelude_start, .query_start = query_start, .expression = self.expression };
        if (tree.errors.items.len != 0) {
            for (tree.errors.items) |diagnostic| {
                const loc = tree.tokens.items[diagnostic.token].loc;
                if (loc.start >= query_start and query.len != 0) {
                    const expr = try Ast.parseExpression(self.a, combined[query_start.. :0]);
                    if (expr.errors.items.len == 0) {
                        const id = expr.rootDecls()[0];
                        const ref = if (expr.fullRead(id)) |read| read.name else id;
                        const name = expr.getNodeSource(ref);
                        const hint = try saved_names.hint(self.a, self.model_tree, name, .expression);
                        try located.render(err, loc.start, loc.end, "a query needs an output declaration", &.{}, hint orelse "use `output result { value: ... }` or pass a relation name directly to `mica query`");
                        break;
                    }
                }
                var message: std.Io.Writer.Allocating = .init(self.a);
                try tree.renderError(diagnostic, &message.writer);
                try located.render(err, loc.start, loc.end, message.written(), &.{}, null);
            }
            tree.deinit(self.gpa);
            return null;
        }
        var air = try Air.analyzeWithOptions(self.gpa, &tree, .{ .catalog = self.catalog, .query_start = query_start, .prelude_start = prelude_start, .after_solve = self.after_solve });
        if (air.diagnostics.len != 0) {
            for (air.diagnostics) |failure| {
                const loc = failure.location;
                const d = if (self.request.probe_outputs != null)
                    try saved_names.contextualize(self.a, self.model_tree, failure, .explain)
                else if (loc.start >= query_start)
                    try saved_names.contextualize(self.a, self.model_tree, failure, .expression)
                else
                    failure;
                try located.render(err, loc.start, loc.end, d.message, d.notes, d.help);
            }
            air.deinit();
            tree.deinit(self.gpa);
            return null;
        }
        return .{ .tree = tree, .air = air, .located = located };
    }

    const IntegritySink = struct {
        located: Located,
        err: *std.Io.Writer,

        pub fn literalWarning(sink: IntegritySink, loc: Air.Location, message: []const u8) !void {
            try sink.located.warn(sink.err, loc.start, loc.end, message);
        }

        pub fn integrityError(sink: IntegritySink, location: ?Air.Location, message: []const u8) !void {
            const loc = location orelse return sink.err.print("error: {s}\n", .{message});
            try sink.located.render(sink.err, loc.start, loc.end, message, &.{}, null);
        }
    };

    /// Drops the definitions `outputs` and `expectations` do not reach, fills
    /// the computed views the rest uses, then evaluates. Returns null after
    /// printing diagnostics.
    fn ground(self: Session, analyzed: *Analyzed, outputs: []const Output, expectations: []const Expectation, err: *std.Io.Writer) !?Grounded {
        assert(outputs.len + expectations.len != 0);
        try analyzed.air.retainReachable(self.gpa, try groundedRoots(self.a, &analyzed.air, outputs, expectations));
        try self.fillComputed(&analyzed.air, err);
        try optimize.query(self.gpa, &analyzed.air);
        var diagnostic: Plan.Diagnostic = .{};
        var plan = Plan.initWithDiagnostic(self.gpa, &analyzed.air, &diagnostic) catch |e| {
            if (e == error.OutOfMemory or diagnostic.len == 0) return e;
            try analyzed.located.render(err, diagnostic.location.start, diagnostic.location.end, diagnostic.message(), &.{}, null);
            return null;
        };
        errdefer plan.deinit();
        var state = try Database.init(self.gpa, &plan);
        errdefer state.deinit(self.gpa);
        var grounding = try Grounding.init(self.gpa);
        errdefer grounding.deinit();
        var grounded: Grounded = .{ .plan = plan, .state = state, .grounding = grounding, .projections = .empty };
        errdefer {
            for (grounded.projections.items) |relation| {
                relation.deinit(self.gpa);
                self.gpa.destroy(relation);
            }
            grounded.projections.deinit(self.gpa);
        }
        try self.attachExternals(&grounded);
        const counts = try self.a.alloc(u64, grounded.plan.graph.operators.len);
        @memset(counts, 0);
        var duplicates: std.ArrayList(Evaluator.Duplicate) = .empty;
        defer {
            for (duplicates.items) |duplicate| self.gpa.free(duplicate.key);
            duplicates.deinit(self.gpa);
        }
        Evaluator.execute(self.gpa, &grounded.plan, &grounded.state, .{ .grounding = &grounded.grounding, .undefined_rows = counts, .duplicates = &duplicates }) catch |e| switch (e) {
            error.OutOfMemory => return e,
            else => {
                if (e == error.DuplicateKey and duplicates.items.len != 0) {
                    for (duplicates.items) |duplicate| {
                        var buffer: [512]u8 = undefined;
                        const message = Report.duplicateMessage(&buffer, &grounded.plan, duplicate) catch "duplicate key";
                        try err.print("Evaluation failed: {s}\n", .{std.mem.cutPrefix(u8, message, "grounding failed: ") orelse message});
                    }
                } else try err.print("Evaluation failed: {t}\n", .{e});
                grounded.deinit(self.gpa);
                return null;
            },
        };
        grounded.undefined_rows = try self.reportUndefined(&grounded.plan, analyzed.located, counts, err);
        const sink = IntegritySink{ .located = analyzed.located, .err = err };
        if (try Report.checkIntegrity(sink, self.gpa, &grounded.plan, &analyzed.air, &grounded.state) != null) {
            grounded.deinit(self.gpa);
            return null;
        }
        try Report.checkEntityLiterals(sink, &grounded.plan, &analyzed.air, &grounded.state, true);
        return grounded;
    }

    /// Reports the failing instances of `expectations` in `grounded`, as a
    /// run reports those of the expectations it checks before solving:
    /// as errors. A run without a saved
    /// assignment has no decision values, so the expectations that read
    /// them are left out, with a note. False after an error.
    fn reportExpectations(self: Session, analyzed: *const Analyzed, grounded: *Grounded, expectations: []const Expectation, err: *std.Io.Writer) !bool {
        const air = &analyzed.air;
        var held = true;
        var unchecked: std.ArrayList([]const u8) = .empty;
        for (expectations) |expectation| {
            const relation = air.relations[expectation.relation];
            const name = std.mem.cutPrefix(u8, relation.name, "model::").?;
            if (expectation.skipped) {
                const own = Air.displayName(name);
                if (unchecked.items.len == 0 or !std.mem.eql(u8, unchecked.items[unchecked.items.len - 1], own)) try unchecked.append(self.a, own);
                continue;
            }
            var failure = (try expectationFailure(self.gpa, self.a, &grounded.state, expectation, name)) orelse continue;
            const reads = try self.a.dupe(SolverModel.ExpectFailure.Read, try model_build.expectationReads(self.a, &grounded.plan, &grounded.state, expectation.relation));
            // The saved model's relations are read under `model::`.
            for (reads) |*read| read.relation = std.mem.cutPrefix(u8, read.relation, "model::") orelse read.relation;
            failure.reads = reads;
            failure.sides = try model_build.expectationSides(self.a, &grounded.plan, &grounded.state, expectation.relation, failure.samples);
            var message: std.Io.Writer.Allocating = .init(self.a);
            try failure.write(&message.writer, relation.metadata.names, if (relation.metadata.role.expectation.entity) |entity| air.relations[entity].name else null);
            // Where a run reports it before solving (`main.reportExpectFailures`).
            const location = for (grounded.plan.rules) |rule| {
                if (rule.target == expectation.relation) break grounded.plan.graph.get(rule.root).location;
            } else unreachable;
            try analyzed.located.render(err, location.start, location.end, message.written(), &.{}, null);
            try failure.writeTable(self.a, err, relation.metadata.names);
            held = false;
        }
        if (unchecked.items.len != 0) {
            try err.writeAll("note: the run has no saved assignment, so these expectations of decision values were not checked: ");
            for (unchecked.items, 0..) |name, i| try err.print("{s}{s}", .{ if (i == 0) "" else ", ", name });
            try err.writeByte('\n');
        }
        if (!held) try err.writeAll("Expectations fail after solving (see above).\n");
        return held;
    }

    /// Reports each operation without a result for some rows, as grounding
    /// does (`main.reportUndefined`), so an output never loses rows silently.
    /// Operations grounding reported for this run (`Request.reported`) and
    /// those of the generated prelude are left out. Returns the rows reported.
    fn reportUndefined(self: Session, plan: *const Plan, located: Located, counts: []const u64, err: *std.Io.Writer) !u64 {
        var total: u64 = 0;
        for (try undefined_rows.sites(self.a, plan, counts)) |site| {
            const location = plan.graph.get(site.op).location;
            if (located.inModel(location.start)) {
                if (std.mem.indexOfScalar(usize, self.request.reported, located.modelOffset(location.start)) != null) continue;
            } else if (location.start < located.query_start) continue;
            total += site.rows;
            // Explanations report undefined operations as a node, not as
            // missing rows in a table the user never asked to print.
            if (self.request.undefined_count != null) continue;
            const name = plan.relations[site.relation].name;
            const title = if (self.expression != null and std.mem.eql(u8, self.expression.?.name, name))
                "result"
            else
                std.mem.cutPrefix(u8, name, "model::") orelse name;
            const message = try undefined_rows.messageNamed(self.a, plan, site, title);
            try located.render(err, location.start, location.end, message, &.{}, null);
        }
        return total;
    }

    /// Every external scan reads an input-snapshot entry (exactly, or
    /// projected from one that read more columns) or a projected view.
    fn attachExternals(self: Session, grounded: *Grounded) !void {
        const plan = &grounded.plan;
        var cache: std.StringHashMapUnmanaged(*Relation) = .empty;
        var buffer: std.ArrayList(types.Type) = .empty;
        for (plan.graph.operators, 0..) |*op, id| {
            if (op.data != .scan or op.data.scan.source != .external) continue;
            try buffer.resize(self.a, op.data.scan.arguments.len);
            const source = external.ofScan(op, buffer.items);
            const name = try external.entryName(self.a, source);
            if (std.mem.startsWith(u8, source.table, view_prefix)) {
                const view = self.views.find(source.table[view_prefix.len..]) orelse return error.UnknownView;
                const relation = cache.get(name) orelse blk: {
                    const projected = try self.projectView(grounded, view, source);
                    try cache.put(self.a, name, projected);
                    break :blk projected;
                };
                grounded.state.attachRelation(@intCast(id), relation);
                continue;
            }
            if (self.inputs.?.find(name)) |entry| {
                grounded.state.externals[id] = self.inputs.?.diskSource(entry);
                continue;
            }
            const relation = cache.get(name) orelse blk: {
                const projected = try self.projectInput(grounded, source);
                try cache.put(self.a, name, projected);
                break :blk projected;
            };
            grounded.state.attachRelation(@intCast(id), relation);
        }
    }

    fn projectView(self: Session, grounded: *Grounded, view: *View, source: external.Source) !*Relation {
        if (source.width != view.columns.len) return error.UnknownViewColumn;
        for (source.columns, source.types) |column, ty| if (view.types[column] != ty) return error.UnknownViewColumn;
        const relation = try self.newRelation(grounded, source.types);
        const tuple = try self.a.alloc(Value, source.columns.len);
        for (try self.builder.rows(view)) |row| {
            for (tuple, source.columns) |*value, column| value.* = row[column];
            try relation.appendRow(self.gpa, tuple);
        }
        try relation.sortAndDeduplicate(self.gpa);
        return relation;
    }

    /// Columns of an input source the model did not read together: project
    /// them from one snapshot entry that read them all, as the same types.
    fn projectInput(self: Session, grounded: *Grounded, source: external.Source) !*Relation {
        for (self.inputs.?.entries) |*entry| {
            const parsed = try external.parseEntryName(self.a, entry.name) orelse continue;
            if (!std.mem.eql(u8, parsed.table, source.table) or parsed.columns.len != source.width) continue;
            // Entry columns hold only the read positions, in order.
            const positions = try self.a.alloc(usize, source.columns.len);
            const complete = for (positions, source.columns, source.types) |*position, column, ty| {
                if (parsed.columns[column] != ty) break false;
                var index: usize = 0;
                for (parsed.columns[0..column]) |earlier| index += @intFromBool(earlier != null);
                position.* = index;
            } else true;
            if (!complete) continue;
            var full = try self.inputs.?.load(self.gpa, entry);
            defer full.deinit(self.gpa);
            const relation = try self.newRelation(grounded, source.types);
            const tuple = try self.a.alloc(Value, positions.len);
            for (0..full.row_count) |row| {
                for (tuple, positions) |*value, position| value.* = full.value(row, position);
                try relation.appendRow(self.gpa, tuple);
            }
            try relation.sortAndDeduplicate(self.gpa);
            return relation;
        }
        return error.MissingInputColumns;
    }

    fn newRelation(self: Session, grounded: *Grounded, schema: []const types.Type) !*Relation {
        const relation = try self.gpa.create(Relation);
        errdefer self.gpa.destroy(relation);
        relation.* = try Relation.init(self.gpa, schema);
        errdefer relation.deinit(self.gpa);
        try grounded.projections.append(self.gpa, relation);
        return relation;
    }

    /// Diagnosis text, disconnected decisions, and the IIS, when the
    /// analysis uses them.
    fn fillComputed(self: Session, air: *const Air, err: *std.Io.Writer) !void {
        var uses_diagnosis = false;
        var uses_disconnected = false;
        var uses_iis = false;
        for (air.instructions) |inst| if (inst.data == .call) {
            const name = air.relations[inst.data.call.relation].name;
            if (std.mem.eql(u8, name, "solution::diagnosis")) uses_diagnosis = true;
            if (std.mem.eql(u8, name, "solution::disconnected")) uses_disconnected = true;
            if (std.mem.eql(u8, name, "solution::iis")) uses_iis = true;
        };
        const loaded = self.loaded;
        const model = &loaded.model;
        const a = self.views.a;
        if (uses_disconnected and !self.views.find("disconnected").?.filled) {
            const view = self.views.find("disconnected").?;
            view.filled = true;
            for (try disconnected(a, model, loaded.selected), 0..) |yes, index| if (yes) {
                const v = model.variables[index];
                try self.views.row(view, &.{ .{ .string = v.name }, .{ .string = try keyText(a, v.keys) }, .{ .i64 = v.column } });
            };
        }
        if (loaded.has_primal) return;
        if (uses_iis and !self.views.find("iis").?.filled) {
            const view = self.views.find("iis").?;
            const diagnostics = self.request.diagnostics orelse backend.diagnostics(backend.Kind.fromName(loaded.solver) orelse .highs);
            if (Iis.compute(self.gpa, model, diagnostics)) |found_value| {
                var found = found_value;
                defer found.deinit(self.gpa);
                if (found.relaxation_feasible) try err.writeAll("note: the LP relaxation is feasible; integrality alone makes the model infeasible, so there is no IIS.\n");
                if (!found.irreducible) try err.print("note: reducing the IIS did not finish within {d} s; some members may be unnecessary.\n", .{Iis.time_limit_seconds});
                for (found.rows) |member| {
                    const root: usize = @intCast(model.matrix.roots[member.index]);
                    try self.views.row(view, &.{ .{ .string = "requirement" }, .{ .string = model.roots[root].name }, .{ .string = try keyText(a, model.roots[root].keys) }, .{ .string = @tagName(member.bound) } });
                }
                for (found.columns) |member| {
                    const v = model.variables[member.index];
                    try self.views.row(view, &.{ .{ .string = "decision" }, .{ .string = v.name }, .{ .string = try keyText(a, v.keys) }, .{ .string = @tagName(member.bound) } });
                }
                view.filled = true;
            } else |e| switch (e) {
                error.UnsupportedOperation => try err.writeAll("note: the solver does not support IIS extraction.\n"),
                else => return e,
            }
        }
        if (uses_diagnosis and !self.views.find("diagnosis_lines").?.filled) {
            const view = self.views.find("diagnosis_lines").?;
            view.filled = true;
            var lines = try diagnosisLines(a, loaded);
            var number: i64 = 1;
            while (lines.next()) |line| : (number += 1) try self.views.row(view, &.{ .{ .i64 = number }, .{ .string = line } });
        }
    }

    /// Analyzes a generated query that copies each picked catalog relation
    /// into output `r<i>`, titled with the relation's name.
    fn explore(self: Session, relations: []const Listed, picked: []const usize, err: *std.Io.Writer) !?struct { analyzed: Analyzed, outputs: []Output } {
        var text: std.Io.Writer.Allocating = .init(self.a);
        const w = &text.writer;
        for (picked, 0..) |index, i| {
            const relation = relations[index];
            if (relation.constant) {
                try w.print("output r{d} {{ value: {s} }}\n", .{ i, relation.entry.name });
                continue;
            }
            try w.print("output r{d} {{ for ", .{i});
            // Untyped: an output takes its column types from its body,
            // entity types included.
            for (relation.types, 0..) |_, k| try w.print("{s}c{d}", .{ if (k == 0) "" else ", ", k });
            try w.writeAll(" where (");
            for (relation.columns, 0..) |_, k| try w.print("{s}c{d}", .{ if (k == 0) "" else ", ", k });
            try w.print(") in {s} {{ ", .{relation.entry.name});
            for (relation.columns, 0..) |_, k| try w.print("c{d}, ", .{k});
            try w.writeAll("} }\n");
        }
        var analyzed = (try self.analyze(text.written(), "generated expression", err)) orelse return null;
        errdefer analyzed.deinit(self.gpa);
        const outputs = try outputRelations(self.a, &analyzed.air, true);
        assert(outputs.len == picked.len);
        for (outputs, picked) |*output, index| {
            const relation = relations[index];
            output.title = relation.entry.name;
            output.columns = relation.columns;
        }
        return .{ .analyzed = analyzed, .outputs = outputs };
    }
};

/// Decision columns the solve cannot depend on. With a selected objective:
/// those without a constraint path to it (union-find over columns sharing a
/// comparison), which includes every column in no comparison and no
/// objective. Without one: the columns in no comparison.
fn disconnected(a: Allocator, model: *const SolverModel, selected: ?SolverModel.RootIndex) ![]const bool {
    const m = model.matrix;
    const result = try a.alloc(bool, model.variables.len);
    const root = selected orelse {
        @memset(result, true);
        for (m.columns) |col| result[@intCast(col)] = false;
        return result;
    };
    const parents = try a.alloc(usize, model.variables.len);
    for (parents, 0..) |*parent, i| parent.* = i;
    const reached = try a.alloc(bool, model.variables.len);
    @memset(reached, false);
    for (0..m.lower.len) |row| {
        const columns = m.columns[m.starts[row]..m.starts[row + 1]];
        for (columns) |col| parents[component(parents, @intCast(col))] = component(parents, @intCast(columns[0]));
    }
    for (m.objectives) |objective| if (objective.root == @backingInt(root)) {
        for (m.objective_columns[objective.start..objective.end]) |col| reached[component(parents, @intCast(col))] = true;
    };
    for (result, 0..) |*yes, col| yes.* = !reached[component(parents, col)];
    return result;
}

fn component(parents: []usize, start: usize) usize {
    var i = start;
    while (parents[i] != i) {
        parents[i] = parents[parents[i]];
        i = parents[i];
    }
    return i;
}

// ---- modes ----------------------------------------------------------------

fn overview(session: Session, builder: *Builder, info: RunInfo, relations: []const Listed, out: *std.Io.Writer) !bool {
    const a = session.a;
    const model = &session.loaded.model;
    try out.print("Status: {s}{s}\n", .{ info.status, if (info.has_primal) "" else " (no saved assignment)" });
    if (info.objective_name) |name| {
        if (info.objective) |value| try out.print("Objective: {s} = {d}\n", .{ name, value }) else try out.print("Objective: {s}, no value\n", .{name});
    } else try out.writeAll("Objective: none (feasibility only)\n");
    {
        var names: std.ArrayList([]const u8) = .empty;
        var counts: std.ArrayList(u64) = .empty;
        var indicators: u64 = 0;
        for (model.variables) |v| {
            if (v.origin == .indicator) {
                indicators += 1;
                continue;
            }
            const index = indexOf(names.items, v.name) orelse blk: {
                try names.append(a, v.name);
                try counts.append(a, 0);
                break :blk names.items.len - 1;
            };
            counts.items[index] += 1;
        }
        const total = model.variables.len - indicators;
        try out.print("Decisions: {d} column{s}", .{ total, if (total == 1) "" else "s" });
        for (names.items[0..@min(names.items.len, 4)], counts.items[0..@min(names.items.len, 4)], 0..) |name, count, row| try out.print("{s}{s} {d}", .{ if (row == 0) " (" else ", ", name, count });
        try out.writeAll(if (names.items.len > 4) ", ...)\n" else if (names.items.len != 0) ")\n" else "\n");
        if (indicators != 0) try out.print("Indicators: {d} binary column{s} for the alternatives of disjunctive requirements\n", .{ indicators, if (indicators == 1) "" else "s" });
    }
    {
        var instances_count: u64 = 0;
        var names: std.ArrayList([]const u8) = .empty;
        var counts: std.ArrayList(u64) = .empty;
        for (model.roots) |root| if (root.kind == .requirement) {
            instances_count += 1;
            const index = indexOf(names.items, root.name) orelse blk: {
                try names.append(a, root.name);
                try counts.append(a, 0);
                break :blk names.items.len - 1;
            };
            counts.items[index] += 1;
        };
        const declarations = names.items.len;
        try out.print("Requirements: {d} instance{s} of {d} declaration{s}", .{ instances_count, if (instances_count == 1) "" else "s", declarations, if (declarations == 1) "" else "s" });
        for (names.items, counts.items, 0..) |name, count, row| try out.print("{s}{s} {d}", .{ if (row == 0) " (" else ", ", name, count });
        if (declarations != 0) try out.writeByte(')');
    }
    if (info.has_primal) {
        var counts: [3]u64 = .{ 0, 0, 0 };
        for (try builder.statuses()) |status| if (status) |s| {
            const index: usize = if (std.mem.eql(u8, s.status, "violated")) 0 else if (std.mem.eql(u8, s.status, "binding")) 1 else 2;
            counts[index] += 1;
        };
        try out.print(": {d} violated, {d} binding, {d} slack", .{ counts[0], counts[1], counts[2] });
    }
    try out.writeByte('\n');
    {
        var shown: usize = 0;
        for (session.loaded.metrics) |metric| {
            if (!std.math.isFinite(metric.value) or metric.value == 0) continue;
            const rounded = @round(metric.value * 10000) / 10000;
            try out.print("{s}{s} {d}", .{ if (shown == 0) "Metrics: " else ", ", metric.name, rounded });
            shown += 1;
        }
        if (shown != 0) try out.writeByte('\n');
    }
    try Solver.Warnings.show(session.loaded.warnings, out);
    if (!info.has_primal) {
        const conflict = try a.alloc([]const Value, session.loaded.conflict_roots.len);
        for (conflict, session.loaded.conflict_roots) |*row, root| {
            const r = model.roots[@intCast(root)];
            row.* = try a.dupe(Value, &.{ .{ .string = r.name }, .{ .string = try keyText(a, r.keys) } });
        }
        const rows = try sortedRows(a, conflict);
        const total = rows.len;
        if (total != 0) {
            const shown = @min(total, 5);
            try out.print("Conflict: {d} requirement instance{s} cannot hold together ({s}):\n", .{ total, if (total == 1) "" else "s", info.conflict_method orelse "?" });
            for (rows[0..shown]) |row| try out.print("  {s}({s})\n", .{ row[0].string, row[1].string });
            if (total > shown) try out.print("  ... {d} more\n", .{total - shown});
        } else if (info.conflict_method) |method| {
            if (std.mem.eql(u8, method, "integrality")) {
                try out.writeAll("Conflict: the LP relaxation is feasible; integrality makes the model infeasible.\n");
            } else try out.print("Conflict: none found; {s}.\n", .{info.diagnosis_note orelse "no step proved infeasibility"});
        }
    }
    var decision: ?[]const u8 = null;
    var requirement: ?[]const u8 = null;
    for (relations) |relation| {
        const name = relation.entry.name;
        if (decision == null and std.mem.startsWith(u8, relation.entry.description, "decision")) decision = name;
        if (requirement == null and std.mem.startsWith(u8, name, "solution::") and std.mem.endsWith(u8, name, "::status") and !std.mem.eql(u8, name, "solution::status")) requirement = name;
    }
    var hints: std.ArrayList([2][]const u8) = .empty;
    const interactive = session.request.interactive != null;
    const prefix: []const u8 = if (interactive) "" else "mica query ";
    if (!info.has_primal) try hints.append(a, .{ if (interactive) "solution::diagnosis" else "mica query solution::diagnosis", "why it is infeasible, with sources and next steps" });
    try hints.append(a, .{ if (interactive) ":list" else "mica query --list", "every relation with its row count" });
    if (session.loaded.warnings.len != 0) try hints.append(a, .{ if (interactive) "solution::solverWarnings" else "mica query solution::solverWarnings", "all captured solver warnings" });
    for (session.loaded.metrics) |metric| {
        if (metric.value > 0 and std.mem.eql(u8, metric.name, "verification_violations")) {
            try hints.append(a, .{ if (interactive) "solution::violations" else "mica query solution::violations", "violated requirement instances" });
            try hints.append(a, .{ if (interactive) "solution::verificationFailures" else "mica query solution::verificationFailures", "individual verification failures" });
        }
    }
    if (info.has_primal) {
        if (decision) |name| try hints.append(a, .{ try std.mem.concat(a, u8, &.{ prefix, name }), "saved decision values" });
        if (requirement) |name| try hints.append(a, .{ try std.mem.concat(a, u8, &.{ prefix, name }), "binding, slack, or violated per instance" });
    }
    try hints.append(a, .{ if (interactive) ":describe <relation>" else "mica query --describe <relation>", "columns, meaning, definition, first rows" });
    try hints.append(a, .{ if (interactive) "for s in solution::status { s }" else "mica query 'for s in solution::status { s }'", "custom queries in Mica" });
    var width: usize = 0;
    for (hints.items) |hint| width = @max(width, hint[0].len);
    try out.writeAll("\nNext:\n");
    for (hints.items) |hint| {
        try out.print("  {s}", .{hint[0]});
        try out.splatByteAll(' ', width - hint[0].len);
        try out.print("  {s}\n", .{hint[1]});
    }
    return true;
}

/// Rows sorted lexicographically.
fn sortedRows(a: Allocator, rows: []const []const Value) ![]const []const Value {
    const sorted = try a.dupe([]const Value, rows);
    std.mem.sort([]const Value, sorted, {}, struct {
        fn lessThan(_: void, x: []const Value, y: []const Value) bool {
            return compareKeys(x, y) == .lt;
        }
    }.lessThan);
    return sorted;
}

pub fn compareKeys(left: []const Value, right: []const Value) std.math.Order {
    if (left.len != right.len) return std.math.order(left.len, right.len);
    for (left, right) |x, y| {
        if (x.ty() != y.ty()) return std.math.order(@backingInt(x.ty()), @backingInt(y.ty()));
        const cmp = compareValues(x, y);
        if (cmp != .eq) return cmp;
    }
    return .eq;
}

fn compareValues(x: Value, y: Value) std.math.Order {
    return switch (x) {
        .string => |s| std.mem.order(u8, s, y.string),
        .bool => |v| std.math.order(@intFromBool(v), @intFromBool(y.bool)),
        inline else => |v, tag| std.math.order(v, @field(y, @tagName(tag))),
    };
}

fn show(session: Session, info: RunInfo, relations: []const Listed, names: []const []const u8, out: *std.Io.Writer, err: *std.Io.Writer) !bool {
    const a = session.a;
    const format = session.request.format;
    const picked = try a.alloc(usize, names.len);
    for (picked, names) |*index, name| index.* = resolve(relations, name) orelse {
        try unknownRelation(session, relations, name, err);
        return false;
    };
    // The command line names one relation with --csv.
    assert(!(format == .csv and picked.len > 1));
    var explored = (try session.explore(relations, picked, err)) orelse return false;
    defer explored.analyzed.deinit(session.gpa);
    var grounded = (try session.ground(&explored.analyzed, explored.outputs, &.{}, err)) orelse return false;
    defer grounded.deinit(session.gpa);
    for (explored.outputs, picked, 0..) |output, index, i| {
        if (session.request.relation_sink) |sink| {
            try sink.accept(sink.context, output, grounded.relation(output));
            continue;
        }
        const rows = try print(a, out, format, output, grounded.relation(output), i, format != .csv, null);
        if (rows == 0 and format == .table) if (info.emptyReason(relations[index].entry.needs)) |reason| try out.print("empty: {s}\n", .{reason});
    }
    return true;
}

fn listRelations(session: Session, info: RunInfo, relations: []const Listed, prefixes: []const []const u8, out: *std.Io.Writer, err: *std.Io.Writer) !bool {
    const a = session.a;
    var picked: std.ArrayList(usize) = .empty;
    var countable: std.ArrayList(usize) = .empty;
    for (relations, 0..) |relation, i| if (matches(relation.entry.name, prefixes)) {
        try picked.append(a, i);
        if (relation.entry.needs != .computed) try countable.append(a, i);
    };
    if (picked.items.len == 0) {
        try err.print("No relation starts with {s}.\n", .{try std.mem.join(a, " or ", prefixes)});
        for (prefixes) |prefix| {
            if (try saved_names.hint(a, session.model_tree, prefix, .table)) |help| try err.print("help: {s}\n", .{help});
        }
        try err.writeAll("`mica query --list` lists every relation.\n");
        return false;
    }
    const counts = try a.alloc(?u64, relations.len);
    @memset(counts, null);
    var failure: std.Io.Writer.Allocating = .init(a);
    if (countable.items.len != 0) if (try session.explore(relations, countable.items, &failure.writer)) |found| {
        var explored = found;
        defer explored.analyzed.deinit(session.gpa);
        if (session.ground(&explored.analyzed, explored.outputs, &.{}, &failure.writer) catch |e| if (e == error.OutOfMemory) return e else null) |grounded_value| {
            var grounded = grounded_value;
            defer grounded.deinit(session.gpa);
            for (countable.items, explored.outputs) |index, output| counts[index] = grounded.relation(output).row_count;
        }
    };
    var section: []const u8 = "";
    for (picked.items) |index| {
        const relation = relations[index];
        const count = counts[index];
        const reason: ?[]const u8 = if (count != null and count.? != 0)
            null
        else if (relation.entry.needs == .computed)
            "computed when queried"
        else
            info.emptyReason(relation.entry.needs) orelse if (count == null) "count unavailable" else null;
        if (session.request.format == .jsonl) {
            try out.writeAll("{\"name\":");
            try std.json.Stringify.value(relation.entry.name, .{}, out);
            try out.writeAll(",\"description\":");
            try std.json.Stringify.value(relation.entry.description, .{}, out);
            try out.writeAll(",\"columns\":[");
            for (relation.columns, relation.types, 0..) |name, ty, i| {
                try out.print("{s}{{\"name\":", .{if (i == 0) "" else ","});
                try std.json.Stringify.value(name, .{}, out);
                try out.print(",\"type\":\"{t}\"}}", .{ty});
            }
            try out.writeAll("],\"rows\":");
            if (count) |n| try out.print("{d}", .{n}) else try out.writeAll("null");
            try out.writeAll(",\"empty_reason\":");
            try std.json.Stringify.value(reason, .{}, out);
            try out.writeAll("}\n");
            continue;
        }
        const top = relation.entry.name[0..std.mem.indexOf(u8, relation.entry.name, "::").?];
        if (!std.mem.eql(u8, top, section)) {
            try out.print("{s}{s}\n", .{ if (section.len == 0) "" else "\n", if (std.mem.eql(u8, top, "model")) "model:: (`model::` may be omitted)" else "solution::" });
            try out.writeAll("   rows  relation  meaning\n");
            section = top;
        }
        var number: [24]u8 = undefined;
        const rows = if (count) |n| try std.fmt.bufPrint(&number, "{d}", .{n}) else "-";
        try out.splatByteAll(' ', 7 -| rows.len);
        const text = try signature(a, relation);
        try out.print("{s}  {s}  {s}", .{ rows, std.mem.cutPrefix(u8, text, "model::") orelse text, relation.entry.description });
        if (reason) |why| try out.print(" ({s}{s})", .{ if (count == null) "" else "empty: ", why });
        try out.writeByte('\n');
    }
    if (failure.written().len != 0 and session.request.format == .table) {
        try err.writeAll("note: row counts are unavailable; grounding the relations failed:\n");
        try err.writeAll(failure.written());
    }
    return true;
}

fn describe(session: Session, info: RunInfo, relations: []const Listed, name: []const u8, out: *std.Io.Writer, err: *std.Io.Writer) !bool {
    const a = session.a;
    const format = session.request.format;
    const index = resolve(relations, name) orelse {
        try unknownRelation(session, relations, name, err);
        return false;
    };
    const relation = relations[index];
    var explored = (try session.explore(relations, &.{index}, err)) orelse return false;
    defer explored.analyzed.deinit(session.gpa);
    var grounded = (try session.ground(&explored.analyzed, explored.outputs, &.{}, err)) orelse return false;
    defer grounded.deinit(session.gpa);
    const output_relation = grounded.relation(explored.outputs[0]);
    const total: u64 = output_relation.row_count;
    const reason = if (total == 0) info.emptyReason(relation.entry.needs) else null;
    const definition: ?[]const u8 = if (relation.line) |line| blk: {
        var lines = std.mem.splitScalar(u8, session.request.model, '\n');
        for (0..line) |_| _ = lines.next();
        break :blk std.mem.trim(u8, lines.next() orelse "", " \t\r");
    } else null;
    if (format == .table) {
        try out.print("{s}\n  {s}\n  rows: {d}", .{ try signature(a, relation), relation.entry.description, total });
        if (reason) |why| try out.print(" (empty: {s})", .{why});
        if (definition) |text| {
            try out.print("\n  defined at {s}:{d}: {s}\n", .{ session.request.model_path, relation.line.? + 1, try text_table.clip(a, text, 400) });
        } else try out.writeAll("\n  generated from the saved run\n");
        if (total == 0) return true;
        try out.writeByte('\n');
    } else if (format == .jsonl) {
        try out.writeAll("{\"describe\":");
        try std.json.Stringify.value(relation.entry.name, .{}, out);
        try out.writeAll(",\"description\":");
        try std.json.Stringify.value(relation.entry.description, .{}, out);
        try out.writeAll(",\"columns\":[");
        for (relation.columns, relation.types, 0..) |column, ty, i| {
            try out.print("{s}{{\"name\":", .{if (i == 0) "" else ","});
            try std.json.Stringify.value(column, .{}, out);
            try out.print(",\"type\":\"{t}\"}}", .{ty});
        }
        try out.print("],\"rows\":{d},\"empty_reason\":", .{total});
        try std.json.Stringify.value(reason, .{}, out);
        try out.writeAll(",\"defined_at\":");
        if (definition != null) try std.json.Stringify.value(try std.fmt.allocPrint(a, "{s}:{d}", .{ session.request.model_path, relation.line.? + 1 }), .{}, out) else try out.writeAll("null");
        try out.writeAll("}\n");
    }
    _ = try print(a, out, format, explored.outputs[0], output_relation, 0, format == .jsonl, .{ .limit = sample_rows, .total = total });
    return true;
}

/// Only format the visible edges, even when the result has millions of rows.
const Preview = struct {
    total: usize,
    edge: usize,

    fn len(p: Preview) usize {
        return if (p.edge == 0) p.total else 2 * p.edge + 1;
    }

    fn index(p: Preview, i: usize) ?usize {
        if (p.edge == 0 or i < p.edge) return i;
        if (i == p.edge) return null;
        return p.total - (p.len() - i);
    }
};

fn printTable(a: Allocator, out: *std.Io.Writer, output: Output, relation: *const Relation, rows: usize, sample: ?Sample) !void {
    const height: Preview = .{ .total = rows, .edge = if (rows > 20) 5 else 0 };
    const width: Preview = .{ .total = output.columns.len, .edge = if (output.columns.len > 10) 4 else 0 };
    const columns = try a.alloc([]const u8, width.len());
    for (columns, 0..) |*name, j| {
        name.* = if (width.index(j)) |col| try text_table.clip(a, output.columns[col], 80) else "...";
    }
    const cells = try a.alloc([]const u8, height.len() * width.len());
    for (0..height.len()) |i| for (0..width.len()) |j| {
        const slot = &cells[i * width.len() + j];
        slot.* = "...";
        const row = height.index(i) orelse continue;
        const col = width.index(j) orelse continue;
        const value = relation.value(row, col);
        slot.* = try cell(a, value, .table);
    };
    try text_table.write(a, out, columns, cells);
    if (width.edge != 0) {
        try out.print("({d} row{s} × {d} columns)\n", .{ relation.row_count, if (relation.row_count == 1) "" else "s", width.total });
    } else if (sample) |shown| {
        if (shown.total > rows) try out.print("(first {d} of {d} rows)\n", .{ rows, shown.total }) else try text_table.footer(out, rows);
    } else try text_table.footer(out, rows);
}

/// Prints one evaluated output in sorted order; returns the unsliced count
/// for ordinary queries, or the sample size for --describe.
fn print(a: Allocator, out: *std.Io.Writer, format: Format, output: Output, relation: *const Relation, index: usize, titled: bool, sample: ?Sample) !usize {
    assert(relation.sorted_unique);
    const rows: usize = if (sample) |s| @min(s.limit, relation.row_count) else relation.row_count;
    if (format == .table) {
        if (titled) try out.print("{s}{s}:\n", .{ if (index == 0) "" else "\n", output.title });
        try printTable(a, out, output, relation, rows, sample);
        return rows;
    }
    if (format == .csv) {
        for (output.columns, 0..) |name, col| try out.print("{s}{s}", .{ if (col == 0) "" else ",", name });
        try out.writeByte('\n');
    }
    var arena = std.heap.ArenaAllocator.init(a);
    defer arena.deinit();
    for (0..rows) |row| {
        defer _ = arena.reset(.retain_capacity);
        if (format == .jsonl) {
            try out.writeAll("{\"relation\":");
            try std.json.Stringify.value(output.title, .{}, out);
        }
        for (output.columns, 0..) |name, col| {
            if (format == .jsonl) {
                try out.writeByte(',');
                try std.json.Stringify.value(name, .{}, out);
                try out.writeByte(':');
            } else if (col != 0) try out.writeByte(',');
            try out.writeAll(try cell(arena.allocator(), relation.value(row, col), format));
        }
        try out.writeAll(if (format == .jsonl) "}\n" else "\n");
    }
    return rows;
}

/// Text for one value: JSON literals for JSONL, quoted strings only where the
/// format needs them.
fn cell(a: Allocator, value: Value, format: Format) ![]const u8 {
    const text = switch (value) {
        .string => |text| text,
        else => return text_table.cell(a, value, .{}),
    };
    return switch (format) {
        .table => blk: {
            const prefix = try text_table.clip(a, text, 80);
            break :blk text_table.clip(a, try text_table.escapeControl(a, prefix), 80);
        },
        .jsonl => std.json.Stringify.valueAlloc(a, text, .{}),
        .csv => if (std.mem.indexOfAny(u8, text, ",\"\n\r") == null) a.dupe(u8, text) else std.fmt.allocPrint(a, "\"{s}\"", .{try std.mem.replaceOwned(u8, a, text, "\"", "\"\"")}),
    };
}

pub const Format = enum { table, jsonl, csv };

/// What `run` does with the saved run.
pub const Mode = union(enum) {
    /// A single inline comprehension or expression without an output declaration.
    projection,
    value,
    /// Evaluate the outputs `Request.query` declares.
    query,
    /// Evaluate the model's own outputs, each with a title; nothing without.
    outputs,
    /// Status, objective, counts, and suggested next commands. Grounds nothing.
    overview,
    /// Print the named relations; the `model::` prefix may be omitted.
    show: []const []const u8,
    /// Every relation with typed columns and row count; names filter by prefix.
    list: []const []const u8,
    /// One relation: signature, meaning, row count, definition, first rows.
    describe: []const u8,
};

/// Receives typed outputs instead of rendered text. All arguments are borrowed
/// for the callback; consumers retaining data must copy it.
pub const RelationSink = struct {
    context: *anyopaque,
    accept: *const fn (*anyopaque, Output, *const Relation) anyerror!void,
};

pub const model_prefix = "module model {\n";
pub const model_suffix = "\n}\n";

/// A relation of the catalog shared by the exploring modes.
pub const Listed = struct {
    entry: Entry,
    constant: bool = false,
    /// Declaration in the analysis of model and prelude.
    id: Air.RelationId,
    columns: []const []const u8,
    types: []const types.Type,
    /// Zero-based model line of the first definition; null for generated
    /// relations.
    line: ?usize = null,
};

/// Every nameable `model::` relation (declaration order), then `solution::`.
pub fn catalog(a: Allocator, air: *const Air, model: *const Air, generated: []const Entry) ![]const Listed {
    var ids: std.StringHashMapUnmanaged(Air.RelationId) = .empty;
    try ids.ensureTotalCapacity(a, @intCast(air.relations.len));
    for (air.relations, 0..) |relation, id| ids.putAssumeCapacity(relation.name, @intCast(id));
    var listed: std.ArrayList(Listed) = .empty;
    try listed.ensureTotalCapacity(a, model.relations.len + air.outputs.len + generated.len);
    for (model.relations, 0..) |relation, model_id| {
        // Synthesized relations (e.g. inline range domains) are not nameable.
        if (!nameable(relation.name) or relation.metadata.properties.requires_binding or relation.choiceView() != null) continue;
        const name = try std.fmt.allocPrint(a, "model::{s}", .{relation.name});
        if (relation.metadata.role == .module_constant) {
            const id = ids.get(name) orelse continue;
            listed.appendAssumeCapacity(.{
                .entry = .{ .name = name, .description = "module constant" },
                .constant = true,
                .id = id,
                .columns = &.{"value"},
                .types = air.relations[id].columns,
                .line = definitionLine(model, @intCast(model_id)),
            });
            continue;
        }
        const entry: Entry = switch (relation.kind) {
            .relation => if (relation.choiceBits() != null) .{ .name = name, .description = "entity choice at its saved value", .needs = .assignment } else .{ .name = name, .description = "relation" },
            .minimize, .maximize => .{ .name = name, .description = try std.fmt.allocPrint(a, "objective ({t}), one value", .{relation.kind}), .needs = .assignment },
            .variable => for (generated) |entry| {
                if (std.mem.eql(u8, entry.name, name)) break entry;
            } else continue,
            .requirement => continue,
        };
        const id = ids.get(name) orelse continue;
        const line = definitionLine(model, @intCast(model_id));
        listed.appendAssumeCapacity(.{ .entry = entry, .id = id, .columns = try parameterNames(a, air, id), .types = air.relations[id].columns, .line = line });
    }
    // Outputs are skipped in the model's own analysis (`model`).
    for (air.outputs) |output| if (!output.in_query) {
        const name = air.relations[output.relation].name;
        listed.appendAssumeCapacity(.{ .entry = .{ .name = name, .description = "output", .needs = .assignment }, .id = output.relation, .columns = try parameterNames(a, air, output.relation), .types = air.relations[output.relation].columns });
    };
    for (generated) |entry| if (std.mem.startsWith(u8, entry.name, "solution::")) {
        const id = ids.get(entry.name).?;
        listed.appendAssumeCapacity(.{ .entry = entry, .id = id, .columns = try parameterNames(a, air, id), .types = air.relations[id].columns });
    };
    for (model.relations) |relation| if (relation.choiceBits() != null) {
        const id = ids.get(try std.fmt.allocPrint(a, "model::{s}", .{relation.name})) orelse continue;
        const name = try std.fmt.allocPrint(a, "solution::{s}::value", .{relation.name});
        try listed.append(a, .{ .entry = .{ .name = name, .description = "selected entity tuple", .needs = .assignment }, .id = id, .columns = try parameterNames(a, air, id), .types = air.relations[id].columns });
    };
    return listed.items;
}

/// Finds a relation by full name or by its name inside `model::`.
pub fn resolve(relations: []const Listed, name: []const u8) ?usize {
    for (relations, 0..) |relation, i| if (std.mem.eql(u8, relation.entry.name, name)) return i;
    for (relations, 0..) |relation, i| {
        const inner = std.mem.cutPrefix(u8, relation.entry.name, "model::") orelse continue;
        if (std.mem.eql(u8, inner, name)) return i;
    }
    return null;
}

fn unknownRelation(session: Session, relations: []const Listed, name: []const u8, err: *std.Io.Writer) !void {
    const target = try Ast.parseExpression(session.a, try session.a.dupeSentinel(u8, name, 0));
    if (target.errors.items.len == 0) {
        const id = target.rootDecls()[0];
        if (target.fullRead(id)) |read| {
            if (read.arguments.len != 0) {
                const family = target.getNodeSource(read.name);
                try err.writeAll("Expected a table name, got a keyed expression.\n");
                if (resolve(relations, family) != null)
                    try err.print("Use `mica query {s}` for the table or `mica explain '{s}'` for one instance.\n", .{ family, name })
                else
                    try unknownRelation(session, relations, family, err);
                return;
            }
        }
    }
    if (try saved_names.hint(session.a, session.model_tree, name, .table)) |hint| {
        try err.print("`{s}` is not a queryable table.\nhelp: {s}\n", .{ name, hint });
        return;
    }
    try err.print("Unknown relation `{s}`.\n", .{name});
    const last = if (std.mem.lastIndexOf(u8, name, "::")) |at| name[at + 2 ..] else name;
    var shown: usize = 0;
    for (relations) |relation| if (shown < 5 and last.len != 0 and std.mem.indexOf(u8, relation.entry.name, last) != null) {
        try err.print("{s}  {s}\n", .{ if (shown == 0) "Did you mean:\n" else "", relation.entry.name });
        shown += 1;
    };
    try err.writeAll("`mica query --list` lists every relation.\n");
}

/// `name(column: type, ...)`.
pub fn signature(a: Allocator, relation: Listed) ![]const u8 {
    var text: std.Io.Writer.Allocating = .init(a);
    try text.writer.print("{s}(", .{relation.entry.name});
    for (relation.columns, relation.types, 0..) |name, ty, i| try text.writer.print("{s}{s}: {t}", .{ if (i == 0) "" else ", ", name, ty });
    try text.writer.writeByte(')');
    return text.written();
}

/// The saved run's outcome, for explaining empty relations.
pub const RunInfo = struct {
    status: []const u8,
    has_primal: bool,
    has_duals: bool,
    has_baseline: bool = false,
    objective: ?f64,
    objective_name: ?[]const u8,
    /// Infeasible runs: how the conflict was found (a `Conflict.Method`
    /// name), or why nothing was.
    conflict_method: ?[]const u8,
    diagnosis_note: ?[]const u8,

    /// Why a relation needing `needs` has no rows in this run, if it is
    /// expected to be empty.
    pub fn emptyReason(self: RunInfo, needs: Needs) ?[]const u8 {
        return switch (needs) {
            .nothing => null,
            .assignment => if (self.has_primal) null else "no saved assignment",
            .duals => if (self.has_duals) null else "no LP duals saved (MIP or not optimal)",
            .diagnosis => if (self.has_primal) "feasible run" else null,
            .computed => null,
            .baseline => if (self.has_baseline) null else "no --baseline run given",
        };
    }
};

pub fn matches(name: []const u8, prefixes: []const []const u8) bool {
    if (prefixes.len == 0) return true;
    const inner = std.mem.cutPrefix(u8, name, "model::");
    for (prefixes) |prefix| {
        if (std.mem.startsWith(u8, name, prefix)) return true;
        if (inner) |rest| if (std.mem.startsWith(u8, rest, prefix)) return true;
    }
    return false;
}

pub const sample_rows = 5;

const Expression = struct { start: usize, text: []const u8, name: []const u8 };

/// Maps combined-source offsets back to the model or query file.
pub const Located = struct {
    expression: ?Expression = null,
    a: Allocator,
    request: Request,
    query: []const u8,
    query_path: []const u8,
    combined: []const u8,
    prelude_start: usize,
    query_start: usize,

    pub fn render(self: Located, err: *std.Io.Writer, start: usize, end: usize, message: []const u8, notes: []const Air.Diagnostic.Note, help: ?[]const u8) !void {
        try self.label(err, start, end, message, .err);
        for (notes) |note| try self.label(err, note.location.start, note.location.end, note.message, .note);
        if (help) |text| try err.print("help: {s}\n", .{text});
    }

    pub fn warn(self: Located, err: *std.Io.Writer, start: usize, end: usize, message: []const u8) !void {
        try self.label(err, start, end, message, .warning);
    }

    /// Whether `start` lies in the saved model (not the prelude or query).
    fn inModel(self: Located, start: usize) bool {
        return start < self.prelude_start;
    }

    fn modelOffset(self: Located, offset: usize) usize {
        return @min(offset -| model_prefix.len, self.request.model.len);
    }

    fn label(self: Located, err: *std.Io.Writer, start: usize, end: usize, message: []const u8, kind: ModelDiagnostics.Kind) !void {
        if (start >= self.query_start) {
            var local_start = start - self.query_start;
            var local_end = end - self.query_start;
            var source = self.query;
            if (self.expression) |expr| {
                if (local_start >= expr.start) {
                    source = expr.text;
                    local_start = @min(local_start - expr.start, source.len);
                    local_end = @min(local_end - expr.start, source.len);
                }
            }
            return switch (kind) {
                .err => SourceDiagnostic.render(err, self.query_path, source, local_start, local_end, message, self.request.color),
                .note => SourceDiagnostic.render(err, self.query_path, source, local_start, local_end, try std.fmt.allocPrint(self.a, "note: {s}", .{message}), self.request.color),
                .warning => SourceDiagnostic.renderWarning(err, self.query_path, source, local_start, local_end, message, self.request.color),
            };
        }
        if (start >= self.prelude_start) {
            // The prelude is generated; an error there is an mica bug.
            return err.print("internal error in the generated solution prelude: {s}\n  {s}\n", .{ message, self.combined[start..@min(end, self.combined.len)] });
        }
        // Offsets inside the module wrapper clamp to the model's ends.
        const model_start = self.modelOffset(start);
        const model_end = @max(self.modelOffset(end), model_start);
        if (self.request.model_diagnostics) |custom| return custom.render(custom.context, err, model_start, model_end, message, kind, self.request.color);
        return switch (kind) {
            .warning => SourceDiagnostic.renderWarning(err, self.request.model_path, self.request.model, model_start, model_end, message, self.request.color),
            .err, .note => SourceDiagnostic.render(err, self.request.model_path, self.request.model, model_start, model_end, message, self.request.color),
        };
    }
};

/// What a relation's rows depend on, to explain an empty relation.
pub const Needs = enum {
    nothing,
    /// Saved decision values: empty for runs without an assignment.
    assignment,
    /// Saved LP duals: empty for MIPs and runs without duals.
    duals,
    /// The infeasibility diagnosis, computed when a query uses it.
    diagnosis,
    /// Computed from the solver model when a query uses it.
    computed,
    /// A baseline run passed with `--baseline`.
    baseline,
};

/// A relation available to queries. Names and descriptions are owned by the
/// query arena.
pub const Entry = struct { name: []const u8, description: []const u8, needs: Needs = .nothing };

fn definitionLine(air: *const Air, id: Air.RelationId) ?usize {
    for (air.definitionsOf(id)) |i| {
        const d = air.definitions[i];
        if (d.start < d.end) return air.instructions[d.start].location.line;
    }
    return null;
}

/// Source parameter names of a declaration's first definition, or `k<i>`.
/// A column of a key of an entity with a composite key (`j.order`) is named
/// `j_order`, so the prelude can declare it.
pub fn parameterNames(a: Allocator, air: *const Air, id: Air.RelationId) ![]const []const u8 {
    const names = try air.columnNames(a, id);
    for (names, 0..) |text, i| {
        if (std.mem.indexOfScalar(u8, text, '.') == null) continue;
        const copy = try a.dupe(u8, text);
        std.mem.replaceScalar(u8, copy, '.', '_');
        names[i] = copy;
    }
    return names;
}

pub fn nameable(name: []const u8) bool {
    for (name) |ch| if (!std.ascii.isAlphanumeric(ch) and ch != '_' and ch != ':') return false;
    return name.len != 0;
}

pub const Output = struct {
    relation: Plan.RelationId,
    /// The declared name (without the `model::` the saved model is analyzed
    /// in), for table headings and file names.
    title: []const u8,
    columns: []const []const u8,
    types: []const types.Type,
};

/// The outputs of the query (`in_query`) or of the model, in declaration
/// order, with column names taken from their parameters.
pub fn outputRelations(a: Allocator, air: *const Air, in_query: bool) ![]Output {
    var outputs: std.ArrayList(Output) = .empty;
    for (air.outputs) |output| if (output.in_query == in_query) {
        const relation = air.relations[output.relation];
        const title = std.mem.cutPrefix(u8, relation.name, "model::") orelse relation.name;
        try outputs.append(a, .{ .relation = output.relation, .title = title, .columns = try air.columnNames(a, output.relation), .types = relation.columns });
    };
    return outputs.items;
}

/// An expectation of the saved model that holds after solving
/// (`Air.after_solve`), as the model analyzed with its outputs has it: each
/// conjunct of one is an expectation of its own (`{name}${i}`).
const Expectation = struct {
    relation: Air.RelationId,
    /// Its instances, `{name}$domain`; null when it quantifies nothing, so
    /// it has one instance, which holds when the relation has its row.
    domain: ?Air.RelationId,
    /// The sides of the comparison it checks (`RelationMetadata.Role.side`), for
    /// reporting its failing instances.
    sides: [2]?Air.RelationId = .{ null, null },
    /// Whether it reads a decision's saved values, which a run without an
    /// assignment does not have.
    skipped: bool = false,
};

/// Outputs and expectations that need the saved assignment, transitively.
fn decisionReaders(a: Allocator, air: *const Air, model: *const Air) ![]bool {
    // The model's decisions: the query reads their saved values under the
    // same names, in `model::`.
    var decision_names: std.StringHashMapUnmanaged(void) = .empty;
    for (model.relations) |relation| if (relation.kind == .variable) {
        const name = if (relation.choiceView()) |view| model.relations[view].name else relation.name;
        try decision_names.put(a, name, {});
    };
    var decisions: std.ArrayList(Air.RelationId) = .empty;
    for (air.relations, 0..) |relation, index| {
        const id: Air.RelationId = @intCast(index);
        const own = std.mem.cutPrefix(u8, relation.name, "model::") orelse continue;
        if (decision_names.contains(own)) try decisions.append(a, id);
    }
    return air.calls.callers.reach(a, decisions.items);
}

/// The expectations in `air` (the saved model `model` with its outputs), in
/// declaration order. Allocated in `a`.
fn expectationRelations(a: Allocator, air: *const Air, model: *const Air, include_decisions: bool) ![]const Expectation {
    if (model.after_solve.len == 0) return &.{};
    var expectations: std.ArrayList(Expectation) = .empty;
    for (air.relations, 0..) |relation, index| {
        if (relation.metadata.role == .expectation and std.mem.startsWith(u8, relation.name, "model::"))
            try expectations.append(a, .{ .relation = @intCast(index), .domain = null });
    }
    const reads = if (include_decisions) null else try decisionReaders(a, air, model);
    for (expectations.items) |*expectation| {
        const name = air.relations[expectation.relation].name;
        if (reads) |dependent| if (dependent[expectation.relation]) {
            expectation.skipped = true;
            continue;
        };
        for (air.relations, 0..) |relation, id| {
            if (relation.metadata.role == .instances) {
                const of = std.mem.cutSuffix(u8, relation.name, "$domain") orelse continue;
                if (std.mem.eql(u8, of, name)) expectation.domain = @intCast(id);
            } else if (relation.metadata.role == .side) for ([_][]const u8{ "$left", "$right" }, &expectation.sides) |suffix, *side| {
                const of = std.mem.cutSuffix(u8, relation.name, suffix) orelse continue;
                if (std.mem.eql(u8, of, name)) side.* = @intCast(id);
            };
        }
    }
    return expectations.items;
}

/// What evaluating `outputs` and `expectations` needs: their relations, and
/// the instances and compared sides of the expectations. Allocated in `a`.
fn groundedRoots(a: Allocator, air: *const Air, outputs: []const Output, expectations: []const Expectation) ![]const Air.RelationId {
    var list: std.ArrayList(Air.RelationId) = try .initCapacity(a, outputs.len + 4 * expectations.len);
    for (outputs) |output| list.appendAssumeCapacity(output.relation);
    for (expectations) |expectation| {
        // A skipped check must not demand aggregate contributions from an
        // assignment that does not exist.
        if (expectation.skipped) continue;
        list.appendAssumeCapacity(expectation.relation);
        if (expectation.domain) |domain| list.appendAssumeCapacity(domain);
        for (expectation.sides) |side| if (side) |id| list.appendAssumeCapacity(id);
    }
    // Checks aren't calls: a data column typed by an entity needs its
    // keys even when the query never explicitly reads that entity.
    try air.includeIntegrityRoots(a, &list);
    return list.items;
}

/// The instances of `expectation` that do not hold in `state`, as
/// evaluation reports those of an expectation before solving
/// (`evaluation/model.zig`); null when all hold. Sorts the relations it
/// reads. Samples are allocated in `a`.
fn expectationFailure(gpa: Allocator, a: Allocator, state: *Database, expectation: Expectation, name: []const u8) !?SolverModel.ExpectFailure {
    const holding = &state.relations[expectation.relation];
    const domain = if (expectation.domain) |id| &state.relations[id] else null;
    if (!holding.sorted_unique) try holding.sortAndDeduplicate(gpa);
    if (domain) |rows| if (!rows.sorted_unique) try rows.sortAndDeduplicate(gpa);
    return model_build.expectationFailure(a, expectation.relation, name, domain, holding);
}

/// The first `limit` of `total` rows, for `--describe`.
pub const Sample = struct { limit: usize, total: u64 };
