//! Batch-pipelined operator graph driver with relation/recursive commit boundaries.
//! Operator dispatch happens once per operator/batch, with typed column loops
//! inside kernels. Joins build a hash multimap of right-side row IDs, preserving
//! all matches for non-unique keys. Streams may contain duplicates; committed
//! relations have set semantics.
//!
//! execute runs from scratch, clearing a compatible Database. Recursive stages
//! read immutable round snapshots and commit all targets together. On failure,
//! Database may contain completed rounds; calling execute again starts fresh.
//!
//! Decision-valued operators record variables, affine forms, and guard sets
//! into the caller's `Grounding`.
const std = @import("std");
const assert = std.debug.assert;
const Plan = @import("../planning/Plan.zig");
const Air = @import("../language/Air.zig");
const Database = @import("Database.zig");
const Relation = @import("../storage/Relation.zig");
const types = @import("../types.zig");
const Allocator = std.mem.Allocator;
const profile = @import("../diagnostics/profile.zig");
const progress = @import("../diagnostics/progress.zig");
const operators = @import("operators.zig");
const kernels = @import("kernels.zig");
const affine = @import("affine.zig");
const Grounding = @import("Grounding.zig");
const model = @import("model.zig");
const undefined_rows = @import("undefined.zig");

pub const Options = struct {
    /// Complete data-only stages restored from a committed snapshot.
    restored: ?[]const bool = null,
    batch_size: usize = 1024,
    disk_buffer: Relation.DiskIterator.BufferOptions = .{},
    /// Receives variables, forms, rows, and guard sets of decision-valued
    /// operators; required when the plan has any.
    grounding: ?*Grounding = null,
    /// Per operator: rows reaching a partial operation without a result
    /// (see `undefined.zig`). Caller-owned, `plan.graph.operators.len` long.
    undefined_rows: ?[]u64 = null,
    /// Set to the relation a data-dependent error is about
    /// (`TooManyAlternatives`), so callers can point at its source.
    failed: ?*?Plan.RelationId = null,
    /// Collects every keyed relation with two rows of the same key; with it,
    /// evaluation continues past them and fails with `DuplicateKey` at the
    /// end. Keys are allocated with `gpa`; the caller frees them.
    duplicates: ?*std.ArrayList(Duplicate) = null,
};

/// A keyed relation with `count` keys that have more than one row; `key` is
/// the first of them, written like a tuple, e.g. `("north", 2)`.
pub const Duplicate = struct { relation: Plan.RelationId, key: []const u8, count: usize };

/// `UnsupportedAffineModel`: the plan's affine gate (`Plan.affine.ineligible`,
/// the one definition of what grounding supports) rejected it; operators
/// assert what the gate checks, so such a plan is never evaluated.
/// `DuplicateKey`: a keyed relation has two rows with the same key.
pub const Error = operators.Error || error{ IncompatibleState, UnsupportedAffineModel, DuplicateKey };

pub fn execute(gpa: Allocator, plan: *const Plan, state: *Database, options: Options) Error!void {
    const status = progress.start("Evaluating", plan.stages.len);
    defer status.end();
    const block = profile.beginBlock("eval.execute");
    defer profile.endBlock(block);
    try check(plan, state, options);
    for (state.relations, 0..) |*relation, id| {
        if (options.restored) |hits| if (hits[id]) continue;
        try clear(gpa, relation);
    }
    defer if (options.undefined_rows) |counts| undefined_rows.ignoreSides(plan, counts);
    for (plan.stages) |stage| {
        if (options.restored) |hits| if (hits[stage.relations[0]]) continue;
        try executeStage(gpa, plan, state, stage, options);
    }
    if (options.duplicates) |duplicates| if (duplicates.items.len != 0) {
        if (options.failed) |failed| failed.* = duplicates.items[0].relation;
        return error.DuplicateKey;
    };
}

/// Evaluates again the stages that read the run's results
/// (`Plan.Stage.round`), after `execute` and with the results of the latest
/// solve attached to their scans (`RoundResults`). Their relations are
/// emptied first; every other relation keeps its rows, and `grounding`
/// keeps what earlier evaluations recorded.
pub fn executeRound(gpa: Allocator, plan: *const Plan, state: *Database, options: Options) Error!void {
    const status = progress.start("Evaluating results", 0);
    defer status.end();
    const block = profile.beginBlock("eval.execute_round");
    defer profile.endBlock(block);
    try check(plan, state, options);
    for (plan.stages) |stage| if (stage.round) {
        for (stage.relations) |id| try clear(gpa, &state.relations[id]);
    };
    defer if (options.undefined_rows) |counts| undefined_rows.ignoreSides(plan, counts);
    for (plan.stages) |stage| if (stage.round) try executeStage(gpa, plan, state, stage, options);
    if (options.duplicates) |duplicates| if (duplicates.items.len != 0) {
        if (options.failed) |failed| failed.* = duplicates.items[0].relation;
        return error.DuplicateKey;
    };
}

fn check(plan: *const Plan, state: *const Database, options: Options) Error!void {
    if (options.batch_size == 0) return error.InvalidBatchSize;
    if (plan.affine.ineligible != null) return error.UnsupportedAffineModel;
    if (plan.relations.len != state.relations.len) return error.IncompatibleState;
    for (plan.relations, state.relations) |expected, actual| {
        if (actual.schema.len != expected.columns.len + @intFromBool(expected.guarded)) return error.IncompatibleState;
    }
}

/// Evaluates one stage over the stages before it, to its fixed point.
fn executeStage(gpa: Allocator, plan: *const Plan, state: *Database, stage: Plan.Stage, options: Options) Error!void {
    if (stage.initial_rules.len == 0) return;
    const name = plan.relations[stage.relations[0]].name;
    var timer = progress.Evaluation.init(name);
    const previous = progress.evaluation;
    progress.evaluation = &timer;
    defer progress.evaluation = previous;
    defer timer.check(true);
    const stage_status = progress.startWith(name, 0, .{ .recursive = stage.recursive, .relations = stage.relations.len, .rules = stage.initial_rules.len });
    defer {
        var rows: u64 = 0;
        for (stage.relations) |id| rows += state.relations[id].row_count;
        timer.retained(rows);
        stage_status.endWith(.{ .output_rows = rows });
    }
    if (!stage.recursive and stage.initial_rules.len == 1) if (snapshotEntry(plan, state, stage.initial_rules[0])) |entry| {
        const block_load = profile.beginBlock("eval.load_entry");
        defer profile.endBlock(block_load);
        const target = &state.relations[plan.rules[stage.initial_rules[0]].target];
        {
            var loaded = try entry.source.load(gpa);
            errdefer loaded.deinit(gpa);
            try permute(gpa, &loaded, entry.order);
            target.deinit(gpa);
            target.* = loaded;
        }
        // The database now owns the snapshot, even when key validation fails.
        try checkKeys(gpa, plan, state, stage, options.duplicates, options.failed);
        return;
    };
    const stage_block = profile.beginBlock("eval.stage");
    defer profile.endBlock(stage_block);
    var runtime: Runtime = .{ .gpa = gpa, .plan = plan, .state = state, .stage = stage, .batch_size = options.batch_size, .disk_buffer = options.disk_buffer, .grounding = options.grounding, .undefined_rows = options.undefined_rows, .failed = options.failed };
    const candidates = try runtime.emptyStage();
    defer deinitRelations(gpa, candidates);
    for (stage.initial_rules) |rule| try runtime.evaluateRule(rule, null, candidates);
    if (!stage.recursive) {
        try runtime.commitNonrecursive(candidates);
        try checkKeys(gpa, plan, state, stage, options.duplicates, options.failed);
        return;
    }
    var deltas = try runtime.commit(candidates);
    defer deinitRelations(gpa, deltas);
    while (hasRows(deltas)) {
        const round_status = progress.start("Recursive round", 0);
        defer round_status.end();
        const round_block = profile.beginBlock("eval.recursive_round");
        defer profile.endBlock(round_block);
        for (candidates) |*relation| relation.clearRetainingCapacity();
        runtime.deltas = deltas;
        for (stage.iterations) |iteration| {
            if (iteration.delta_scan) |scan| {
                const id = plan.graph.get(scan).data.scan.source.relation;
                if (deltas[runtime.localIndex(id)].row_count == 0) continue;
            }
            try runtime.evaluateRule(iteration.rule, iteration.delta_scan, candidates);
        }
        const next = try runtime.commit(candidates);
        deinitRelations(gpa, deltas);
        deltas = next;
    }
    // The known relations grew in place round by round; compact them once.
    for (stage.relations) |id| try state.relations[id].freeze(gpa);
    try checkKeys(gpa, plan, state, stage, options.duplicates, options.failed);
}

/// Empties `relation` for a new evaluation. A relation loaded from a
/// snapshot entry (`snapshotEntry`) is frozen, so it is replaced by an
/// empty one of its schema.
fn clear(gpa: Allocator, relation: *Relation) Relation.Error!void {
    if (relation.frozen_buffer == null) return relation.clearRetainingCapacity();
    var empty = try Relation.init(gpa, relation.schema);
    errdefer empty.deinit(gpa);
    relation.deinit(gpa);
    relation.* = empty;
}

/// The snapshot entry rule `rule_id` copies, when its relation is exactly
/// that entry, its columns maybe in another order: the rule only scans an
/// external source, binding a distinct variable to each column it reads
/// (`define r(a: i64) -> (b: f64) { @"duckdb://t"(a, _, b) }`), maybe projected
/// on all of them in another order (`order`, the entry column of each
/// relation column; null for the entry's own order), and nothing about the
/// relation is decision-dependent or changed (`Air.changes`). The snapshot
/// holds the entry without repeats (`Inputs.snapshot`), so it is read as it
/// is instead of evaluated, appended and sorted again (`permute`). Null for
/// any other rule, or a scan not attached to a file.
pub fn snapshotEntry(plan: *const Plan, state: *const Database, rule_id: Plan.RuleId) ?struct { source: Relation.DiskSource, order: ?[]const u32 } {
    const rule = plan.rules[rule_id];
    const relation = plan.relations[rule.target];
    if (rule.sink != null or rule.domain != .rows or rule.changes.len != 0 or relation.guarded) return null;
    for (relation.symbolic) |symbolic| if (symbolic) return null;
    for (plan.rules) |other| for (other.changes) |change| {
        if (change.target == rule.target or change.base == rule.target) return null;
    };
    var id = rule.root;
    var order: ?[]const u32 = null;
    if (plan.graph.get(id).data == .project) {
        const project = plan.graph.get(id).data.project;
        if (project.unguard or project.distinct) return null;
        id = project.input;
        order = project.indices;
    }
    const op = plan.graph.get(id);
    if (op.guarded or op.data != .scan or op.data.scan.source != .external) return null;
    if (op.columns.len != relation.columns.len) return null;
    for (op.data.scan.arguments, 0..) |argument, i| {
        if (argument != .column or argument.column != i) return null;
    }
    if (order) |indices| for (indices, 0..) |index, i| {
        // A permutation: each entry column once.
        if (index >= op.columns.len or std.mem.indexOfScalar(u32, indices[0..i], index) != null) return null;
    };
    for (relation.columns, 0..) |ty, i| if (op.columns[if (order) |indices| indices[i] else i].type != ty) return null;
    return .{ .source = state.externalSource(id) orelse return null, .order = order };
}

/// Reorders the columns of `relation` so that column `i` is its column
/// `order[i]`, and sorts its rows again. They stay distinct, and stay sorted
/// by the leading columns the two orders share, so only rows within a run
/// of those move (`Relation.sortWithinRuns`); without any, they are sorted
/// whole. Scans of a relation in its own order are ordered, which joins and
/// estimates rely on.
fn permute(gpa: Allocator, relation: *Relation, order: ?[]const u32) Relation.Error!void {
    const indices = order orelse return;
    assert(indices.len == relation.columns.len);
    const columns = try gpa.dupe(@TypeOf(relation.columns[0]), relation.columns);
    defer gpa.free(columns);
    const schema = try gpa.dupe(Relation.Type, relation.schema);
    defer gpa.free(schema);
    var identity = true;
    for (indices, 0..) |index, i| {
        relation.columns[i] = columns[index];
        @constCast(relation.schema)[i] = schema[index];
        identity = identity and index == i;
    }
    if (identity) return;
    relation.sorted_unique = false;
    var shared: usize = 0;
    while (shared < indices.len and indices[shared] == shared) shared += 1;
    if (shared == 0) return relation.sortAndDeduplicate(gpa);
    try relation.sortWithinRuns(gpa, shared);
}

/// Records each keyed relation of `stage` with two rows of the same key in
/// `duplicates`, or without it fails with `DuplicateKey`, setting `failed`.
/// A relation read by value without keys (`Air.Key.prefix`) has
/// a key of the prefix it is read by: of no columns for `fee`, so any two
/// rows share it. Rows of guarded relations hold under conditions on
/// decisions, so their keys are not compared.
fn checkKeys(gpa: Allocator, plan: *const Plan, state: *const Database, stage: Plan.Stage, duplicates: ?*std.ArrayList(Duplicate), failed: ?*?Plan.RelationId) Error!void {
    for (stage.relations) |id| {
        const plan_relation = plan.relations[id];
        if (plan_relation.guarded) continue;
        if (plan_relation.key == .none) continue;
        const prefix = if (plan_relation.key.readPrefix()) |width| try gpa.alloc(u32, width) else null;
        defer if (prefix) |columns| gpa.free(columns);
        if (prefix) |columns| for (columns, 0..) |*column, c| {
            column.* = @intCast(c);
        };
        const keys = prefix orelse plan_relation.key.columns;
        const relation = &state.relations[id];
        const found = try duplicateKeys(gpa, relation, keys) orelse continue;
        const list = duplicates orelse {
            if (failed) |out| out.* = id;
            return error.DuplicateKey;
        };
        const key = renderKey(gpa, relation, found.row, keys) catch return error.OutOfMemory;
        errdefer gpa.free(key);
        try list.append(gpa, .{ .relation = id, .key = key, .count = found.count });
    }
}

/// Values of `relation`'s columns `columns` that are no value of `keys`'s
/// columns `key_columns` (an entity's keys, one column or a composite key):
/// how many distinct ones, and a rendered sample of the first, e.g. `"nort"`
/// or `("A17", 3)`. Null when there are none. The sample is allocated with
/// `gpa`; the caller frees it.
pub fn missingKeys(gpa: Allocator, relation: *const Relation, columns: []const u32, keys: *const Relation, key_columns: []const u32) Allocator.Error!?struct { count: usize, sample: []const u8 } {
    assert(columns.len == key_columns.len and columns.len != 0);
    if (relation.row_count == 0) return null;
    const sorted = try gpa.alloc(usize, keys.row_count);
    defer gpa.free(sorted);
    for (sorted, 0..) |*row, i| row.* = i;
    const Rows = struct {
        relation: *const Relation,
        columns: []const u32,

        fn order(a: @This(), row: usize, b: @This(), other: usize) std.math.Order {
            for (a.columns, b.columns) |left, right| {
                const result = kernels.compareCells(a.relation.column(left), row, b.relation.column(right), other);
                if (result != .eq) return result;
            }
            return .eq;
        }

        fn lessThan(rows: @This(), x: usize, y: usize) bool {
            return rows.order(x, rows, y) == .lt;
        }
    };
    const key_rows: Rows = .{ .relation = keys, .columns = key_columns };
    const value_rows: Rows = .{ .relation = relation, .columns = columns };
    std.mem.sort(usize, sorted, key_rows, Rows.lessThan);
    // Distinct missing values: sort the missing rows by value.
    var missing: std.ArrayList(usize) = .empty;
    defer missing.deinit(gpa);
    for (0..relation.row_count) |row| {
        var low: usize = 0;
        var high: usize = sorted.len;
        var found = false;
        while (low < high) {
            const middle = low + (high - low) / 2;
            switch (key_rows.order(sorted[middle], value_rows, row)) {
                .lt => low = middle + 1,
                .gt => high = middle,
                .eq => {
                    found = true;
                    break;
                },
            }
        }
        if (!found) try missing.append(gpa, row);
    }
    if (missing.items.len == 0) return null;
    std.mem.sort(usize, missing.items, value_rows, Rows.lessThan);
    var count: usize = 1;
    for (missing.items[0 .. missing.items.len - 1], missing.items[1..]) |a, b| {
        if (value_rows.order(a, value_rows, b) != .eq) count += 1;
    }
    const sample = renderKey(gpa, relation, missing.items[0], columns) catch return error.OutOfMemory;
    if (columns.len > 1) return .{ .count = count, .sample = sample };
    // `renderKey` writes a tuple; a single value reads better without it.
    defer gpa.free(sample);
    return .{ .count = count, .sample = try gpa.dupe(u8, sample[1 .. sample.len - 1]) };
}

pub fn renderKey(gpa: Allocator, relation: *const Relation, row: usize, keys: []const u32) (Allocator.Error || std.Io.Writer.Error)![]const u8 {
    var text: std.Io.Writer.Allocating = .init(gpa);
    defer text.deinit();
    try text.writer.writeByte('(');
    for (keys, 0..) |column, i| {
        if (i != 0) try text.writer.writeAll(", ");
        switch (relation.value(row, column)) {
            .string => |s| try text.writer.print("\"{s}\"", .{s}),
            inline else => |v| try text.writer.print("{any}", .{v}),
        }
    }
    try text.writer.writeByte(')');
    return text.toOwnedSlice();
}

/// The keys of `relation` (its `keys` columns) with more than one row: how
/// many, and a row of the first. Null when every key has one row.
/// The first row of a key two rows share, and how many keys rows share.
/// Sorted rows (`sorted_unique`) whose leading columns are keys have rows of
/// equal leading keys together: with all keys leading, equal keys are
/// adjacent; with some, the rest are compared within each run of equal
/// leading keys. Otherwise the rows are sorted by key first.
fn duplicateKeys(gpa: Allocator, relation: *const Relation, keys: []const u32) Allocator.Error!?struct { row: usize, count: usize } {
    if (relation.row_count < 2) return null;
    const Context = struct {
        relation: *const Relation,
        keys: []const u32,
        fn order(c: @This(), a: usize, b: usize) std.math.Order {
            for (c.keys) |column| {
                const cells = c.relation.column(column);
                const result = kernels.compareCells(cells, a, cells, b);
                if (result != .eq) return result;
            }
            return .eq;
        }
        fn lessThan(c: @This(), a: usize, b: usize) bool {
            return c.order(a, b) == .lt;
        }
    };
    // The leading key columns of the rows' order.
    var leading: std.ArrayList(u32) = .empty;
    defer leading.deinit(gpa);
    var rest: std.ArrayList(u32) = .empty;
    defer rest.deinit(gpa);
    const width: u32 = @intCast(relation.schema.len);
    var position: u32 = 0;
    while (relation.sorted_unique and position < width and std.mem.indexOfScalar(u32, keys, position) != null) : (position += 1) {
        try leading.append(gpa, position);
    }
    for (keys) |column| if (std.mem.indexOfScalar(u32, leading.items, column) == null) try rest.append(gpa, column);
    const all: Context = .{ .relation = relation, .keys = keys };
    var first: ?usize = null;
    var count: usize = 0;
    if (leading.items.len != 0) {
        const runs: Context = .{ .relation = relation, .keys = leading.items };
        const within: Context = .{ .relation = relation, .keys = rest.items };
        var members: std.ArrayList(usize) = .empty;
        defer members.deinit(gpa);
        var start: usize = 0;
        while (start < relation.row_count) {
            var end = start + 1;
            while (end < relation.row_count and runs.order(start, end) == .eq) end += 1;
            if (end - start > 1) {
                // A run of equal leading keys: sort its rows by the rest.
                members.clearRetainingCapacity();
                for (start..end) |row| try members.append(gpa, row);
                if (rest.items.len != 0) std.sort.pdq(usize, members.items, within, Context.lessThan);
                var i: usize = 0;
                while (i + 1 < members.items.len) : (i += 1) {
                    if (within.order(members.items[i], members.items[i + 1]) != .eq) continue;
                    if (first == null) first = members.items[i];
                    count += 1;
                    while (i + 1 < members.items.len and within.order(members.items[i], members.items[i + 1]) == .eq) i += 1;
                }
            }
            start = end;
        }
        return if (first) |row| .{ .row = row, .count = count } else null;
    }
    const rows = try gpa.alloc(usize, relation.row_count);
    defer gpa.free(rows);
    for (rows, 0..) |*row, i| row.* = i;
    std.sort.pdq(usize, rows, all, Context.lessThan);
    var i: usize = 0;
    while (i + 1 < rows.len) : (i += 1) {
        if (all.order(rows[i], rows[i + 1]) != .eq) continue;
        if (first == null) first = rows[i];
        count += 1;
        // Skip the rest of this key's rows.
        while (i + 1 < rows.len and all.order(rows[i], rows[i + 1]) == .eq) i += 1;
    }
    return if (first) |row| .{ .row = row, .count = count } else null;
}

fn hasRows(relations: []const Relation) bool {
    for (relations) |relation| if (relation.row_count != 0) return true;
    return false;
}

fn deinitRelations(gpa: Allocator, relations: []Relation) void {
    for (relations) |*relation| relation.deinit(gpa);
    gpa.free(relations);
}

const Runtime = struct {
    gpa: Allocator,
    plan: *const Plan,
    state: *Database,
    stage: Plan.Stage,
    batch_size: usize,
    disk_buffer: Relation.DiskIterator.BufferOptions,
    deltas: []const Relation = &.{},
    grounding: ?*Grounding = null,
    undefined_rows: ?[]u64 = null,
    failed: ?*?Plan.RelationId = null,

    fn localIndex(rt: *const Runtime, id: Plan.RelationId) usize {
        for (rt.stage.relations, 0..) |relation, i| if (relation == id) return i;
        unreachable;
    }

    fn emptyStage(rt: *const Runtime) Error![]Relation {
        const relations = try rt.gpa.alloc(Relation, rt.stage.relations.len);
        var initialized: usize = 0;
        errdefer {
            for (relations[0..initialized]) |*relation| relation.deinit(rt.gpa);
            rt.gpa.free(relations);
        }
        for (rt.stage.relations, relations) |id, *relation| {
            relation.* = try Relation.init(rt.gpa, rt.state.relations[id].schema);
            initialized += 1;
        }
        return relations;
    }

    fn evaluateRule(rt: *Runtime, rule_id: Plan.RuleId, delta_scan: ?Plan.OpId, candidates: []Relation) Error!void {
        rt.evaluateRuleInner(rule_id, delta_scan, candidates) catch |e| {
            // Callers point at the declaration whose bounds are ambiguous.
            if (e == error.AmbiguousDecisionBounds) if (rt.failed) |failed| {
                failed.* = rt.plan.rules[rule_id].target;
            };
            return e;
        };
    }

    fn evaluateRuleInner(rt: *Runtime, rule_id: Plan.RuleId, delta_scan: ?Plan.OpId, candidates: []Relation) Error!void {
        const block = profile.beginBlock("eval.rule");
        defer profile.endBlock(block);
        const rule = rt.plan.rules[rule_id];
        const candidate = &candidates[rt.localIndex(rule.target)];
        const before = candidate.row_count;
        var batches: usize = 0;
        var inputs: std.ArrayList(operators.InputSize) = .empty;
        defer inputs.deinit(rt.gpa);
        const status = progress.startWith(rt.plan.relations[rule.target].name, 0, .{
            .rule = rule_id,
            .delta_scan = delta_scan,
            .columns = candidate.schema.len,
            .operator = @tagName(rt.plan.graph.get(rule.root).data),
        });
        defer status.endWith(.{ .inputs = inputs.items, .output_rows = candidate.row_count - before, .batches = batches });
        // A `choose` rule's keys are its instance domain (see `operators.Decisions`).
        var domain: ?Relation = if (rt.plan.graph.get(rule.root).data == .decisions and rt.grounding != null)
            try model.decisionDomain(rt.gpa, rt.plan, rt.state, rt.grounding.?, .{ .batch_size = rt.batch_size, .disk_buffer = rt.disk_buffer }, rule)
        else
            null;
        defer if (domain) |*keys| keys.deinit(rt.gpa);
        var graph = try operators.Graph.init(rt.gpa, rt.plan.graph, rt.state, rule.root, .{
            .inputs = if (progress.spans != null) &inputs else null,
            .batch_size = rt.batch_size,
            .disk_buffer = rt.disk_buffer,
            .delta_scan = delta_scan,
            .delta_relation = if (delta_scan) |id| &rt.deltas[rt.localIndex(rt.plan.graph.get(id).data.scan.source.relation)] else null,
            .program = rt.plan,
            .grounding = rt.grounding,
            .undefined_rows = rt.undefined_rows,
            .decision_domain = if (domain) |*keys| keys else null,
        });
        defer graph.deinit();
        var adapter = try Adapter.init(rt.gpa, rt.plan.relations[rule.target], rt.plan.graph.get(rule.root), rt.batch_size, rt.grounding);
        defer adapter.deinit(rt.gpa);
        const preserve_order = candidate.row_count == 0 and graph.root.sortedUnique() and adapter.lifts.len == 0;
        if (graph.root.exactRows()) |rows| {
            const count = std.math.cast(usize, rows) orelse return error.TooManyRows;
            try candidate.ensureTotalCapacityPrecise(rt.gpa, std.math.add(usize, candidate.row_count, count) catch return error.TooManyRows);
        }
        while (try graph.next()) |batch| {
            try candidate.appendBatch(rt.gpa, try adapter.adapt(batch));
            batches += 1;
        }
        if (preserve_order) candidate.sorted_unique = true;
    }

    /// Nonrecursive stages have no consumers of a delta. Prepare all candidates
    /// before swapping, so allocation failure leaves state slots unchanged.
    fn commitNonrecursive(rt: *Runtime, candidates: []Relation) Error!void {
        const block = profile.beginBlock("eval.commit_nonrecursive");
        defer profile.endBlock(block);
        const status = progress.start("Committing results", 0);
        defer status.end();
        for (candidates, rt.stage.relations) |*candidate, id| {
            try candidate.sortAndDeduplicate(rt.gpa);
            if (rt.plan.relations[id].guarded) mergeGuards(rt.gpa, rt.grounding.?, candidate) catch |e| {
                if (e == error.TooManyAlternatives) if (rt.failed) |failed| {
                    failed.* = id;
                };
                return e;
            };
            try candidate.freeze(rt.gpa);
        }
        for (candidates, rt.stage.relations) |*candidate, id| {
            assert(rt.state.relations[id].row_count == 0);
            std.mem.swap(Relation, candidate, &rt.state.relations[id]);
        }
    }

    /// The rows of `candidates` not yet known, as the deltas of the next
    /// round, added to the known relations. A failed allocation leaves every
    /// known relation's rows as they were.
    fn commit(rt: *Runtime, candidates: []Relation) Error![]Relation {
        const status = progress.start("Committing results", 0);
        defer status.end();
        const block = profile.beginBlock("eval.commit");
        defer profile.endBlock(block);
        const delta = try rt.emptyStage();
        errdefer deinitRelations(rt.gpa, delta);
        for (candidates, delta, rt.stage.relations) |*candidate, *new, id| {
            try candidate.sortAndDeduplicate(rt.gpa);
            try rt.difference(new, candidate, &rt.state.relations[id]);
            try new.freeze(rt.gpa);
        }
        if (!hasRows(delta)) return delta;
        // The known relations grow in place by their new rows (sorted,
        // unique, and disjoint from them: `difference`), so a round costs
        // its new rows, not everything known: only their strings are
        // interned, and only rows after the first insertion point move.
        // Every merge is prepared before any is applied.
        const merges = try rt.gpa.alloc(Relation.Merge, delta.len);
        defer rt.gpa.free(merges);
        var prepared: usize = 0;
        defer for (merges[0..prepared]) |*merge| merge.deinit(rt.gpa);
        for (merges, delta, rt.stage.relations) |*merge, *new, id| {
            merge.* = try rt.state.relations[id].prepareMerge(rt.gpa, new);
            prepared += 1;
        }
        for (merges, delta, rt.stage.relations) |*merge, *new, id| rt.state.relations[id].applyMerge(merge, new);
        return delta;
    }

    fn difference(rt: *const Runtime, out: *Relation, source: *const Relation, known: *const Relation) Error!void {
        const block = profile.beginBlock("eval.difference");
        defer profile.endBlock(block);
        var buffer = try Buffer.init(rt.gpa, out.schema, rt.batch_size);
        defer buffer.deinit(rt.gpa);
        const selected = try rt.gpa.alloc(usize, rt.batch_size);
        defer rt.gpa.free(selected);
        const descriptors = try rt.gpa.alloc(Relation.ColumnSlice, source.schema.len);
        defer rt.gpa.free(descriptors);
        // Both relations' columns, once; rows compare without rebuilding them.
        const known_columns = try rt.gpa.alloc(Relation.ColumnSlice, known.schema.len);
        defer rt.gpa.free(known_columns);
        const source_columns = try rt.gpa.alloc(Relation.ColumnSlice, source.schema.len);
        defer rt.gpa.free(source_columns);
        for (known_columns, source_columns, 0..) |*k, *c, col| {
            k.* = known.column(col);
            c.* = source.column(col);
        }
        var cursor = source.iterator(rt.batch_size, descriptors) catch unreachable;
        var offset: usize = 0;
        var k: usize = 0;
        while (cursor.next()) |batch| {
            const count = switch (uniformType(source.schema) orelse .string) {
                inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |tag| typed: {
                    // Every column of one fixed-width type: typed slices.
                    const T = @FieldType(Relation.Value, @tagName(tag));
                    const typed_known = try rt.gpa.alloc([]const T, known_columns.len);
                    defer rt.gpa.free(typed_known);
                    const typed_source = try rt.gpa.alloc([]const T, source_columns.len);
                    defer rt.gpa.free(typed_source);
                    for (typed_known, typed_source, known_columns, source_columns) |*tk, *ts, kc, sc| {
                        tk.* = @field(kc, @tagName(tag));
                        ts.* = @field(sc, @tagName(tag));
                    }
                    break :typed mergeNew(TypedRows(T){ .left = typed_known, .right = typed_source }, known.row_count, offset, batch.row_count, &k, selected);
                },
                else => mergeNew(CellRows{ .left = known_columns, .right = source_columns }, known.row_count, offset, batch.row_count, &k, selected),
            };
            for (batch.columns, 0..) |col, i| buffer.gather(i, col, selected[0..count]);
            try buffer.flush(rt.gpa, out, count);
            offset += batch.row_count;
        }
        // A subsequence of sorted unique candidates is sorted and unique.
        out.sorted_unique = true;
    }
};

/// The rows `offset..offset + rows` of a sorted relation that the sorted
/// relation `known` (`known_rows` rows from `k.*`) lacks, as batch rows into
/// `selected`, searching `known` from `k.*` on. Returns their number.
fn mergeNew(compare: anytype, known_rows: usize, offset: usize, rows: usize, k: *usize, selected: []usize) usize {
    const Before = struct {
        compare: @TypeOf(compare),
        row: usize,
        pub fn less(before: @This(), index: usize) bool {
            return before.compare.order(index, before.row) == .lt;
        }
    };
    var count: usize = 0;
    for (0..rows) |row| {
        // Galloping: few new rows among many known cost O(log) each, not a
        // walk over every known row.
        k.* = Relation.gallop(Before{ .compare = compare, .row = offset + row }, k.*, known_rows);
        const new = k.* == known_rows or compare.order(k.*, offset + row) != .eq;
        if (new) {
            selected[count] = row;
            count += 1;
        }
    }
    return count;
}

/// The type all columns share, if they share one.
fn uniformType(schema: []const Relation.Type) ?Relation.Type {
    if (schema.len == 0) return null;
    for (schema[1..]) |ty| if (ty != schema[0]) return null;
    return schema[0];
}

/// Rows of two relations whose columns all have the type `T`.
fn TypedRows(comptime T: type) type {
    return struct {
        left: []const []const T,
        right: []const []const T,
        inline fn order(c: @This(), a: usize, b: usize) std.math.Order {
            for (c.left, c.right) |l, r| {
                if (l[a] < r[b]) return .lt;
                if (l[a] > r[b]) return .gt;
            }
            return .eq;
        }
    };
}

/// Rows of two relations of any columns, compared cell by cell.
const CellRows = struct {
    left: []const Relation.ColumnSlice,
    right: []const Relation.ColumnSlice,
    inline fn order(c: CellRows, a: usize, b: usize) std.math.Order {
        for (c.left, c.right) |l, r| switch (kernels.compareCells(l, a, r, b)) {
            .eq => {},
            else => |result| return result,
        };
        return .eq;
    }
};

const Buffer = kernels.Buffer;

/// Converts a rule's output rows to its relation's physical layout: data in a
/// decision-valued relation column becomes constant forms, and a guarded
/// relation fed by an unguarded rule gets the true set.
const Adapter = struct {
    const Lift = struct { column: u32, forms: []u64 };
    views: []Relation.ColumnSlice = &.{},
    lifts: []Lift = &.{},
    trues: []u64 = &.{},
    grounding: ?*Grounding = null,

    fn init(gpa: Allocator, relation: Plan.Relation, root: *const Plan.Operator, batch_size: usize, grounding: ?*Grounding) Error!Adapter {
        assert(root.columns.len == relation.columns.len);
        var count: usize = 0;
        for (relation.symbolic, root.columns) |symbolic, column| count += @intFromBool(symbolic and !column.symbolic);
        const pad = relation.guarded and !root.guarded;
        if (count == 0 and !pad) return .{};
        var adapter: Adapter = .{ .grounding = grounding };
        errdefer adapter.deinit(gpa);
        adapter.views = try gpa.alloc(Relation.ColumnSlice, relation.columns.len + @intFromBool(relation.guarded));
        adapter.lifts = try gpa.alloc(Lift, count);
        for (adapter.lifts) |*lift| lift.forms = &.{};
        var index: usize = 0;
        for (relation.symbolic, root.columns, 0..) |symbolic, column, i| if (symbolic and !column.symbolic) {
            if (grounding == null) return error.MissingGrounding;
            adapter.lifts[index] = .{ .column = @intCast(i), .forms = try gpa.alloc(u64, batch_size) };
            index += 1;
        };
        if (pad) {
            adapter.trues = try gpa.alloc(u64, batch_size);
            @memset(adapter.trues, Grounding.true_set);
        }
        return adapter;
    }

    fn deinit(adapter: *Adapter, gpa: Allocator) void {
        for (adapter.lifts) |lift| gpa.free(lift.forms);
        gpa.free(adapter.lifts);
        gpa.free(adapter.views);
        gpa.free(adapter.trues);
    }

    fn adapt(adapter: *Adapter, batch: Relation.Batch) Error!Relation.Batch {
        if (adapter.views.len == 0) return batch;
        @memcpy(adapter.views[0..batch.columns.len], batch.columns);
        if (adapter.trues.len != 0) adapter.views[batch.columns.len] = .{ .u64 = adapter.trues[0..batch.row_count] };
        for (adapter.lifts) |lift| {
            const forms = lift.forms[0..batch.row_count];
            try affine.lift(adapter.grounding.?, batch.columns[lift.column], forms);
            adapter.views[lift.column] = .{ .u64 = forms };
        }
        return .{ .columns = adapter.views, .row_count = batch.row_count };
    }
};

/// The guard sets of a tuple's rows are the alternatives under which it
/// holds, an implicit 'or' of its witnesses (`a or b`, an `exists` with
/// several witnesses, a negated conjunction). Normalized per tuple: a true
/// witness makes the tuple true, false witnesses add nothing (a tuple with
/// only false witnesses keeps one false row), and an alternative whose rows
/// include another's is implied by it and dropped. `relation` is sorted, so
/// a tuple's rows are adjacent with the guard set last; the result keeps
/// that order.
fn mergeGuards(gpa: Allocator, grounding: *const Grounding, relation: *Relation) Error!void {
    const width = relation.schema.len - 1;
    var keep: std.ArrayList(usize) = .empty;
    defer keep.deinit(gpa);
    try keep.ensureTotalCapacity(gpa, relation.row_count);
    const sets = relation.column(width).u64;
    var start: usize = 0;
    while (start < relation.row_count) {
        var end = start + 1;
        while (end < relation.row_count and sameTuple(relation, start, end, width)) end += 1;
        // Guard sets ascend: true (0), then false (1), then the others.
        if (sets[start] == Grounding.true_set or end - start == 1) {
            keep.appendAssumeCapacity(start);
        } else {
            const first = if (sets[start] == Grounding.false_set) start + 1 else start;
            if (end - first > Grounding.max_alternatives) return error.TooManyAlternatives;
            const absorb = end - first <= absorb_limit;
            for (first..end) |row| {
                const implied = absorb and for (first..end) |other| {
                    if (other != row and contains(grounding.members(sets[row]), grounding.members(sets[other]))) break true;
                } else false;
                if (!implied) keep.appendAssumeCapacity(row);
            }
        }
        start = end;
    }
    if (keep.items.len == relation.row_count) return;
    var compact = try Relation.init(gpa, relation.schema);
    errdefer compact.deinit(gpa);
    try compact.ensureTotalCapacityPrecise(gpa, keep.items.len);
    const views = try gpa.alloc(Relation.ColumnSlice, relation.schema.len);
    defer gpa.free(views);
    for (keep.items) |row| try compact.appendBatch(gpa, relation.view(row, row + 1, views));
    compact.sorted_unique = true;
    relation.deinit(gpa);
    relation.* = compact;
}

/// Alternatives of one tuple compared pairwise for absorption, at most.
const absorb_limit = 64;

/// Whether the sorted row set `superset` contains every row of `subset`.
fn contains(superset: []const Grounding.RowId, subset: []const Grounding.RowId) bool {
    if (subset.len > superset.len) return false;
    var i: usize = 0;
    for (subset) |row| {
        while (i < superset.len and superset[i] < row) i += 1;
        if (i == superset.len or superset[i] != row) return false;
        i += 1;
    }
    return true;
}

fn sameTuple(relation: *const Relation, a: usize, b: usize, width: usize) bool {
    for (0..width) |col| if (kernels.compareCells(relation.column(col), a, relation.column(col), b) != .eq) return false;
    return true;
}

test "duplicate keys are found by run, by sort, or between adjacent rows" {
    const gpa = std.testing.allocator;
    // Rows sorted by (a, b, c): keys (a, c) repeat (1, 5) in rows 0 and 2,
    // which are not adjacent.
    var relation = try Relation.init(gpa, &.{ .i64, .i64, .i64 });
    defer relation.deinit(gpa);
    const a = [_]i64{ 1, 1, 1, 2 };
    const b = [_]i64{ 1, 2, 3, 1 };
    const c = [_]i64{ 5, 6, 5, 7 };
    try relation.appendBatch(gpa, .{ .columns = &.{ .{ .i64 = &a }, .{ .i64 = &b }, .{ .i64 = &c } }, .row_count = 4 });
    try relation.sortAndDeduplicate(gpa);
    // `a` leads: compared within its runs.
    const by_run = (try duplicateKeys(gpa, &relation, &.{ 0, 2 })).?;
    try std.testing.expectEqual(@as(usize, 0), by_run.row);
    try std.testing.expectEqual(@as(usize, 1), by_run.count);
    // Keys (c) alone do not lead: sorted by key.
    const by_sort = (try duplicateKeys(gpa, &relation, &.{2})).?;
    try std.testing.expectEqual(@as(usize, 1), by_sort.count);
    // Keys (a, b), all leading: adjacent rows, none equal.
    try std.testing.expectEqual(null, try duplicateKeys(gpa, &relation, &.{ 0, 1 }));
    // Key (a) alone: one key with three rows, one with one.
    const leading = (try duplicateKeys(gpa, &relation, &.{0})).?;
    try std.testing.expectEqual(@as(usize, 1), leading.count);
}
