//! Solver input from an evaluated plan: one root per requirement
//! instance and objective, requirement rows from the instances' guard sets, and
//! objective coefficients from the objective's form. Instances are the rows
//! of the rule's planned domain (`Plan.Rule.domain`).
//!
//! An instance whose relation has several rows (several guard sets) holds
//! when any of them does: a disjunction. It is normalized first: strict and
//! `!=` rows become closed rows over integral terms (`Grounding.closed`; a
//! `!=` splits its alternative in two), constant rows decide, duplicate
//! and implied (superset) alternatives go, and rows common to all
//! alternatives are stated once. Surviving alternatives have binary guards
//! and stated comparisons. Bound propagation on unconditional rows tightens
//! each comparison's maximum violation. Solver preparation chooses how to
//! encode each guard after grounding has finished.
//!
//! Lifetimes: the returned model owns everything in its arena; the Plan,
//! Database, and Grounding may be released afterwards. Disjunctions waiting
//! for their bounds live in the builder's `pending_arena`.
const std = @import("std");
const assert = std.debug.assert;
const Plan = @import("../planning/Plan.zig");
const SolverModel = @import("../solver/Model.zig");
const Constraints = @import("../solver/Constraints.zig");
const Relation = @import("../storage/Relation.zig");
const types = @import("../types.zig");
const Database = @import("Database.zig");
const Grounding = @import("Grounding.zig");
const MatrixFamily = @import("MatrixFamily.zig");
const operators = @import("operators.zig");
const kernels = @import("kernels.zig");
const profile = @import("../diagnostics/profile.zig");
const Propagation = @import("../solver/Propagation.zig");
const Allocator = std.mem.Allocator;

pub const Options = struct {
    families: ?[]?MatrixFamily = null,
    batch_size: usize = 1024,
    disk_buffer: Relation.DiskIterator.BufferOptions = .{},
    /// Set to the relation a data-dependent error is about
    /// (`ObjectiveNotUnique`, `InexactObjectiveValue`).
    failed: ?*?Plan.RelationId = null,
    /// Receives each instance with two or more alternatives after
    /// normalization, before big-M lowering simplifies it with the bounds
    /// (for comparing with the semantics). Alternatives live in `arena`.
    record: ?Record = null,
    /// The instances of the lazy requirements (`Plan.Relation.round`): a
    /// model with any is built from these, not from the rows of the latest
    /// evaluation, which holds one round's instances.
    lazy: ?*const Lazy = null,

    pub const Record = struct { arena: Allocator, list: *std.ArrayList(Disjunction) };
    /// A root and its alternatives, sorted sets of closed grounding rows.
    pub const Disjunction = struct { root: u32, alternatives: []const []const Grounding.RowId };
};

pub const Error = operators.Error || error{ ObjectiveNotUnique, InexactObjectiveValue, InvalidInput, UnboundedDisjunct, InexactStrictComparison, LazyAlternatives };

/// The instances the lazy requirements of a plan have so far. A lazy
/// requirement selects its instances from the results of the latest solve
/// (`Plan.Relation.round`), so each round's evaluation holds only the
/// instances of that round. They accumulate here, by key: an instance
/// selected again holds the rows of every round that selected it, each
/// grounded with the data of its round. `absorb` adds a round.
///
/// Lifetimes: owned by the caller of `init`; guard sets and rows are IDs of
/// the `Grounding` every round records into, which must outlive it.
pub const Lazy = struct {
    /// One per lazy requirement, in rule order.
    pools: []Pool,
    /// Per `Grounding.RowId`: whether an instance of a pool has the row.
    known: std.DynamicBitSetUnmanaged = .{},

    pub const Pool = struct {
        requirement: Plan.RelationId,
        /// The instances, sorted by key: the requirement's columns, then
        /// the guard set (`Grounding.SetId`) of the instance's rows.
        instances: Relation,
    };

    pub fn init(gpa: Allocator, plan: *const Plan) Relation.Error!Lazy {
        var count: usize = 0;
        for (plan.rules) |rule| count += @intFromBool(isLazy(plan, rule));
        const pools = try gpa.alloc(Pool, count);
        errdefer gpa.free(pools);
        var initialized: usize = 0;
        errdefer for (pools[0..initialized]) |*made| made.instances.deinit(gpa);
        var schema: std.ArrayList(types.Type) = .empty;
        defer schema.deinit(gpa);
        for (plan.rules) |rule| {
            if (!isLazy(plan, rule)) continue;
            schema.clearRetainingCapacity();
            try schema.appendSlice(gpa, plan.relations[rule.target].columns);
            try schema.append(gpa, .u64);
            pools[initialized] = .{ .requirement = rule.target, .instances = try Relation.init(gpa, schema.items) };
            initialized += 1;
        }
        return .{ .pools = pools };
    }

    pub fn deinit(lazy: *Lazy, gpa: Allocator) void {
        for (lazy.pools) |*owned| owned.instances.deinit(gpa);
        gpa.free(lazy.pools);
        lazy.known.deinit(gpa);
        lazy.* = undefined;
    }

    fn isLazy(plan: *const Plan, rule: Plan.Rule) bool {
        const relation = plan.relations[rule.target];
        return rule.sink == .requirement and relation.round and relation.role != .expectation;
    }

    fn pool(lazy: *const Lazy, requirement: Plan.RelationId) ?*const Pool {
        for (lazy.pools) |*candidate| if (candidate.requirement == requirement) return candidate;
        return null;
    }
};

/// Adds the instances the lazy requirements have in `state`, after an
/// evaluation of the round's stages (`Evaluator.executeRound`), to `lazy`.
/// Returns how many constraint rows they add that no instance had: with
/// none, the solved model already states everything the round selects,
/// and the run has reached its fixed point.
pub fn absorb(gpa: Allocator, plan: *const Plan, state: *const Database, grounding: *Grounding, options: Options, lazy: *Lazy) Error!usize {
    var builder: Builder = .{ .gpa = gpa, .a = undefined, .plan = plan, .state = state, .grounding = grounding, .options = options, .pending_arena = .init(gpa), .scratch = .init(gpa) };
    defer builder.deinit();
    var added: usize = 0;
    for (plan.rules) |rule| {
        if (!Lazy.isLazy(plan, rule)) continue;
        const target = for (lazy.pools) |*candidate| {
            if (candidate.requirement == rule.target) break candidate;
        } else unreachable;
        added += try builder.absorb(rule, target, &lazy.known);
    }
    return added;
}

/// Build the solver input after `Evaluator.execute` filled `state` and
/// `grounding`. Roots are ordered stage by stage, rule by rule.
pub fn build(gpa: Allocator, plan: *const Plan, state: *const Database, grounding: *Grounding, options: Options) Error!SolverModel {
    return buildFor(gpa, plan, state, grounding, options, .linear);
}

/// Physical constraint-rows / objective-terms operator. All indices and
/// scratch storage are local; assembly consumes its output in plan order.
pub fn materializeFamily(gpa: Allocator, plan: *const Plan, state: *const Database, grounding: *Grounding, options: Options, rule: Plan.Rule, f: *MatrixFamily) Error!void {
    assert(rule.changes.len == 0 and options.record == null);
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    var local: Builder = .{ .gpa = gpa, .a = scratch.allocator(), .plan = plan, .state = state, .grounding = grounding, .options = options, .pending_arena = .init(gpa), .scratch = .init(gpa) };
    defer local.deinit();
    const sink = rule.sink.?;
    if (sink == .requirement) {
        try local.requirement(rule, f);
    } else try local.objective(rule, sink == .maximize);
    _ = try Builder.solverIndex(local.lower.items.len);
    _ = try Builder.solverIndex(local.columns.items.len);
    try f.materialize(&local, sink != .requirement);
    f.pending = local.pending;
    local.pending = .empty;
    f.arena = local.pending_arena;
    local.pending_arena = .init(gpa);
}

pub fn buildFor(gpa: Allocator, plan: *const Plan, state: *const Database, grounding: *Grounding, options: Options, policy: Constraints.Policy) Error!SolverModel {
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    var builder: Builder = .{ .gpa = gpa, .a = a, .plan = plan, .state = state, .grounding = grounding, .options = options, .pending_arena = .init(gpa), .scratch = .init(gpa) };
    defer builder.deinit();
    for (plan.stages) |stage| for (stage.initial_rules) |rule_id| {
        const rule = plan.rules[rule_id];
        const sink = rule.sink orelse continue;
        if (options.families) |families| if (families[rule.target]) |*f| {
            try builder.appendFamily(rule, f);
            continue;
        };
        switch (sink) {
            .requirement => try builder.requirement(rule, null),
            .minimize, .maximize => try builder.objective(rule, sink == .maximize),
        }
    };
    const decisions = grounding.variables.items.len;
    try builder.indicators.ensureTotalCapacity(gpa, decisions);
    // The decision columns of one key share its keys (`Grounding.ownKeys`):
    // copied once, as each declaration's name is.
    var shared: []const types.Value = &.{};
    var copied: []const types.Value = &.{};
    for (grounding.variables.items, 0..) |source, id| {
        if (source.keys.ptr != shared.ptr or source.keys.len != shared.len) {
            shared = source.keys;
            copied = try copyValues(a, source.keys);
        }
        builder.indicators.appendAssumeCapacity(.{
            .id = @intCast(id),
            .declaration = source.declaration,
            .keys = copied,
            .column = source.column,
            .name = try builder.relationName(source.declaration),
            .kind = source.kind,
            .lower = source.lower,
            .upper = source.upper,
        });
    }
    try builder.lowerDisjunctions();
    const variables = try a.dupe(SolverModel.Variable, builder.indicators.items);
    try builder.starts.append(gpa, try Builder.solverIndex(builder.columns.items.len));
    const input: Constraints = .{
        .alternatives = builder.alternatives.items,
        .matrix = .{
            .lower = builder.lower.items,
            .upper = builder.upper.items,
            .starts = builder.starts.items,
            .columns = builder.columns.items,
            .values = builder.values.items,
            .roots = builder.row_roots.items,
            .objectives = builder.objectives.items,
            .objective_columns = builder.objective_columns.items,
            .objective_values = builder.objective_values.items,
        },
    };
    var failed_root: ?u32 = null;
    const prepared = input.prepare(a, policy, &failed_root) catch |err| {
        if (failed_root) |root| return builder.fail(builder.roots.items[root].declaration, err);
        return err;
    };
    var model: SolverModel = .{
        .arena = undefined,
        .variables = variables,
        .roots = try a.dupe(SolverModel.Root, builder.roots.items),
        .matrix = prepared.matrix,
        .drops = try a.dupe(SolverModel.Drop, builder.drops.items),
        .expect_failures = try a.dupe(SolverModel.ExpectFailure, builder.expect_failures.items),
        .alternatives = prepared.alternatives,
        .largest_big_m = prepared.largest_big_m,
    };
    try model.matrix.validate(variables.len, model.roots.len);
    model.arena = arena;
    return model;
}

/// The decision keys of the `choose` rule `rule` (its planned instance
/// domain), evaluated over `state`, which must hold the relations it reads;
/// null when the body's rows define the decisions. Sorted and distinct;
/// owned by the caller.
pub fn decisionDomain(gpa: Allocator, plan: *const Plan, state: *const Database, grounding: *Grounding, options: Options, rule: Plan.Rule) operators.Error!?Relation {
    const root = switch (rule.domain) {
        .op => |id| id,
        .rows => return null,
    };
    var builder: Builder = .{ .gpa = gpa, .a = undefined, .plan = plan, .state = state, .grounding = grounding, .options = options, .pending_arena = .init(gpa), .scratch = .init(gpa) };
    defer builder.deinit();
    return try builder.evaluate(root);
}

const Builder = struct {
    gpa: Allocator,
    /// The model arena: roots' keys and names.
    a: Allocator,
    plan: *const Plan,
    state: *const Database,
    grounding: *Grounding,
    options: Options,
    roots: std.ArrayList(SolverModel.Root) = .empty,
    /// Relation names copied into `a`, by relation (`relationName`).
    names: []?[]const u8 = &.{},
    lower: std.ArrayList(f64) = .empty,
    upper: std.ArrayList(f64) = .empty,
    /// Solver-model indices (`solverIndex`), like `SolverModel.Matrix`.
    starts: std.ArrayList(u32) = .empty,
    columns: std.ArrayList(u32) = .empty,
    values: std.ArrayList(f64) = .empty,
    row_roots: std.ArrayList(u32) = .empty,
    objectives: std.ArrayList(SolverModel.Matrix.Objective) = .empty,
    objective_columns: std.ArrayList(u32) = .empty,
    objective_values: std.ArrayList(f64) = .empty,
    /// Contents in the model arena `a`.
    drops: std.ArrayList(SolverModel.Drop) = .empty,
    expect_failures: std.ArrayList(SolverModel.ExpectFailure) = .empty,
    /// Disjunctive instances, lowered once every unconditional row is known
    /// (`lowerDisjunctions`). Their alternatives live in `pending_arena`.
    pending: std.ArrayList(Pending) = .empty,
    pending_arena: std.heap.ArenaAllocator,
    /// Per-instance scratch, reset after each disjunctive instance.
    scratch: std.heap.ArenaAllocator,
    /// The solver's variables: the grounding's decisions, then indicators.
    /// Keys and names in the model arena `a`.
    indicators: std.ArrayList(SolverModel.Variable) = .empty,
    alternatives: std.ArrayList(Constraints.Alternative) = .empty,

    /// A requirement instance with two or more alternatives, each a sorted
    /// set of closed rows, no row common to all of them.
    const Pending = MatrixFamily.Pending;

    fn deinit(b: *Builder) void {
        inline for (.{ "roots", "lower", "upper", "starts", "columns", "values", "row_roots", "objectives", "objective_columns", "objective_values", "drops", "expect_failures", "pending", "indicators", "alternatives" }) |name| @field(b, name).deinit(b.gpa);
        b.pending_arena.deinit();
        b.scratch.deinit();
    }

    fn appendFamily(b: *Builder, rule: Plan.Rule, f: *const MatrixFamily) Error!void {
        try b.pending.ensureUnusedCapacity(b.gpa, f.pending.items.len);
        for (f.pending.items) |pending| {
            var rebased = pending;
            rebased.root = try solverIndex(b.roots.items.len + pending.root);
            b.pending.appendAssumeCapacity(rebased);
        }
        const keys = &f.tables[MatrixFamily.roots].?;
        const rows = &f.tables[MatrixFamily.rows].?;
        const terms = &f.tables[MatrixFamily.terms].?;
        const columns = terms.column(1).u32;
        const values = terms.column(2).f64;
        if (rule.sink.? != .requirement) {
            const maximize = rule.sink.? == .maximize;
            const root = try b.addRoot(rule, if (maximize) .maximize else .minimize, &.{});
            const start = try solverIndex(b.objective_columns.items.len);
            try b.objective_columns.appendSlice(b.gpa, columns);
            try b.objective_values.appendSlice(b.gpa, values);
            try b.objectives.append(b.gpa, .{ .root = root, .maximize = maximize, .offset = keys.column(0).f64[0], .start = start, .end = try solverIndex(b.objective_columns.items.len) });
            return;
        }
        const base = try solverIndex(b.roots.items.len);
        const tuple = try b.gpa.alloc(types.Value, keys.schema.len);
        defer b.gpa.free(tuple);
        try b.roots.ensureUnusedCapacity(b.gpa, keys.row_count);
        for (0..keys.row_count) |i| {
            for (tuple, 0..) |*v, j| v.* = keys.value(i, j);
            _ = try b.addRoot(rule, .requirement, tuple);
        }
        const first = try solverIndex(b.columns.items.len);
        _ = try solverIndex(b.columns.items.len + columns.len);
        try b.columns.appendSlice(b.gpa, columns);
        try b.values.appendSlice(b.gpa, values);
        inline for (.{ "lower", "upper", "row_roots", "starts" }) |field| try @field(b, field).ensureUnusedCapacity(b.gpa, rows.row_count);
        for (rows.column(1).u32, rows.column(2).u32, rows.column(3).u64, rows.column(4).u64) |root, offset, lo, hi| {
            b.row_roots.appendAssumeCapacity(base + root);
            b.starts.appendAssumeCapacity(first + offset);
            b.lower.appendAssumeCapacity(@bitCast(lo));
            b.upper.appendAssumeCapacity(@bitCast(hi));
        }
    }

    /// The name of relation `id` in the model arena, copied once.
    fn relationName(b: *Builder, id: Plan.RelationId) Allocator.Error![]const u8 {
        if (b.names.len == 0) {
            b.names = try b.a.alloc(?[]const u8, b.plan.relations.len);
            @memset(b.names, null);
        }
        if (b.names[id]) |text| return text;
        const text = try b.a.dupe(u8, b.plan.relations[b.plan.relations[id].role.choiceView() orelse id].name);
        b.names[id] = text;
        return text;
    }

    fn addRoot(b: *Builder, rule: Plan.Rule, kind: @FieldType(SolverModel.Root, "kind"), keys: []const types.Value) Error!u32 {
        const id = try solverIndex(b.roots.items.len);
        try b.roots.append(b.gpa, .{
            .declaration = rule.target,
            .keys = try copyValues(b.a, keys),
            .name = try b.relationName(rule.target),
            .root = id,
            .kind = kind,
        });
        return id;
    }

    /// One root per instance; the rows of its guard sets (false if the body
    /// has no row for the instance): one set is a conjunction of rows,
    /// several are alternatives (`instance`).
    /// The roots of a lazy requirement: its instances so far.
    fn pooled(b: *Builder, rule: Plan.Rule, pool: *const Lazy.Pool) Error!void {
        const width = b.plan.relations[rule.target].columns.len;
        const stated = &pool.instances;
        assert(stated.schema.len == width + 1);
        const keys = try b.gpa.alloc(types.Value, width);
        defer b.gpa.free(keys);
        for (0..stated.row_count) |row| {
            for (keys, 0..) |*key, col| key.* = stated.value(row, col);
            const root = try b.addRoot(rule, .requirement, keys);
            try b.instance(rule.target, root, &.{stated.column(width).u64[row]});
        }
    }

    /// Merges the instances of the lazy requirement of `rule` in `state`
    /// into `pool` (`absorb`), marking their rows in `known`. Returns how
    /// many rows were not marked before.
    fn absorb(b: *Builder, rule: Plan.Rule, pool: *Lazy.Pool, known: *std.DynamicBitSetUnmanaged) Error!usize {
        const relation = &b.state.relations[rule.target];
        const width = b.plan.relations[rule.target].columns.len;
        const guarded = b.plan.relations[rule.target].guarded;
        assert(relation.schema.len == width + @intFromBool(guarded) and relation.sorted_unique);
        var domain = try b.instances(rule, width);
        defer domain.deinit(b.gpa);
        if (domain.row_count == 0) return 0;
        const old = &pool.instances;
        var merged = try Relation.init(b.gpa, old.schema);
        errdefer merged.deinit(b.gpa);
        try merged.ensureTotalCapacityPrecise(b.gpa, old.row_count + domain.row_count);
        const tuple = try b.gpa.alloc(types.Value, width + 1);
        defer b.gpa.free(tuple);
        var added: usize = 0;
        var matched: usize = 0;
        var kept: usize = 0;
        for (0..domain.row_count) |row| {
            // All three are sorted by the key columns; merge.
            while (kept < old.row_count and compareKeys(old, kept, &domain, row, width) == .lt) : (kept += 1) {
                for (tuple, 0..) |*value, col| value.* = old.value(kept, col);
                try merged.appendRow(b.gpa, tuple);
            }
            while (matched < relation.row_count and compareKeys(relation, matched, &domain, row, width) == .lt) matched += 1;
            var end = matched;
            while (end < relation.row_count and compareKeys(relation, end, &domain, row, width) == .eq) end += 1;
            // Several rows are alternatives, which the rows of an earlier
            // round cannot be conjoined with as one guard set.
            if (end - matched > 1) return b.fail(rule.target, error.LazyAlternatives);
            var set: u64 = if (end == matched) Grounding.false_set else if (guarded) relation.column(width).u64[matched] else Grounding.true_set;
            if (kept < old.row_count and compareKeys(old, kept, &domain, row, width) == .eq) {
                set = try b.grounding.conjoin(old.column(width).u64[kept], set);
                kept += 1;
            }
            for (b.grounding.members(set)) |member| {
                if (member >= known.bit_length) try known.resize(b.gpa, @max(@as(usize, member) + 1, known.bit_length * 2), false);
                if (known.isSet(member)) continue;
                known.set(member);
                added += 1;
            }
            for (tuple[0..width], 0..) |*value, col| value.* = domain.value(row, col);
            tuple[width] = .{ .u64 = set };
            try merged.appendRow(b.gpa, tuple);
        }
        while (kept < old.row_count) : (kept += 1) {
            for (tuple, 0..) |*value, col| value.* = old.value(kept, col);
            try merged.appendRow(b.gpa, tuple);
        }
        // Appended in key order, one row per key.
        try merged.sortAndDeduplicate(b.gpa);
        old.deinit(b.gpa);
        pool.instances = merged;
        return added;
    }

    fn requirement(b: *Builder, rule: Plan.Rule, family: ?*MatrixFamily) Error!void {
        if (b.options.lazy) |lazy| if (lazy.pool(rule.target)) |pool| return b.pooled(rule, pool);
        const relation = &b.state.relations[rule.target];
        const width = b.plan.relations[rule.target].columns.len;
        const guarded = b.plan.relations[rule.target].guarded;
        assert(relation.schema.len == width + @intFromBool(guarded) and relation.sorted_unique);
        var domain = try b.instances(rule, width);
        // The domain is already the sorted root-key relation. Transfer
        // ownership directly instead of copying keys into temporary roots.
        defer if (family == null) domain.deinit(b.gpa);
        if (family) |f| f.tables[MatrixFamily.roots] = domain;
        if (b.plan.relations[rule.target].role == .expectation) {
            if (try expectationFailure(b.a, rule.target, b.plan.relations[rule.target].name, &domain, relation)) |failure| {
                var diagnostic = failure;
                diagnostic.reads = try expectationReads(b.a, b.plan, b.state, rule.target);
                diagnostic.sides = try expectationSides(b.a, b.plan, b.state, rule.target, failure.samples);
                try b.expect_failures.append(b.gpa, diagnostic);
            }
            return;
        }
        const keys = try b.gpa.alloc(types.Value, width);
        defer b.gpa.free(keys);
        var matched: usize = 0;
        const constant = [2]u64{ Grounding.false_set, Grounding.true_set };
        for (0..domain.row_count) |row| {
            // Both are sorted by the key columns; merge. An instance's rows
            // (one per alternative) are adjacent.
            while (matched < relation.row_count and compareKeys(relation, matched, &domain, row, width) == .lt) matched += 1;
            var end = matched;
            while (end < relation.row_count and compareKeys(relation, end, &domain, row, width) == .eq) end += 1;
            const sets: []const u64 = if (end == matched) constant[0..1] else if (guarded) relation.column(width).u64[matched..end] else constant[1..2];
            const root = if (family != null) try solverIndex(row) else blk: {
                for (keys, 0..) |*key, col| key.* = domain.value(row, col);
                break :blk try b.addRoot(rule, .requirement, keys);
            };
            try b.instance(rule.target, root, sets);
        }
        try b.dropped(rule, &domain);
    }

    /// The rows of an instance that holds under any of the guard sets
    /// `sets`. One set of closed rows is the common case: its rows as they
    /// are (a constant contradiction stays one, for the run to report).
    fn instance(b: *Builder, declaration: Plan.RelationId, root: u32, sets: []const u64) Error!void {
        if (sets.len == 1) {
            const members = b.grounding.members(sets[0]);
            const closed = for (members) |member| {
                if (b.grounding.rowSense(member) != .closed) break false;
            } else true;
            if (closed) {
                for (members) |member| try b.addRow(root, member);
                return;
            }
        }
        defer _ = b.scratch.reset(.retain_capacity);
        const scratch = &b.scratch;
        const alternatives = (try b.normalize(scratch.allocator(), declaration, sets)) orelse return;
        switch (alternatives.len) {
            0 => return b.addRow(root, 0),
            1 => for (alternatives[0]) |member| try b.addRow(root, member),
            else => {
                if (b.options.record) |record| {
                    const copy = try record.arena.alloc([]const Grounding.RowId, alternatives.len);
                    for (copy, alternatives) |*dest, alternative| dest.* = try record.arena.dupe(Grounding.RowId, alternative);
                    try record.list.append(record.arena, .{ .root = root, .alternatives = copy });
                }
                // Rows every alternative has hold either way.
                var common: std.ArrayList(Grounding.RowId) = .empty;
                for (alternatives[0]) |member| {
                    const everywhere = for (alternatives[1..]) |other| {
                        if (std.sort.binarySearch(Grounding.RowId, other, member, compareRows) == null) break false;
                    } else true;
                    if (everywhere) try common.append(scratch.allocator(), member);
                }
                for (common.items) |member| try b.addRow(root, member);
                const pa = b.pending_arena.allocator();
                const owned = try pa.alloc([]const Grounding.RowId, alternatives.len);
                for (owned, alternatives) |*dest, alternative| {
                    var rest: std.ArrayList(Grounding.RowId) = try .initCapacity(pa, alternative.len - common.items.len);
                    for (alternative) |member| {
                        if (std.sort.binarySearch(Grounding.RowId, common.items, member, compareRows) == null) rest.appendAssumeCapacity(member);
                    }
                    // The common rows imply this alternative: the instance holds.
                    if (rest.items.len == 0) return;
                    dest.* = rest.items;
                }
                try b.pending.append(b.gpa, .{ .declaration = declaration, .root = root, .alternatives = owned });
            },
        }
    }

    fn compareRows(key: Grounding.RowId, item: Grounding.RowId) std.math.Order {
        return std.math.order(key, item);
    }

    /// The alternatives of guard sets `sets` as sorted sets of closed rows,
    /// without duplicates and without an alternative that contains another;
    /// null when one is empty (the instance holds). Allocated in `a`.
    fn normalize(b: *Builder, a: Allocator, declaration: Plan.RelationId, sets: []const u64) Error!?[]const []const Grounding.RowId {
        var result: std.ArrayList([]const Grounding.RowId) = .empty;
        var partial: std.ArrayList(std.ArrayList(Grounding.RowId)) = .empty;
        for (sets) |set| {
            if (set == Grounding.true_set) return null;
            partial.clearRetainingCapacity();
            try partial.append(a, .empty);
            for (b.grounding.members(set)) |member| {
                if (b.grounding.rowConstant(member)) |holds| {
                    if (holds) continue;
                    partial.clearRetainingCapacity();
                    break;
                }
                switch (try b.grounding.closed(member)) {
                    .row => |closed| for (partial.items) |*rows| try rows.append(a, closed),
                    .always => {},
                    .inexact => return b.fail(declaration, error.InexactStrictComparison),
                    .either => |pair| {
                        const count = partial.items.len;
                        if (result.items.len + 2 * count > Grounding.max_alternatives) return b.fail(declaration, error.TooManyAlternatives);
                        for (0..count) |i| {
                            var copy = try partial.items[i].clone(a);
                            try copy.append(a, pair[1]);
                            try partial.items[i].append(a, pair[0]);
                            try partial.append(a, copy);
                        }
                    },
                }
            }
            if (result.items.len + partial.items.len > Grounding.max_alternatives) return b.fail(declaration, error.TooManyAlternatives);
            for (partial.items) |*rows| {
                std.mem.sort(Grounding.RowId, rows.items, {}, std.sort.asc(Grounding.RowId));
                const unique = uniqueRows(rows.items);
                if (unique.len == 0) return null;
                try result.append(a, unique);
            }
        }
        std.mem.sort([]const Grounding.RowId, result.items, {}, lessRows);
        var kept: std.ArrayList([]const Grounding.RowId) = try .initCapacity(a, result.items.len);
        for (result.items, 0..) |alternative, i| {
            if (i > 0 and std.mem.eql(Grounding.RowId, result.items[i - 1], alternative)) continue;
            // Shorter alternatives sort first: one contained in this one implies it.
            const implied = for (kept.items) |other| {
                if (contains(alternative, other)) break true;
            } else false;
            if (!implied) kept.appendAssumeCapacity(alternative);
        }
        return kept.items;
    }

    fn uniqueRows(rows: []Grounding.RowId) []Grounding.RowId {
        if (rows.len == 0) return rows;
        var n: usize = 1;
        for (rows[1..]) |row| {
            if (row == rows[n - 1]) continue;
            rows[n] = row;
            n += 1;
        }
        return rows[0..n];
    }

    /// By length, then lexicographically.
    fn lessRows(_: void, x: []const Grounding.RowId, y: []const Grounding.RowId) bool {
        if (x.len != y.len) return x.len < y.len;
        return std.mem.order(Grounding.RowId, x, y) == .lt;
    }

    /// Whether sorted `superset` has every row of sorted `subset`.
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

    /// Simplifies pending disjunctions using unconditional bounds, then
    /// orders the rows by root again. `indicators` holds the decisions.
    fn lowerDisjunctions(b: *Builder) Error!void {
        if (b.pending.items.len == 0) return;
        const decisions = b.indicators.items.len;
        const lower = try b.gpa.alloc(f64, decisions);
        defer b.gpa.free(lower);
        const upper = try b.gpa.alloc(f64, decisions);
        defer b.gpa.free(upper);
        try b.impliedBounds(lower, upper);
        const unordered = b.lower.items.len;
        for (b.pending.items) |pending| try b.lowerDisjunction(pending, lower, upper);
        try b.sortRowsByRoot(unordered);
        // Canonical order (as `run_results` loads them): by root, indicator, active.
        std.mem.sort(Constraints.Alternative, b.alternatives.items, {}, struct {
            fn less(_: void, x: Constraints.Alternative, y: Constraints.Alternative) bool {
                if (x.root != y.root) return x.root < y.root;
                if (x.indicator != y.indicator) return x.indicator < y.indicator;
                return !x.active and y.active;
            }
        }.less);
    }

    /// Decision bounds the unconditional rows imply (bound propagation), or
    /// the declared bounds when propagation finds the rows contradictory.
    fn impliedBounds(b: *Builder, lower: []f64, upper: []f64) Error!void {
        for (b.indicators.items, lower, upper) |variable, *lo, *hi| {
            lo.* = variable.lower;
            hi.* = variable.upper;
        }
        try b.starts.append(b.gpa, try solverIndex(b.columns.items.len));
        defer b.starts.items.len -= 1;
        const view: SolverModel = .{
            .arena = undefined,
            .variables = b.indicators.items,
            .roots = b.roots.items,
            .matrix = .{
                .lower = b.lower.items,
                .upper = b.upper.items,
                .starts = b.starts.items,
                .columns = b.columns.items,
                .values = b.values.items,
                .roots = b.row_roots.items,
                .objectives = &.{},
                .objective_columns = &.{},
                .objective_values = &.{},
            },
        };
        var propagation = try Propagation.init(b.gpa, &view);
        defer propagation.deinit(b.gpa);
        const status = try propagation.run(b.gpa);
        if (status == .conflict) return;
        for (propagation.lower, propagation.upper, lower, upper) |plo, phi, *lo, *hi| {
            // A margin against rounding in the propagated bounds.
            if (plo > lo.*) lo.* = plo - Propagation.feasibility_tolerance * @max(1, @abs(plo));
            if (phi < hi.*) hi.* = phi + Propagation.feasibility_tolerance * @max(1, @abs(phi));
        }
    }

    /// One closed row's side: `terms <= bound` (`upper`) or `>=`.
    const Side = struct { row: Grounding.RowId, upper: bool, bound: f64, violation: f64 };

    fn lowerDisjunction(b: *Builder, pending: Pending, lower: []const f64, upper: []const f64) Error!void {
        defer _ = b.scratch.reset(.retain_capacity);
        const a = b.scratch.allocator();
        // Per alternative: a literal, or the sides its bounds do not imply.
        const Lowered = union(enum) { literal: struct { column: u32, active: bool }, sides: struct { rows: []const Grounding.RowId, sides: []const Side } };
        var lowered: std.ArrayList(Lowered) = try .initCapacity(a, pending.alternatives.len);
        for (pending.alternatives) |alternative| {
            if (b.literalOf(alternative)) |literal| switch (literal) {
                .always => return,
                .never => continue,
                .at => |at| {
                    lowered.appendAssumeCapacity(.{ .literal = .{ .column = at.column, .active = at.active } });
                    continue;
                },
            };
            var sides: std.ArrayList(Side) = .empty;
            const possible = for (alternative) |row| {
                const range = b.activity(row, lower, upper);
                const lo = b.grounding.rounded(b.grounding.row_lower.items[row]);
                const hi = b.grounding.rounded(b.grounding.row_upper.items[row]);
                if (range.min > hi or range.max < lo) break false;
                if (range.max > hi) {
                    try sides.append(a, .{ .row = row, .upper = true, .bound = hi, .violation = range.max - hi });
                }
                if (range.min < lo) {
                    try sides.append(a, .{ .row = row, .upper = false, .bound = lo, .violation = lo - range.min });
                }
            } else true;
            if (!possible) continue;
            // The bounds imply every row: the instance holds.
            if (sides.items.len == 0) return;
            lowered.appendAssumeCapacity(.{ .sides = .{ .rows = alternative, .sides = sides.items } });
        }
        switch (lowered.items.len) {
            0 => return b.addRow(pending.root, 0),
            1 => switch (lowered.items[0]) {
                .literal => |literal| return b.addRawRow(pending.root, &.{literal.column}, &.{1}, if (literal.active) 1 else 0, if (literal.active) 1 else 0),
                // The one possible alternative: its rows as stated.
                .sides => |only| {
                    for (only.rows) |row| try b.addRow(pending.root, row);
                    return;
                },
            },
            else => {},
        }
        // `y = a or rows` is exactly `y != a implies rows`. Use the
        // opposite polarity of y, unless a row already contains y (we
        // must retain its original coefficient for verification).
        if (lowered.items.len == 2) for (lowered.items, 0..) |arm, i| {
            if (arm != .literal or lowered.items[1 - i] != .sides) continue;
            const literal = arm.literal;
            const sides = lowered.items[1 - i].sides.sides;
            for (sides) |side| {
                if (std.mem.indexOfScalar(u32, b.grounding.rowTerms(side.row).variables, literal.column) != null) break;
            } else {
                try b.alternatives.append(b.gpa, .{ .root = pending.root, .indicator = literal.column, .active = literal.active, .literal = true, .start = 0, .end = 0 });
                try b.addSwitchedRows(pending.root, sides, literal.column, !literal.active);
                return;
            }
        };
        const root = b.roots.items[pending.root];
        // Indicator terms of the row that some alternative holds, by column.
        var coupling: std.AutoArrayHashMapUnmanaged(u32, f64) = .empty;
        var coupling_lower: f64 = 1;
        for (lowered.items, 0..) |item, index| switch (item) {
            .literal => |literal| {
                const slot = try coupling.getOrPutValue(a, literal.column, 0);
                slot.value_ptr.* += if (literal.active) 1 else -1;
                if (!literal.active) coupling_lower -= 1;
                try b.alternatives.append(b.gpa, .{ .root = pending.root, .indicator = literal.column, .active = literal.active, .literal = true, .start = 0, .end = 0 });
            },
            .sides => |alternative| {
                const indicator = try solverIndex(b.indicators.items.len);
                try b.indicators.append(b.gpa, .{
                    .id = indicator,
                    .declaration = root.declaration,
                    .keys = root.keys,
                    .column = @intCast(index),
                    .name = root.name,
                    .kind = .binary,
                    .lower = 0,
                    .upper = 1,
                    .origin = .indicator,
                });
                try coupling.put(a, indicator, 1);
                try b.addSwitchedRows(pending.root, alternative.sides, indicator, true);
            },
        };
        const Entry = struct { column: u32, value: f64 };
        var terms: std.ArrayList(Entry) = try .initCapacity(a, coupling.count());
        var it = coupling.iterator();
        while (it.next()) |entry| if (entry.value_ptr.* != 0) terms.appendAssumeCapacity(.{ .column = entry.key_ptr.*, .value = entry.value_ptr.* });
        std.mem.sort(Entry, terms.items, {}, struct {
            fn less(_: void, x: Entry, y: Entry) bool {
                return x.column < y.column;
            }
        }.less);
        const columns = try a.alloc(u32, terms.items.len);
        const values = try a.alloc(f64, terms.items.len);
        for (terms.items, columns, values) |entry, *col, *value| {
            col.* = entry.column;
            value.* = entry.value;
        }
        // `b` and `1 - b` both literals: some alternative always holds.
        if (columns.len == 0 and coupling_lower <= 0) return;
        try b.addRawRow(pending.root, columns, values, coupling_lower, std.math.inf(f64));
    }

    const Literal = union(enum) { always, never, at: struct { column: u32, active: bool } };

    /// An alternative that is one row on one binary decision: which value
    /// of it the row allows (`at`), both (`always`), or neither (`never`).
    fn literalOf(b: *Builder, alternative: []const Grounding.RowId) ?Literal {
        if (alternative.len != 1) return null;
        const terms = b.grounding.rowTerms(alternative[0]);
        if (terms.variables.len != 1) return null;
        const variable = terms.variables[0];
        if (b.grounding.variables.items[variable].kind != .binary) return null;
        const c = b.grounding.rounded(terms.coefficients[0]);
        const lo = b.grounding.rounded(b.grounding.row_lower.items[alternative[0]]);
        const hi = b.grounding.rounded(b.grounding.row_upper.items[alternative[0]]);
        const one = lo <= c and c <= hi;
        const zero = lo <= 0 and 0 <= hi;
        if (one and zero) return .always;
        if (!one and !zero) return .never;
        return .{ .at = .{ .column = variable, .active = one } };
    }

    /// The range of `row`'s terms within the bounds `lower`/`upper`.
    fn activity(b: *Builder, row: Grounding.RowId, lower: []const f64, upper: []const f64) struct { min: f64, max: f64 } {
        const terms = b.grounding.rowTerms(row);
        var min: f64 = 0;
        var max: f64 = 0;
        for (terms.variables, terms.coefficients) |variable, coefficient| {
            const c = b.grounding.rounded(coefficient);
            const lo = lower[variable];
            const hi = upper[variable];
            if (c > 0) {
                min += c * lo;
                max += c * hi;
            } else {
                min += c * hi;
                max += c * lo;
            }
        }
        return .{ .min = min, .max = max };
    }

    /// Store the comparisons as stated. Their maximum violations survive
    /// per-instance scratch resets until the builder releases pending_arena.
    fn addSwitchedRows(b: *Builder, root: u32, sides: []const Side, indicator: u32, active: bool) Error!void {
        const start = try solverIndex(b.lower.items.len);
        const violations = try b.pending_arena.allocator().alloc(f64, sides.len);
        for (violations, sides) |*violation, side| {
            violation.* = side.violation;
            const terms = b.grounding.rowTerms(side.row);
            const infinity = std.math.inf(f64);
            try b.starts.append(b.gpa, try solverIndex(b.columns.items.len));
            try b.lower.append(b.gpa, if (side.upper) -infinity else side.bound);
            try b.upper.append(b.gpa, if (side.upper) side.bound else infinity);
            try b.row_roots.append(b.gpa, root);
            try b.columns.appendSlice(b.gpa, terms.variables);
            try b.grounding.appendRounded(b.gpa, &b.values, terms.coefficients);
        }
        try b.alternatives.append(b.gpa, .{ .root = root, .indicator = indicator, .active = active, .literal = false, .start = start, .end = try solverIndex(b.lower.items.len), .violations = violations });
    }

    /// A row of rounded terms (columns ascending).
    fn addRawRow(b: *Builder, root: u32, columns: []const u32, values: []const f64, lower: f64, upper: f64) Error!void {
        try b.starts.append(b.gpa, try solverIndex(b.columns.items.len));
        try b.lower.append(b.gpa, lower);
        try b.upper.append(b.gpa, upper);
        try b.row_roots.append(b.gpa, root);
        try b.columns.appendSlice(b.gpa, columns);
        try b.values.appendSlice(b.gpa, values);
    }

    /// Rows from `unordered` on (lowered disjunctions) belong to roots that
    /// came earlier: order all rows by root again, keeping each root's rows
    /// in order, and move the alternatives' row ranges along.
    fn sortRowsByRoot(b: *Builder, unordered: usize) Error!void {
        const count = b.lower.items.len;
        if (unordered == count) return;
        const order = try b.gpa.alloc(u32, count);
        defer b.gpa.free(order);
        for (order, 0..) |*o, i| o.* = @intCast(i);
        const roots = b.row_roots.items;
        std.sort.pdq(u32, order, roots, struct {
            fn less(r: []const u32, x: u32, y: u32) bool {
                return r[x] < r[y] or (r[x] == r[y] and x < y);
            }
        }.less);
        const position = try b.gpa.alloc(u32, count);
        defer b.gpa.free(position);
        for (order, 0..) |old, new| position[old] = @intCast(new);
        const lower = try b.gpa.alloc(f64, count);
        defer b.gpa.free(lower);
        const upper = try b.gpa.alloc(f64, count);
        defer b.gpa.free(upper);
        const row_roots = try b.gpa.alloc(u32, count);
        defer b.gpa.free(row_roots);
        const starts = try b.gpa.alloc(u32, count);
        defer b.gpa.free(starts);
        const columns = try b.gpa.alloc(u32, b.columns.items.len);
        defer b.gpa.free(columns);
        const values = try b.gpa.alloc(f64, b.values.items.len);
        defer b.gpa.free(values);
        var next: usize = 0;
        for (order, 0..) |old, new| {
            lower[new] = b.lower.items[old];
            upper[new] = b.upper.items[old];
            row_roots[new] = roots[old];
            starts[new] = @intCast(next);
            const begin = b.starts.items[old];
            const end = if (old + 1 < count) b.starts.items[old + 1] else b.columns.items.len;
            @memcpy(columns[next..][0 .. end - begin], b.columns.items[begin..end]);
            @memcpy(values[next..][0 .. end - begin], b.values.items[begin..end]);
            next += end - begin;
        }
        @memcpy(b.lower.items, lower);
        @memcpy(b.upper.items, upper);
        @memcpy(b.row_roots.items, row_roots);
        @memcpy(b.starts.items, starts);
        @memcpy(b.columns.items, columns);
        @memcpy(b.values.items, values);
        for (b.alternatives.items) |*alternative| {
            if (alternative.literal) continue;
            const length = alternative.end - alternative.start;
            alternative.start = position[alternative.start];
            alternative.end = alternative.start + length;
        }
    }

    /// Records the instances of `domain` (sorted) the changes the rule's
    /// domain reads (`Plan.Rule.changes`) took away: those of the domain
    /// over the unchanged rows. When the relations between cannot be
    /// evaluated again (recursive or decision-dependent), records instead
    /// how many rows each change removed.
    fn dropped(b: *Builder, rule: Plan.Rule, domain: *const Relation) Error!void {
        if (rule.changes.len == 0) return;
        const root = rule.domain.op;
        const width = domain.schema.len;
        const name = b.plan.relations[rule.target].name;
        var changed: std.ArrayList(u8) = .empty;
        for (rule.changes) |change| {
            if (changed.items.len != 0) try changed.appendSlice(b.a, ", ");
            try changed.appendSlice(b.a, b.plan.relations[change.target].name);
        }
        var view = try Unchanged.init(b, rule) orelse {
            for (rule.changes) |change| {
                const removed = removedRows(&b.state.relations[change.base], &b.state.relations[change.target]);
                if (removed == 0) continue;
                try b.drops.append(b.gpa, .{
                    .declaration = rule.target,
                    .requirement = try b.a.dupe(u8, name),
                    .changed = try b.a.dupe(u8, b.plan.relations[change.target].name),
                    .kind = .rows,
                    .count = removed,
                    .samples = &.{},
                });
            }
            return;
        };
        defer view.deinit(b.gpa);
        var unchanged = try b.evaluateIn(&view.state, root);
        defer unchanged.deinit(b.gpa);
        assert(unchanged.schema.len == width);
        // Both are sorted by the key columns; merge.
        var count: u64 = 0;
        var samples: std.ArrayList([]const types.Value) = .empty;
        var matched: usize = 0;
        for (0..unchanged.row_count) |row| {
            while (matched < domain.row_count and compareKeys(domain, matched, &unchanged, row, width) == .lt) matched += 1;
            if (matched < domain.row_count and compareKeys(domain, matched, &unchanged, row, width) == .eq) continue;
            count += 1;
            if (samples.items.len == SolverModel.Drop.sample_limit) continue;
            const keys = try b.a.alloc(types.Value, width);
            for (keys, 0..) |*key, col| key.* = unchanged.value(row, col);
            try samples.append(b.a, try copyValues(b.a, keys));
        }
        if (count == 0) return;
        try b.drops.append(b.gpa, .{
            .declaration = rule.target,
            .requirement = try b.a.dupe(u8, name),
            .changed = changed.items,
            .kind = .instances,
            .count = count,
            .samples = samples.items,
        });
    }

    /// Evaluates plan operator `root` to its distinct rows, sorted. Owned by
    /// the caller.
    fn evaluate(b: *Builder, root: Plan.OpId) operators.Error!Relation {
        return b.evaluateIn(b.state, root);
    }

    /// `evaluate` over `state`.
    fn evaluateIn(b: *Builder, state: *const Database, root: Plan.OpId) operators.Error!Relation {
        const columns = b.plan.graph.get(root).columns;
        const schema = try b.gpa.alloc(Relation.Type, columns.len);
        defer b.gpa.free(schema);
        for (schema, columns) |*ty, column| ty.* = column.type;
        var result = try Relation.init(b.gpa, schema);
        errdefer result.deinit(b.gpa);
        var graph = try operators.Graph.init(b.gpa, b.plan.graph, state, root, .{
            .batch_size = b.options.batch_size,
            .disk_buffer = b.options.disk_buffer,
            .program = b.plan,
            .grounding = b.grounding,
        });
        defer graph.deinit();
        while (try graph.next()) |batch| try result.appendBatch(b.gpa, batch);
        try result.sortAndDeduplicate(b.gpa);
        return result;
    }

    fn addRow(b: *Builder, root: u32, row: Grounding.RowId) Error!void {
        const terms = b.grounding.rowTerms(row);
        try b.starts.append(b.gpa, try solverIndex(b.columns.items.len));
        try b.lower.append(b.gpa, b.grounding.rounded(b.grounding.row_lower.items[row]));
        try b.upper.append(b.gpa, b.grounding.rounded(b.grounding.row_upper.items[row]));
        try b.row_roots.append(b.gpa, root);
        try b.columns.ensureUnusedCapacity(b.gpa, terms.variables.len);
        for (terms.variables) |variable| b.columns.appendAssumeCapacity(variable);
        try b.grounding.appendRounded(b.gpa, &b.values, terms.coefficients);
    }

    /// The length `len` of one of the model's lists as the index of its next
    /// entry: rows, columns, roots and nonzeros are u32 (`SolverModel.Matrix`).
    fn solverIndex(len: usize) Error!u32 {
        return std.math.cast(u32, len) orelse error.TooManyAffineValues;
    }

    /// `err`, about relation `id` (`Options.failed`).
    fn fail(b: *const Builder, id: Plan.RelationId, err: Error) Error {
        if (b.options.failed) |failed| failed.* = id;
        return err;
    }

    fn objective(b: *Builder, rule: Plan.Rule, maximize: bool) Error!void {
        const definition = b.plan.relations[rule.target];
        const relation = &b.state.relations[rule.target];
        if (relation.row_count != 1) return b.fail(rule.target, error.ObjectiveNotUnique);
        // The affine gate rejects objectives that depend on a comparison of
        // decision values.
        assert(!definition.guarded);
        const root = try b.addRoot(rule, if (maximize) .maximize else .minimize, &.{});
        const start = try solverIndex(b.objective_columns.items.len);
        var offset: f64 = undefined;
        if (definition.symbolic[0]) {
            const form = relation.column(0).u64[0];
            offset = b.grounding.rounded(b.grounding.offsetOf(form));
            if (Grounding.asVariable(form)) |id| {
                try b.objective_columns.append(b.gpa, id);
                try b.objective_values.append(b.gpa, 1);
            } else {
                const terms = b.grounding.termsOf(form);
                try b.objective_columns.appendSlice(b.gpa, terms.variables);
                try b.grounding.appendRounded(b.gpa, &b.objective_values, terms.coefficients);
            }
        } else offset = switch (relation.value(0, 0)) {
            inline .f32, .f64 => |value| value,
            inline .u8, .u32, .u64, .u128, .i32, .i64 => |value| if (@abs(value) <= 1 << 53) @floatFromInt(value) else return b.fail(rule.target, error.InexactObjectiveValue),
            else => unreachable,
        };
        try b.objectives.append(b.gpa, .{ .root = root, .maximize = maximize, .offset = offset, .start = start, .end = try solverIndex(b.objective_columns.items.len) });
    }

    /// A requirement's instances (its `width` root columns), sorted and
    /// distinct: the rows of its planned domain, or its own rows when the
    /// domain leaves a key unbound. Owned by the caller.
    fn instances(b: *Builder, rule: Plan.Rule, width: usize) Error!Relation {
        const relation = &b.state.relations[rule.target];
        // A planned domain gives the instances, before `result` exists (its
        // `errdefer` must not free it again when evaluating the domain fails):
        // a keyless requirement has one instance when its data part holds.
        switch (rule.domain) {
            .op => |id| return b.evaluate(id),
            .rows => {},
        }
        var result = try Relation.init(b.gpa, relation.schema[0..width]);
        errdefer result.deinit(b.gpa);
        if (width == 0) {
            try result.appendRow(b.gpa, &.{});
            return result;
        }
        if (relation.row_count != 0) {
            const views = try b.gpa.alloc(Relation.ColumnSlice, relation.schema.len);
            defer b.gpa.free(views);
            const batch = relation.view(0, relation.row_count, views);
            try result.appendBatch(b.gpa, .{ .columns = batch.columns[0..width], .row_count = batch.row_count });
        }
        try result.sortAndDeduplicate(b.gpa);
        return result;
    }
};

/// The evaluated state as it would be without a requirement's changes
/// (`Plan.Rule.changes`): each change target reads as its base, and the
/// relations between the requirement's domain and the targets
/// (`Plan.Rule.recompute`) are evaluated again over the bases. Every other
/// relation, and the external sources, are borrowed from the evaluated
/// state, which must outlive the view; `owned` are the recomputed ones.
const Unchanged = struct {
    state: Database,
    owned: []const Plan.RelationId,

    /// Null when a relation in between is recursive or depends on decisions:
    /// its rules alone do not evaluate it. A decision relation in between
    /// gets its keys evaluated again, its decision columns zero: domains read
    /// only the keys of decisions.
    fn init(b: *Builder, rule: Plan.Rule) Error!?Unchanged {
        const relations = try b.gpa.dupe(Relation, b.state.relations);
        errdefer b.gpa.free(relations);
        var owned: std.ArrayList(Plan.RelationId) = try .initCapacity(b.gpa, rule.recompute.len);
        errdefer {
            for (owned.items) |id| relations[id].deinit(b.gpa);
            owned.deinit(b.gpa);
        }
        for (rule.changes) |change| relations[change.target] = b.state.relations[change.base];
        var view: Database = .{ .relations = relations, .externals = b.state.externals, .memory = b.state.memory };
        // Stages are in evaluation order, so a relation's inputs come first.
        for (b.plan.stages) |stage| for (stage.relations) |id| {
            if (std.mem.indexOfScalar(Plan.RelationId, rule.recompute, id) == null) continue;
            const definition = b.plan.relations[id];
            if (definition.kind == .variable and !stage.recursive) {
                if (try decisionKeys(b, &view, stage, id)) |keys| {
                    relations[id] = keys;
                    owned.appendAssumeCapacity(id);
                    continue;
                }
            }
            if (stage.recursive or definition.guarded or std.mem.indexOfScalar(bool, definition.symbolic, true) != null) {
                for (owned.items) |done| relations[done].deinit(b.gpa);
                owned.deinit(b.gpa);
                b.gpa.free(relations);
                return null;
            }
            var result = try Relation.init(b.gpa, b.state.relations[id].schema);
            errdefer result.deinit(b.gpa);
            for (stage.initial_rules) |rule_id| {
                const source = b.plan.rules[rule_id];
                if (source.target != id) continue;
                var graph = try operators.Graph.init(b.gpa, b.plan.graph, &view, source.root, .{
                    .batch_size = b.options.batch_size,
                    .disk_buffer = b.options.disk_buffer,
                    .program = b.plan,
                    .grounding = b.grounding,
                });
                defer graph.deinit();
                while (try graph.next()) |batch| try result.appendBatch(b.gpa, batch);
            }
            try result.sortAndDeduplicate(b.gpa);
            relations[id] = result;
            owned.appendAssumeCapacity(id);
        };
        return .{ .state = view, .owned = try owned.toOwnedSlice(b.gpa) };
    }

    /// Decision relation `id` over `view`: its keys, from its `choose` rule's
    /// domain, with every other column zero. Null without such a domain.
    fn decisionKeys(b: *Builder, view: *const Database, stage: Plan.Stage, id: Plan.RelationId) Error!?Relation {
        const rule = for (stage.initial_rules) |rule_id| {
            if (b.plan.rules[rule_id].target == id) break b.plan.rules[rule_id];
        } else return null;
        const key_count = b.plan.relations[id].kind.variable.key_count;
        const root = switch (rule.domain) {
            .op => |op| op,
            .rows => switch (b.plan.graph.get(rule.root).data) {
                .decisions => |decisions| decisions.input,
                else => return null,
            },
        };
        var keys = try b.evaluateIn(view, root);
        defer keys.deinit(b.gpa);
        assert(keys.schema.len >= key_count);
        const schema = b.state.relations[id].schema;
        const row = try b.gpa.alloc(types.Value, schema.len);
        defer b.gpa.free(row);
        for (row[key_count..], schema[key_count..]) |*value, ty| value.* = zero(ty) orelse return null;
        var result = try Relation.init(b.gpa, schema);
        errdefer result.deinit(b.gpa);
        for (0..keys.row_count) |key_row| {
            for (row[0..key_count], 0..) |*value, col| value.* = keys.value(key_row, col);
            try result.appendRow(b.gpa, row);
        }
        try result.sortAndDeduplicate(b.gpa);
        return result;
    }

    fn zero(ty: types.Type) ?types.Value {
        return switch (ty) {
            .string, .unknown => null,
            .bool => .{ .bool = false },
            inline else => |tag| @unionInit(types.Value, @tagName(tag), 0),
        };
    }

    fn deinit(view: *Unchanged, gpa: Allocator) void {
        for (view.owned) |id| view.state.relations[id].deinit(gpa);
        gpa.free(view.owned);
        gpa.free(view.state.relations);
        view.* = undefined;
    }
};

/// The rows of `base` that `target`, its changed version, lacks: the rows a
/// `remove` took and no `insert` put back.
fn removedRows(base: *const Relation, target: *const Relation) u64 {
    assert(base.sorted_unique and target.sorted_unique and base.schema.len == target.schema.len);
    const width = base.schema.len;
    var removed: u64 = 0;
    var matched: usize = 0;
    for (0..base.row_count) |row| {
        while (matched < target.row_count and compareKeys(target, matched, base, row, width) == .lt) matched += 1;
        if (matched < target.row_count and compareKeys(target, matched, base, row, width) == .eq) continue;
        removed += 1;
    }
    return removed;
}

/// User expectations and generated domain obligations both require every
/// instance to hold. Merge in key order; the returned failure lives in `a`.
/// A closed expectation has one implicit instance (the empty tuple).
pub fn expectationFailure(a: Allocator, target: Plan.RelationId, name: []const u8, instances: ?*const Relation, holding: *const Relation) Allocator.Error!?SolverModel.ExpectFailure {
    const width = if (instances) |domain| domain.schema.len else 0;
    const guarded = holding.schema.len == width + 1;
    assert(holding.schema.len == width or guarded);
    var matched: usize = 0;
    var failures: u64 = 0;
    var samples: std.ArrayList([]const types.Value) = .empty;
    for (0..if (instances) |domain| domain.row_count else 1) |row| {
        if (instances) |domain| {
            while (matched < holding.row_count and compareKeys(holding, matched, domain, row, width) == .lt) matched += 1;
        }
        // With no symbolic decisions a true guard absorbs all alternatives.
        if (matched < holding.row_count and (instances == null or compareKeys(holding, matched, instances.?, row, width) == .eq) and
            (!guarded or holding.column(width).u64[matched] != Grounding.false_set)) continue;
        failures += 1;
        if (instances == null or samples.items.len == SolverModel.ExpectFailure.sample_limit) continue;
        const keys = try a.alloc(types.Value, width);
        for (keys, 0..) |*key, col| key.* = switch (instances.?.value(row, col)) {
            .string => |text| .{ .string = try a.dupe(u8, text) },
            else => |value| value,
        };
        try samples.append(a, keys);
    }
    if (failures == 0) return null;
    return .{ .declaration = target, .expectation = try a.dupe(u8, name), .count = failures, .samples = samples.items };
}

fn compareKeys(relation: *const Relation, row: usize, domain: *const Relation, domain_row: usize, width: usize) std.math.Order {
    for (0..width) |col| {
        const order = kernels.compareCells(relation.column(col), row, domain.column(col), domain_row);
        if (order != .eq) return order;
    }
    return .eq;
}

/// The relations the rules of the expectation `target` scan that hold at
/// most one row, each once, in the order of their first scans
/// (`ExpectFailure.reads`). The
/// expectation's own generated relations (`name$...`), relations without
/// columns, and relations computed from decisions are left out. Names and
/// rows are copied into `a`.
pub fn expectationReads(a: Allocator, plan: *const Plan, state: *const Database, target: Plan.RelationId) Allocator.Error![]const SolverModel.ExpectFailure.Read {
    var reads: std.ArrayList(SolverModel.ExpectFailure.Read) = .empty;
    var seen: std.ArrayList(Plan.RelationId) = .empty;
    for (plan.rules) |rule| {
        if (rule.target != target) continue;
        for (rule.start..rule.end) |op_id| {
            const op = plan.graph.get(@intCast(op_id));
            if (op.data != .scan or op.data.scan.source != .relation) continue;
            const id = op.data.scan.source.relation;
            if (std.mem.indexOfScalar(Plan.RelationId, seen.items, id) != null) continue;
            try seen.append(a, id);
            const relation = plan.relations[id];
            const stored = &state.relations[id];
            if (std.mem.indexOfScalar(u8, relation.name, '$') != null or relation.columns.len == 0) continue;
            if (std.mem.indexOfScalar(bool, relation.symbolic, true) != null or stored.row_count > 1) continue;
            const row: ?[]const types.Value = if (stored.row_count == 0) null else row: {
                const values = try a.alloc(types.Value, relation.columns.len);
                for (values, 0..) |*value, col| value.* = stored.value(0, col);
                break :row try copyValues(a, values);
            };
            try reads.append(a, .{ .relation = try a.dupe(u8, relation.name), .row = row });
        }
    }
    return reads.items;
}

/// The values of the sides of the comparison the expectation `target`
/// checks (`RelationMetadata.Role.side`, `{name}$left` and `{name}$right`) at each of
/// `samples`, the keys of failing instances; at its one instance when it
/// has no keys (`samples` empty). Empty when it checks no comparison.
/// Allocated in `a`.
pub fn expectationSides(a: Allocator, plan: *const Plan, state: *const Database, target: Plan.RelationId, samples: []const []const types.Value) Allocator.Error![]const SolverModel.ExpectFailure.Side {
    const width = plan.relations[target].columns.len;
    assert(samples.len != 0 or width == 0);
    const no_keys = [_][]const types.Value{&.{}};
    const instances = if (width == 0) no_keys[0..] else samples;
    var sides: std.ArrayList(SolverModel.ExpectFailure.Side) = .empty;
    for ([_][]const u8{ "left", "right" }) |which| {
        const name = try std.fmt.allocPrint(a, "{s}${s}", .{ plan.relations[target].name, which });
        const id = for (plan.relations, 0..) |relation, id| {
            if (std.mem.eql(u8, relation.name, name)) break id;
        } else continue;
        const relation = plan.relations[id];
        assert(relation.columns.len == width + 1 and relation.names.len == width + 1);
        const stored = &state.relations[id];
        const values = try a.alloc(?types.Value, instances.len);
        for (values, instances) |*value, keys| {
            assert(keys.len == width);
            value.* = for (0..stored.row_count) |row| {
                const matches = for (keys, 0..) |key, col| {
                    if (!sameValue(key, stored.value(row, col))) break false;
                } else true;
                if (matches) break (try copyValues(a, &.{stored.value(row, width)}))[0];
            } else null;
        }
        try sides.append(a, .{ .text = try a.dupe(u8, relation.names[width]), .values = values });
    }
    return sides.items;
}

fn sameValue(x: types.Value, y: types.Value) bool {
    if (std.meta.activeTag(x) != std.meta.activeTag(y)) return false;
    return switch (x) {
        .string => |text| std.mem.eql(u8, text, y.string),
        inline else => |value, tag| value == @field(y, @tagName(tag)),
    };
}

fn copyValues(a: Allocator, values: []const types.Value) Allocator.Error![]const types.Value {
    const result = try a.dupe(types.Value, values);
    for (result) |*value| if (value.* == .string) {
        value.string = try a.dupe(u8, value.string);
    };
    return result;
}
