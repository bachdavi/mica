//! Integer-aware bound propagation with explanations, used to diagnose
//! infeasibility that the LP relaxation does not see (for example a binary
//! decision forced to zero because its coefficient exceeds its row's limit).
//!
//! Every bound reduction is an `Event` recording the affine row (and which of
//! its two bounds) that implied it. Events are appended in time order, so an
//! event can only depend on events with a smaller index; explanations walk
//! that DAG backwards from the contradiction to named rows and declared
//! decision bounds.
//!
//! Lifetimes: the matrix is borrowed from the caller's `Model` and must outlive
//! this struct. All other state is owned by `gpa` and freed by `deinit`.
//! `Explanation` slices are owned by the allocator passed to `explain`.
const std = @import("std");
const Model = @import("Model.zig");
const snaptest = @import("../testing/snaptest.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Propagation = @This();

pub const feasibility_tolerance: f64 = 1e-6;
const integer_tolerance: f64 = 1e-6;
/// Continuous reductions must shrink a bound by this relative amount, so that
/// geometric convergence cannot loop for long without proving anything.
const continuous_progress: f64 = 1e-3;
/// Rows considered by the deletion filter. Larger explanations are shown as derived.
pub const minimize_limit: usize = 256;

pub const Bound = enum(u1) {
    lower,
    upper,

    fn flip(self: Bound) Bound {
        return if (self == .lower) .upper else .lower;
    }
};

pub const Event = struct {
    pub const Index = enum(u32) {
        none = std.math.maxInt(u32),
        _,

        fn of(i: usize) Index {
            return @fromBackingInt(@intCast(@as(u32, @intCast(i))));
        }
        fn get(self: Index) usize {
            assert(self != .none);
            return @backingInt(self);
        }
    };
    column: u32,
    bound: Bound,
    value: f64,
    /// Bound before this event (declared bound if no earlier event).
    previous_value: f64,
    row: u32,
    /// Which of the row's bounds implied the reduction.
    side: Bound,
    /// Integer rounding changed the implied bound, i.e. the LP relaxation would not derive it.
    rounded: bool,
    /// Earlier event for the same column and bound, or `none` for the declared bound.
    previous: Index,
};

pub const Conflict = union(enum) {
    /// Derived lower bound of a decision exceeds its derived upper bound.
    column: u32,
    /// A row's bound cannot be met by any value within the current decision bounds.
    row: struct { index: u32, side: Bound, activity: f64 },
};

pub const Status = enum { conflict, fixpoint, work_limit };

pub const Declared = struct { column: u32, bound: Bound };

pub const Explanation = struct {
    /// Reductions needed by the contradiction, in derivation order.
    events: []Event.Index,
    /// Distinct rows used by `events` and the conflicting row, ascending.
    rows: []u32,
    /// Declared decision bounds that the derivation relies on.
    declared: []Declared,
    /// Some needed reduction relied on integer rounding.
    integral: bool,
};

matrix: *const Model.Matrix,
integer: []bool,
/// Integer rounding of the declared bounds changed them.
declared_rounded: []bool,
declared_lower: []f64,
declared_upper: []f64,
lower: []f64,
upper: []f64,
heads: [2][]Event.Index,
/// Column-major incidence (CSC) of the row matrix, built once in `init`.
column_starts: []u32,
column_rows: []u32,
active: []bool,
queue: []u32,
queued: []bool,
events: std.ArrayList(Event) = .empty,
conflict: ?Conflict = null,

pub fn init(gpa: Allocator, model: *const Model) !Propagation {
    const m = &model.matrix;
    const n = model.variables.len;
    const rows = m.lower.len;
    var self: Propagation = .{
        .matrix = m,
        .integer = &.{},
        .declared_rounded = &.{},
        .declared_lower = &.{},
        .declared_upper = &.{},
        .lower = &.{},
        .upper = &.{},
        .heads = .{ &.{}, &.{} },
        .column_starts = &.{},
        .column_rows = &.{},
        .active = &.{},
        .queue = &.{},
        .queued = &.{},
    };
    errdefer self.deinit(gpa);
    self.integer = try gpa.alloc(bool, n);
    self.declared_rounded = try gpa.alloc(bool, n);
    self.declared_lower = try gpa.alloc(f64, n);
    self.declared_upper = try gpa.alloc(f64, n);
    self.lower = try gpa.alloc(f64, n);
    self.upper = try gpa.alloc(f64, n);
    self.heads[0] = try gpa.alloc(Event.Index, n);
    self.heads[1] = try gpa.alloc(Event.Index, n);
    self.column_starts = try gpa.alloc(u32, n + 1);
    self.column_rows = try gpa.alloc(u32, m.columns.len);
    self.active = try gpa.alloc(bool, rows);
    self.queue = try gpa.alloc(u32, rows);
    self.queued = try gpa.alloc(bool, rows);
    try self.events.ensureTotalCapacity(gpa, @min(n + rows, 1 << 16));
    for (model.variables, 0..) |v, i| {
        self.integer[i] = v.kind != .continuous;
        const lo = if (v.kind == .binary) @max(0, v.lower) else v.lower;
        const hi = if (v.kind == .binary) @min(1, v.upper) else v.upper;
        self.declared_lower[i] = if (self.integer[i]) @ceil(lo - integer_tolerance) else lo;
        self.declared_upper[i] = if (self.integer[i]) @floor(hi + integer_tolerance) else hi;
        self.declared_rounded[i] = self.declared_lower[i] != lo or self.declared_upper[i] != hi;
    }
    @memset(self.column_starts, 0);
    for (m.columns) |col| self.column_starts[col + 1] += 1;
    for (1..n + 1) |i| self.column_starts[i] += self.column_starts[i - 1];
    // Rows are visited in order, so each column's rows end up ascending.
    const cursor = try gpa.dupe(u32, self.column_starts[0..n]);
    defer gpa.free(cursor);
    for (0..rows) |row| for (m.columns[m.starts[row]..m.starts[row + 1]]) |col| {
        self.column_rows[cursor[col]] = @intCast(row);
        cursor[col] += 1;
    };
    @memset(self.active, true);
    // A native indicator's stated comparison is conditional. It is not
    // a valid source of unconditional bounds for the LP relaxation.
    for (model.alternatives) |alt| for (alt.start..alt.end) |row| {
        if (alt.native(&model.matrix, row)) self.active[row] = false;
    };
    return self;
}

pub fn deinit(self: *Propagation, gpa: Allocator) void {
    gpa.free(self.integer);
    gpa.free(self.declared_rounded);
    gpa.free(self.declared_lower);
    gpa.free(self.declared_upper);
    gpa.free(self.lower);
    gpa.free(self.upper);
    gpa.free(self.heads[0]);
    gpa.free(self.heads[1]);
    gpa.free(self.column_starts);
    gpa.free(self.column_rows);
    gpa.free(self.active);
    gpa.free(self.queue);
    gpa.free(self.queued);
    self.events.deinit(gpa);
    self.* = undefined;
}

fn tolerance(value: f64) f64 {
    return feasibility_tolerance * @max(1, @abs(value));
}

/// Propagates the active rows from declared bounds until a contradiction, a
/// fixpoint, or the work limit. Previous events and conflicts are discarded.
pub fn run(self: *Propagation, gpa: Allocator) !Status {
    const m = self.matrix;
    const rows = m.lower.len;
    self.events.clearRetainingCapacity();
    self.conflict = null;
    @memcpy(self.lower, self.declared_lower);
    @memcpy(self.upper, self.declared_upper);
    @memset(self.heads[0], .none);
    @memset(self.heads[1], .none);
    for (self.lower, self.upper, 0..) |lo, hi, col| if (lo > hi + tolerance(hi)) {
        self.conflict = .{ .column = @intCast(col) };
        return .conflict;
    };
    var head: usize = 0;
    var count: usize = 0;
    for (self.active, self.queued, 0..) |active, *queued, row| {
        queued.* = active;
        if (active) {
            self.queue[count] = @intCast(row);
            count += 1;
        }
    }
    // Work is bounded by row visits and events, both linear in the model size.
    var visits_left: usize = 32 * rows + 1024;
    const event_limit: usize = @min(16 * (self.lower.len + rows) + 1024, std.math.maxInt(u32) - 1);
    while (count > 0) {
        if (visits_left == 0) return .work_limit;
        visits_left -= 1;
        const row = self.queue[head];
        head = (head + 1) % rows;
        count -= 1;
        self.queued[row] = false;
        const start = self.events.items.len;
        if (try self.propagateRow(gpa, row, event_limit)) return .conflict;
        if (self.events.items.len >= event_limit) return .work_limit;
        // Wake every other active row touching a column this row tightened.
        for (self.events.items[start..]) |event| {
            for (self.column_rows[self.column_starts[event.column]..self.column_starts[event.column + 1]]) |other| {
                if (other == row or !self.active[other] or self.queued[other]) continue;
                self.queued[other] = true;
                self.queue[(head + count) % rows] = other;
                count += 1;
            }
        }
    }
    return .fixpoint;
}

const Activity = struct { finite: f64 = 0, infinite: u32 = 0 };

/// Contribution of column `col` with coefficient `a` to the row's minimum
/// (`side == .upper`, compared against the upper bound) or maximum activity.
fn contribution(self: *const Propagation, col: u32, a: f64, side: Bound) f64 {
    return a * self.bound(col, needed(a, side));
}

fn bound(self: *const Propagation, col: u32, which: Bound) f64 {
    return if (which == .lower) self.lower[col] else self.upper[col];
}

/// Decision bound that bounds `a * x` against the row bound `side`: the upper
/// side needs the minimum activity, the lower side the maximum.
fn needed(a: f64, side: Bound) Bound {
    return if ((a > 0) == (side == .upper)) .lower else .upper;
}

fn propagateRow(self: *Propagation, gpa: Allocator, row: u32, event_limit: usize) !bool {
    const m = self.matrix;
    const columns = m.columns[m.starts[row]..m.starts[row + 1]];
    const values = m.values[m.starts[row]..m.starts[row + 1]];
    const limits = [2]f64{ m.lower[row], m.upper[row] };
    for ([_]Bound{ .upper, .lower }) |side| {
        const limit = limits[@backingInt(side)];
        if (std.math.isInf(limit)) continue;
        var activity: Activity = .{};
        for (columns, values) |col, a| {
            const value = self.contribution(col, a, side);
            if (std.math.isInf(value)) activity.infinite += 1 else activity.finite += value;
        }
        if (activity.infinite == 0 and (if (side == .upper) activity.finite > limit + tolerance(limit) else activity.finite < limit - tolerance(limit))) {
            self.conflict = .{ .row = .{ .index = row, .side = side, .activity = activity.finite } };
            return true;
        }
        if (activity.infinite > 1) continue;
        for (columns, values) |col, a| {
            const own = self.contribution(col, a, side);
            const residual = if (std.math.isInf(own)) activity.finite else if (activity.infinite == 0) activity.finite - own else continue;
            // a*x <= limit - residual (upper side) or a*x >= limit - residual (lower side).
            const implied = (limit - residual) / a;
            const which = needed(a, side).flip();
            if (try self.tighten(gpa, col, which, implied, row, side)) return true;
            if (self.events.items.len >= event_limit) return false;
        }
    }
    return false;
}

fn tighten(self: *Propagation, gpa: Allocator, col: u32, which: Bound, raw: f64, row: u32, side: Bound) !bool {
    if (std.math.isNan(raw) or std.math.isInf(raw)) return false;
    var value = raw;
    if (self.integer[col]) value = if (which == .upper) @floor(raw + integer_tolerance) else @ceil(raw - integer_tolerance);
    const old = self.bound(col, which);
    const improves = if (std.math.isInf(old))
        true
    else if (self.integer[col])
        (if (which == .upper) value < old - 0.5 else value > old + 0.5)
    else blk: {
        const step = @max(tolerance(old), continuous_progress * @max(1, @abs(old)));
        break :blk if (which == .upper) value < old - step else value > old + step;
    };
    if (!improves) return false;
    const heads = &self.heads[@backingInt(which)];
    try self.events.append(gpa, .{
        .column = col,
        .bound = which,
        .value = value,
        .previous_value = old,
        .row = row,
        .side = side,
        .rounded = @abs(value - raw) > integer_tolerance * @max(1, @abs(raw)),
        .previous = heads.*[col],
    });
    heads.*[col] = .of(self.events.items.len - 1);
    if (which == .upper) self.upper[col] = value else self.lower[col] = value;
    if (self.lower[col] > self.upper[col] + tolerance(self.upper[col])) {
        self.conflict = .{ .column = col };
        return true;
    }
    return false;
}

/// Latest event for (`col`, `which`) strictly before `before`, or `none` if the
/// declared bound was in effect.
fn latest(self: *const Propagation, col: u32, which: Bound, before: usize) Event.Index {
    var index = self.heads[@backingInt(which)][col];
    while (index != .none and index.get() >= before) index = self.events.items[index.get()].previous;
    return index;
}

/// Traces the current conflict back to the reductions, rows and declared
/// bounds it depends on. Requires the last `run` to have returned `.conflict`.
pub fn explain(self: *const Propagation, a: Allocator, scratch: Allocator) !Explanation {
    const conflict = self.conflict.?;
    const m = self.matrix;
    const n = self.lower.len;
    const events = self.events.items;
    const needed_events = try scratch.alloc(bool, events.len);
    defer scratch.free(needed_events);
    @memset(needed_events, false);
    const used_rows = try scratch.alloc(bool, m.lower.len);
    defer scratch.free(used_rows);
    @memset(used_rows, false);
    const used_declared = try scratch.alloc(bool, 2 * n);
    defer scratch.free(used_declared);
    @memset(used_declared, false);
    var work: std.ArrayList(Event.Index) = .empty;
    defer work.deinit(scratch);
    try work.ensureTotalCapacity(scratch, events.len + 2);
    const Seed = struct {
        fn add(p: *const Propagation, list: *std.ArrayList(Event.Index), marks: []bool, declared: []bool, col: u32, which: Bound, before: usize) void {
            const index = p.latest(col, which, before);
            if (index == .none) {
                declared[2 * col + @backingInt(which)] = true;
            } else if (!marks[index.get()]) {
                marks[index.get()] = true;
                list.appendAssumeCapacity(index);
            }
        }
        fn row(p: *const Propagation, list: *std.ArrayList(Event.Index), marks: []bool, declared: []bool, r: u32, side: Bound, skip: ?u32, before: usize) void {
            const mm = p.matrix;
            for (mm.columns[mm.starts[r]..mm.starts[r + 1]], mm.values[mm.starts[r]..mm.starts[r + 1]]) |col, coefficient| {
                if (skip != null and skip.? == col) continue;
                add(p, list, marks, declared, col, needed(coefficient, side), before);
            }
        }
    };
    switch (conflict) {
        .column => |col| {
            Seed.add(self, &work, needed_events, used_declared, col, .lower, events.len);
            Seed.add(self, &work, needed_events, used_declared, col, .upper, events.len);
        },
        .row => |r| {
            used_rows[r.index] = true;
            Seed.row(self, &work, needed_events, used_declared, r.index, r.side, null, events.len);
        },
    }
    while (work.pop()) |index| {
        const event = events[index.get()];
        used_rows[event.row] = true;
        Seed.row(self, &work, needed_events, used_declared, event.row, event.side, event.column, index.get());
    }
    var event_count: usize = 0;
    var integral = false;
    for (needed_events, events) |yes, event| if (yes) {
        event_count += 1;
        integral = integral or event.rounded;
    };
    const result_events = try a.alloc(Event.Index, event_count);
    errdefer a.free(result_events);
    var i: usize = 0;
    for (needed_events, 0..) |yes, e| if (yes) {
        result_events[i] = .of(e);
        i += 1;
    };
    const result_rows = try a.alloc(u32, std.mem.count(bool, used_rows, &.{true}));
    errdefer a.free(result_rows);
    i = 0;
    for (used_rows, 0..) |yes, r| if (yes) {
        result_rows[i] = @intCast(r);
        i += 1;
    };
    const result_declared = try a.alloc(Declared, std.mem.count(bool, used_declared, &.{true}));
    i = 0;
    for (used_declared, 0..) |yes, k| if (yes) {
        result_declared[i] = .{ .column = @intCast(k / 2), .bound = @fromBackingInt(@intCast(k % 2)) };
        i += 1;
    };
    // Declared bounds of an integer decision may contain no integer at all.
    for (result_declared) |d| integral = integral or self.declared_rounded[d.column];
    return .{ .events = result_events, .rows = result_rows, .declared = result_declared, .integral = integral };
}

pub fn freeExplanation(a: Allocator, explanation: Explanation) void {
    a.free(explanation.events);
    a.free(explanation.rows);
    a.free(explanation.declared);
}

/// Deletion filter: shrinks `rows` to a subset whose propagation still
/// contradicts, removing each row whose absence keeps the contradiction.
/// Leaves `active` set to the result and the last `run` re-executed on it, so
/// `explain` describes the minimized derivation. Returns false (and restores
/// all rows active, rerunning the full model) if `rows` alone does not
/// reproduce the contradiction or exceeds `minimize_limit`.
pub fn minimize(self: *Propagation, gpa: Allocator, rows: []const u32) !bool {
    if (rows.len > minimize_limit) return false;
    @memset(self.active, false);
    for (rows) |r| self.active[r] = true;
    if (try self.run(gpa) != .conflict) {
        @memset(self.active, true);
        const status = try self.run(gpa);
        assert(status == .conflict);
        return false;
    }
    for (rows) |r| {
        self.active[r] = false;
        if (try self.run(gpa) != .conflict) self.active[r] = true;
    }
    const status = try self.run(gpa);
    assert(status == .conflict);
    return true;
}

const TestRow = struct { lower: f64, upper: f64, terms: []const struct { u32, f64 } };

fn testModel(gpa: Allocator, kinds: []const Model.Variable, rows: []const TestRow) !Model {
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    var nonzeros: usize = 0;
    for (rows) |r| nonzeros += r.terms.len;
    const roots = try a.alloc(Model.Root, rows.len);
    const lower = try a.alloc(f64, rows.len);
    const upper = try a.alloc(f64, rows.len);
    const owners = try a.alloc(u32, rows.len);
    const starts = try a.alloc(u32, rows.len + 1);
    const columns = try a.alloc(u32, nonzeros);
    const values = try a.alloc(f64, nonzeros);
    starts[0] = 0;
    for (rows, 0..) |r, i| {
        roots[i] = .{ .declaration = 1, .keys = &.{}, .name = "row", .root = @intCast(i), .kind = .requirement };
        lower[i] = r.lower;
        upper[i] = r.upper;
        owners[i] = @intCast(i);
        starts[i + 1] = starts[i] + @as(u32, @intCast(r.terms.len));
        for (r.terms, starts[i]..) |term, k| {
            columns[k] = term[0];
            values[k] = term[1];
        }
    }
    const model: Model = .{ .arena = arena, .variables = try a.dupe(Model.Variable, kinds), .roots = roots, .matrix = .{ .lower = lower, .upper = upper, .starts = starts, .columns = columns, .values = values, .roots = owners, .objectives = &.{}, .objective_columns = &.{}, .objective_values = &.{} } };
    try model.matrix.validate(kinds.len, rows.len);
    return model;
}

fn decision(kind: @FieldType(Model.Variable, "kind")) Model.Variable {
    const bounds = kind.defaultBounds();
    return .{ .id = 0, .declaration = 0, .keys = &.{}, .column = 0, .name = "x", .kind = kind, .lower = bounds.lower, .upper = bounds.upper };
}

fn describe(gpa: Allocator, p: *const Propagation, explanation: Explanation) ![]u8 {
    var out: std.Io.Writer.Allocating = .init(gpa);
    errdefer out.deinit();
    for (explanation.events) |index| {
        const e = p.events.items[index.get()];
        try out.writer.print("row {d} [{t}] => x{d} {t} {d}{s}\n", .{ e.row, e.side, e.column, e.bound, e.value, if (e.rounded) " (rounded)" else "" });
    }
    switch (p.conflict.?) {
        .column => |col| try out.writer.print("conflict x{d}: {d} > {d}\n", .{ col, p.lower[col], p.upper[col] }),
        .row => |r| try out.writer.print("conflict row {d} [{t}] activity {d}\n", .{ r.index, r.side, r.activity }),
    }
    try out.writer.print("rows {any}; declared", .{explanation.rows});
    for (explanation.declared) |d| try out.writer.print(" x{d}.{t}", .{ d.column, d.bound });
    try out.writer.print("; integral {}\n", .{explanation.integral});
    return out.toOwnedSlice();
}

test "propagation explains binary decisions forced to zero by oversized coefficients" {
    const gpa = std.testing.allocator;
    const inf = std.math.inf(f64);
    // Two agents can each take the task only with load 3 > capacity 2, but
    // the task must be covered. The LP relaxation (x=y=0.5) is feasible.
    var model = try testModel(gpa, &.{ decision(.binary), decision(.binary), decision(.continuous) }, &.{
        .{ .lower = -inf, .upper = 2, .terms = &.{.{ 0, 3 }} },
        .{ .lower = -inf, .upper = 2, .terms = &.{.{ 1, 3 }} },
        .{ .lower = 0, .upper = 10, .terms = &.{.{ 2, 1 }} },
        .{ .lower = 1, .upper = inf, .terms = &.{ .{ 0, 1 }, .{ 1, 1 } } },
    });
    defer model.deinit();
    var p = try Propagation.init(gpa, &model);
    defer p.deinit(gpa);
    try std.testing.expectEqual(Status.conflict, try p.run(gpa));
    const full = try p.explain(gpa, gpa);
    defer freeExplanation(gpa, full);
    try std.testing.expect(try p.minimize(gpa, full.rows));
    const minimal = try p.explain(gpa, gpa);
    defer freeExplanation(gpa, minimal);
    const text = try describe(gpa, &p, minimal);
    defer gpa.free(text);
    try snaptest.snap(@src(),
        \\row 0 [upper] => x0 upper 0 (rounded)
        \\row 1 [upper] => x1 upper 0 (rounded)
        \\conflict row 3 [lower] activity 0
        \\rows { 0, 1, 3 }; declared; integral true
        \\
    ).diff(text);
}

test "propagation detects integer parity, continuous chains, and fixpoints" {
    const gpa = std.testing.allocator;
    const inf = std.math.inf(f64);
    {
        var model = try testModel(gpa, &.{decision(.integer)}, &.{.{ .lower = 1, .upper = 1, .terms = &.{.{ 0, 2 }} }});
        defer model.deinit();
        var p = try Propagation.init(gpa, &model);
        defer p.deinit(gpa);
        try std.testing.expectEqual(Status.conflict, try p.run(gpa));
        const explanation = try p.explain(gpa, gpa);
        defer freeExplanation(gpa, explanation);
        const text = try describe(gpa, &p, explanation);
        defer gpa.free(text);
        try snaptest.snap(@src(),
            \\row 0 [upper] => x0 upper 0 (rounded)
            \\conflict row 0 [lower] activity 0
            \\rows { 0 }; declared; integral true
            \\
        ).diff(text);
    }
    {
        // x >= 2 via x - y >= 0 and y >= 2, but x <= 1: a pure LP conflict.
        var model = try testModel(gpa, &.{ decision(.continuous), decision(.continuous) }, &.{
            .{ .lower = 2, .upper = inf, .terms = &.{.{ 1, 1 }} },
            .{ .lower = 0, .upper = inf, .terms = &.{ .{ 0, 1 }, .{ 1, -1 } } },
            .{ .lower = -inf, .upper = 1, .terms = &.{.{ 0, 1 }} },
        });
        defer model.deinit();
        var p = try Propagation.init(gpa, &model);
        defer p.deinit(gpa);
        try std.testing.expectEqual(Status.conflict, try p.run(gpa));
        const explanation = try p.explain(gpa, gpa);
        defer freeExplanation(gpa, explanation);
        try std.testing.expect(!explanation.integral);
        try std.testing.expectEqualSlices(u32, &.{ 0, 1, 2 }, explanation.rows);
    }
    {
        // x + y = 1 and x - y = 0 over binaries: infeasible only by branching.
        var model = try testModel(gpa, &.{ decision(.binary), decision(.binary) }, &.{
            .{ .lower = 1, .upper = 1, .terms = &.{ .{ 0, 1 }, .{ 1, 1 } } },
            .{ .lower = 0, .upper = 0, .terms = &.{ .{ 0, 1 }, .{ 1, -1 } } },
        });
        defer model.deinit();
        var p = try Propagation.init(gpa, &model);
        defer p.deinit(gpa);
        try std.testing.expectEqual(Status.fixpoint, try p.run(gpa));
    }
}
