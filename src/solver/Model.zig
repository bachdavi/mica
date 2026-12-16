//! Owned affine solver input. All slices, names and typed keys belong to arena;
//! neither grounding storage nor the compiler must remain alive after loading.
const std = @import("std");
const Air = @import("../language/Air.zig");
const types = @import("../types.zig");
const text_table = @import("../text_table.zig");
const assert = std.debug.assert;
pub const Matrix = @import("Matrix.zig");
const Model = @This();
pub const RootIndex = enum(u32) { _ };

/// One solver column. Identity is (declaration, key tuple, decision column),
/// never the display name.
pub const Variable = struct {
    id: u32,
    declaration: Air.RelationId,
    keys: []const types.Value,
    column: u32,
    name: []const u8,
    kind: Air.DecisionType,
    lower: f64,
    upper: f64,
    /// A decision of a `choose` declaration, or the indicator binary of an
    /// alternative of a requirement instance (`Alternative`): then
    /// `declaration`, `keys` and `name` are the requirement instance's and
    /// `column` numbers the alternative.
    origin: enum { decision, indicator } = .decision,
};

/// One alternative of a requirement instance that holds when any of its
/// alternatives does (`or`, `not`, `implies` and `exists` over decision
/// values; lowered by `evaluation/model.zig`). Its indicator column at value
/// `active` switches it on. Matrix rows `start..end` (of the instance's
/// root) are native indicators or rows relaxed by a big-M term, e.g. `a·x +
/// M·z <= u + M` for `a·x <= u` and `active`: they hold for any value of `x`
/// within the decisions' bounds when the indicator is off, and are the rows
/// as stated when it is on. A `literal` alternative is one binary decision
/// at a value (`open[w] >= 1`): it reuses that decision as its indicator and
/// has no rows (`start = end = 0`). Opposite polarities of the same
/// decision need no coupling row; otherwise one more row enforces
/// that at least one indicator is on.
pub const Alternative = struct {
    root: u32,
    indicator: u32,
    active: bool,
    literal: bool,
    start: u32,
    end: u32,
    /// In matrix order within this alternative. A row permutation moves
    /// the whole range together, so the slice remains valid.
    comparisons: []const Comparison = &.{},

    pub const Comparison = struct {
        bound: f64,
        upper: bool,
        encoding: enum { native, big_m },
    };

    pub fn native(alt: Alternative, row: usize) bool {
        return alt.comparisons[row - alt.start].encoding == .native;
    }

    /// The activity of matrix row `row` (one of this alternative's) as
    /// stated, omitting the relaxation term rather than subtracting two
    /// potentially large shifted values during verification.
    pub fn statedActivity(alternative: Alternative, m: *const Matrix, row: usize, values: []const f64) f64 {
        assert(row >= alternative.start and row < alternative.end);
        var activity: f64 = 0;
        for (m.columns[m.starts[row]..m.starts[row + 1]], m.values[m.starts[row]..m.starts[row + 1]]) |col, value| {
            if (col == alternative.indicator and !alternative.native(row)) continue;
            activity += value * values[col];
        }
        return activity;
    }
};

/// One named requirement or objective instance per grounded key tuple. Matrix
/// rows refer to roots by index so this metadata does not widen row scans.
pub const Root = struct {
    declaration: Air.RelationId,
    keys: []const types.Value,
    name: []const u8,
    root: u32,
    kind: enum { requirement, minimize, maximize },
};

arena: std.heap.ArenaAllocator,
variables: []const Variable,
roots: []const Root,
matrix: Matrix,
/// The alternatives of disjunctive requirement instances, grouped by root
/// (ascending) and with ascending rows.
alternatives: []const Alternative = &.{},
/// The largest big-M coefficient of `alternatives`' rows and its root, for
/// warning about weak, numerically fragile relaxations; 0 without one.
largest_big_m: struct { value: f64 = 0, root: u32 = 0 } = .{},
/// What-if audit, not solver input and not saved: requirement instances that
/// `insert`/`remove` changes took away (`Plan.Rule.unchanged`).
drops: []const Drop = &.{},
/// Integrity audit, not solver input and not saved: the failing instances
/// of `expect`s (data that violates them). Expectations add no roots.
expect_failures: []const ExpectFailure = &.{},

/// The instances of an `expect` that do not hold: `count` of them,
/// `samples` the first in key order.
pub const ExpectFailure = struct {
    declaration: u32,
    expectation: []const u8,
    count: u64,
    samples: []const []const types.Value,
    /// The relations of at most one row the expectation reads, such as
    /// `solution::status`: what it compared, written after the instances
    /// when it has no `sides`.
    reads: []const Read = &.{},
    /// The sides of the comparison it checks that show a value, at each of
    /// `samples` (at its one instance without keys): what each failing
    /// instance compared. Empty for any other check.
    sides: []const Side = &.{},

    pub const sample_limit = 5;

    /// One side of the comparison: its source text and its value per
    /// instance, null where it has none (a read without a row).
    pub const Side = struct {
        text: []const u8,
        values: []const ?types.Value,
    };

    /// A relation the expectation reads and its one row (null when it has
    /// none). Borrows no evaluation state.
    pub const Read = struct {
        relation: []const u8,
        row: ?[]const types.Value,

        /// `solution::status is "optimal"`, `total is (2, 3.5)`, or
        /// `total has no row`.
        pub fn write(read: Read, writer: *std.Io.Writer) std.Io.Writer.Error!void {
            const row = read.row orelse return writer.print("{s} has no row", .{read.relation});
            try writer.print("{s} is ", .{read.relation});
            if (row.len > 1) try writer.writeByte('(');
            for (row, 0..) |value, i| {
                if (i != 0) try writer.writeAll(", ");
                try writeKey(writer, value);
            }
            if (row.len > 1) try writer.writeByte(')');
        }
    };

    /// `expectation c fails`, `... for j = "huge"`, or with several
    /// instances `... for 3 instances, e.g. (m = "B", h = 0), ...`, naming
    /// the key columns `names` (empty for an expectation that quantifies
    /// nothing). An expectation in the entity named `entity` names its
    /// instances as keys of it: `... for Job "j"`, `... for Op ("A17", 1)`.
    /// Then what it compared: without keys, the `sides`
    /// (`expectation c fails: total[] is 5`); with keys and sides, only the
    /// count (`... fails for 3 instances`), as `writeTable` shows them;
    /// otherwise the `reads` (`expectation s fails: status is "optimal"`,
    /// or `...; cap is 5` after instances).
    pub fn write(failure: ExpectFailure, writer: *std.Io.Writer, names: []const []const u8, entity: ?[]const u8) std.Io.Writer.Error!void {
        // A conjunct of an expectation is an expectation of its own, `{name}${i}`.
        try writer.print("expectation {s} fails", .{Air.displayName(failure.expectation)});
        if (failure.sides.len != 0) {
            if (names.len != 0) return writer.print(" for {d} instance{s}", .{ failure.count, if (failure.count == 1) "" else "s" });
            for (failure.sides, 0..) |side, i| {
                try writer.writeAll(if (i == 0) ": " else ", ");
                const value = side.values[0] orelse {
                    try writer.print("{s} has no value", .{side.text});
                    continue;
                };
                try writer.print("{s} is ", .{side.text});
                try writeKey(writer, value);
            }
            return;
        }
        try failure.writeInstances(writer, names, entity);
        for (failure.reads, 0..) |read, i| {
            try writer.writeAll(if (i != 0) ", " else if (names.len == 0) ": " else "; ");
            try read.write(writer);
        }
    }

    /// With keys and `sides`, the failing instances `samples` as a table:
    /// a column per key (`names`), then one per side, `-` where a side has
    /// no value, and how many instances it leaves out. Nothing otherwise.
    pub fn writeTable(failure: ExpectFailure, a: std.mem.Allocator, writer: *std.Io.Writer, names: []const []const u8) !void {
        if (failure.sides.len == 0 or names.len == 0) return;
        const width = names.len + failure.sides.len;
        const columns = try a.alloc([]const u8, width);
        defer a.free(columns);
        @memcpy(columns[0..names.len], names);
        for (columns[names.len..], failure.sides) |*column, side| column.* = side.text;
        var arena = std.heap.ArenaAllocator.init(a);
        defer arena.deinit();
        const cells = try arena.allocator().alloc([]const u8, width * failure.samples.len);
        for (failure.samples, 0..) |keys, row| {
            const line = cells[row * width ..][0..width];
            assert(keys.len == names.len);
            for (line[0..keys.len], keys) |*cell, key| cell.* = try text_table.cell(arena.allocator(), key, .{});
            for (line[keys.len..], failure.sides) |*cell, side| cell.* = if (side.values[row]) |value| try text_table.cell(arena.allocator(), value, .{}) else "-";
        }
        try text_table.write(a, writer, columns, cells);
        if (failure.count > failure.samples.len) try writer.print("(first {d} of {d} instances)\n", .{ failure.samples.len, failure.count });
    }

    fn writeInstances(failure: ExpectFailure, writer: *std.Io.Writer, names: []const []const u8, entity: ?[]const u8) std.Io.Writer.Error!void {
        if (names.len == 0) return;
        try writer.writeAll(" for ");
        if (failure.count > 1) try writer.print("{d} instances, e.g. ", .{failure.count});
        const short: ?[]const u8 = if (entity) |name| name[if (std.mem.lastIndexOf(u8, name, "::")) |split| split + 2 else 0..] else null;
        for (failure.samples[0..@min(failure.samples.len, 3)], 0..) |keys, s| {
            if (s != 0) try writer.writeAll(", ");
            if (short) |type_name| {
                try writer.print("{s} ", .{type_name});
                if (keys.len > 1) try writer.writeByte('(');
                for (keys, 0..) |key, i| {
                    if (i != 0) try writer.writeAll(", ");
                    try writeKey(writer, key);
                }
                if (keys.len > 1) try writer.writeByte(')');
                continue;
            }
            if (failure.count > 1) try writer.writeByte('(');
            for (keys, names, 0..) |key, name, i| {
                if (i != 0) try writer.writeAll(", ");
                try writer.print("{s} = ", .{name});
                try writeKey(writer, key);
            }
            if (failure.count > 1) try writer.writeByte(')');
        }
    }

    fn writeKey(writer: *std.Io.Writer, key: types.Value) std.Io.Writer.Error!void {
        switch (key) {
            .string => |text| try writer.print("\"{s}\"", .{text}),
            inline .f32, .f64 => |value| try writer.print("{d}", .{value}),
            inline else => |value| try writer.print("{any}", .{value}),
        }
    }
};

/// A requirement whose instances shrank because a what-if changed data its
/// domain reads.
pub const Drop = struct {
    /// The requirement declaration and its name.
    declaration: u32,
    requirement: []const u8,
    /// The changed relation(s), comma-separated.
    changed: []const u8,
    /// `instances`: `count` instances over the unchanged rows are not
    /// instances, `samples` the first of them in key order. `rows`: the
    /// domain reads `changed` only through derived relations, and the change
    /// removed `count` of its rows (`samples` empty), so instances may be gone.
    kind: enum { instances, rows },
    count: u64,
    samples: []const []const types.Value,

    pub const sample_limit = 5;
};

pub fn deinit(self: *Model) void {
    self.arena.deinit();
    self.* = undefined;
}

pub fn getRoot(self: *const Model, index: RootIndex) Root {
    return self.roots[@backingInt(index)];
}

/// Null selects the sole objective, or feasibility (null) when there are none.
/// Multiple objectives require an explicit root index.
pub fn selectObjective(self: *const Model, requested: ?RootIndex) error{ ObjectiveRequired, InvalidObjective }!?Matrix.Objective {
    var chosen: ?Matrix.Objective = null;
    for (self.matrix.objectives) |objective| {
        if (requested) |id| {
            if (objective.root == @backingInt(id)) chosen = objective;
        } else {
            if (chosen != null) return error.ObjectiveRequired;
            chosen = objective;
        }
    }
    if (requested != null and chosen == null) return error.InvalidObjective;
    return chosen;
}

/// The objective an LP-relaxation diagnosis loads: any one works, since only
/// feasibility matters.
pub fn anyObjective(self: *const Model) ?RootIndex {
    const objectives = self.matrix.objectives;
    return if (objectives.len == 0) null else @fromBackingInt(objectives[0].root);
}
