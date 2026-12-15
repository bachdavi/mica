//! The run's results as a model reads them between solves: one relation per
//! scan of a results source (`Air.results_scheme`) in the plan, served to
//! the evaluator from memory (`Database.attachRelation`). The sources are
//! `value/<decision>` (the decision's keys, then its solved values),
//! `round` (the number of solves so far), `objective` and `status`. Before
//! the first solve, and after a solve without a solution, the values and
//! the objective have no rows.
//!
//! Lifetimes: owns the relations it attaches to `state`, which must not be
//! evaluated after `deinit`. `fill` replaces their rows in place, so no
//! evaluation may run across it. Solved values are copied; nothing of a
//! `Solved` is kept.
const std = @import("std");
const assert = std.debug.assert;
const Air = @import("../language/Air.zig");
const Plan = @import("../planning/Plan.zig");
const Relation = @import("../storage/Relation.zig");
const SolverModel = @import("../solver/Model.zig");
const external = @import("../connector/external.zig");
const types = @import("../types.zig");
const Database = @import("Database.zig");
const Allocator = std.mem.Allocator;
const RoundResults = @This();

/// One per results scan of the plan, in operator order.
scans: []Scan,

const Scan = struct {
    op: Plan.OpId,
    /// The scan's columns, in its order.
    relation: Relation,
    source: Source,
};

const Source = union(enum) {
    /// The solved values of this decision relation.
    value: Plan.RelationId,
    round,
    objective,
    status,
};

/// The outcome of one solve.
pub const Solved = struct {
    model: *const SolverModel,
    /// One per variable of `model`; null without a solution.
    values: ?[]const f64,
    objective: ?f64,
    status: []const u8,
    /// The number of solves so far, from 1.
    round: i64,
};

pub const Error = Relation.Error || error{UnknownResults};

/// Attaches an empty relation to every results scan of `plan`.
pub fn init(gpa: Allocator, plan: *const Plan, state: *Database) Error!RoundResults {
    var count: usize = 0;
    for (plan.graph.operators) |*op| count += @intFromBool(isResultsScan(op));
    const scans = try gpa.alloc(Scan, count);
    errdefer gpa.free(scans);
    var initialized: usize = 0;
    errdefer for (scans[0..initialized]) |*scan| scan.relation.deinit(gpa);
    var buffer: std.ArrayList(types.Type) = .empty;
    defer buffer.deinit(gpa);
    for (plan.graph.operators, 0..) |*op, id| {
        if (!isResultsScan(op)) continue;
        try buffer.resize(gpa, op.data.scan.arguments.len);
        const scanned = external.ofScan(op, buffer.items);
        const name = scanned.table[Air.results_scheme.len..];
        const source: Source = if (std.mem.cutPrefix(u8, name, "value/")) |decision| for (plan.relations, 0..) |relation, relation_id| {
            if (relation.kind == .variable and std.mem.eql(u8, relation.name, decision)) break .{ .value = @intCast(relation_id) };
        } else return error.UnknownResults else if (std.mem.eql(u8, name, "round"))
            .round
        else if (std.mem.eql(u8, name, "objective"))
            .objective
        else if (std.mem.eql(u8, name, "status"))
            .status
        else
            return error.UnknownResults;
        scans[initialized] = .{ .op = @intCast(id), .relation = try Relation.init(gpa, scanned.types), .source = source };
        initialized += 1;
    }
    // The array does not move, so the relations' addresses are stable.
    for (scans) |*scan| state.attachRelation(scan.op, &scan.relation);
    return .{ .scans = scans };
}

pub fn deinit(self: *RoundResults, gpa: Allocator) void {
    for (self.scans) |*scan| scan.relation.deinit(gpa);
    gpa.free(self.scans);
    self.* = undefined;
}

fn isResultsScan(op: *const Plan.Operator) bool {
    return op.data == .scan and op.data.scan.source == .external and Air.isResultsTable(op.data.scan.source.external.table);
}

/// Replaces the rows of every results relation by those of `solved`.
pub fn fill(self: *RoundResults, gpa: Allocator, plan: *const Plan, solved: Solved) Error!void {
    var tuple: std.ArrayList(types.Value) = .empty;
    defer tuple.deinit(gpa);
    for (self.scans) |*scan| {
        const relation = &scan.relation;
        relation.clearRetainingCapacity();
        const columns = plan.graph.get(scan.op).data.scan.source.external.columns;
        try tuple.resize(gpa, columns.len);
        switch (scan.source) {
            .round => {
                for (tuple.items) |*value| value.* = .{ .i64 = solved.round };
                try relation.appendRow(gpa, tuple.items);
            },
            .status => {
                for (tuple.items) |*value| value.* = .{ .string = solved.status };
                try relation.appendRow(gpa, tuple.items);
            },
            .objective => if (solved.values != null) if (solved.objective) |objective| if (std.math.isFinite(objective)) {
                for (tuple.items) |*value| value.* = .{ .f64 = objective };
                try relation.appendRow(gpa, tuple.items);
            },
            .value => |decision| if (solved.values) |values| {
                const keys = plan.relations[decision].kind.variable.key_count;
                const width = plan.relations[decision].columns.len;
                // The decision columns of one key are consecutive variables
                // (`operators.zig`, where a `choose` rule adds them).
                for (solved.model.variables, 0..) |variable, id| {
                    if (variable.origin != .decision or variable.declaration != decision or variable.column != 0) continue;
                    if (plan.relations[decision].role.choiceView() != null and values[id] < 0.5) continue;
                    assert(variable.keys.len == keys and id + (width - keys) <= values.len);
                    for (tuple.items, columns) |*value, column| {
                        value.* = if (column < keys) variable.keys[column] else .{ .f64 = values[id + (column - keys)] };
                    }
                    try relation.appendRow(gpa, tuple.items);
                }
            },
        }
        try relation.sortAndDeduplicate(gpa);
    }
}
