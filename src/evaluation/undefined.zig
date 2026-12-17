//! Rows that reach a partial operation without a result: an overflow, a
//! division by zero, a non-finite float, an inexact conversion, or an
//! aggregate total out of range. Such a row has no tuple (decision 1, see
//! `semantics/Mica/Reach.lean`), so evaluation continues; this report makes
//! the missing rows visible. Evaluation counts them per operator
//! (`evaluator.Options.undefined_rows`); `sites` turns the counts into source
//! sites with their relation.
//!
//! A false conjunct guards a partial operation wherever it is written
//! (`Mica.Reach`), so a row counts only where the rest of its conjunction
//! would not discard it. The planner runs a conjunction's partial clauses
//! after its other clauses, so rows those discard never reach the operation.
//! An aggregate that reads nothing bound outside it is computed on its own
//! stream before its conjunction is joined; its rows without a result stay
//! pending until that join sees whether the conjunction has a row
//! (`Plan.Operator.Join.provisional`, `operators.Graph.countUndefined`).
//!
//! Still counted although guarded: rows that a clause running after the
//! operation discards (another partial clause or a decision clause of the
//! same conjunction, or a clause of an enclosing conjunction after the
//! subformula). Rows of recursive rules count once per round.
const std = @import("std");
const assert = std.debug.assert;
const Plan = @import("../planning/Plan.zig");
const types = @import("../types.zig");
const Allocator = std.mem.Allocator;

pub const Site = struct {
    op: Plan.OpId,
    /// The relation whose rule contains the operation.
    relation: Plan.RelationId,
    rows: u64,
};

/// Operations with undefined rows, one per operation as written, in plan
/// order. `counts` is indexed by operator. The result is owned by `a`.
pub fn sites(a: Allocator, plan: *const Plan, counts: []const u64) Allocator.Error![]const Site {
    assert(counts.len == plan.graph.operators.len);
    var result: std.ArrayList(Site) = .empty;
    for (counts, 0..) |rows, id| {
        if (rows == 0) continue;
        const rule = for (plan.rules) |rule| {
            if (id >= rule.start and id < rule.end) break rule;
        } else continue;
        // The planner may compute an operation twice: for candidates, and
        // again in its conjunction (`Plan.generate`). It is one site, with
        // the rows of the fuller count.
        const location = plan.graph.get(@intCast(id)).location;
        const earlier = for (result.items) |*site| {
            const other = plan.graph.get(site.op).location;
            if (site.relation == rule.target and other.start == location.start and other.end == location.end) break site;
        } else null;
        if (earlier) |site| {
            if (rows > site.rows) site.* = .{ .op = @intCast(id), .relation = rule.target, .rows = rows };
            continue;
        }
        try result.append(a, .{ .op = @intCast(id), .relation = rule.target, .rows = rows });
    }
    return result.items;
}

/// The error for `site`, owned by `a`.
pub fn message(a: Allocator, plan: *const Plan, site: Site) Allocator.Error![]const u8 {
    return messageNamed(a, plan, site, plan.relations[site.relation].name);
}

pub fn messageNamed(a: Allocator, plan: *const Plan, site: Site, name: []const u8) Allocator.Error![]const u8 {
    const what = describe(plan.graph.get(site.op));
    return std.fmt.allocPrint(a, "'{s}' has no result for {d} row{s} of '{s}' ({s})", .{
        what.name,
        site.rows,
        if (site.rows == 1) "" else "s",
        name,
        what.reason,
    });
}

/// The operation, as written, and why it may have no result.
pub fn describe(op: *const Plan.Operator) struct { name: []const u8, reason: []const u8 } {
    return switch (op.data) {
        .extend => |extend| switch (extend.operation) {
            .arithmetic => |arithmetic| switch (arithmetic.op) {
                .add => .{ .name = "+", .reason = "overflow or a non-finite float" },
                .subtract => .{ .name = "-", .reason = "overflow or a non-finite float" },
                .multiply => .{ .name = "*", .reason = "overflow or a non-finite float" },
                .divide => .{ .name = "/", .reason = "division by zero, overflow, or a non-finite float" },
                .remainder => .{ .name = "%", .reason = "division by zero" },
            },
            .math => |function| .{ .name = types.stdName(function), .reason = "the result is not a finite float" },
            .convert => |function| .{ .name = function.syntax(), .reason = switch (function) {
                .to_bool => "only 0, 1, \"true\" and \"false\" convert",
                .to_string => unreachable,
                else => "the value has no exact representation, or the text spells no value of the type",
            } },
            .builtin => |b| .{ .name = types.stdName(b.function), .reason = builtinReason(b.function) },
            .identity, .string_match => unreachable,
        },
        // A comparison whose decision-valued side divides by a zero datum.
        .filter, .guard => .{ .name = "/", .reason = "division by zero" },
        .reduce => |reduce| .{
            .name = if (reduce.aggregates.len == 1) @tagName(reduce.aggregates[0].kind) else "reducer",
            .reason = "the total is out of range",
        },
        else => unreachable,
    };
}

fn builtinReason(function: types.Builtin) []const u8 {
    return switch (function) {
        .abs => "the absolute value is out of range",
        .pow, .atan2 => "the result is not a finite float",
        .length => "the text is not valid UTF-8",
        .substring => "the start is past the end of the text, or the start or count is negative",
        .split_part => "the separator is empty, or there is no part with that index",
        .parse_date => "the text is not a valid YYYY-MM-DD date",
        .make_date => "the year, month and day are not a valid date in years 1 to 9999",
        .format_date, .year, .month, .day, .weekday, .day_of_year, .iso_week, .iso_year => "the day number is outside years 1 to 9999",
        .min, .max, .lower, .upper, .trim, .concat, .replace => unreachable,
    };
}

/// Total undefined rows.
/// Clears the counts of the operators of side relations
/// (`Plan.Relation.role`). A side shows what a failing expectation instance
/// compared; where its operand has no result the side has no value, which
/// is no error of the model (the expectation reports its own rows).
pub fn ignoreSides(plan: *const Plan, counts: []u64) void {
    for (plan.rules) |rule| {
        if (plan.relations[rule.target].role == .side) @memset(counts[rule.start..rule.end], 0);
    }
}

pub fn total(counts: []const u64) u64 {
    var sum: u64 = 0;
    for (counts) |rows| sum += rows;
    return sum;
}
