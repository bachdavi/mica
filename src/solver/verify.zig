//! Independent verification of a solve against the full model, trusting
//! nothing the solver did besides the returned values:
//!
//! - primal: every row and column bound holds, integer columns are integral,
//!   every disjunctive requirement instance has an alternative whose rows
//!   hold as stated (not only relaxed by its indicator: an indicator that is
//!   integral within tolerance still loosens a big-M row by that much), and
//!   the reported objective equals `c·x + offset`;
//! - LP optimality (when row duals are available): with reduced costs
//!   recomputed as `d = c - Aᵀy`, the duals are feasible and complementary to
//!   the solution. Together with primal feasibility this certifies optimality
//!   within the tolerances, however the solution was found.
//!
//! Sign conventions match the backends' sensitivity: `y` is the objective's
//! change per unit increase of a row bound. Minimizing, a column at its lower
//! bound needs `d >= 0`, at its upper bound `d <= 0`, strictly inside `d = 0`;
//! a row at its lower bound needs `y >= 0`, at its upper bound `y <= 0`,
//! strictly inside `y = 0`. Maximizing flips every sign.
const std = @import("std");
const assert = std.debug.assert;
const Model = @import("Model.zig");
const Solver = @import("Solver.zig");
const diagnosis = @import("diagnosis.zig");
const fixture = @import("../testing/affine_fixture.zig");

/// Solvers accept integrality up to 1e-5 (Gurobi's default IntFeasTol).
pub const integrality_tolerance: f64 = 1e-5;
/// Relative to the magnitude of the terms a dual condition sums.
pub const dual_tolerance: f64 = 1e-6;

pub const Report = struct {
    /// Rows, column bounds and integer columns that fail their check.
    violations: usize = 0,
    /// Largest violation beyond tolerance, in the units of its row or column.
    largest_violation: f64 = 0,
    /// The reported objective differs from `c·x + offset`.
    objective_mismatch: bool = false,
    /// Null when duals were not checked (a MIP, or no duals); otherwise the
    /// number of dual conditions that fail.
    dual_violations: ?usize = null,
    /// Largest dual violation beyond tolerance, relative to its term scale.
    largest_dual_violation: f64 = 0,

    pub fn passed(report: Report) bool {
        return report.violations == 0 and !report.objective_mismatch and (report.dual_violations orelse 0) == 0;
    }
};

/// Position of `value` relative to `[lower, upper]`, with the assignment-check
/// tolerances.
pub const Position = struct {
    at_lower: bool,
    at_upper: bool,
    /// Distance outside the bounds beyond the tolerance; 0 inside.
    excess: f64,
};

/// The tightest side of a comparison and its status, shared by saved-run
/// queries and single-row explanations. Higher ranks take precedence when
/// several comparisons belong to one requirement instance.
pub const Comparison = struct {
    slack: f64,
    rank: enum(u8) { slack, binding, violated },

    pub fn at(value: f64, lower: f64, upper: f64) Comparison {
        const place = position(value, lower, upper);
        return .{
            .slack = @min(value - lower, upper - value),
            .rank = if (place.excess > 0) .violated else if (place.at_lower or place.at_upper) .binding else .slack,
        };
    }
};

pub fn position(value: f64, lower: f64, upper: f64) Position {
    const below = if (std.math.isFinite(lower)) lower - value - diagnosis.tolerance(value, lower) else -std.math.inf(f64);
    const above = if (std.math.isFinite(upper)) value - upper - diagnosis.tolerance(value, upper) else -std.math.inf(f64);
    return .{
        .at_lower = std.math.isFinite(lower) and @abs(value - lower) <= diagnosis.tolerance(value, lower),
        .at_upper = std.math.isFinite(upper) and @abs(value - upper) <= diagnosis.tolerance(value, upper),
        .excess = @max(0, @max(below, above)),
    };
}

/// A decision value against its declared bounds and kind.
pub const Column = struct {
    /// Distance outside the bounds beyond the tolerance; infinite for a value
    /// that is not finite.
    excess: f64,
    /// Distance to the nearest integer; 0 for real decisions.
    fraction: f64,

    pub const Problem = enum { bounds, integrality };

    pub fn problem(self: Column) ?Problem {
        if (self.excess > 0) return .bounds;
        if (self.fraction > integrality_tolerance) return .integrality;
        return null;
    }
};

pub fn column(variable: Model.Variable, value: f64) Column {
    if (!std.math.isFinite(value)) return .{ .excess = std.math.inf(f64), .fraction = 0 };
    const binary = variable.kind == .binary;
    const lower = if (binary) @max(0, variable.lower) else variable.lower;
    const upper = if (binary) @min(1, variable.upper) else variable.upper;
    return .{
        .excess = position(value, lower, upper).excess,
        .fraction = if (variable.kind == .continuous) 0 else @abs(value - @round(value)),
    };
}

/// The value of `objective` at `values` differs from `reported`.
pub fn objectiveMismatch(m: *const Model.Matrix, objective: Model.Matrix.Objective, values: []const f64, reported: f64) bool {
    var value = objective.offset;
    var magnitude = @abs(objective.offset);
    for (m.objective_columns[objective.start..objective.end], m.objective_values[objective.start..objective.end]) |col, coefficient| {
        value += coefficient * values[col];
        magnitude += @abs(coefficient * values[col]);
    }
    return !(@abs(value - reported) <= diagnosis.absolute_tolerance + diagnosis.relative_tolerance * @max(magnitude, @abs(reported)));
}

/// Checks `values` (one per column) against `model` with `objective`
/// selected. `reported` is the solver's objective value. `duals`, when given,
/// are the row duals of an LP solve (one per row). `gpa` holds scratch for the
/// call only.
pub fn solution(gpa: std.mem.Allocator, model: *const Model, objective: ?Model.Matrix.Objective, values: []const f64, reported: ?f64, duals: ?[]const f64) !Report {
    return checkSolution(gpa, model, objective, values, reported, duals, null);
}

pub const Failure = struct {
    kind: enum { lower_bound, upper_bound, integrality, constraint, alternative },
    /// Zero-based matrix column, matrix row, or alternative group root.
    index: u32,
    excess: f64,
};

/// Same checks as the solve, without objective and dual checks (separate metrics).
pub fn failures(a: std.mem.Allocator, model: *const Model, values: []const f64) ![]const Failure {
    var list: std.ArrayList(Failure) = .empty;
    errdefer list.deinit(a);
    const report = try checkSolution(a, model, null, values, null, null, &list);
    assert(list.items.len == report.violations);
    return list.toOwnedSlice(a);
}

fn checkSolution(gpa: std.mem.Allocator, model: *const Model, objective: ?Model.Matrix.Objective, values: []const f64, reported: ?f64, duals: ?[]const f64, details: ?*std.ArrayList(Failure)) !Report {
    const m = &model.matrix;
    assert(values.len == model.variables.len);
    var report: Report = .{};
    var integer = false;
    for (model.variables, values) |variable, value| {
        integer = integer or variable.kind != .continuous;
        const checked = column(variable, value);
        if (checked.excess > 0) {
            if (details) |list| try list.append(gpa, .{ .kind = if (value < variable.lower or (variable.kind == .binary and value < 0)) .lower_bound else .upper_bound, .index = variable.id, .excess = checked.excess });
            report.violations += 1;
            if (std.math.isFinite(checked.excess)) report.largest_violation = @max(report.largest_violation, checked.excess);
        }
        if (checked.fraction > integrality_tolerance) {
            if (details) |list| try list.append(gpa, .{ .kind = .integrality, .index = variable.id, .excess = checked.fraction - integrality_tolerance });
            report.violations += 1;
            report.largest_violation = @max(report.largest_violation, checked.fraction);
        }
    }
    var inactive = try inactiveRows(gpa, model, values);
    defer inactive.deinit(gpa);
    for (0..m.lower.len) |row| {
        if (inactive.isSet(row)) continue;
        const place = position(m.activity(row, values), m.lower[row], m.upper[row]);
        if (place.excess > 0) {
            if (details) |list| try list.append(gpa, .{ .kind = .constraint, .index = @intCast(row), .excess = place.excess });
            report.violations += 1;
            report.largest_violation = @max(report.largest_violation, place.excess);
        }
    }
    var first: usize = 0;
    while (first < model.alternatives.len) {
        var end = first + 1;
        while (end < model.alternatives.len and model.alternatives[end].root == model.alternatives[first].root) end += 1;
        const least = groupPosition(m, model.alternatives[first..end], values).excess;
        if (least > 0) {
            if (details) |list| try list.append(gpa, .{ .kind = .alternative, .index = model.alternatives[first].root, .excess = least });
            report.violations += 1;
            report.largest_violation = @max(report.largest_violation, least);
        }
        first = end;
    }
    if (objective) |chosen| if (reported) |claimed| {
        report.objective_mismatch = objectiveMismatch(m, chosen, values, claimed);
    };
    const y = duals orelse return report;
    if (integer) return report;
    assert(y.len == m.lower.len);
    report.dual_violations = 0;
    const sign: f64 = if (objective != null and objective.?.maximize) -1 else 1;

    // d = c - Aᵀy, with the magnitude of the summed terms per column.
    const reduced = try gpa.alloc(f64, model.variables.len);
    defer gpa.free(reduced);
    const scale = try gpa.alloc(f64, model.variables.len);
    defer gpa.free(scale);
    @memset(reduced, 0);
    @memset(scale, 1);
    if (objective) |chosen| for (m.objective_columns[chosen.start..chosen.end], m.objective_values[chosen.start..chosen.end]) |col, coefficient| {
        reduced[col] += coefficient;
        scale[col] += @abs(coefficient);
    };
    for (0..m.lower.len) |row| {
        for (m.columns[m.starts[row]..m.starts[row + 1]], m.values[m.starts[row]..m.starts[row + 1]]) |col, coefficient| {
            reduced[col] -= coefficient * y[row];
            scale[col] += @abs(coefficient * y[row]);
        }
    }
    for (model.variables, values, reduced, scale) |variable, value, d, magnitude| {
        const place = position(value, variable.lower, variable.upper);
        dualCondition(&report, sign * d, magnitude, place);
    }
    for (0..m.lower.len) |row| {
        const place = position(m.activity(row, values), m.lower[row], m.upper[row]);
        dualCondition(&report, sign * y[row], 1 + @abs(y[row]), place);
    }
    return report;
}

/// Native comparisons are conditional even in the saved matrix.
pub fn inactiveRows(gpa: std.mem.Allocator, model: *const Model, values: []const f64) !std.DynamicBitSetUnmanaged {
    var inactive = try std.DynamicBitSetUnmanaged.initEmpty(gpa, model.matrix.lower.len);
    for (model.alternatives) |alt| {
        if ((values[alt.indicator] >= 0.5) == alt.active) continue;
        for (alt.start..alt.end) |row| if (alt.native(row)) {
            inactive.set(row);
        };
    }
    return inactive;
}

/// How far `alternative`'s rows as stated (a literal: its decision at its
/// value) are from holding; 0 when they hold within tolerance.
pub fn alternativeExcess(m: *const Model.Matrix, alternative: Model.Alternative, values: []const f64) f64 {
    return alternativePosition(m, alternative, values).excess;
}

pub const AlternativePosition = struct { slack: f64, excess: f64 };

/// One satisfied alternative suffices. Slack is meaningful for failures only.
pub fn groupPosition(m: *const Model.Matrix, alternatives: []const Model.Alternative, values: []const f64) AlternativePosition {
    var best: AlternativePosition = .{ .slack = -std.math.inf(f64), .excess = std.math.inf(f64) };
    for (alternatives) |alt| {
        const place = alternativePosition(m, alt, values);
        if (place.excess == 0) return place;
        best.slack = @max(best.slack, place.slack);
        best.excess = @min(best.excess, place.excess);
    }
    return best;
}

pub fn alternativePosition(m: *const Model.Matrix, alternative: Model.Alternative, values: []const f64) AlternativePosition {
    if (alternative.literal) {
        const on: f64 = if (alternative.active) 1 else 0;
        const distance = @abs(values[alternative.indicator] - on);
        return .{ .slack = -distance, .excess = @max(0, distance - integrality_tolerance) };
    }
    var excess: f64 = 0;
    const inf = std.math.inf(f64);
    var slack = inf;
    for (alternative.start..alternative.end, alternative.comparisons) |row, comparison| {
        const activity = alternative.statedActivity(m, row, values);
        slack = @min(slack, if (comparison.upper) comparison.bound - activity else activity - comparison.bound);
        excess = @max(excess, position(activity, if (comparison.upper) -inf else comparison.bound, if (comparison.upper) comparison.bound else inf).excess);
    }
    return .{ .slack = slack, .excess = excess };
}

/// `d` is a reduced cost or row dual in minimization signs.
fn dualCondition(report: *Report, d: f64, magnitude: f64, place: Position) void {
    if (place.at_lower and place.at_upper) return;
    const tolerance = dual_tolerance * magnitude;
    const excess = if (place.at_lower) -d - tolerance else if (place.at_upper) d - tolerance else @abs(d) - tolerance;
    if (excess > 0) {
        report.dual_violations.? += 1;
        report.largest_dual_violation = @max(report.largest_dual_violation, excess / magnitude);
    }
}

test "verification certifies an optimal LP and rejects wrong values and duals" {
    // max x0 + x1 with x in [0, 100] and rows x0 <= 10, x1 <= 10.
    var model = try fixture.create(std.testing.allocator, 2, 2);
    defer model.deinit();
    var objectives = [_]Model.Matrix.Objective{.{ .root = 0, .maximize = true, .offset = 1, .start = 0, .end = 2 }};
    var columns = [_]u32{ 0, 1 };
    var costs = [_]f64{ 1, 1 };
    model.matrix.objectives = &objectives;
    model.matrix.objective_columns = &columns;
    model.matrix.objective_values = &costs;
    const gpa = std.testing.allocator;
    const optimal = try solution(gpa, &model, objectives[0], &.{ 10, 10 }, 21, &.{ 1, 1 });
    try std.testing.expect(optimal.passed());
    try std.testing.expectEqual(@as(?usize, 0), optimal.dual_violations);

    // A feasible but suboptimal point fails complementary slackness.
    const suboptimal = try solution(gpa, &model, objectives[0], &.{ 10, 5 }, 16, &.{ 1, 1 });
    try std.testing.expect(!suboptimal.passed());
    try std.testing.expectEqual(@as(usize, 0), suboptimal.violations);
    // Duals of the wrong sign for a maximization are infeasible.
    const wrong_sign = try solution(gpa, &model, objectives[0], &.{ 10, 10 }, 21, &.{ -1, 1 });
    try std.testing.expect(wrong_sign.dual_violations.? > 0);

    const infeasible = try solution(gpa, &model, objectives[0], &.{ 10.5, 10 }, 21.5, null);
    try std.testing.expectEqual(@as(usize, 1), infeasible.violations);
    try std.testing.expectApproxEqAbs(@as(f64, 0.5), infeasible.largest_violation, 1e-5);
    try std.testing.expect(infeasible.dual_violations == null);

    const mismatch = try solution(gpa, &model, objectives[0], &.{ 10, 10 }, 20, null);
    try std.testing.expect(mismatch.objective_mismatch);
}

test "verification checks integrality and skips duals of integer models" {
    var model = try fixture.create(std.testing.allocator, 1, 1);
    defer model.deinit();
    var variables = [_]Model.Variable{model.variables[0]};
    variables[0].kind = .integer;
    model.variables = &variables;
    const gpa = std.testing.allocator;
    try std.testing.expect((try solution(gpa, &model, null, &.{3.000001}, null, &.{0})).passed());
    const fractional = try solution(gpa, &model, null, &.{3.5}, null, &.{0});
    try std.testing.expectEqual(@as(usize, 1), fractional.violations);
    try std.testing.expect(fractional.dual_violations == null);
    variables[0].upper = 4;
    const assignment = [_]f64{4.5};
    const report = try solution(gpa, &model, null, &assignment, null, null);
    const details = try failures(gpa, &model, &assignment);
    defer gpa.free(details);
    try std.testing.expectEqual(report.violations, details.len);
    try std.testing.expectEqual(2, details.len);
    try std.testing.expectEqual(.upper_bound, details[0].kind);
    try std.testing.expectEqual(.integrality, details[1].kind);
}
