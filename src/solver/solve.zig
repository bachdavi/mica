//! Solves a grounded model whole and verifies the result against it
//! (`verify`): every row, bound and integrality, and for LPs the duals.
const std = @import("std");
const assert = std.debug.assert;
const Model = @import("Model.zig");
const Solver = @import("Solver.zig");
const verify = @import("verify.zig");
const backend = @import("backend.zig");
const types = @import("../types.zig");
const progress = @import("../diagnostics/progress.zig");
const Allocator = std.mem.Allocator;

/// `result.sensitivity` is backend-owned: valid until the next load or run.
pub const Outcome = struct {
    result: Solver.Result,
    verification: verify.Report,
    start_submitted: bool = false,
};

/// Loads `model` with `objective` and solves it, writing one value per
/// column into `values`. Afterwards the solver holds the whole model.
pub fn run(gpa: Allocator, solver: Solver, model: *const Model, values: []f64, objective: ?Model.RootIndex) !Outcome {
    return runWithStart(gpa, solver, model, values, objective, false);
}

/// When seeded, `values` first holds the candidate, then the new result.
pub fn runWithStart(gpa: Allocator, solver: Solver, model: *const Model, values: []f64, objective: ?Model.RootIndex, seeded: bool) !Outcome {
    assert(values.len == model.variables.len);
    try solver.load(model, objective);
    const submitted = seeded and solver.warmStart(values);
    const result = try solver.run(values);
    return .{ .result = result, .verification = try check(gpa, model, objective, values, result), .start_submitted = submitted };
}

fn check(gpa: Allocator, model: *const Model, objective: ?Model.RootIndex, values: []const f64, result: Solver.Result) !verify.Report {
    if (!result.has_primal) return .{};
    const status = progress.start("Verifying", 0);
    defer status.end();
    const chosen = try model.selectObjective(objective);
    const duals = if (result.sensitivity) |sensitivity| sensitivity.shadow_prices else null;
    return verify.solution(gpa, model, chosen, values, result.objective, duals);
}

/// A transportation-style LP over `make(item)`: minimize Σ cost·x + 5 with
/// x(item) <= cap and, per group g, Σ x(item) >= demand over the items
/// `i` with `i % groups == g`. Owned by `std.testing.allocator`.
fn testModel(items: []const []const u8, groups: usize, demand: f64) !Model {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    errdefer arena.deinit();
    const a = arena.allocator();
    const n = items.len;
    const row_count = n + groups;
    const variables = try a.alloc(Model.Variable, n);
    const roots = try a.alloc(Model.Root, row_count + 1);
    for (items, variables, roots[0..n], 0..) |item, *variable, *root, i| {
        const keys = try a.dupe(types.Value, &.{.{ .string = item }});
        variable.* = .{ .id = @intCast(i), .declaration = 0, .keys = keys, .column = 0, .name = "make", .kind = .continuous, .lower = 0, .upper = std.math.inf(f64) };
        root.* = .{ .declaration = 1, .keys = keys, .name = "cap", .root = @intCast(i), .kind = .requirement };
    }
    for (roots[n..row_count], 0..) |*root, g| {
        root.* = .{ .declaration = 2, .keys = try a.dupe(types.Value, &.{.{ .i64 = @intCast(g) }}), .name = "demand", .root = @intCast(n + g), .kind = .requirement };
    }
    roots[row_count] = .{ .declaration = 3, .keys = &.{}, .name = "cost", .root = @intCast(row_count), .kind = .minimize };
    const lower = try a.alloc(f64, row_count);
    const upper = try a.alloc(f64, row_count);
    const owners = try a.alloc(u32, row_count);
    const starts = try a.alloc(u32, row_count + 1);
    const columns = try a.alloc(u32, 2 * n);
    const coefficients = try a.alloc(f64, 2 * n);
    const costs = try a.alloc(f64, n);
    for (items, 0..) |item, i| {
        lower[i] = -std.math.inf(f64);
        upper[i] = @floatFromInt(2 + item.len);
        owners[i] = @intCast(i);
        starts[i] = @intCast(i);
        columns[i] = @intCast(i);
        coefficients[i] = 1;
        costs[i] = @floatFromInt(item[0]);
    }
    var next = n;
    for (0..groups) |g| {
        lower[n + g] = demand;
        upper[n + g] = std.math.inf(f64);
        owners[n + g] = @intCast(n + g);
        starts[n + g] = @intCast(next);
        var i = g;
        while (i < n) : (i += groups) {
            columns[next] = @intCast(i);
            coefficients[next] = 1;
            next += 1;
        }
    }
    starts[row_count] = @intCast(next);
    const objective_columns = try a.alloc(u32, n);
    for (objective_columns, 0..) |*col, i| col.* = @intCast(i);
    const objectives = try a.dupe(Model.Matrix.Objective, &.{.{ .root = @intCast(row_count), .maximize = false, .offset = 5, .start = 0, .end = @intCast(n) }});
    var model: Model = .{ .arena = arena, .variables = variables, .roots = roots, .matrix = .{ .lower = lower, .upper = upper, .starts = starts, .columns = columns, .values = coefficients, .roots = owners, .objectives = objectives, .objective_columns = objective_columns, .objective_values = costs } };
    try model.matrix.validate(n, row_count + 1);
    return model;
}

test "a whole solve is verified, with duals for an LP" {
    const gpa = std.testing.allocator;
    var model = try testModel(&.{ "a", "bb", "c", "dd" }, 2, 3);
    defer model.deinit();
    var instance = try backend.Instance.init(.highs, gpa, model.variables.len, null);
    defer instance.deinit();
    const values = try gpa.alloc(f64, model.variables.len);
    defer gpa.free(values);
    const outcome = try run(gpa, instance.interface(), &model, values, null);
    try std.testing.expectEqual(Solver.Status.optimal, outcome.result.status);
    try std.testing.expect(outcome.verification.passed());
    try std.testing.expectEqual(@as(?usize, 0), outcome.verification.dual_violations);
}
