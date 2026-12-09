//! The numeric LP/MIP matrix of a solver model, owned by the model arena.
//! Variable IDs are dense solver column indices. Rows and objectives use CSR.
//! Indices are u32, like HiGHS's 32-bit `HighsInt`, which bounds rows,
//! columns and nonzeros anyway; it also keeps them `usize` on wasm32.
const std = @import("std");
const Matrix = @This();

lower: []f64,
upper: []f64,
starts: []u32,
columns: []u32,
values: []f64,
/// Row-to-root metadata, separate from numerical coefficient scans.
roots: []u32,
objectives: []Objective,
objective_columns: []u32,
objective_values: []f64,
pub const Objective = struct { root: u32, maximize: bool, offset: f64, start: u32, end: u32 };

pub fn validate(m: *const Matrix, variables: usize, root_count: usize) error{InvalidInput}!void {
    if (m.lower.len != m.upper.len or m.roots.len != m.lower.len or m.starts.len != m.lower.len + 1 or m.columns.len != m.values.len) return error.InvalidInput;
    if (m.starts[0] != 0 or m.starts[m.lower.len] != m.values.len) return error.InvalidInput;
    for (m.lower, m.upper, m.roots, 0..) |lo, hi, root, row| {
        if (std.math.isNan(lo) or std.math.isNan(hi) or root >= root_count) return error.InvalidInput;
        const start = m.starts[row];
        const end = m.starts[row + 1];
        if (start > end or end > m.values.len) return error.InvalidInput;
        for (m.columns[start..end], m.values[start..end], 0..) |col, value, i| {
            if (col >= variables or !std.math.isFinite(value) or value == 0) return error.InvalidInput;
            if (i > 0 and m.columns[start + i - 1] >= col) return error.InvalidInput;
        }
    }
    if (m.objective_columns.len != m.objective_values.len) return error.InvalidInput;
    var previous: u32 = 0;
    for (m.objectives) |objective| {
        if (objective.root >= root_count or !std.math.isFinite(objective.offset) or objective.start != previous or objective.end < objective.start or objective.end > m.objective_values.len) return error.InvalidInput;
        for (m.objective_columns[objective.start..objective.end], m.objective_values[objective.start..objective.end], 0..) |col, value, i| {
            if (col >= variables or !std.math.isFinite(value) or value == 0) return error.InvalidInput;
            if (i > 0 and m.objective_columns[objective.start + i - 1] >= col) return error.InvalidInput;
        }
        previous = objective.end;
    }
    if (previous != m.objective_values.len) return error.InvalidInput;
}

/// The row holds for no assignment: inconsistent bounds, or no variables and
/// bounds that exclude zero.
pub fn contradicts(m: *const Matrix, row: usize) bool {
    const lo = m.lower[row];
    const hi = m.upper[row];
    return lo > hi or (m.starts[row] == m.starts[row + 1] and (lo > 0 or hi < 0));
}

pub fn activity(m: *const Matrix, row: usize, assignment: []const f64) f64 {
    var value: f64 = 0;
    for (m.columns[m.starts[row]..m.starts[row + 1]], m.values[m.starts[row]..m.starts[row + 1]]) |col, coefficient| value += coefficient * assignment[col];
    return value;
}

test "affine CSR rejects malformed coordinates and retains constant contradictions" {
    var lower = [_]f64{1};
    var upper = [_]f64{0};
    var roots = [_]u32{0};
    var starts = [_]u32{ 0, 0 };
    var model: Matrix = .{ .lower = &lower, .upper = &upper, .roots = &roots, .starts = &starts, .columns = &.{}, .values = &.{}, .objectives = &.{}, .objective_columns = &.{}, .objective_values = &.{} };
    try model.validate(2, 1);
    var columns = [_]u32{ 0, 0 };
    var values = [_]f64{ 1, 2 };
    model.columns = &columns;
    model.values = &values;
    starts[1] = 2;
    try std.testing.expectError(error.InvalidInput, model.validate(2, 1));
    columns[1] = 1;
    try model.validate(2, 1);
    values[0] = std.math.inf(f64);
    try std.testing.expectError(error.InvalidInput, model.validate(2, 1));
    values[0] = 1;
    starts[1] = 3;
    try std.testing.expectError(error.InvalidInput, model.validate(2, 1));
    starts[1] = 2;
    roots[0] = 1;
    try std.testing.expectError(error.InvalidInput, model.validate(2, 1));
}
