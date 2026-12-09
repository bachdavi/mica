//! An irreducible infeasible subset (IIS) of the LP relaxation, for the
//! on-demand `solution::iis` relation: a minimal set of comparison bounds and
//! decision bounds that cannot hold together. The backend re-solves the LP per
//! candidate while reducing, so it can take far longer than the solve; it is
//! never computed automatically, and the reduction stops after
//! `time_limit_seconds` with the subset found so far.
//!
//! Lifetimes: `rows` and `columns` are owned by the `gpa` passed to `compute`
//! and released by `deinit`.
const std = @import("std");
const Model = @import("Model.zig");
const Solver = @import("Solver.zig");
const Propagation = @import("Propagation.zig");
const profile = @import("../diagnostics/profile.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Iis = @This();

pub const time_limit_seconds = 10;
pub const Bound = Solver.Diagnostics.Bound;
/// A comparison row or decision column and the bound side involved.
pub const Member = Solver.Diagnostics.Member;

/// Comparison rows (original indices) in the subset.
rows: []Member = &.{},
/// Declared decision bounds in the subset.
columns: []Member = &.{},
/// False when the reduction hit the time limit: some members may be
/// unnecessary.
irreducible: bool = true,
/// The LP relaxation is feasible, so there is no subset (only integrality
/// makes the model infeasible).
relaxation_feasible: bool = false,

pub fn deinit(self: *Iis, gpa: Allocator) void {
    gpa.free(self.rows);
    gpa.free(self.columns);
    self.* = undefined;
}

pub fn compute(gpa: Allocator, model: *const Model, diagnostics: Solver.Diagnostics) !Iis {
    const block = profile.beginBlock("iis.compute");
    defer profile.endBlock(block);
    const compute_iis = diagnostics.iis orelse return error.UnsupportedOperation;
    var folded = try Folded.init(gpa, model);
    defer folded.deinit();
    const n = model.variables.len;
    const cols = try gpa.alloc(Member, n);
    defer gpa.free(cols);
    const rows = try gpa.alloc(Member, folded.rows.len);
    defer gpa.free(rows);
    const subset = try compute_iis(gpa, &folded.model, time_limit_seconds, rows, cols);
    var self: Iis = .{ .irreducible = subset.irreducible, .relaxation_feasible = subset.relaxation_feasible };
    if (subset.columns > cols.len or subset.rows > rows.len) return error.IisFailed;
    // Map back to original rows: a folded column bound names the
    // single-variable comparison that set it; declared bounds stay columns.
    var members: std.ArrayList(Member) = .empty;
    errdefer members.deinit(gpa);
    var columns: std.ArrayList(Member) = .empty;
    errdefer columns.deinit(gpa);
    for (rows[0..subset.rows]) |member| {
        if (member.index >= folded.rows.len) return error.IisFailed;
        try members.append(gpa, .{ .index = folded.rows[member.index], .bound = member.bound });
    }
    for (cols[0..subset.columns]) |member| {
        if (member.index >= n) return error.IisFailed;
        const col = member.index;
        const lower = member.bound != .upper;
        const upper = member.bound != .lower;
        const lower_row = if (lower) folded.sources[0][col] else null;
        const upper_row = if (upper) folded.sources[1][col] else null;
        if (lower_row != null and lower_row == upper_row) {
            try members.append(gpa, .{ .index = lower_row.?, .bound = .both });
            continue;
        }
        if (lower) {
            if (lower_row) |row| try members.append(gpa, .{ .index = row, .bound = folded.rowBound(row, .lower) }) else try columns.append(gpa, .{ .index = col, .bound = .lower });
        }
        if (upper) {
            if (upper_row) |row| try members.append(gpa, .{ .index = row, .bound = folded.rowBound(row, .upper) }) else try columns.append(gpa, .{ .index = col, .bound = .upper });
        }
    }
    self.rows = try members.toOwnedSlice(gpa);
    errdefer gpa.free(self.rows);
    self.columns = try columns.toOwnedSlice(gpa);
    return self;
}

/// The LP handed to the backend for the IIS, with every single-variable
/// comparison folded into its column's bounds (unless that would cross them). Models often
/// state bounds as requirements (`x >= 0`), one row per decision; an IIS
/// search scales with rows, so folding keeps it to the coupling comparisons.
///
/// Lifetimes: owns its arena (variables, kept rows, maps); borrows the
/// original model's roots, objectives, and coefficients, which must outlive it.
const Folded = struct {
    model: Model,
    original: *const Model.Matrix,
    /// Folded row -> original row.
    rows: []const u32,
    /// Per bound side (lower, upper) and column: the original single-variable
    /// row that set the folded bound, or null for the declared bound.
    sources: [2][]const ?u32,

    fn init(gpa: Allocator, model: *const Model) !Folded {
        const m = &model.matrix;
        var arena = std.heap.ArenaAllocator.init(gpa);
        errdefer arena.deinit();
        const a = arena.allocator();
        const variables = try a.alloc(Model.Variable, model.variables.len);
        const lower_sources = try a.alloc(?u32, model.variables.len);
        const upper_sources = try a.alloc(?u32, model.variables.len);
        @memset(lower_sources, null);
        @memset(upper_sources, null);
        for (variables, model.variables) |*v, original| {
            v.* = original;
            if (original.kind == .binary) {
                v.lower = @max(0, original.lower);
                v.upper = @min(1, original.upper);
            }
        }
        // A single-variable row stays a row when folding it would cross its
        // column's bounds: backends reject crossed bounds instead of explaining.
        const folded = try a.alloc(bool, m.lower.len);
        @memset(folded, false);
        var kept: usize = 0;
        var nonzeros: usize = 0;
        for (0..m.lower.len) |row| {
            const start = m.starts[row];
            const single = m.starts[row + 1] - start == 1;
            const crosses = single and blk: {
                const col = m.columns[start];
                const coefficient = m.values[start];
                const lo = if (coefficient > 0) m.lower[row] / coefficient else m.upper[row] / coefficient;
                const hi = if (coefficient > 0) m.upper[row] / coefficient else m.lower[row] / coefficient;
                break :blk @max(lo, variables[col].lower) > @min(hi, variables[col].upper);
            };
            if (!single or crosses) {
                kept += 1;
                nonzeros += m.starts[row + 1] - start;
                continue;
            }
            folded[row] = true;
            // a*x within [lo, hi] bounds x by [lo/a, hi/a], swapped when a < 0.
            const col = m.columns[start];
            const coefficient = m.values[start];
            const from_lower = m.lower[row] / coefficient;
            const from_upper = m.upper[row] / coefficient;
            const lo = if (coefficient > 0) from_lower else from_upper;
            const hi = if (coefficient > 0) from_upper else from_lower;
            if (lo > variables[col].lower) {
                variables[col].lower = lo;
                lower_sources[col] = @intCast(row);
            }
            if (hi < variables[col].upper) {
                variables[col].upper = hi;
                upper_sources[col] = @intCast(row);
            }
        }
        const rows = try a.alloc(u32, kept);
        const lower = try a.alloc(f64, kept);
        const upper = try a.alloc(f64, kept);
        const owners = try a.alloc(u32, kept);
        const starts = try a.alloc(u32, kept + 1);
        const columns = try a.alloc(u32, nonzeros);
        const values = try a.alloc(f64, nonzeros);
        var r: usize = 0;
        var k: usize = 0;
        for (0..m.lower.len) |row| {
            const start = m.starts[row];
            const end = m.starts[row + 1];
            if (folded[row]) continue;
            rows[r] = @intCast(row);
            lower[r] = m.lower[row];
            upper[r] = m.upper[row];
            owners[r] = m.roots[row];
            starts[r] = @intCast(k);
            @memcpy(columns[k..][0 .. end - start], m.columns[start..end]);
            @memcpy(values[k..][0 .. end - start], m.values[start..end]);
            k += end - start;
            r += 1;
        }
        starts[kept] = @intCast(k);
        assert(r == kept and k == nonzeros);
        return .{
            .model = .{ .arena = arena, .variables = variables, .roots = model.roots, .matrix = .{ .lower = lower, .upper = upper, .starts = starts, .columns = columns, .values = values, .roots = owners, .objectives = m.objectives, .objective_columns = m.objective_columns, .objective_values = m.objective_values } },
            .original = m,
            .rows = rows,
            .sources = .{ lower_sources, upper_sources },
        };
    }

    fn deinit(self: *Folded) void {
        self.model.deinit();
        self.* = undefined;
    }

    /// The bound of a folded single-variable row that its column bound came
    /// from: a positive coefficient maps lower to lower, a negative one swaps.
    fn rowBound(self: *const Folded, row: u32, column_side: Propagation.Bound) Bound {
        const positive = self.original.values[self.original.starts[row]] > 0;
        return if (positive == (column_side == .lower)) .lower else .upper;
    }
};
