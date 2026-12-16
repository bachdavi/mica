//! Batch evaluation of the planner's affine recipes (`planning/affine.zig`).
//! Coefficient expressions are evaluated column-wise, once per expression node
//! per batch; each row then produces an interned form or constraint row.
//!
//! Recipes reference columns of their operator's input. A term column holds a
//! variable's leaf form and a source column holds any form, so both expand the
//! same way: `coefficient * form`.
//!
//! Coefficient arithmetic is exact, as in the semantics (`Symbolic.lean`:
//! affine forms over ℚ): values are `Grounding.Number`s, plain f64 while
//! exact and interned rationals otherwise.
//!
//! Lifetimes: `scratch` holds per-batch coefficient columns; callers reset it.
const std = @import("std");
const assert = std.debug.assert;
const Affine = @import("../planning/affine.zig");
const Plan = @import("../planning/Plan.zig");
const Relation = @import("../storage/Relation.zig");
const types = @import("../types.zig");
const Grounding = @import("Grounding.zig");
const Allocator = std.mem.Allocator;

pub const Error = Grounding.Error || error{InexactAffineConstant};

/// Largest integer magnitude every f64 represents exactly.
const exact_integer: u64 = 1 << 53;

/// Write the interned form of `form` for each row of `batch` into `output`.
/// A row whose coefficients divide by a zero data value has no form
/// (decision 1): it clears `defined[row]`, which must start true, and gets no
/// form. Returns the number of such rows.
pub fn evaluate(grounding: *Grounding, scratch: Allocator, form: Affine.Form, batch: Relation.Batch, output: []u64, defined: []bool) Error!usize {
    return evaluateBatch(grounding, scratch, form, null, batch, output, defined);
}

/// The guard set of `constraint` for each row of `batch` into `output`; each
/// row's expression becomes a constraint row directly, without interning it
/// as a form.
/// A comparison with an undefined side does not hold: such a row clears
/// `defined[row]` and gets the false set.
pub fn evaluateConstraints(grounding: *Grounding, scratch: Allocator, constraint: Affine.Constraint, batch: Relation.Batch, output: []u64, defined: []bool) Error!usize {
    return evaluateBatch(grounding, scratch, constraint.form, constraint.comparison, batch, output, defined);
}

fn evaluateBatch(grounding: *Grounding, scratch: Allocator, form: Affine.Form, comparison: ?Plan.Comparison, batch: Relation.Batch, output: []u64, defined: []bool) Error!usize {
    const rows = batch.row_count;
    assert(output.len >= rows and defined.len >= rows);
    const offsets = try column(grounding, scratch, form.offset, batch, defined);
    const count = form.terms.len + form.sources.len;
    const coefficients = try scratch.alloc([]const f64, count);
    const handles = try scratch.alloc([]const u64, count);
    for (form.terms, coefficients[0..form.terms.len], handles[0..form.terms.len]) |term, *coefficient, *handle| {
        coefficient.* = try column(grounding, scratch, term.coefficient, batch, defined);
        handle.* = batch.columns[term.variable].u64;
    }
    for (form.sources, coefficients[form.terms.len..], handles[form.terms.len..]) |source, *coefficient, *handle| {
        coefficient.* = try column(grounding, scratch, source.coefficient, batch, defined);
        handle.* = batch.columns[source.variable].u64;
    }
    var undefined_rows: usize = 0;
    for (output[0..rows], defined[0..rows], 0..) |*result, ok, row| {
        if (!ok) {
            result.* = if (comparison != null) Grounding.false_set else std.math.maxInt(u64);
            undefined_rows += 1;
            continue;
        }
        grounding.begin();
        errdefer grounding.abort();
        try grounding.addOffset(offsets[row]);
        var data = count != 0;
        for (coefficients, handles) |coefficient, handle| {
            data = data and Grounding.isData(handle[row]);
            try grounding.addForm(handle[row], coefficient[row]);
        }
        result.* = if (comparison) |cmp| try grounding.finishConstraint(cmp) else if (data) try grounding.finishData() else try grounding.finish();
    }
    return undefined_rows;
}

/// The recipe `0 + 1 * column`: the column's forms are already the result.
pub fn identityColumn(form: Affine.Form) ?u32 {
    if (form.offset != .zero or form.terms.len + form.sources.len != 1) return null;
    const term = if (form.terms.len == 1) form.terms[0] else form.sources[0];
    return if (term.coefficient == .one) term.variable else null;
}

/// Constant forms for concrete numbers (lifting data into a decision-valued
/// column). Integers must be exactly representable.
pub fn lift(grounding: *Grounding, input: Relation.ColumnSlice, output: []u64) Error!void {
    for (output, 0..) |*result, row| result.* = try grounding.liftData(switch (input) {
        inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |items| try exact(items[row]),
        else => unreachable,
    });
}

/// Evaluate one coefficient expression exactly for every row of `batch`
/// (`Grounding.Number`s). A division by a zero data value clears
/// `defined[row]` (its value is then zero).
pub fn column(grounding: *Grounding, scratch: Allocator, expr: Affine.Expr, batch: Relation.Batch, defined: []bool) Error![]const Grounding.Number {
    const rows = batch.row_count;
    const result = try scratch.alloc(f64, rows);
    switch (expr) {
        .zero => @memset(result, 0),
        .one => @memset(result, 1),
        .checked_number => |number| switch (number.value) {
            .constant => |value| @memset(result, switch (value) {
                inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |n| try exact(n),
                else => unreachable,
            }),
            .column => |index| switch (batch.columns[index]) {
                inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |items| for (result, items[0..rows]) |*dest, item| {
                    dest.* = try exact(item);
                },
                else => unreachable,
            },
        },
        .negate => |inner| for (result, try column(grounding, scratch, inner.*, batch, defined)) |*dest, value| {
            dest.* = try grounding.negate(value);
        },
        inline .add, .subtract, .multiply, .divide => |pair, tag| {
            const lhs = try column(grounding, scratch, pair.lhs.*, batch, defined);
            const rhs = try column(grounding, scratch, pair.rhs.*, batch, defined);
            for (result, lhs, rhs, defined[0..rows]) |*dest, l, r, *ok| dest.* = switch (tag) {
                .add => try grounding.add(l, r),
                .subtract => try grounding.subtract(l, r),
                .multiply => try grounding.multiply(l, r),
                // A boxed rational is never zero.
                .divide => if (r == 0) blk: {
                    ok.* = false;
                    break :blk 0;
                } else try grounding.quotient(l, r),
                else => comptime unreachable,
            };
        },
    }
    return result;
}

fn exact(value: anytype) Error!f64 {
    if (@typeInfo(@TypeOf(value)) == .float) {
        if (!std.math.isFinite(value)) return error.InexactAffineConstant;
        return if (value == 0) 0 else value;
    }
    if (@abs(value) > exact_integer) return error.InexactAffineConstant;
    return @floatFromInt(value);
}

test "batch recipes intern one form per row" {
    var grounding = try Grounding.init(std.testing.allocator);
    defer grounding.deinit();
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const x = try grounding.addVariable(.{ .declaration = 0, .column = 0, .kind = .continuous, .lower = 0, .upper = 1, .keys = &.{} });
    const y = try grounding.addVariable(.{ .declaration = 0, .column = 0, .kind = .continuous, .lower = 0, .upper = 1, .keys = &.{} });
    // 2*c0 + c2*x_handle - 1 over rows (c0, handle, c2).
    const coefficient: Affine.Expr = .{ .checked_number = .{ .value = .{ .column = 2 }, .type = .i64 } };
    const two: Affine.Expr = .{ .checked_number = .{ .value = .{ .constant = .{ .f64 = 2 } }, .type = .f64 } };
    const c0: Affine.Expr = .{ .checked_number = .{ .value = .{ .column = 0 }, .type = .f64 } };
    const one: Affine.Expr = .one;
    const offset: Affine.Expr = .{ .subtract = .{ .lhs = &.{ .multiply = .{ .lhs = &two, .rhs = &c0 } }, .rhs = &one } };
    const form: Affine.Form = .{ .offset = offset, .terms = &.{.{ .variable = 1, .coefficient = coefficient }} };
    const batch: Relation.Batch = .{ .row_count = 3, .columns = &.{
        .{ .f64 = &.{ 1, 1, 0.5 } },
        .{ .u64 = &.{ x, x, y } },
        .{ .i64 = &.{ 3, 3, 0 } },
    } };
    var output: [3]u64 = undefined;
    var defined: [3]bool = @splat(true);
    try std.testing.expectEqual(0, try evaluate(&grounding, arena.allocator(), form, batch, &output, &defined));
    try std.testing.expectEqual(output[0], output[1]);
    try std.testing.expectEqual(try grounding.constant(0), output[2]);
    try std.testing.expectEqual(@as(f64, 1), grounding.offsetOf(output[0]));
    try std.testing.expectEqualSlices(f64, &.{3}, grounding.termsOf(output[0]).coefficients);
    try std.testing.expectEqual(@as(?u32, null), identityColumn(form));
    try std.testing.expectError(error.InexactAffineConstant, lift(&grounding, .{ .i64 = &.{1 << 54} }, output[0..1]));

    // x / c0: the row dividing by zero has no form.
    const quotient: Affine.Form = .{ .offset = .zero, .terms = &.{.{ .variable = 1, .coefficient = .{ .divide = .{ .lhs = &one, .rhs = &c0 } } }} };
    const zero_batch: Relation.Batch = .{ .row_count = 2, .columns = &.{ .{ .f64 = &.{ 2, 0 } }, .{ .u64 = &.{ x, x } } } };
    defined = @splat(true);
    try std.testing.expectEqual(1, try evaluate(&grounding, arena.allocator(), quotient, zero_batch, &output, &defined));
    try std.testing.expectEqualSlices(bool, &.{ true, false }, defined[0..2]);
    try std.testing.expectEqualSlices(f64, &.{0.5}, grounding.termsOf(output[0]).coefficients);
}
