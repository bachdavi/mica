//! Fold literal scalar arithmetic after typing and semantic validation.
//! References and source locations stay stable. Invalid arithmetic (overflow,
//! division by zero) is left unfolded for the evaluator to report during
//! grounding; no wrapping or reassociation.
const std = @import("std");
const Air = @import("Air.zig");
const Ast = @import("Ast.zig");
const types = @import("../types.zig");

pub fn run(instructions: []Air.Inst) void {
    for (instructions) |*inst| {
        const pair = switch (inst.data) {
            .add, .subtract, .multiply, .divide, .remainder => |p| p,
            else => continue,
        };
        const lhs = instructions[pair.lhs].data;
        const rhs = instructions[pair.rhs].data;
        if (lhs != .constant or rhs != .constant) continue;
        const value = arithmetic(inst.data, lhs.constant, rhs.constant) orelse continue;
        inst.data = .{ .constant = value };
    }
}

/// The value of arithmetic instruction `op` on constants, or null when it has
/// none (overflow, division by zero, a non-finite float) or the operand types
/// differ.
pub fn arithmetic(op: Air.Inst.Data, lhs: types.Value, rhs: types.Value) ?types.Value {
    if (std.meta.activeTag(lhs) != std.meta.activeTag(rhs)) return null;
    return switch (lhs) {
        inline .u8, .u32, .u64, .u128, .i32, .i64 => |l, tag| @unionInit(types.Value, @tagName(tag), integer(@TypeOf(l), op, l, @field(rhs, @tagName(tag))) orelse return null),
        inline .f32, .f64 => |l, tag| blk: {
            const r = @field(rhs, @tagName(tag));
            const v = switch (op) {
                .add => l + r,
                .subtract => l - r,
                .multiply => l * r,
                .divide => if (r == 0) return null else l / r,
                else => unreachable,
            };
            if (!std.math.isFinite(v)) return null;
            break :blk @unionInit(types.Value, @tagName(tag), v);
        },
        .string, .bool => null,
    };
}

fn integer(comptime T: type, op: Air.Inst.Data, lhs: T, rhs: T) ?T {
    switch (op) {
        .add, .subtract, .multiply => {
            const result = switch (op) {
                .add => @addWithOverflow(lhs, rhs),
                .subtract => @subWithOverflow(lhs, rhs),
                .multiply => @mulWithOverflow(lhs, rhs),
                else => unreachable,
            };
            return if (result[1] == 0) result[0] else null;
        },
        .divide => {
            if (rhs == 0) return null;
            if (std.math.minInt(T) != 0 and lhs == std.math.minInt(T) and rhs == -1) return null;
            return @divTrunc(lhs, rhs);
        },
        .remainder => {
            if (rhs == 0) return null;
            // minInt % -1 is 0, but the hardware division behind @rem traps.
            if (std.math.minInt(T) != 0 and rhs == -1) return 0;
            return @rem(lhs, rhs);
        },
        else => unreachable,
    }
}

test "literal arithmetic folds transitively without overflow or precision loss" {
    const source = "define result(x: i64) { x=(2+3)*4 } " ++
        "define negative(x: i64) { x=(-7)/2 } " ++
        "define exact(x: u64) { x=18446744073709551615-1 } " ++
        "define overflow(x: i64) { x=9223372036854775807+1 } " ++
        "define zero(x: i64) { x=1/0 } " ++
        "define remainder(x: i64) { x=(-7)%3 } " ++
        "define remainderZero(x: i64) { x=7%0 } " ++
        "define fraction(x: f64) { x=(2.0+3.0)/2.0 }";
    var tree = try Ast.parse(std.testing.allocator, source);
    defer tree.deinit(std.testing.allocator);
    var air = try Air.analyze(std.testing.allocator, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var found: [5]bool = @splat(false);
    var unfolded: usize = 0;
    for (air.instructions) |inst| switch (inst.data) {
        .constant => |value| switch (value) {
            .i64 => |v| {
                if (v == 20) found[0] = true;
                if (v == -3) found[1] = true;
                if (v == -1) found[4] = true;
            },
            .u64 => |v| {
                if (v == 18446744073709551614) found[2] = true;
            },
            .f64 => |v| {
                if (v == 2.5) found[3] = true;
            },
            else => {},
        },
        .add, .subtract, .multiply, .divide, .remainder => unfolded += 1,
        else => {},
    };
    for (found) |yes| try std.testing.expect(yes);
    try std.testing.expectEqual(@as(usize, 3), unfolded);
}
