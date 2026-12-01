//! Shared typed batch loops. Kernels supply scalar and vector calculations;
//! operand dispatch remains outside the loop.
const std = @import("std");
const assert = std.debug.assert;

pub fn length(comptime T: type) comptime_int {
    // Amortize checks across multiple native vectors on narrower targets.
    return @max(8, std.simd.suggestVectorLength(T) orelse 1);
}

pub inline fn load(comptime T: type, comptime lanes: comptime_int, input: anytype, row: usize) @Vector(lanes, T) {
    return if (@TypeOf(input) == T) @splat(input) else input[row..][0..lanes].*;
}

pub inline fn finite(comptime lanes: comptime_int, result: anytype) error{NonFiniteArithmetic}!@TypeOf(result) {
    const T = @typeInfo(@TypeOf(result)).vector.child;
    const infinity: @Vector(lanes, T) = @splat(std.math.inf(T));
    if (!@reduce(.And, @abs(result) < infinity)) return error.NonFiniteArithmetic;
    const zero: @Vector(lanes, T) = @splat(0);
    return @select(T, result == zero, zero, result);
}

/// Kernel defines ErrorSet, scalar(row), and (when enabled) vector(lanes, row).
/// An operation without a result for a row (decision 1: partial operations
/// are relations) clears `defined[row]` and writes zero there; chunks whose
/// vector calculation fails are replayed scalarly. `defined` must start true.
/// Returns the number of rows without a result.
pub fn map(comptime T: type, comptime enabled: bool, kernel: anytype, output: []T, defined: []bool) usize {
    assert(defined.len >= output.len);
    var undefined_rows: usize = 0;
    var i: usize = 0;
    if (enabled) {
        const lanes = length(T);
        while (output.len - i >= lanes) : (i += lanes) {
            const result = kernel.vector(lanes, i) catch {
                for (i..i + lanes) |row| undefined_rows += scalar(T, kernel, output, defined, row);
                continue;
            };
            const values: [lanes]T = result;
            @memcpy(output[i..][0..lanes], &values);
        }
    }
    while (i < output.len) : (i += 1) undefined_rows += scalar(T, kernel, output, defined, i);
    return undefined_rows;
}

inline fn scalar(comptime T: type, kernel: anytype, output: []T, defined: []bool, row: usize) usize {
    output[row] = kernel.scalar(row) catch {
        output[row] = 0;
        defined[row] = false;
        return 1;
    };
    return 0;
}
