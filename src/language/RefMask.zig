//! A set of AIR instructions (variables, mostly) of one definition: a bitset
//! over the definition's window of refs, addressed by global `Air.Ref`.
//! Binding analysis uses it for "which variables are bound here", in the
//! safety check (`Air`) and in the planner's scheduling (`Plan`).
//!
//! Lifetimes: `init` and `copy` allocate, `deinit` frees with the same
//! (scratch) allocator. A mask passed by value borrows its words: the other
//! methods mutate them in place and never resize, so a callee's changes are
//! visible to the caller.
const std = @import("std");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const RefMask = @This();
const Ref = u32;

start: Ref,
bits: std.DynamicBitSetUnmanaged,

pub fn init(scratch: Allocator, start: Ref, end: Ref) Allocator.Error!RefMask {
    assert(start <= end);
    return .{ .start = start, .bits = try .initEmpty(scratch, end - start) };
}

pub fn copy(mask: RefMask, scratch: Allocator) Allocator.Error!RefMask {
    return .{ .start = mask.start, .bits = try mask.bits.clone(scratch) };
}

pub fn deinit(mask: RefMask, scratch: Allocator) void {
    var bits = mask.bits;
    bits.deinit(scratch);
}

pub fn get(mask: RefMask, ref: Ref) bool {
    assert(ref >= mask.start and ref - mask.start < mask.bits.bit_length);
    return mask.bits.isSet(ref - mask.start);
}

pub fn set(mask: RefMask, ref: Ref, value: bool) void {
    assert(ref >= mask.start and ref - mask.start < mask.bits.bit_length);
    var bits = mask.bits;
    bits.setValue(ref - mask.start, value);
}

pub fn clear(mask: RefMask) void {
    var bits = mask.bits;
    bits.unsetAll();
}

/// Overwrite `mask` with `other`.
pub fn assign(mask: RefMask, other: RefMask) void {
    assert(mask.start == other.start and mask.bits.bit_length == other.bits.bit_length);
    mask.clear();
    _ = mask.merge(other);
}

pub fn intersect(mask: RefMask, other: RefMask) void {
    assert(mask.start == other.start and mask.bits.bit_length == other.bits.bit_length);
    var bits = mask.bits;
    bits.setIntersection(other.bits);
}

/// Add `other`'s members and report whether any was new.
pub fn merge(mask: RefMask, other: RefMask) bool {
    assert(mask.start == other.start and mask.bits.bit_length == other.bits.bit_length);
    const changed = !other.bits.subsetOf(mask.bits);
    var bits = mask.bits;
    bits.setUnion(other.bits);
    return changed;
}

test "a copy is independent, a value shares its words" {
    const gpa = std.testing.allocator;
    const mask = try RefMask.init(gpa, 10, 20);
    defer mask.deinit(gpa);
    mask.set(12, true);
    const other = try mask.copy(gpa);
    defer other.deinit(gpa);
    other.set(15, true);
    try std.testing.expect(mask.get(12) and !mask.get(15));
    try std.testing.expect(mask.merge(other) and mask.get(15) and !mask.merge(other));
    other.clear();
    mask.intersect(other);
    try std.testing.expect(!mask.get(12));
    other.set(19, true);
    mask.assign(other);
    try std.testing.expect(mask.get(19) and !mask.get(15));
}
