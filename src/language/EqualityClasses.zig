//! Equality of dense variable IDs within a positive join region.
//! Representatives are stable minima. Constants never enter a class.
const std = @import("std");
const EqualityClasses = @This();

parent: []u32,

pub fn init(scratch: std.mem.Allocator, count: usize) std.mem.Allocator.Error!EqualityClasses {
    const parent = try scratch.alloc(u32, count);
    for (parent, 0..) |*p, i| p.* = @intCast(i);
    return .{ .parent = parent };
}

pub fn find(classes: EqualityClasses, id: u32) u32 {
    var current = id;
    while (classes.parent[current] != current) {
        classes.parent[current] = classes.parent[classes.parent[current]];
        current = classes.parent[current];
    }
    return current;
}

pub fn merge(classes: EqualityClasses, a: u32, b: u32) void {
    const x = classes.find(a);
    const y = classes.find(b);
    classes.parent[@max(x, y)] = @min(x, y);
}
