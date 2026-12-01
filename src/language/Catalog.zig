//! Borrowed schema provider. The provider and its context must outlive analysis.
//! Lookup results are allocated in the supplied scratch arena; AIR never retains
//! them.
//!
//! External references are positional and their column types are inferred
//! from the model, so a catalog checks them and narrows inference: the source
//! must have exactly as many columns as the reference has arguments, and each
//! column must be readable as its inferred type (see `accepts`).
const std = @import("std");
const assert = std.debug.assert;
const Catalog = @This();
const snaptest = @import("../testing/snaptest.zig");
pub const Type = @import("../types.zig").Type;

context: *anyopaque,
lookup: *const fn (*anyopaque, std.mem.Allocator, []const u8) std.mem.Allocator.Error!Result,

/// What a source column holds, in physical order.
pub const Column = struct {
    /// For messages only.
    name: []const u8,
    kind: Kind,
    /// The source's own type name, for messages.
    type_name: []const u8,
};

pub const Kind = union(enum) {
    /// Values of this scalar type; readable as any type that holds them all.
    typed: Type,
    /// Text parsed into whatever type the reference declares (CSV cells).
    text,
    /// No supported scalar reading, whatever the declaration.
    unsupported,
    /// Exists, but its values are unavailable: a saved run's input snapshot
    /// holds only the columns its model read.
    missing,
};

pub const Failure = struct {
    kind: enum { invalid_name, unknown_table, catalog_error },
    message: []const u8,
};
pub const Result = union(enum) { columns: []const Column, failure: Failure };

pub fn resolve(catalog: Catalog, scratch: std.mem.Allocator, table: []const u8) std.mem.Allocator.Error!Result {
    return catalog.lookup(catalog.context, scratch, table);
}

/// Whether a column of type `source` reads exactly as `declared`: the same
/// type, or one that holds every value of it (integers widen to integers and
/// floats with enough bits, f32 to f64).
pub fn accepts(source: Type, declared: Type) bool {
    assert(source != .unknown and declared != .unknown);
    if (source == declared) return true;
    return switch (source) {
        .u8 => switch (declared) {
            .u32, .u64, .u128, .i32, .i64, .f32, .f64 => true,
            else => false,
        },
        .u32 => switch (declared) {
            .u64, .u128, .i64, .f64 => true,
            else => false,
        },
        .u64 => declared == .u128,
        .i32 => declared == .i64 or declared == .f64,
        .f32 => declared == .f64,
        .u128, .i64, .f64, .string, .bool, .unknown => false,
    };
}

test "catalog columns read as types that hold every value" {
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    for (Type.numerics ++ [_]Type{ .string, .bool }) |source| {
        try out.writer.print("{t}:", .{source});
        for (Type.numerics ++ [_]Type{ .string, .bool }) |declared| if (source != declared and accepts(source, declared)) try out.writer.print(" {t}", .{declared});
        try out.writer.writeByte('\n');
    }
    try snaptest.snap(@src(),
        \\u8: u32 u64 u128 i32 i64 f32 f64
        \\u32: u64 u128 i64 f64
        \\u64: u128
        \\u128:
        \\i32: i64 f64
        \\i64:
        \\f32: f64
        \\f64:
        \\string:
        \\bool:
        \\
    ).diff(out.written());
}
