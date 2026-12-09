//! External sources (`@"<scheme>://<name>"(term: type, _, ...)`) a plan reads,
//! independent of where their rows come from. A reference is positional: of
//! the source's `width` columns it reads `columns[i]` as `types[i]`; `_`
//! columns are not read. A connector snapshots each Source into a
//! DatabaseFile entry named `entryName(source)`; the evaluator finds a scan's
//! rows by that same name.
//!
//! Lifetimes: `sources` returns slices owned by the caller's allocator that
//! borrow table names and column positions from the Plan arena (the Plan must
//! outlive them); release them with `freeSources`.
const std = @import("std");
const assert = std.debug.assert;
const Plan = @import("../planning/Plan.zig");
const Air = @import("../language/Air.zig");
const types = @import("../types.zig");
const snaptest = @import("../testing/snaptest.zig");
const Allocator = std.mem.Allocator;

pub const Source = struct {
    table: []const u8,
    /// Columns of the source, read or not.
    width: u32,
    /// Ascending positions below `width`.
    columns: []const u32,
    types: []const types.Type,
};

/// Where a source's rows come from: the part of its table name before `://`.
pub const Scheme = enum {
    /// A table of a configured DuckDB database: `duckdb://<database>.<table>`.
    duckdb,
    /// A configured CSV file: `csv://<name>`.
    csv,
    /// A typed view of a saved run (`mica query` only): `run://<view>`.
    run,
};

pub const Location = struct { scheme: Scheme, name: []const u8 };

/// Null when `table` names no known scheme. `name` borrows `table`.
pub fn locate(table: []const u8) ?Location {
    const separator = std.mem.indexOf(u8, table, "://") orelse return null;
    const scheme = std.meta.stringToEnum(Scheme, table[0..separator]) orelse return null;
    return .{ .scheme = scheme, .name = table[separator + 3 ..] };
}

/// Why a snapshot failed, for people. `table` borrows the failing Source;
/// `message` is static or lives in `storage` (see `setMessage`), so it
/// outlives the connector's scratch memory.
pub const Diagnostic = struct {
    table: []const u8 = "",
    /// Source column, from 0.
    column: ?u32 = null,
    /// Line in a text source, from 1.
    line: ?usize = null,
    message: []const u8 = "",
    storage: [512]u8 = undefined,

    /// Copy a transient message, truncated to fit.
    pub fn setMessage(d: *Diagnostic, text: []const u8) void {
        const length = @min(text.len, d.storage.len);
        @memcpy(d.storage[0..length], text[0..length]);
        d.message = d.storage[0..length];
    }

    pub fn format(d: Diagnostic, w: *std.Io.Writer) std.Io.Writer.Error!void {
        try w.print("{s}", .{d.table});
        if (d.line) |line| try w.print(" line {d}", .{line});
        if (d.column) |column| try w.print(" column {d}", .{column + 1});
        try w.print(": {s}", .{d.message});
    }
};

/// Distinct external sources in operator order, then those of the unoptimized
/// program no scan reads (`Plan.unoptimized_sources`: optimizations may drop
/// scans, but a later query compiles without them). Column types come from
/// the scan arguments, which analysis bound to their declared types.
pub fn sources(gpa: Allocator, plan: *const Plan) Allocator.Error![]Source {
    var result: std.ArrayList(Source) = .empty;
    errdefer {
        for (result.items) |source| gpa.free(source.types);
        result.deinit(gpa);
    }
    for (plan.graph.operators) |op| {
        if (op.data != .scan or op.data.scan.source != .external) continue;
        const scan = op.data.scan;
        const external = scan.source.external;
        // The run's results a model reads between solves are no inputs.
        if (Air.isResultsTable(external.table)) continue;
        assert(scan.arguments.len == external.columns.len);
        const column_types = try gpa.alloc(types.Type, external.columns.len);
        errdefer gpa.free(column_types);
        for (scan.arguments, column_types) |argument, *ty| ty.* = argumentType(&op, argument);
        const candidate: Source = .{ .table = external.table, .width = external.width, .columns = external.columns, .types = column_types };
        if (contains(result.items, candidate)) {
            gpa.free(column_types);
            continue;
        }
        try result.append(gpa, candidate);
    }
    for (plan.unoptimized_sources) |source| {
        if (Air.isResultsTable(source.table)) continue;
        const candidate: Source = .{ .table = source.table, .width = source.width, .columns = source.columns, .types = source.types };
        if (contains(result.items, candidate)) continue;
        try result.ensureUnusedCapacity(gpa, 1);
        result.appendAssumeCapacity(.{ .table = source.table, .width = source.width, .columns = source.columns, .types = try gpa.dupe(types.Type, source.types) });
    }
    return result.toOwnedSlice(gpa);
}

/// `list` followed by the sources of `extra` it lacks, such as those only
/// outputs read. Frees `list`; the caller owns the result (`freeSources`).
pub fn appendSources(gpa: Allocator, list: []Source, extra: []const Air.ExternalSource) Allocator.Error![]Source {
    var result: std.ArrayList(Source) = .fromOwnedSlice(list);
    errdefer {
        for (result.items) |source| gpa.free(source.types);
        result.deinit(gpa);
    }
    for (extra) |source| {
        const candidate: Source = .{ .table = source.table, .width = source.width, .columns = source.columns, .types = source.types };
        if (contains(result.items, candidate)) continue;
        try result.ensureUnusedCapacity(gpa, 1);
        result.appendAssumeCapacity(.{ .table = source.table, .width = source.width, .columns = source.columns, .types = try gpa.dupe(types.Type, source.types) });
    }
    return result.toOwnedSlice(gpa);
}

pub fn freeSources(gpa: Allocator, list: []Source) void {
    for (list) |source| gpa.free(source.types);
    gpa.free(list);
}

fn contains(list: []const Source, source: Source) bool {
    for (list) |listed| if (same(listed, source)) return true;
    return false;
}

pub fn same(a: Source, b: Source) bool {
    return std.mem.eql(u8, a.table, b.table) and a.width == b.width and
        std.mem.eql(u32, a.columns, b.columns) and std.mem.eql(types.Type, a.types, b.types);
}

/// Stable snapshot entry name, shaped like the reference: one type or `_` per
/// source column, e.g. `@"duckdb://main.items"(i64,_,string)`. Caller owns
/// the result.
pub fn entryName(gpa: Allocator, source: Source) Allocator.Error![]u8 {
    assert(source.columns.len == source.types.len);
    var out: std.Io.Writer.Allocating = .init(gpa);
    errdefer out.deinit();
    const w = &out.writer;
    w.print("@\"{s}\"(", .{source.table}) catch return error.OutOfMemory;
    var next: usize = 0;
    for (0..source.width) |position| {
        if (position != 0) w.writeByte(',') catch return error.OutOfMemory;
        if (next < source.columns.len and source.columns[next] == position) {
            w.print("{t}", .{source.types[next]}) catch return error.OutOfMemory;
            next += 1;
        } else w.writeByte('_') catch return error.OutOfMemory;
    }
    assert(next == source.columns.len);
    w.writeByte(')') catch return error.OutOfMemory;
    return out.toOwnedSlice();
}

/// The table and per-column types (null for `_`) an `entryName` encodes, or
/// null for another name. Slices borrow `name` or live in `a`.
pub fn parseEntryName(a: Allocator, name: []const u8) Allocator.Error!?struct { table: []const u8, columns: []const ?types.Type } {
    if (!std.mem.startsWith(u8, name, "@\"") or !std.mem.endsWith(u8, name, ")")) return null;
    const close = std.mem.lastIndexOf(u8, name, "\"(") orelse return null;
    const list = name[close + 2 .. name.len - 1];
    var columns: std.ArrayList(?types.Type) = .empty;
    if (list.len != 0) {
        var it = std.mem.splitScalar(u8, list, ',');
        while (it.next()) |part| {
            const ty: ?types.Type = if (std.mem.eql(u8, part, "_")) null else std.meta.stringToEnum(types.Type, part) orelse return null;
            try columns.append(a, ty);
        }
    }
    return .{ .table = name[2..close], .columns = columns.items };
}

/// The source a single external scan reads. `types` borrows `buffer`.
pub fn ofScan(op: *const Plan.Operator, buffer: []types.Type) Source {
    const scan = op.data.scan;
    const source = scan.source.external;
    assert(scan.arguments.len == source.columns.len and buffer.len >= source.columns.len);
    for (scan.arguments, buffer[0..source.columns.len]) |argument, *ty| ty.* = argumentType(op, argument);
    return .{ .table = source.table, .width = source.width, .columns = source.columns, .types = buffer[0..source.columns.len] };
}

fn argumentType(op: *const Plan.Operator, argument: Plan.Scalar) types.Type {
    return switch (argument) {
        .column => |index| op.columns[index].type,
        .constant => |value| switch (value) {
            inline else => |_, tag| @field(types.Type, @tagName(tag)),
        },
    };
}

test "external names locate schemes and round-trip snapshot entries" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    for ([_][]const u8{ "duckdb://inputs.items", "csv://demand", "run://summary", "ftp://x", "items", "csv:/x" }) |table| {
        if (locate(table)) |location| try out.writer.print("{s}: {t} '{s}'\n", .{ table, location.scheme, location.name }) else try out.writer.print("{s}: none\n", .{table});
    }
    const name = try entryName(a, .{ .table = "duckdb://inputs.items", .width = 4, .columns = &.{ 0, 2 }, .types = &.{ .i64, .string } });
    const parsed = (try parseEntryName(a, name)).?;
    try out.writer.print("{s} -> {s}:", .{ name, parsed.table });
    for (parsed.columns) |column| try out.writer.print(" {?t}", .{column});
    try out.writer.print("\nempty: {s}\n", .{try entryName(a, .{ .table = "csv://flags", .width = 0, .columns = &.{}, .types = &.{} })});
    try std.testing.expect(try parseEntryName(a, "@\"t\"(i64,decimal)") == null);
    try snaptest.snap(@src(),
        \\duckdb://inputs.items: duckdb 'inputs.items'
        \\csv://demand: csv 'demand'
        \\run://summary: run 'summary'
        \\ftp://x: none
        \\items: none
        \\csv:/x: none
        \\@"duckdb://inputs.items"(i64,_,string,_) -> duckdb://inputs.items: i64 null string null
        \\empty: @"csv://flags"()
        \\
    ).diff(out.written());
}
