//! The test oracle: the executable Lean semantics (`semantics/`, binary
//! `mica-oracle`), proven to compute the semantics on the fragment it does
//! not report as unverified (`Mica.ExecCorrect`, `Mica.RunCorrect`).
//!
//! `check` elaborates a program into the core calculus (`core_export.zig`),
//! runs the oracle on it and returns what it computed: every
//! decision-independent relation, the declarations that reach an undefined
//! operation, the failing expectation instances, and the solver model
//! (decisions, requirement rows, objectives; `Mica.Sym.model`) with its
//! big-M lowering (`Mica.Sym.lower`).
//! `differential.zig` compares the engine with it.
//!
//! `ORACLE_SHOW=1` prints each core program and the oracle's answer.
//!
//! The oracle is found at `$MICA_ORACLE`, else at
//! `semantics/.lake/build/bin/mica-oracle`. Without it, `check` fails with
//! `error.OracleMissing` after printing how to build it.
//!
//! Lifetimes: results live in the caller's arena.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const Ast = mica.Ast;
const Air = mica.Air;
const types = mica.types;
const core_export = @import("core_export.zig");
const Allocator = std.mem.Allocator;

pub const Report = struct {
    /// Rows of every relation the oracle evaluated (decision-independent
    /// ones), by AIR id; null for the others.
    relations: []const ?[]const []const types.Value,
    /// Relations (AIR ids) whose declarations reach an undefined operation.
    undefined: []const Air.RelationId,
    /// Failing instances of expectations.
    check_failures: []const Instance = &.{},
    /// Data relations with `key` columns that have two rows of one key.
    duplicate_keys: []const Air.RelationId = &.{},
    /// Relations the oracle skipped (they read decisions).
    skipped: []const Air.RelationId,
    /// The solver model of the symbolic semantics (`Mica.Sym.model`), as the
    /// oracle printed it: decisions with their bound rows, requirement
    /// instances with their rows, objectives.
    model: std.json.Value,
    /// The model lowered with big-M (`Mica.Sym.lower`), proven to have the
    /// same solutions on the decisions (`Mica.Sym.lower_correct`): decisions,
    /// indicators and closed rows, or `{"error": why}`.
    milp: std.json.Value,

    pub const Instance = struct { relation: Air.RelationId, keys: []const u8 };
};

pub const Outcome = union(enum) {
    /// The oracle's results.
    matched: Report,
    /// Not comparable: rejected by parsing or analysis, or outside the
    /// exported fragment (the reason).
    skipped: []const u8,
};

/// A number the oracle printed: the bits of the nearest float, or `inf`.
pub fn oracleNumber(v: std.json.Value) !f64 {
    if (std.mem.eql(u8, v.string, "inf")) return std.math.inf(f64);
    if (std.mem.eql(u8, v.string, "-inf")) return -std.math.inf(f64);
    return @bitCast(try std.fmt.parseInt(u64, v.string, 10));
}

pub fn oraclePath(a: Allocator) ![]const u8 {
    return std.process.Environ.getAlloc(std.testing.environ, a, "MICA_ORACLE") catch "semantics/.lake/build/bin/mica-oracle";
}

/// Parse and analyze `source` (no external tables) and run the oracle on it.
pub fn check(a: Allocator, source: [:0]const u8) !Outcome {
    var tree = try Ast.parse(a, source);
    if (tree.errors.items.len != 0) return .{ .skipped = "syntax" };
    var air = try Air.analyze(a, &tree);
    if (air.diagnostics.len != 0) return .{ .skipped = "analysis" };
    return checkAir(a, &air, source, null, null);
}

/// Run the oracle on analyzed `air` (of `source`, printed on failures),
/// reading external tables through `external`. Errors (after printing the
/// program) when the oracle fails or reports a declaration outside the
/// verified fragment. With `timeout_ms`, an oracle run that takes longer is
/// killed and the program skipped ("oracle timeout"): the oracle enumerates
/// naively, so generated programs can make it explode.
pub fn checkAir(a: Allocator, air: *const Air, source: []const u8, external: ?core_export.External, timeout_ms: ?u64) !Outcome {
    const io = std.testing.io;
    var json: std.Io.Writer.Allocating = .init(a);
    core_export.write(a, air, &json.writer, external) catch |err| switch (err) {
        error.Unsupported => return .{ .skipped = "export" },
        else => return err,
    };
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    try tmp.dir.writeFile(io, .{ .sub_path = "program.json", .data = json.written() });
    var directory: [4096]u8 = undefined;
    const len = try tmp.dir.realPath(io, &directory);
    const path = try std.fmt.allocPrint(a, "{s}/program.json", .{directory[0..len]});
    const binary = try oraclePath(a);
    const timeout: std.Io.Timeout = if (timeout_ms) |ms| (std.Io.Timeout{ .duration = .{
        .raw = .fromMilliseconds(@intCast(ms)),
        .clock = .awake,
    } }).toDeadline(io) else .none;
    const result = std.process.run(a, io, .{ .argv = &.{ binary, path }, .timeout = timeout }) catch |err| switch (err) {
        error.Timeout => return .{ .skipped = "oracle timeout" },
        error.FileNotFound => {
            std.debug.print("the Lean oracle is missing at {s}; build it with `cd semantics && lake build mica-oracle` (or set MICA_ORACLE)\n", .{binary});
            return error.OracleMissing;
        },
        else => return err,
    };
    if (std.process.Environ.containsConstant(std.testing.environ, "ORACLE_SHOW")) std.debug.print("--- core\n{s}\n--- oracle\n{s}\n", .{ json.written(), result.stdout });
    if (!result.term.success()) {
        std.debug.print("oracle failed: {s}\nprogram:\n{s}\ncore:\n{s}\n", .{ result.stderr, source, json.written() });
        return error.OracleFailed;
    }
    const parsed = try std.json.parseFromSliceLeaky(std.json.Value, a, result.stdout, .{});
    const root = parsed.object;
    // Every compared declaration must lie in the fragment the Lean proof
    // covers (`Mica.Exec.safe`, a stratification).
    if (root.get("unsafe").?.array.items.len != 0) {
        std.debug.print("oracle: declarations outside the verified fragment:", .{});
        for (root.get("unsafe").?.array.items) |entry| std.debug.print(" {s}", .{entry.string});
        std.debug.print("\nprogram:\n{s}\ncore:\n{s}\n", .{ source, json.written() });
        return error.OracleUnverified;
    }

    const relations = try a.alloc(?[]const []const types.Value, air.relations.len);
    @memset(relations, null);
    var entries = root.get("relations").?.object.iterator();
    while (entries.next()) |entry| {
        // External scans (`e<i>`) are inputs, not relations of the program.
        if (entry.key_ptr.*[0] != 'r') continue;
        const id = try relationId(entry.key_ptr.*);
        const rows = try a.alloc([]const types.Value, entry.value_ptr.array.items.len);
        for (rows, entry.value_ptr.array.items) |*row, item| {
            const values = try a.alloc(types.Value, item.array.items.len);
            for (values, item.array.items) |*v, x| v.* = try oracleValue(x);
            row.* = values;
        }
        relations[id] = rows;
    }
    var undefined_relations: std.ArrayList(Air.RelationId) = .empty;
    for (root.get("undefined").?.array.items) |entry| try undefined_relations.append(a, try relationId(entry.object.get("rel").?.string));
    var check_failures: std.ArrayList(Report.Instance) = .empty;
    if (root.get("check_failures")) |failures| for (failures.array.items) |entry| {
        var keys: std.Io.Writer.Allocating = .init(a);
        // In key order: a JSON object's keys have none.
        for (entry.object.get("keys").?.array.items, 0..) |value, i| {
            if (i != 0) try keys.writer.writeAll(",");
            try renderValue(&keys.writer, try oracleValue(value));
        }
        try check_failures.append(a, .{ .relation = try relationId(entry.object.get("rel").?.string), .keys = keys.written() });
    };
    var duplicate_keys: std.ArrayList(Air.RelationId) = .empty;
    if (root.get("duplicate_keys")) |duplicates| for (duplicates.array.items) |entry| {
        const id = try relationId(entry.object.get("rel").?.string);
        if (std.mem.indexOfScalar(Air.RelationId, duplicate_keys.items, id) == null) try duplicate_keys.append(a, id);
    };
    var skipped: std.ArrayList(Air.RelationId) = .empty;
    for (root.get("skipped").?.array.items) |entry| try skipped.append(a, try relationId(entry.string));
    return .{ .matched = .{
        .relations = relations,
        .undefined = undefined_relations.items,
        .check_failures = check_failures.items,
        .duplicate_keys = duplicate_keys.items,
        .skipped = skipped.items,
        .model = root.get("model").?,
        .milp = root.get("milp").?,
    } };
}

pub fn relationId(name: []const u8) !Air.RelationId {
    if (name.len < 2 or name[0] != 'r') return error.InvalidOracleOutput;
    return std.fmt.parseInt(Air.RelationId, name[1..], 10);
}

pub fn oracleValue(v: std.json.Value) !types.Value {
    const object = v.object;
    inline for (types.Type.integers) |ty| if (object.get(@tagName(ty))) |n| {
        return @unionInit(types.Value, @tagName(ty), try std.fmt.parseInt(types.Type.Native(ty), n.string, 10));
    };
    inline for (types.Type.floats) |ty| if (object.get(@tagName(ty))) |n| {
        const Bits = @Int(.unsigned, @bitSizeOf(types.Type.Native(ty)));
        return @unionInit(types.Value, @tagName(ty), @bitCast(try std.fmt.parseInt(Bits, n.string, 10)));
    };
    if (object.get("str")) |s| return .{ .string = s.string };
    if (object.get("bool")) |b| return .{ .bool = b.bool };
    return error.InvalidOracleOutput;
}

/// `r<id>(keys...)`, keys rendered as in reports.
pub fn renderInstance(a: Allocator, relation: Air.RelationId, keys: []const types.Value) ![]const u8 {
    var out: std.Io.Writer.Allocating = .init(a);
    try out.writer.print("r{d}(", .{relation});
    for (keys, 0..) |key, i| {
        if (i != 0) try out.writer.writeAll(",");
        try renderValue(&out.writer, key);
    }
    try out.writer.writeAll(")");
    return out.written();
}

pub fn sortStrings(items: [][]const u8) void {
    std.mem.sort([]const u8, items, {}, struct {
        fn lessThan(_: void, x: []const u8, y: []const u8) bool {
            return std.mem.order(u8, x, y) == .lt;
        }
    }.lessThan);
}

fn renderValue(w: *std.Io.Writer, v: types.Value) std.Io.Writer.Error!void {
    switch (v) {
        .i64 => |n| try w.print("{d}", .{n}),
        inline .u8, .u32, .u64, .u128, .i32 => |n, tag| try w.print("{d}" ++ @tagName(tag), .{n}),
        .f64 => |x| try w.print("{e:.11}", .{if (x == 0) @as(f64, 0) else x}),
        .f32 => |x| try w.print("{e:.6}f32", .{if (x == 0) @as(f32, 0) else x}),
        .string => |s| try w.print("\"{s}\"", .{s}),
        .bool => |b| try w.print("{}", .{b}),
    }
}

fn expectReport(source: [:0]const u8, undefined_names: []const []const u8, failing: []const []const u8) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const outcome = try check(a, source);
    const report = switch (outcome) {
        .matched => |r| r,
        .skipped => |reason| {
            std.debug.print("skipped ({s})\n", .{reason});
            return error.TestUnexpectedResult;
        },
    };
    var tree = try Ast.parse(a, source);
    const air = try Air.analyze(a, &tree);
    var names: std.ArrayList([]const u8) = .empty;
    for (report.undefined) |id| try names.append(a, air.relations[id].name);
    try std.testing.expectEqual(undefined_names.len, names.items.len);
    for (undefined_names, names.items) |want, got| try std.testing.expectEqualStrings(want, got);
    try std.testing.expectEqual(failing.len, report.check_failures.len);
    for (failing, report.check_failures) |want, got| {
        const rendered = try std.fmt.allocPrint(a, "{s}({s})", .{ air.relations[got.relation].name, got.keys });
        try std.testing.expectEqualStrings(want, rendered);
    }
}

test "oracle: a conjunct guards a division in either order; both branches of or are evaluated" {
    try expectReport(
        \\define a { (1, 4); (2, 0) }
        \\define guarded(i: i64, q: i64) { exists y { (i, y) in a and q = 8 / y and y != 0 } }
        \\define guardedOr(i: i64) { exists y { (i, y) in a and (y = 0 or 8 / y > 1) } }
        \\define unguarded(i: i64, q: i64) { exists y { (i, y) in a and q = 8 / y } }
        \\define negated(i: i64) { exists y { (i, y) in a and not (8 / y > 1) } }
        \\
    , &.{ "guardedOr", "unguarded", "negated" }, &.{});
}

test "oracle: undefined values in negation hold under decision 1" {
    // `not (8 / 0 > 1)` holds (decision 1), and is reported.
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    switch (try check(arena.allocator(),
        \\define a { (1, 4); (2, 0) }
        \\define negated(i: i64) { exists y { (i, y) in a and not (8 / y > 1) } }
        \\
    )) {
        .matched => |report| try std.testing.expectEqual(1, report.undefined.len),
        .skipped => |reason| {
            std.debug.print("skipped ({s})\n", .{reason});
            return error.TestUnexpectedResult;
        },
    }
}

test "oracle: an empty sum makes an expectation instance fail" {
    try expectReport(
        \\use std::{sum};
        \\define k { 1; 2; 3 }
        \\define a { (1, 4); (2, 0) }
        \\define total(i: i64, s: i64) { i in k and s = sum { y for y where (i, y) in a } }
        \\expect covered { forall i in k { exists s { (i, s) in total and s > 1 } } }
        \\
    , &.{}, &.{ "covered(2)", "covered(3)" });
}

test "oracle: overflow and inexact conversions are reported" {
    try expectReport(
        \\use std::{sum};
        \\define big { 9223372036854775807; 1 }
        \\define r { 0.5; 2.0 }
        \\define wrapped(y: i64) { exists x { x in big and y = x + 1 } }
        \\define converted(y: i64) { exists x { x in r and y = x as i64 } }
        \\define total(s: i64) { s = sum { x for x where x in big } }
        \\
    , &.{ "wrapped", "converted", "total" }, &.{});
}

test "oracle: decision relations without a body are decisions" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    switch (try check(arena.allocator(),
        \\use std::{sum};
        \\define item(k: f64) { k=1 or k=2 } choose x -> (v: integer); define subtotal(k: f64) -> (t: f64) { k in item and t = sum { k*v for v where v in x } }
        \\minimize cost { subtotal[1.0] }
        \\
    )) {
        .matched => |report| {
            try std.testing.expectEqual(0, report.undefined.len);
            try std.testing.expectEqual(3, report.skipped.len); // x, subtotal and cost
        },
        .skipped => return error.TestUnexpectedResult,
    }
}
