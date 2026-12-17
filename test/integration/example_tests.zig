//! Builds and runs every example project through the built `mica` binary,
//! each in a temporary copy, so saved runs and the solve cache of the
//! checkout never take part.
//!
//! Every example must pass `mica check` with its base settings and with
//! each profile of its `mica.zon`; `solves` lists the runs that must also
//! solve, with the objective value they must report when it is exact, or
//! that must be found infeasible and diagnosed. The
//! saved evaluations of an example (`queries/*.mica`) must evaluate over its
//! last solve listed here, with `mica query --file`.
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const ProjectConfig = mica.ProjectConfig;
const mica_binary = @import("mica_binary");
const explain_tests = @import("explain_tests.zig");
const Allocator = std.mem.Allocator;

/// Tests run in the build root.
const examples_path = "examples";

const Solve = struct {
    example: []const u8,
    profile: ?[]const u8 = null,
    /// The `Objective value:` line's text; null checks only that the
    /// solution is optimal (for values with rounding noise).
    objective: ?[]const u8,
    /// The run must fail as infeasible, with a diagnosed conflict.
    infeasible: bool = false,
};

const solves = [_]Solve{
    .{ .example = "transportation", .objective = "250" },
    .{ .example = "transportation", .profile = "peak", .objective = "324" },
    .{ .example = "transportation", .profile = "storm", .objective = null, .infeasible = true },
    .{ .example = "staffing", .objective = "215" },
    .{ .example = "staffing", .profile = "completion_time", .objective = "7" },
    .{ .example = "staffing", .profile = "preferred_assignments", .objective = "6" },
    .{ .example = "nurse_rostering", .objective = "3" },
    .{ .example = "nurse_rostering", .profile = "sick", .objective = "8" },
    .{ .example = "multi_commodity_network", .objective = "143.228" },
    .{ .example = "cluster_placement", .objective = "9.4" },
    // 1 within big-M tolerances: HiGHS 1.16 reports 0.999999.
    .{ .example = "job_shop", .objective = null },
    // Three solves: its lazy requirement cuts off subtours in between.
    .{ .example = "travelling_salesman", .objective = "44" },
    // 9.5 within big-M tolerances (`examples/workshop_schedule`).
    .{ .example = "workshop_schedule", .objective = null },
    // 11.828861111111111: its last digits are rounding noise.
    .{ .example = "diet", .objective = null },
    .{ .example = "network_flow", .objective = "13" },
    // 16.25 within MIP tolerances.
    .{ .example = "shard_balancing", .objective = null },
    .{ .example = "factory_scheduling", .objective = "12906400" },
    .{ .example = "assembly_planning", .objective = "5164" },
    .{ .example = "delivery_calendar", .objective = "79" },
};

/// Saved evaluations of an example, evaluated over its latest run.
const queries_path = "queries";

test "every example checks with every profile and solves to its known optimum" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = std.testing.io;
    const binary = try std.Io.Dir.cwd().realPathFileAlloc(io, mica_binary.path, a);
    var examples = try std.Io.Dir.cwd().openDir(io, examples_path, .{ .iterate = true });
    defer examples.close(io);
    var names: std.ArrayList([]const u8) = .empty;
    var iterator = examples.iterate();
    while (try iterator.next(io)) |entry| {
        if (entry.kind == .directory) try names.append(a, try a.dupe(u8, entry.name));
    }
    std.mem.sort([]const u8, names.items, {}, lessThan);
    // Every solve names an example that exists.
    for (solves) |solve| assert(for (names.items) |name| {
        if (std.mem.eql(u8, name, solve.example)) break true;
    } else false);

    var report: std.Io.Writer.Allocating = .init(a);
    var failures: usize = 0;
    for (names.items) |name| {
        var tmp = std.testing.tmpDir(.{});
        defer tmp.cleanup();
        const project = try tmp.dir.realPathFileAlloc(io, ".", a);
        const source = try std.fs.path.join(a, &.{ examples_path, name, "." });
        const copied = try std.process.run(a, io, .{ .argv = &.{ "cp", "-R", source, project } });
        if (!copied.term.success()) return error.CopyFailed;
        // A copy of a checkout may hold its saved runs; start without them.
        tmp.dir.deleteTree(io, ".mica") catch {};

        const text = try tmp.dir.readFileAlloc(io, ProjectConfig.filename, a, .unlimited);
        var ignored: std.Io.Writer.Discarding = .init(&.{});
        const config = try ProjectConfig.parse(std.testing.allocator, a, try a.dupeSentinel(u8, text, 0), &ignored.writer);
        const profiles = try a.alloc(?[]const u8, config.profiles.len + 1);
        profiles[0] = null;
        for (profiles[1..], config.profiles) |*profile, configured| profile.* = configured.name;
        for (profiles) |profile| {
            const args: []const []const u8 = if (profile) |p| &.{ "check", "--profile", p } else &.{"check"};
            if (try run(a, binary, project, args, null)) |failure| {
                failures += 1;
                try report.writer.print("{s}:\n{s}\n", .{ name, failure });
            }
        }
        var solved = false;
        for (solves) |solve| if (std.mem.eql(u8, solve.example, name)) {
            solved = true;
            const args: []const []const u8 = if (solve.profile) |p| &.{ "run", "--profile", p } else &.{"run"};
            const failed = if (solve.infeasible)
                try runInfeasible(a, binary, project, args)
            else
                try run(a, binary, project, args, solve.objective);
            if (failed) |failure| {
                failures += 1;
                try report.writer.print("{s}:\n{s}\n", .{ name, failure });
            } else if (solve.profile == null) try explain_tests.checkSaved(tmp.dir, name);
        };

        if (!solved) {
            failures += 1;
            try report.writer.print("{s}: no entry in `solves`; add its known optimum\n\n", .{name});
        }

        var queries = tmp.dir.openDir(io, queries_path, .{ .iterate = true }) catch |err| switch (err) {
            error.FileNotFound => continue,
            else => return err,
        };
        defer queries.close(io);
        var files: std.ArrayList([]const u8) = .empty;
        var query_iterator = queries.iterate();
        while (try query_iterator.next(io)) |entry| {
            if (entry.kind != .file or !std.mem.endsWith(u8, entry.name, ".mica")) continue;
            try files.append(a, try std.fs.path.join(a, &.{ queries_path, entry.name }));
        }
        std.mem.sort([]const u8, files.items, {}, lessThan);
        // Queries read a saved run, which every example solves.
        if (solved) for (files.items) |file| {
            if (try run(a, binary, project, &.{ "query", "--file", file }, null)) |failure| {
                failures += 1;
                try report.writer.print("{s}:\n{s}\n", .{ name, failure });
            }
        };
    }
    if (failures != 0) {
        std.debug.print("{d} example commands failed:\n\n{s}", .{ failures, report.written() });
        return error.ExampleFailed;
    }
}

test "the project mica init creates is formatted and solves" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = std.testing.io;
    const binary = try std.Io.Dir.cwd().realPathFileAlloc(io, mica_binary.path, a);
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const project = try tmp.dir.realPathFileAlloc(io, ".", a);

    const commands = [_]struct { args: []const []const u8, objective: ?[]const u8 = null }{
        .{ .args = &.{"init"} },
        .{ .args = &.{ "fmt", "--check" } },
        .{ .args = &.{"run"}, .objective = "60" },
    };
    for (commands) |command| {
        if (try run(a, binary, project, command.args, command.objective)) |failure| {
            std.debug.print("{s}\n", .{failure});
            return error.StarterFailed;
        }
    }
}

test "run writes only its outputs to standard output, and a reader that leaves early does not fail the run" {
    var arena: std.heap.ArenaAllocator = .init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = std.testing.io;
    const binary = try std.Io.Dir.cwd().realPathFileAlloc(io, mica_binary.path, a);
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const project = try tmp.dir.realPathFileAlloc(io, ".", a);
    try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data = ".{ .model = \"model.mica\" }\n" });
    try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data =
        \\choose amount -> (v: continuous) { v >= 0.0 and v <= 2.0 }
        \\maximize best { amount }
        \\output shown { for name, value where name = "x\ty" and value = amount { name, value } }
        \\
    });

    const result = try std.process.run(a, io, .{ .argv = &.{ binary, "run" }, .cwd = .{ .path = project } });
    try std.testing.expect(result.term.success());
    // The summary is on standard error; a tab in a value is escaped.
    try std.testing.expect(std.mem.indexOf(u8, result.stderr, "\nStatus: optimal") != null);
    try std.testing.expectEqualStrings(
        \\shown:
        \\name | value
        \\-----+------
        \\x\ty | 2
        \\(1 row)
        \\
    , result.stdout);

    // The reader closes the pipe before the outputs are written.
    var child = try std.process.spawn(io, .{ .argv = &.{ binary, "run" }, .cwd = .{ .path = project }, .stdout = .pipe, .stderr = .ignore });
    child.stdout.?.close(io);
    child.stdout = null;
    const term = try child.wait(io);
    try std.testing.expect(term.success());
    const runs = try std.process.run(a, io, .{ .argv = &.{ binary, "runs", "--jsonl" }, .cwd = .{ .path = project } });
    var lines = std.mem.splitScalar(u8, std.mem.trimEnd(u8, runs.stdout, "\n"), '\n');
    while (lines.next()) |line| try std.testing.expect(std.mem.indexOf(u8, line, "\"status\":\"optimal\"") != null);
}

/// Runs `mica args...` in `project`; null when it succeeds (and, for a
/// solve, reports an optimal solution with objective value `objective`),
/// else the command and its output.
fn run(a: Allocator, binary: []const u8, project: []const u8, args: []const []const u8, objective: ?[]const u8) !?[]const u8 {
    const argv = try a.alloc([]const u8, args.len + 1);
    argv[0] = binary;
    @memcpy(argv[1..], args);
    const result = try std.process.run(a, std.testing.io, .{ .argv = argv, .cwd = .{ .path = project } });
    const solving = std.mem.eql(u8, args[0], "run");
    const expected = if (objective) |value| try std.fmt.allocPrint(a, "\nObjective value: {s}\n", .{value}) else "";
    const ok = result.term.success() and (!solving or
        (std.mem.indexOf(u8, result.stderr, "\nSolution: optimal\n") != null and std.mem.indexOf(u8, result.stderr, expected) != null));
    if (ok) return null;
    return try std.fmt.allocPrint(a, "$ mica {s}\n{s}{s}{s}", .{
        try std.mem.join(a, " ", args),
        result.stdout,
        result.stderr,
        if (objective) |value| try std.fmt.allocPrint(a, "(expected an optimal solution with objective value {s})\n", .{value}) else "",
    });
}

/// Runs `mica args...` in `project`, a solve that must fail as infeasible
/// with a diagnosed conflict; null when it does, else the command and its
/// output.
fn runInfeasible(a: Allocator, binary: []const u8, project: []const u8, args: []const []const u8) !?[]const u8 {
    assert(std.mem.eql(u8, args[0], "run"));
    const argv = try a.alloc([]const u8, args.len + 1);
    argv[0] = binary;
    @memcpy(argv[1..], args);
    const result = try std.process.run(a, std.testing.io, .{ .argv = argv, .cwd = .{ .path = project } });
    const ok = !result.term.success() and
        std.mem.indexOf(u8, result.stderr, "\nStatus: infeasible") != null and
        std.mem.indexOf(u8, result.stderr, "\nConflict: ") != null;
    if (ok) return null;
    return try std.fmt.allocPrint(a, "$ mica {s}\n{s}{s}(expected an infeasible run with a diagnosed conflict)\n", .{
        try std.mem.join(a, " ", args),
        result.stdout,
        result.stderr,
    });
}

fn lessThan(_: void, x: []const u8, y: []const u8) bool {
    return std.mem.lessThan(u8, x, y);
}
