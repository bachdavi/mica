//! Engine-only fuzzing: the native pipeline checked against itself, without
//! the Lean oracle. It does not establish that results are right, only that
//! the engine agrees with itself where it must, which catches crashes, leaks
//! and inconsistencies in the evaluator, planner and optimizer many times
//! faster than `differential_fuzz.zig`. Programs come from `engine_gen.zig`:
//! wide and long tables (literal or CSV), deep and wide joins, nesting,
//! unions, recursion, modules and models of many terms.
//!
//! Each generated program is parsed, analyzed (CSV sources resolved through
//! `Inputs`, as `mica build run` does), planned, snapshotted, evaluated and
//! grounded, then checked:
//! - evaluation (at the engine's batch size) renders the relations,
//!   undefined-operation report and solver model the other checks compare
//!   with;
//! - optimization: compiled optimized, analysis and planning succeed, the model stays affine, and the
//!   observable results (`Air.observable`: undefined report and solver
//!   model) equal the unoptimized ones;
//! - metamorphic variants: the generator's variant (declarations and
//!   conjunctions reversed, comparisons flipped, each table read from the
//!   other of its literal rows and CSV file), and the program as `mica fmt`
//!   writes it, render the same results (internal `raw_` tables aside, and
//!   undefined reports, which depend on clause order; see `normalized`).
//! - allocation failures: compiled and evaluated again with a drawn
//!   allocation failing, the program fails with `error.OutOfMemory` and
//!   frees everything (`checkAllocationFailure`); a saved program reruns
//!   with `ENGINE_FAIL_INDEX=<n>`.
//! A documented rejection (`documented`) is part of the rendering, so it too
//! must be stable across variants; any other evaluation or
//! grounding error fails with the program printed.
//!
//! Regression smoke run (fixed seeds): zig build test-fuzz-engine
//! FUZZ_TIMING=1 zig build test-fuzz-engine -Dtest-filter='fuzz engine deterministic programs' -Doptimize=ReleaseSafe
//! Coverage-guided campaign:          zig build test-fuzz-engine --fuzz=100K
//! Triage a failure: run with ENGINE_FAILURES=<dir>, then
//!   ENGINE_PROGRAM=<dir>/<hash> zig build test-fuzz-engine -Dtest-filter='fuzz engine replays a saved program'
//! (run the test binary directly to rerun it: `zig build` caches passing runs).
const std = @import("std");
const mica = @import("mica");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Ast = mica.Ast;
const Air = mica.Air;
const format = mica.format;
const Plan = mica.Plan;
const NativeDatabase = mica.Database;
const Evaluator = mica.evaluator;
const Grounding = mica.Grounding;
const native_model = mica.model_builder;
const undefined_rows = mica.undefined_rows;
const text_table = mica.text_table;
const differential = @import("../integration/differential.zig");
const differential_fuzz = @import("differential_fuzz.zig");
const engine_gen = @import("engine_gen.zig");
const Inputs = mica.Inputs;
const external = mica.external;
const DatabaseFile = mica.DatabaseFile;
const ProjectConfig = mica.ProjectConfig;
const Smith = std.testing.Smith;

const render_options: text_table.Options = .{ .significant_digits = 12 };

const Counts = struct { evaluated: usize = 0, unsupported: usize = 0, rejected: usize = 0, skipped: usize = 0 };

/// What one compilation of a program renders. Text is in the caller's arena.
const Outcome = union(enum) {
    /// Not compiled: rejected by parsing, analysis or planning.
    skipped: []const u8,
    /// The planner finds the model non-affine.
    unsupported,
    /// Evaluated and grounded (possibly to a documented rejection): the
    /// rendering of every concrete relation, the undefined report and the
    /// model, and of the observable part only.
    evaluated: struct { full: []const u8, observable: []const u8, rejected: bool },
};

/// Exclusive wall times across all variants, only for the fixed-seed run.
const Timing = struct {
    const Stage = enum { generate, files, parse, analyze, plan, snapshot, evaluate, render, model, cleanup, compare, format_source, failure };
    ns: std.EnumArray(Stage, i128) = .initFill(0),
    stage: Stage = .generate,
    last: i128,
    threadlocal var active: ?*Timing = null;

    fn now() i128 {
        return std.Io.Timestamp.now(std.testing.io, .awake).toNanoseconds();
    }

    fn enter(next: Stage) void {
        const t = active orelse return;
        const end = now();
        t.ns.getPtr(t.stage).* += end - t.last;
        t.last = end;
        t.stage = next;
    }

    fn report(t: *Timing, comptime n: usize) void {
        enter(.generate);
        var total: i128 = 0;
        for (std.enums.values(Stage)) |stage| {
            const ns = t.ns.get(stage);
            total += ns;
            std.debug.print("{t}: {d:.3} ms/program\n", .{ stage, @as(f64, @floatFromInt(ns)) / (n * std.time.ns_per_ms) });
        }
        std.debug.print("total: {d:.3} ms/program\n", .{@as(f64, @floatFromInt(total)) / (n * std.time.ns_per_ms)});
    }
};

/// FUZZ_STATES reports only the original program, before any rewrites
/// or failure injection. Counts refer to materialized results, not syntax.
const States = struct {
    derived: usize = 0,
    populated: usize = 0,
    recursive: usize = 0,
    populated_recursive: usize = 0,
    undefined_sites: usize = 0,
    model: bool = false,
    decisions: usize = 0,
    rows: usize = 0,
    multi: usize = 0,
    alternatives: usize = 0,

    threadlocal var active: ?*States = null;

    fn observe(s: *States, plan: *const Plan, state: *const NativeDatabase) void {
        for (plan.relations, 0..) |rel, id| {
            const name = if (std.mem.lastIndexOfScalar(u8, rel.name, ':')) |i| rel.name[i + 1 ..] else rel.name;
            if (name.len < 2 or name[0] != 'r' or !std.ascii.isDigit(name[1])) continue;
            s.derived += 1;
            s.populated += @intFromBool(state.relations[id].row_count != 0);
        }
        for (plan.stages) |stage| {
            if (!stage.recursive) continue;
            s.recursive += 1;
            for (stage.relations) |id| if (state.relations[id].row_count != 0) {
                s.populated_recursive += 1;
                break;
            };
        }
    }
};

/// Where a program's CSV files are, and where its input snapshots go.
const Files = struct {
    inputs: *Inputs,
    directory: []const u8,
    snapshots: usize = 0,
};

/// Errors of evaluation and grounding that reject a program by design.
fn documented(err: anyerror) bool {
    return switch (err) {
        error.TooManyAlternatives, error.AmbiguousDecisionBounds, error.ObjectiveNotUnique, error.InexactObjectiveValue, error.DuplicateKey => true,
        else => false,
    };
}

/// Compile `source`, optimized or not, and evaluate it at every batch
/// size, which must agree. `a` is an arena for the returned text; `gpa`
/// checks the engine's own allocations.
fn compile(gpa: Allocator, a: Allocator, files: *Files, source: [:0]const u8, optimize: bool) !Outcome {
    Timing.enter(.parse);
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    if (tree.errors.items.len != 0) return .{ .skipped = "syntax" };
    // The unoptimized analysis names the observable relations, which an
    // optimized compilation keeps under the same IDs.
    Timing.enter(.analyze);
    var reference = try Air.analyzeWithOptions(gpa, &tree, .{ .catalog = files.inputs.catalog() });
    defer reference.deinit();
    if (reference.diagnostics.len != 0) {
        if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_VERBOSE")) std.debug.print("analysis: {s}\n", .{reference.diagnostics[0].message});
        return .{ .skipped = "analysis" };
    }
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .catalog = files.inputs.catalog(), .optimize = optimize });
    defer air.deinit();
    if (air.diagnostics.len != 0) {
        std.debug.print("optimized analysis: {s}\n", .{air.diagnostics[0].message});
        return error.OptimizedAnalysisFailed;
    }
    if (air.relations.len < reference.relations.len) return error.OptimizedRelationsRenumbered;
    for (reference.relations, air.relations[0..reference.relations.len]) |before, after| {
        if (!std.mem.eql(u8, before.name, after.name)) return error.OptimizedRelationsRenumbered;
    }
    Timing.enter(.plan);
    var diagnostic: Plan.Diagnostic = .{};
    var plan = Plan.initWithDiagnostic(gpa, &air, &diagnostic) catch |err| switch (err) {
        error.OutOfMemory => return err,
        // Analysis promises an evaluation order (`Air.checkSafety`).
        error.UnplannablePredicate => {
            std.debug.print("accepted by analysis, but at {d}:{d} (optimize={}): {s}\n", .{ diagnostic.location.line, diagnostic.location.column, optimize, diagnostic.message() });
            return err;
        },
        else => {
            if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_VERBOSE")) std.debug.print("planning: {s}\n", .{diagnostic.message()});
            return .{ .skipped = "planning" };
        },
    };
    defer plan.deinit();
    if (plan.affine.ineligible != null) return .unsupported;
    const visible = try reference.observable(a);
    const columns = try a.alloc([]const []const u8, air.relations.len);
    for (columns, 0..) |*names, id| names.* = try air.columnNames(a, @intCast(id));

    // Snapshot the CSV sources, as `mica build run` does.
    Timing.enter(.snapshot);
    const sources = try external.sources(gpa, &plan);
    defer external.freeSources(gpa, sources);
    files.snapshots += 1;
    const path = try std.fmt.allocPrint(a, "{s}/inputs{d}.db", .{ files.directory, files.snapshots });
    var source_diagnostic: external.Diagnostic = .{};
    files.inputs.snapshot(gpa, sources, path, &source_diagnostic) catch |err| {
        if (err != error.OutOfMemory) std.debug.print("snapshot {t}: {f}\n", .{ err, source_diagnostic });
        return err;
    };
    var snapshot = try DatabaseFile.open(gpa, std.testing.io, path);
    defer snapshot.deinit();
    var state = try NativeDatabase.init(gpa, &plan);
    defer state.deinit(gpa);
    try state.attach(gpa, &plan, &snapshot, null);
    const counts = try gpa.alloc(u64, plan.graph.operators.len);
    defer gpa.free(counts);
    defer Timing.enter(.cleanup);
    return evaluate(gpa, a, &plan, &state, columns, visible, counts);
}

/// One evaluation and grounding of `plan` into `state`. Every relation,
/// undefined report and model line is its own section (blank-line
/// separated), so `differential_fuzz.normalized` orders them by content
/// rather than by the declaration order a variant changes.
fn evaluate(gpa: Allocator, a: Allocator, plan: *const Plan, state: *NativeDatabase, columns: []const []const []const u8, visible: []const bool, counts: []u64) !Outcome {
    Timing.enter(.evaluate);
    var full: std.Io.Writer.Allocating = .init(a);
    var observable: std.Io.Writer.Allocating = .init(a);
    var grounding = try Grounding.init(gpa);
    defer grounding.deinit();
    @memset(counts, 0);
    Evaluator.execute(gpa, plan, state, .{ .grounding = &grounding, .undefined_rows = counts }) catch |err| {
        if (!documented(err)) return err;
        const text = try std.fmt.allocPrint(a, "rejected: {t}\n", .{err});
        return .{ .evaluated = .{ .full = text, .observable = text, .rejected = true } };
    };
    Timing.enter(.render);
    if (States.active) |s| s.observe(plan, state);
    for (plan.relations, 0..) |relation, id| {
        if (relation.kind != .relation or relation.guarded or relation.requires_binding) continue;
        if (std.mem.indexOfScalar(bool, relation.symbolic, true) != null) continue;
        // Literal rows of a table, which a variant may read from a CSV file.
        if (std.mem.startsWith(u8, relation.name, "raw_")) continue;
        // A change's rows; their names number changes in declaration order,
        // which a variant reverses. The changed relation shows their effect.
        if (isChange(relation.name)) continue;
        try text_table.writeRelation(gpa, &full.writer, relation.name, columns[id], &state.relations[id], render_options);
        try full.writer.writeByte('\n');
    }
    // The declarations that reach an undefined operation, by name.
    const reached = try a.alloc(bool, plan.relations.len);
    @memset(reached, false);
    const sites = try undefined_rows.sites(a, plan, counts);
    if (States.active) |s| s.undefined_sites = sites.len;
    for (sites) |site| reached[site.relation] = true;
    for (plan.relations, reached, 0..) |relation, reaches, id| {
        if (!reaches) continue;
        try full.writer.print("\nundefined {s}\n\n", .{relation.name});
        if (id < visible.len and visible[id]) try observable.writer.print("\nundefined {s}\n\n", .{relation.name});
    }
    var rejected = false;
    var has_model = false;
    for (plan.rules) |rule| has_model = has_model or rule.sink != null;
    if (has_model) model: {
        Timing.enter(.model);
        // Equivalent traversal orders can number the indicator columns
        // differently. Compare the alternatives by their decision terms.
        var disjunctions: std.ArrayList(native_model.Options.Disjunction) = .empty;
        var model = native_model.build(gpa, plan, state, &grounding, .{ .record = .{ .arena = a, .list = &disjunctions } }) catch |err| {
            if (!documented(err)) return err;
            try full.writer.print("\nrejected: {t}\n", .{err});
            try observable.writer.print("\nrejected: {t}\n", .{err});
            rejected = true;
            break :model;
        };
        defer model.deinit();
        if (States.active) |s| {
            s.model = true;
            for (model.variables) |v| s.decisions += @intFromBool(v.origin == .decision);
            s.rows = model.matrix.lower.len;
            s.alternatives = disjunctions.items.len;
            for (0..s.rows) |row| {
                var terms: usize = 0;
                for (model.matrix.columns[model.matrix.starts[row]..model.matrix.starts[row + 1]]) |col| {
                    terms += @intFromBool(model.variables[col].origin == .decision);
                }
                s.multi += @intFromBool(terms > 1);
            }
        }
        Timing.enter(.render);
        const recorded: differential.Recorded = .{ .grounding = &grounding, .disjunctions = disjunctions.items };
        for ([_]*std.Io.Writer{ &full.writer, &observable.writer }, [_]?[]const bool{ null, visible }) |writer, mask| {
            for (try differential.nativeModelLines(a, &model, recorded, mask)) |line| try writer.print("\nmodel {s}\n\n", .{line});
        }
    }
    return .{ .evaluated = .{ .full = full.written(), .observable = observable.written(), .rejected = rejected } };
}

fn mismatch(what: []const u8, source: []const u8, other: []const u8) error{EngineMismatch} {
    std.debug.print("{s}\noriginal:\n{s}\nvariant:\n{s}\n", .{ what, source, other });
    return error.EngineMismatch;
}

/// Checks one program and its variants; see the file comment.
fn check(counts: *Counts, gpa: Allocator, a: Allocator, files: *Files, source: [:0]const u8, variant: [:0]const u8, failure_index: ?usize) !void {
    var states: States = .{};
    if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_STATES")) States.active = &states;
    defer States.active = null;
    const original = try compile(gpa, a, files, source, false);
    if (States.active != null) {
        States.active = null;
        if (original == .evaluated and !original.evaluated.rejected) std.debug.print("states: {any}\n", .{states});
    }
    if (failure_index) |index| {
        // Account for the whole injected failure separately.
        Timing.enter(.failure);
        const saved = Timing.active;
        Timing.active = null;
        defer Timing.active = saved;
        try checkAllocationFailure(a, files, source, original, index);
    }
    Timing.enter(.compare);
    switch (original) {
        .skipped => |reason| {
            counts.skipped += 1;
            if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_VERBOSE")) std.debug.print("skipped ({s}):\n{s}\n", .{ reason, source });
            return;
        },
        .unsupported => counts.unsupported += 1,
        .evaluated => |e| if (e.rejected) {
            counts.rejected += 1;
        } else {
            counts.evaluated += 1;
        },
    }
    // The optimized compilation, checked where optimization preserves meaning.
    if (original == .evaluated and !original.evaluated.rejected) {
        const optimized = try compile(gpa, a, files, source, true);
        Timing.enter(.compare);
        if (optimized != .evaluated or optimized.evaluated.rejected) {
            std.debug.print("the unoptimized program evaluated, the optimized one is {t}\n", .{optimized});
            return mismatch("optimized outcome differs", source, source);
        }
        // Undefined reports aside (`normalized`): optimization reorders
        // clauses too.
        const want = try normalized(a, original.evaluated.observable);
        const got = try normalized(a, optimized.evaluated.observable);
        if (!std.mem.eql(u8, want, got)) {
            std.debug.print("optimized observable results differ\n", .{});
            try std.testing.expectEqualStrings(want, got);
        }
    }
    // Rewrites that must mean the same.
    var diagnostics: std.Io.Writer.Discarding = .init(&.{});
    Timing.enter(.format_source);
    const formatted = try format.format(a, source, "generated", &diagnostics.writer);
    const variants = [_][:0]const u8{ variant, try a.dupeSentinel(u8, formatted, 0) };
    for (variants, [_][]const u8{ "metamorphic variant", "formatted program" }) |other_source, what| {
        const other = try compile(gpa, a, files, other_source, false);
        Timing.enter(.compare);
        const same = std.meta.activeTag(original) == std.meta.activeTag(other) and switch (original) {
            .evaluated => |e| std.mem.eql(u8, try normalized(a, e.full), try normalized(a, other.evaluated.full)),
            else => true,
        };
        if (!same) {
            std.debug.print("{s} disagrees ({t} vs {t})\n", .{ what, original, other });
            if (original == .evaluated and other == .evaluated)
                std.testing.expectEqualStrings(try normalized(a, original.evaluated.full), try normalized(a, other.evaluated.full)) catch {};
            return mismatch(what, source, other_source);
        }
    }
}

/// Compiles and evaluates `source` again with its `index`th allocation
/// failing (`std.testing.FailingAllocator` over a leak-checking allocator of
/// its own). It must fail with `error.OutOfMemory` and free everything it
/// allocated, or, when it allocates fewer times, give `expected` again.
fn checkAllocationFailure(a: Allocator, files: *Files, source: [:0]const u8, expected: Outcome, index: usize) !void {
    var debug: std.heap.DebugAllocator(.{}) = .init;
    var failing: std.testing.FailingAllocator = .init(debug.allocator(), .{ .fail_index = index });
    const result = compile(failing.allocator(), a, files, source, false);
    const leaked = debug.deinit() == .leak;
    if (failing.has_induced_failure) {
        if (result) |outcome| {
            std.debug.print("allocation {d} failed, and compilation still gave {t}\n", .{ index, outcome });
            return error.AllocationFailureIgnored;
        } else |err| if (err != error.OutOfMemory) {
            std.debug.print("allocation {d} failed, and compilation failed with {t}\n", .{ index, err });
            return error.AllocationFailureMisreported;
        }
    } else {
        const outcome = try result;
        const same = std.meta.activeTag(outcome) == std.meta.activeTag(expected) and switch (expected) {
            .evaluated => |e| std.mem.eql(u8, e.full, outcome.evaluated.full),
            else => true,
        };
        if (!same) {
            std.debug.print("compiled again (with {d} allocations), the program gives another outcome\n", .{failing.allocations});
            return error.NondeterministicOutcome;
        }
    }
    if (leaked) {
        std.debug.print("allocation {d} failed, and memory leaked\n", .{index});
        return error.LeakAfterAllocationFailure;
    }
}

/// A change's rows (`insert$<n>`, `ns::remove$<n>`, `update$<n>`): changes
/// are numbered in declaration order, which a variant reverses.
fn isChange(name: []const u8) bool {
    const local = if (std.mem.lastIndexOf(u8, name, "::")) |i| name[i + 2 ..] else name;
    return std.mem.startsWith(u8, local, "insert$") or std.mem.startsWith(u8, local, "remove$") or std.mem.startsWith(u8, local, "update$");
}

/// Results as order-independent text (`differential_fuzz.normalized`)
/// without the internal `raw_` tables, which only one version may have.
/// Without `undefined` reports unless `ENGINE_STRICT_UNDEFINED` is set: a
/// partial clause that runs before another partial clause discarding its
/// rows still counts them (`evaluation/undefined.zig`), so the report of a
/// variant with reordered clauses may differ.
fn normalized(a: Allocator, text: []const u8) ![]const u8 {
    const strict = std.process.Environ.containsConstant(std.testing.environ, "ENGINE_STRICT_UNDEFINED");
    var kept: std.ArrayList([]const u8) = .empty;
    var sections = std.mem.splitSequence(u8, try differential_fuzz.normalized(a, text), "\n\n");
    while (sections.next()) |untrimmed| {
        const section = std.mem.trim(u8, untrimmed, "\n");
        if (section.len == 0 or std.mem.startsWith(u8, section, "raw_")) continue;
        if (!strict and std.mem.startsWith(u8, section, "undefined ")) continue;
        try kept.append(a, section);
    }
    return std.mem.join(a, "\n\n", kept.items);
}

fn one(counts: *Counts, smith: *Smith) !void {
    Timing.enter(.generate);
    const gpa = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    const program = try engine_gen.generate(a, smith);
    // An allocation to fail, on a log scale: up to 2^17.
    const failure_index = smith.value(u64) % (@as(u64, 1) << @intCast(smith.value(u64) % 18));
    Timing.enter(.files);
    try run(counts, a, program, failure_index);
}

/// Checks `program` with its CSV files in a temporary directory. On a
/// failure, saves the program, its variant and its files to a directory
/// under `$ENGINE_FAILURES` or `.zig-cache/fuzz-failures/engine` (named by
/// the program's hash): fuzz inputs do not always replay the same program,
/// saved programs do (`ENGINE_PROGRAM`).
fn run(counts: *Counts, a: Allocator, program: engine_gen.Program, failure_index: ?usize) !void {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    const source = program.source;
    if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_SHOW")) std.debug.print("--- program\n{s}\n--- variant\n{s}\n", .{ source, program.variant });
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var buffer: [4096]u8 = undefined;
    const directory = try a.dupe(u8, buffer[0..try tmp.dir.realPath(io, &buffer)]);
    const csv_files = try a.alloc(ProjectConfig.CsvFile, program.files.len);
    for (csv_files, program.files) |*file, generated| {
        const name = try std.fmt.allocPrint(a, "{s}.csv", .{generated.name});
        try tmp.dir.writeFile(io, .{ .sub_path = name, .data = generated.text });
        file.* = .{ .name = generated.name, .path = try std.fmt.allocPrint(a, "{s}/{s}", .{ directory, name }) };
    }
    var inputs: Inputs = .{ .io = io, .csv_files = csv_files };
    var files: Files = .{ .inputs = &inputs, .directory = directory };
    defer Timing.enter(.cleanup);
    check(counts, gpa, a, &files, source, program.variant, failure_index) catch |err| {
        std.debug.print("engine fuzz failure ({t}) for program:\n{s}\n", .{ err, source });
        save(a, program) catch |save_err| std.debug.print("could not save the program: {t}\n", .{save_err});
        return err;
    };
}

fn save(a: Allocator, program: engine_gen.Program) !void {
    const io = std.testing.io;
    // The fuzzer's test processes may not see the environment.
    const root = std.process.Environ.getAlloc(std.testing.environ, a, "ENGINE_FAILURES") catch ".zig-cache/fuzz-failures/engine";
    const path = try std.fmt.allocPrint(a, "{s}/{x:0>16}", .{ root, std.hash.Wyhash.hash(0, program.source) });
    var dir = try std.Io.Dir.cwd().createDirPathOpen(io, path, .{});
    defer dir.close(io);
    try dir.writeFile(io, .{ .sub_path = "program.mica", .data = program.source });
    try dir.writeFile(io, .{ .sub_path = "variant.mica", .data = program.variant });
    for (program.files) |file| try dir.writeFile(io, .{ .sub_path = try std.fmt.allocPrint(a, "{s}.csv", .{file.name}), .data = file.text });
    std.debug.print("saved to {s}\n", .{path});
}

/// A program saved by `save`.
fn load(a: Allocator, path: []const u8) !engine_gen.Program {
    const io = std.testing.io;
    var dir = try std.Io.Dir.cwd().openDir(io, path, .{ .iterate = true });
    defer dir.close(io);
    var files: std.ArrayList(engine_gen.CsvFile) = .empty;
    var it = dir.iterate();
    while (try it.next(io)) |entry| {
        if (!std.mem.endsWith(u8, entry.name, ".csv")) continue;
        try files.append(a, .{ .name = try a.dupe(u8, entry.name[0 .. entry.name.len - 4]), .text = try dir.readFileAlloc(io, entry.name, a, .unlimited) });
    }
    return .{
        .source = try dir.readFileAllocOptions(io, "program.mica", a, .unlimited, .of(u8), 0),
        .variant = try dir.readFileAllocOptions(io, "variant.mica", a, .unlimited, .of(u8), 0),
        .files = files.items,
    };
}

fn target(_: void, smith: *Smith) !void {
    var counts: Counts = .{};
    try one(&counts, smith);
}

test "fuzz engine" {
    try std.testing.fuzz({}, target, .{});
}

// Triage: `ENGINE_PROGRAM=<dir>` rechecks a program saved on a failure
// (see `run`), with every optimization pass.
test "fuzz engine replays a saved program" {
    const path = std.process.Environ.getAlloc(std.testing.environ, std.testing.allocator, "ENGINE_PROGRAM") catch return;
    defer std.testing.allocator.free(path);
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counts: Counts = .{};
    const failure_index = if (std.process.Environ.getAlloc(std.testing.environ, arena.allocator(), "ENGINE_FAIL_INDEX")) |text| try std.fmt.parseInt(usize, text, 10) else |_| null;
    try run(&counts, arena.allocator(), try load(arena.allocator(), path), failure_index);
}

// Triage: `ENGINE_REPLAY=<file>` reruns the program of a saved fuzz input
// (such as `.zig-cache/f/crash`); add `FUZZ_SHOW=1` to print it. The
// coverage-guided fuzzer does not always replay the same program from its
// saved input; prefer `ENGINE_PROGRAM`.
test "fuzz engine replays a saved input" {
    const path = std.process.Environ.getAlloc(std.testing.environ, std.testing.allocator, "ENGINE_REPLAY") catch return;
    defer std.testing.allocator.free(path);
    const bytes = try std.Io.Dir.cwd().readFileAlloc(std.testing.io, path, std.testing.allocator, .unlimited);
    defer std.testing.allocator.free(bytes);
    var smith: Smith = .{ .in = bytes };
    var counts: Counts = .{};
    try one(&counts, &smith);
}

test "fuzz engine duplicate key in a loaded snapshot" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var counts: Counts = .{};
    const source = "define t(k: i64) -> (v: i64) { @\"csv://t\"(k, v) }";
    try run(&counts, arena.allocator(), .{
        .source = source,
        .variant = source,
        .files = &.{.{ .name = "t", .text = "k,v\n1,2\n1,3\n1,4\n" }},
    }, null);
    try std.testing.expectEqual(1, counts.rejected);
}

// A separate non-instrumented campaign. Print each batch's seed before
// generation so even a panic can be replayed with the same ENGINE_SEED.
test "randomized engine campaign" {
    const text = std.process.Environ.getAlloc(std.testing.environ, std.testing.allocator, "ENGINE_SEED") catch return;
    defer std.testing.allocator.free(text);
    const seed = try std.fmt.parseInt(u64, text, 10);
    const batches = if (std.process.Environ.containsConstant(std.testing.environ, "ENGINE_CAMPAIGN")) 1_000_000 else @as(usize, 1);
    for (0..batches) |batch| {
        const current = seed +% batch;
        std.debug.print("ENGINE_SEED={d}\n", .{current});
        var random = std.Random.DefaultPrng.init(current);
        var bytes: [4096]u8 = undefined;
        var counts: Counts = .{};
        for (0..100) |_| {
            random.random().bytes(&bytes);
            var smith: Smith = .{ .in = &bytes };
            try one(&counts, &smith);
        }
        std.debug.print("batch: {d} evaluated, {d} unsupported, {d} rejected, {d} skipped\n", .{ counts.evaluated, counts.unsupported, counts.rejected, counts.skipped });
    }
}

test "fuzz engine deterministic programs" {
    var random = std.Random.DefaultPrng.init(0x656e67696e65);
    var bytes: [4096]u8 = undefined;
    var counts: Counts = .{};
    const programs: usize = 50;
    var timing: Timing = .{ .last = Timing.now() };
    if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_TIMING")) Timing.active = &timing;
    defer Timing.active = null;
    defer if (Timing.active != null) timing.report(programs);
    for (0..programs) |_| {
        random.random().bytes(&bytes);
        var smith: Smith = .{ .in = &bytes };
        try one(&counts, &smith);
    }
    if (std.process.Environ.containsConstant(std.testing.environ, "FUZZ_VERBOSE")) std.debug.print("engine fuzz: {d} evaluated, {d} unsupported, {d} rejected, {d} skipped of {d}\n", .{ counts.evaluated, counts.unsupported, counts.rejected, counts.skipped, programs });
    // Most programs must evaluate, or the generator has drifted.
    try std.testing.expectEqual(0, counts.skipped);
    try std.testing.expect(counts.evaluated * 2 >= programs);
}
