const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const options = b.addOptions();
    options.addOption(bool, "profiling_enabled", b.option(bool, "profiling_enabled", "Enable profiling") orelse false);
    options.addOption(bool, "profiling_page_faults", b.option(bool, "profiling_page_faults", "Collect per-span minor page faults") orelse false);
    const filters = b.option([]const []const u8, "test-filter", "Run tests matching a filter") orelse &.{};
    const bench_smoke = b.option(bool, "bench-smoke", "Run benchmarks with small inputs, as a quick check that they still work") orelse false;
    // Snapshot paths are relative to the root of the module that runs the test.
    const test_options = b.addOptions();
    test_options.addOption(bool, "benchmark", !bench_smoke);
    test_options.addOption([]const u8, "source_root", "test");
    const test_options_module = test_options.createModule();
    const unit_test_options = b.addOptions();
    unit_test_options.addOption(bool, "benchmark", false);
    unit_test_options.addOption([]const u8, "source_root", "src");
    const highs = b.dependency("highs", .{ .target = target, .optimize = .ReleaseFast }).artifact("highs");
    const mod = b.addModule("mica", .{
        .root_source_file = b.path("src/root.zig"),
        .target = target,
        .optimize = optimize,
        .link_libcpp = true,
    });
    mod.linkLibrary(highs);
    mod.addOptions("config", options);
    mod.addImport("test_options", test_options_module);
    const bindings = b.addTranslateC(.{
        .root_source_file = b.path("src/c/bindings.h"),
        .target = target,
        .optimize = optimize,
    });
    bindings.addIncludePath(highs.getEmittedIncludeTree());
    mod.addImport("c", bindings.createModule());
    const exe = b.addExecutable(.{
        .name = "mica",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/main.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "mica", .module = mod }},
        }),
    });
    exe.root_module.addAnonymousImport("mica_skill", .{ .root_source_file = b.path(".agents/skills/mica/SKILL.md") });
    exe.root_module.addAnonymousImport("mica_docs", .{ .root_source_file = b.path("src/language/mica.md") });
    exe.root_module.addAnonymousImport("mica_cheatsheet", .{ .root_source_file = b.path("src/language/mica_cheatsheet.md") });
    b.installArtifact(exe);
    const run = b.addRunArtifact(exe);
    run.addPassthruArgs();
    b.step("run", "Run mica").dependOn(&run.step);
    // In-file unit tests of every source file: the module root has to be in src.
    const unit_test_module = b.createModule(.{
        .root_source_file = b.path("src/unit_tests.zig"),
        .target = target,
        .optimize = optimize,
        .link_libcpp = true,
    });
    unit_test_module.addOptions("config", options);
    unit_test_module.addOptions("test_options", unit_test_options);
    unit_test_module.addImport("c", bindings.createModule());
    unit_test_module.linkLibrary(highs);
    unit_test_module.addAnonymousImport("staffing_example", .{ .root_source_file = b.path("examples/staffing/src/model.mica") });
    const unit_tests = b.addTest(.{ .root_module = unit_test_module, .filters = filters });
    b.step("test", "Run the in-file unit tests of every source file").dependOn(&b.addRunArtifact(unit_tests).step);

    // The suites under test/ reach the compiler through the `mica` module.
    const binary = b.addOptions();
    binary.addOptionPath("path", exe.getEmittedBin());
    const suites = [_]struct { suite: Suite, step: []const u8, description: []const u8, filters: []const []const u8 = &.{} }{
        .{ .suite = .fuzz, .step = "test-fuzz", .description = "Run Mica fuzz seeds; add --fuzz for coverage-guided fuzzing", .filters = &.{"fuzz mica"} },
        // The suite's own files only: the files they import bring tests that
        // other suites already run.
        .{ .suite = .differential_fuzz, .step = "test-fuzz-differential", .description = "Differentially fuzz the evaluator against the Lean oracle; add --fuzz for coverage-guided fuzzing", .filters = &.{ "fuzz.differential_fuzz.", "fuzz.grammar_fuzz.", "integration.oracle." } },
        .{ .suite = .engine_fuzz, .step = "test-fuzz-engine", .description = "Fuzz the engine against itself (batch sizes, optimizations, rewrites) without the Lean oracle; add --fuzz for coverage-guided fuzzing", .filters = &.{ "fuzz.engine_fuzz.", "fuzz.csv_fuzz." } },
        .{ .suite = .integration, .step = "test-integration", .description = "Run DuckDB, solve, query, and differential integration tests" },
        .{ .suite = .docs, .step = "test-docs", .description = "Run every Mica snippet of the docs and the skill through the mica binary" },
        .{ .suite = .examples, .step = "test-examples", .description = "Build every example project with every profile and solve those with known optima through the mica binary" },
        .{ .suite = .benchmark, .step = "bench", .description = "Run the benchmarks (use -Doptimize=ReleaseFast; -Dbench-smoke for small inputs)" },
    };
    for (suites) |entry| {
        const module = b.createModule(.{
            .root_source_file = b.path("test/test_runner.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "mica", .module = mod }},
        });
        const suite_options = b.addOptions();
        suite_options.addOption(Suite, "suite", entry.suite);
        module.addOptions("test_suite", suite_options);
        module.addImport("test_options", test_options_module);
        module.addAnonymousImport("staffing_example", .{ .root_source_file = b.path("examples/staffing/src/model.mica") });
        switch (entry.suite) {
            .docs => {
                module.addOptions("mica_binary", binary);
                module.addAnonymousImport("mica_skill", .{ .root_source_file = b.path(".agents/skills/mica/SKILL.md") });
                module.addAnonymousImport("mica_docs", .{ .root_source_file = b.path("src/language/mica.md") });
                module.addAnonymousImport("mica_cheatsheet", .{ .root_source_file = b.path("src/language/mica_cheatsheet.md") });
            },
            .examples => module.addOptions("mica_binary", binary),
            // `syntax_fuzz.zig` generates from the grammar file, and checks
            // it against the docs' snippets.
            .fuzz => {
                module.addAnonymousImport("mica_ebnf", .{ .root_source_file = b.path("src/language/mica.ebnf") });
                module.addAnonymousImport("mica_skill", .{ .root_source_file = b.path(".agents/skills/mica/SKILL.md") });
                module.addAnonymousImport("mica_docs", .{ .root_source_file = b.path("src/language/mica.md") });
                module.addAnonymousImport("mica_cheatsheet", .{ .root_source_file = b.path("src/language/mica_cheatsheet.md") });
            },
            else => {},
        }
        const tests = b.addTest(.{ .root_module = module, .filters = if (filters.len == 0) entry.filters else filters });
        const run_tests = b.addRunArtifact(tests);
        // The examples suite reads examples/, which no build input covers, so it always runs.
        if (entry.suite == .examples) run_tests.has_side_effects = true;
        b.step(entry.step, entry.description).dependOn(&run_tests.step);
    }
}

const Suite = enum { fuzz, differential_fuzz, engine_fuzz, integration, docs, examples, benchmark };
