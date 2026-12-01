const std = @import("std");

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const options = b.addOptions();
    options.addOption(bool, "profiling_enabled", b.option(bool, "profiling_enabled", "Enable profiling") orelse false);
    options.addOption(bool, "profiling_page_faults", b.option(bool, "profiling_page_faults", "Collect per-span minor page faults") orelse false);
    const filters = b.option([]const []const u8, "test-filter", "Run tests matching a filter") orelse &.{};
    const test_options = b.addOptions();
    test_options.addOption(bool, "benchmark", for (filters) |filter| {
        if (std.mem.indexOf(u8, filter, "benchmark") != null) break true;
    } else false);
    const highs = b.dependency("highs", .{ .target = target, .optimize = .ReleaseFast }).artifact("highs");
    const mod = b.addModule("neon", .{
        .root_source_file = b.path("src/root.zig"),
        .target = target,
        .optimize = optimize,
        .link_libcpp = true,
    });
    mod.linkLibrary(highs);
    mod.addOptions("config", options);
    mod.addOptions("test_options", test_options);
    const bindings = b.addTranslateC(.{
        .root_source_file = b.path("src/c/bindings.h"),
        .target = target,
        .optimize = optimize,
    });
    bindings.addIncludePath(highs.getEmittedIncludeTree());
    mod.addImport("c", bindings.createModule());
    const exe = b.addExecutable(.{
        .name = "neon",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/main.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "neon", .module = mod }},
        }),
    });
    exe.root_module.addAnonymousImport("neon_skill", .{ .root_source_file = b.path(".agents/skills/neon/SKILL.md") });
    exe.root_module.addAnonymousImport("neon_docs", .{ .root_source_file = b.path("src/language/neon.md") });
    exe.root_module.addAnonymousImport("neon_cheatsheet", .{ .root_source_file = b.path("src/language/neon_cheatsheet.md") });
    b.installArtifact(exe);
    const run = b.addRunArtifact(exe);
    run.addPassthruArgs();
    b.step("run", "Run neon").dependOn(&run.step);
    const test_module = b.createModule(.{
        .root_source_file = b.path("src/test_runner.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    test_module.addOptions("config", options);
    test_module.addOptions("test_options", test_options);
    addTestSuite(b, test_module, .unit);
    test_module.addAnonymousImport("staffing_example", .{ .root_source_file = b.path("examples/staffing/src/model.neon") });
    const tests = b.addTest(.{ .root_module = test_module, .filters = filters });
    b.step("test", "Run compiler unit tests").dependOn(&b.addRunArtifact(tests).step);
    const fuzz_module = b.createModule(.{
        .root_source_file = b.path("src/test_runner.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    fuzz_module.addOptions("config", options);
    fuzz_module.addOptions("test_options", test_options);
    addTestSuite(b, fuzz_module, .fuzz);
    fuzz_module.addAnonymousImport("staffing_example", .{ .root_source_file = b.path("examples/staffing/src/model.neon") });
    const fuzz_tests = b.addTest(.{ .root_module = fuzz_module, .filters = if (filters.len == 0) &.{"fuzz neon"} else filters });
    b.step("test-fuzz", "Run Neon fuzz seeds; add --fuzz for coverage-guided fuzzing").dependOn(&b.addRunArtifact(fuzz_tests).step);
    const integration_test_module = b.createModule(.{
        .root_source_file = b.path("src/test_runner.zig"),
        .target = target,
        .optimize = optimize,
        .link_libcpp = true,
    });
    integration_test_module.addOptions("config", options);
    integration_test_module.addOptions("test_options", test_options);
    addTestSuite(b, integration_test_module, .integration);
    integration_test_module.addAnonymousImport("staffing_example", .{ .root_source_file = b.path("examples/staffing/src/model.neon") });
    integration_test_module.addImport("c", bindings.createModule());
    integration_test_module.linkLibrary(highs);
    const integration_tests = b.addTest(.{ .root_module = integration_test_module, .filters = filters });
    b.step("test-integration", "Run DuckDB connector, solve, query, and differential integration tests").dependOn(&b.addRunArtifact(integration_tests).step);
    const differential_fuzz_module = b.createModule(.{
        .root_source_file = b.path("src/test_runner.zig"),
        .target = target,
        .optimize = optimize,
        .link_libcpp = true,
    });
    differential_fuzz_module.addOptions("config", options);
    differential_fuzz_module.addOptions("test_options", test_options);
    addTestSuite(b, differential_fuzz_module, .differential_fuzz);
    differential_fuzz_module.addAnonymousImport("staffing_example", .{ .root_source_file = b.path("examples/staffing/src/model.neon") });
    differential_fuzz_module.addImport("c", bindings.createModule());
    differential_fuzz_module.linkLibrary(highs);
    // The suite's own files only: the files they import bring tests that
    // other suites already run.
    const differential_fuzz_tests = b.addTest(.{ .root_module = differential_fuzz_module, .filters = if (filters.len == 0) &.{ "testing.differential_fuzz.", "testing.grammar_fuzz.", "testing.oracle." } else filters });
    b.step("test-fuzz-differential", "Differentially fuzz the evaluator against the Lean oracle; add --fuzz for coverage-guided fuzzing").dependOn(&b.addRunArtifact(differential_fuzz_tests).step);
    const engine_fuzz_module = b.createModule(.{
        .root_source_file = b.path("src/test_runner.zig"),
        .target = target,
        .optimize = optimize,
        .link_libcpp = true,
    });
    engine_fuzz_module.addOptions("config", options);
    engine_fuzz_module.addOptions("test_options", test_options);
    addTestSuite(b, engine_fuzz_module, .engine_fuzz);
    engine_fuzz_module.addAnonymousImport("staffing_example", .{ .root_source_file = b.path("examples/staffing/src/model.neon") });
    engine_fuzz_module.addImport("c", bindings.createModule());
    engine_fuzz_module.linkLibrary(highs);
    const engine_fuzz_tests = b.addTest(.{ .root_module = engine_fuzz_module, .filters = if (filters.len == 0) &.{ "testing.engine_fuzz.", "testing.csv_fuzz." } else filters });
    b.step("test-fuzz-engine", "Fuzz the engine against itself (batch sizes, optimizations, rewrites) without the Lean oracle; add --fuzz for coverage-guided fuzzing").dependOn(&b.addRunArtifact(engine_fuzz_tests).step);
    const solver_test_module = b.createModule(.{
        .root_source_file = b.path("src/test_runner.zig"),
        .target = target,
        .optimize = optimize,
        .link_libcpp = true,
    });
    solver_test_module.addOptions("config", options);
    solver_test_module.addOptions("test_options", test_options);
    addTestSuite(b, solver_test_module, .solver);
    solver_test_module.addAnonymousImport("staffing_example", .{ .root_source_file = b.path("examples/staffing/src/model.neon") });
    solver_test_module.addImport("c", bindings.createModule());
    solver_test_module.linkLibrary(highs);
    const solver_tests = b.addTest(.{ .root_module = solver_test_module, .filters = filters });
    b.step("test-solver", "Run HiGHS lowering and solving tests").dependOn(&b.addRunArtifact(solver_tests).step);
    // Runs the snippets of the public docs through the built binary.
    const docs_test_module = b.createModule(.{
        .root_source_file = b.path("src/test_runner.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    addTestSuite(b, docs_test_module, .docs);
    const binary = b.addOptions();
    binary.addOptionPath("path", exe.getEmittedBin());
    docs_test_module.addOptions("neon_binary", binary);
    docs_test_module.addAnonymousImport("neon_skill", .{ .root_source_file = b.path(".agents/skills/neon/SKILL.md") });
    docs_test_module.addAnonymousImport("neon_docs", .{ .root_source_file = b.path("src/language/neon.md") });
    docs_test_module.addAnonymousImport("neon_cheatsheet", .{ .root_source_file = b.path("src/language/neon_cheatsheet.md") });
    const docs_tests = b.addTest(.{ .root_module = docs_test_module, .filters = filters });
    b.step("test-docs", "Run every Neon snippet of the docs and the skill through the neon binary").dependOn(&b.addRunArtifact(docs_tests).step);
    // Builds every example with every profile and solves those with known optima.
    const examples_test_module = b.createModule(.{
        .root_source_file = b.path("src/test_runner.zig"),
        .target = target,
        .optimize = optimize,
        .link_libc = true,
    });
    addTestSuite(b, examples_test_module, .examples);
    examples_test_module.addOptions("neon_binary", binary);
    const examples_tests = b.addTest(.{ .root_module = examples_test_module, .filters = filters });
    const run_examples = b.addRunArtifact(examples_tests);
    // It reads examples/, which no build input covers, so it always runs.
    run_examples.has_side_effects = true;
    b.step("test-examples", "Build every example project with every profile and solve those with known optima through the neon binary").dependOn(&run_examples.step);
}

fn addTestSuite(b: *std.Build, module: *std.Build.Module, suite: enum { unit, fuzz, integration, differential_fuzz, engine_fuzz, solver, docs, examples }) void {
    const options = b.addOptions();
    options.addOption(@TypeOf(suite), "suite", suite);
    module.addOptions("test_suite", options);
}
