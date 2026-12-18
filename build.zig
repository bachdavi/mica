const std = @import("std");
const manifest: Manifest = @import("build.zig.zon");

const Manifest = struct {
    name: @EnumLiteral(),
    version: []const u8,
    fingerprint: u64,
    minimum_zig_version: []const u8,
    dependencies: struct { highs: struct { path: []const u8 } },
    paths: []const []const u8,
};

pub fn build(b: *std.Build) void {
    const target = b.standardTargetOptions(.{});
    const optimize = b.standardOptimizeOption(.{});
    const options = b.addOptions();
    // The mica version, which `mica init` writes into a new mica.zon.
    options.addOption([]const u8, "version", manifest.version);
    var exit_code: u8 = undefined;
    const commit = b.runAllowFail(&.{ "git", "rev-parse", "--short", "HEAD" }, &exit_code, .ignore) catch "unknown";
    options.addOption([]const u8, "commit", std.mem.trim(u8, commit, " \r\n"));
    options.addOption(bool, "profiling_enabled", b.option(bool, "profiling_enabled", "Enable profiling") orelse false);
    options.addOption(bool, "profiling_page_faults", b.option(bool, "profiling_page_faults", "Collect per-span minor page faults") orelse false);
    const filters = b.option([]const []const u8, "test-filter", "Run tests matching a filter") orelse &.{};
    const bench_smoke = b.option(bool, "bench-smoke", "Run benchmarks with small inputs, as a quick check that they still work") orelse false;
    const tolerance = b.option(u32, "bench-tolerance", "Allowed slowdown for bench-check, in percent (default 25)") orelse 25;
    // Snapshot paths are relative to the root of the module that runs the test.
    const test_options = b.addOptions();
    test_options.addOption(bool, "benchmark", !bench_smoke);
    test_options.addOption([]const u8, "source_root", "test");
    const test_options_module = test_options.createModule();
    const unit_test_options = b.addOptions();
    unit_test_options.addOption(bool, "benchmark", false);
    unit_test_options.addOption([]const u8, "source_root", "src");
    const mod = b.addModule("mica", .{
        .root_source_file = b.path("src/root.zig"),
        .target = target,
        .optimize = optimize,
        .link_libcpp = true,
    });
    mod.addOptions("config", options);
    mod.addImport("test_options", test_options_module);
    linkHighs(b, mod);
    // The documentation `mica skill` and `mica docs` print (`cli/cli.zig`).
    addDocs(mod, b);
    const exe = b.addExecutable(.{
        .name = "mica",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/main.zig"),
            .target = target,
            .optimize = optimize,
            .imports = &.{.{ .name = "mica", .module = mod }},
        }),
    });
    b.installArtifact(exe);
    addSite(b, options, test_options_module);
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
    linkHighs(b, unit_test_module);
    addDocs(unit_test_module, b);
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
        .{ .suite = .engine_fuzz, .step = "test-fuzz-engine", .description = "Fuzz the engine against itself (evaluation, rewrites, cache edits) without the Lean oracle; add --fuzz for coverage-guided fuzzing", .filters = &.{ "fuzz.engine_fuzz.", "fuzz.csv_fuzz.", "fuzz.cache_fuzz." } },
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
        // openpty lives in libutil on Linux before glibc 2.34.
        if (entry.suite == .integration and target.result.os.tag == .linux and target.result.abi.isGnu())
            module.linkSystemLibrary("util", .{});
        switch (entry.suite) {
            .integration, .docs, .examples => module.addOptions("mica_binary", binary),
            // `syntax_fuzz.zig` generates from the grammar file, and checks
            // it against the docs' snippets (`mica.cli.docs`).
            .fuzz => module.addAnonymousImport("mica_ebnf", .{ .root_source_file = b.path("src/language/mica.ebnf") }),
            else => {},
        }
        const tests = b.addTest(.{ .root_module = module, .filters = if (filters.len == 0) entry.filters else filters });
        const run_tests = b.addRunArtifact(tests);
        // The examples suite reads examples/, which no build input covers, so it always runs.
        if (entry.suite == .examples or entry.suite == .benchmark) run_tests.has_side_effects = true;
        if (entry.suite == .benchmark) {
            const step = b.step("bench-check", "Check ReleaseFast benchmark snapshots (BENCH_UPDATE=1 to refresh)");
            if (bench_smoke or optimize != .fast) {
                step.dependOn(&b.addFail("bench-check requires -Doptimize=ReleaseFast and full inputs").step);
            } else {
                const check = b.addRunArtifact(tests);
                check.has_side_effects = true;
                check.setEnvironmentVariable("MICA_BENCH_TOLERANCE", b.fmt("{d}", .{tolerance}));
                step.dependOn(&check.step);
            }
        }
        b.step(entry.step, entry.description).dependOn(&run_tests.step);
    }
}

const Suite = enum { fuzz, differential_fuzz, engine_fuzz, integration, docs, examples, benchmark };

/// HiGHS, built for `module`'s target, and its C API as the import `c`.
fn linkHighs(b: *std.Build, module: *std.Build.Module) void {
    const target = module.resolved_target.?;
    const highs = b.dependency("highs", .{ .target = target, .optimize = .ReleaseFast }).artifact("highs");
    module.linkLibrary(highs);
    const bindings = b.addTranslateC(.{
        .root_source_file = b.path("src/c/bindings.h"),
        .target = target,
        .optimize = module.optimize.?,
    });
    bindings.addIncludePath(highs.getEmittedIncludeTree());
    module.addImport("c", bindings.createModule());
}

/// The examples the playground offers: one file each, with inline data.
const docs_examples = [_][]const u8{
    "first_model", "functions_and_domains", "production_plan", "machine_assignment", "controlling_binaries",
};
const project_examples = [_][]const u8{
    "staffing", "diet",              "network_flow",    "multi_commodity_network", "assembly_planning",
    "job_shop", "workshop_schedule", "shard_balancing", "travelling_salesman",
};

/// `zig build site` writes what the Zine site in `site/` needs besides its
/// own files: mica for the browser (`site/assets/mica.wasm`, wasm32-wasi,
/// single-threaded), the reference and cheat sheet as documentation pages
/// (by `site/docs_page.zig`), the examples
/// (`site/assets/examples/`) and the logo (from `assets/`). Then `zine` in `site/` serves it, and `zine
/// release` builds it.
fn addSite(b: *std.Build, options: *std.Build.Step.Options, test_options_module: *std.Build.Module) void {
    const target = b.resolveTargetQuery(.{ .cpu_arch = .wasm32, .os_tag = .wasi });
    const mod = b.createModule(.{
        .root_source_file = b.path("src/root.zig"),
        .target = target,
        .optimize = .ReleaseSmall,
        .link_libcpp = true,
    });
    mod.addOptions("config", options);
    mod.addImport("test_options", test_options_module);
    linkHighs(b, mod);
    addDocs(mod, b);
    const wasm = b.addExecutable(.{
        .name = "mica",
        .root_module = b.createModule(.{
            .root_source_file = b.path("src/main.zig"),
            .target = target,
            .optimize = .ReleaseSmall,
            .imports = &.{.{ .name = "mica", .module = mod }},
        }),
    });
    const docs_page = b.addExecutable(.{
        .name = "docs_page",
        .root_module = b.createModule(.{ .root_source_file = b.path("site/docs_page.zig"), .target = b.graph.host }),
    });
    const convert = b.addRunArtifact(docs_page);
    convert.addFileArg(b.path("src/language/mica.md"));
    convert.addFileArg(b.path("src/language/mica_cheatsheet.md"));
    const docs = convert.addOutputFileArg("docs.smd");
    const quick = convert.addOutputFileArg("quick.smd");
    const update = b.addUpdateSourceFiles();
    const bundle = b.addRunArtifact(b.addExecutable(.{
        .name = "playground_examples",
        .root_module = b.createModule(.{ .root_source_file = b.path("site/examples.zig"), .target = b.graph.host }),
    }));
    update.addCopyFileToSource(bundle.addOutputFileArg("examples.js"), "site/assets/examples.js");
    for (docs_examples) |name| {
        const file = b.fmt("{s}.mica", .{name});
        const model = convert.addOutputFileArg(file);
        bundle.addArg(name);
        bundle.addFileArg(model);
        update.addCopyFileToSource(model, b.fmt("site/assets/examples/{s}", .{file}));
    }
    update.addCopyFileToSource(wasm.getEmittedBin(), "site/assets/mica.wasm");
    update.addCopyFileToSource(docs, "site/content/docs.smd");
    update.addCopyFileToSource(quick, "site/content/quick.smd");
    update.addCopyFileToSource(b.path("assets/mica-icon-black.svg"), "site/assets/mica-icon.svg");
    update.addCopyFileToSource(b.path("assets/mica-180.png"), "site/assets/mica-180.png");
    for (project_examples) |name| {
        const model = b.path(b.fmt("examples/{s}/src/model.mica", .{name}));
        bundle.addArg(name);
        bundle.addFileArg(model);
        update.addCopyFileToSource(model, b.fmt("site/assets/examples/{s}.mica", .{name}));
    }
    var index: std.Io.Writer.Allocating = .init(b.allocator);
    std.json.Stringify.value(docs_examples ++ project_examples, .{}, &index.writer) catch @panic("OOM");
    update.addBytesToSource(index.written(), "site/assets/examples/index.json");
    b.step("site", "Write mica.wasm, the documentation page and the examples into the Zine site in site/").dependOn(&update.step);
    const playground = b.addSystemCommand(&.{ "node", "--test" });
    playground.addFileArg(b.path("test/playground.mjs"));
    playground.step.dependOn(&update.step);
    playground.has_side_effects = true;
    b.step("test-playground", "Run the playground worker and WASI examples in Node.js 22+").dependOn(&playground.step);
}

/// The agent skills and language references shipped in the binary.
fn addDocs(module: *std.Build.Module, b: *std.Build) void {
    module.addAnonymousImport("mica_skill", .{ .root_source_file = b.path(".agents/skills/mica/SKILL.md") });
    module.addAnonymousImport("explain_skill", .{ .root_source_file = b.path(".agents/skills/explain/SKILL.md") });
    module.addAnonymousImport("mica_docs", .{ .root_source_file = b.path("src/language/mica.md") });
    module.addAnonymousImport("mica_cheatsheet", .{ .root_source_file = b.path("src/language/mica_cheatsheet.md") });
}
