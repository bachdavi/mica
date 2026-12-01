// Adapted from rai-solver-service-refactor/deps/highs.
const std = @import("std");

pub fn build(b: *std.Build) void {
    const upstream = b.dependency("highs", .{});
    const config = b.addConfigHeader(.{
        .style = .{ .cmake = source(upstream, b, "highs/HConfig.h.in") },
        .include_path = "HConfig.h",
    }, .{
        .FAST_BUILD = {},
        .HIGHS_VERSION_MAJOR = 1,
        .HIGHS_VERSION_MINOR = 15,
        .HIGHS_VERSION_PATCH = 1,
        .GITHASH = "v1.15.1",
        .CMAKE_BUILD_TYPE = "Release",
        .CUPDLP_CPU = {},
        .HIGHS_HAVE_BUILTIN_CLZ = {},
    });
    const module = b.createModule(.{
        .target = b.standardTargetOptions(.{}),
        .optimize = b.standardOptimizeOption(.{}),
        .link_libcpp = true,
    });
    module.addConfigHeader(config);
    for ([_][]const u8{ "highs", "extern", "highs/io/filereaderlp", "highs/ipm/ipx", "highs/ipm/basiclu/include", "highs/pdlp/cupdlp" }) |dir|
        module.addIncludePath(source(upstream, b, dir));
    for ([_][]const u8{
        "highs/interfaces", "highs/io",   "highs/lp_data",         "highs/mip",      "highs/model",
        "highs/parallel",   "highs/pdlp", "highs/presolve",        "highs/qpsolver", "highs/simplex",
        "highs/util",       "highs/ipm",  "highs/io/filereaderlp", "highs/test_kkt",
    }) |dir| addSources(b, module, upstream, dir, ".cpp");
    for ([_][]const u8{ "highs", "extern", "highs/ipm/hipo/ipm", "highs/ipm/hipo/factorhighs", "highs/ipm/hipo/auxiliary" }) |dir|
        addSources(b, module, upstream, dir, ".cpp");
    addSources(b, module, upstream, "highs/ipm/ipx", ".cc");
    addSources(b, module, upstream, "highs/pdlp/hipdlp", ".cc");
    addSources(b, module, upstream, "highs/ipm/basiclu", ".c");
    addSources(b, module, upstream, "highs/pdlp/cupdlp", ".c");
    const lib = b.addLibrary(.{ .name = "highs", .linkage = .static, .root_module = module });
    lib.installHeader(source(upstream, b, "highs/interfaces/highs_c_api.h"), "highs_c_api.h");
    lib.installHeader(source(upstream, b, "highs/lp_data/HighsCallbackStruct.h"), "lp_data/HighsCallbackStruct.h");
    lib.installHeader(source(upstream, b, "highs/util/HighsInt.h"), "util/HighsInt.h");
    lib.installConfigHeader(config);
    b.installArtifact(lib);
}

fn addSources(b: *std.Build, module: *std.Build.Module, upstream: *std.Build.Dependency, dir: []const u8, ext: []const u8) void {
    const io = b.graph.io;
    b.dependOnDirectoryContents(source(upstream, b, dir));
    var d = upstream.builder.root.openDir(io, dir, .{ .iterate = true }) catch @panic("missing HiGHS source directory");
    defer d.close(io);
    var files: std.ArrayList([]const u8) = .empty;
    var it = d.iterate();
    while (it.next(io) catch @panic("cannot enumerate HiGHS sources")) |entry| {
        if (entry.kind == .file and std.mem.endsWith(u8, entry.name, ext))
            files.append(b.allocator, b.dupe(entry.name)) catch @panic("OOM");
    }
    std.mem.sort([]const u8, files.items, {}, struct {
        fn less(_: void, a: []const u8, c: []const u8) bool {
            return std.mem.lessThan(u8, a, c);
        }
    }.less);
    module.addCSourceFiles(.{
        .root = source(upstream, b, dir),
        .files = files.items,
        .flags = if (std.mem.eql(u8, ext, ".c")) &.{"-DNDEBUG"} else if (std.mem.eql(u8, dir, "extern"))
            &.{ "-std=c++17", "-DNDEBUG", "-DHIGHS_EXTRAS_VERSION=\"1.15.1\"" }
        else
            &.{ "-std=c++17", "-DNDEBUG" },
    });
}

fn source(upstream: *std.Build.Dependency, b: *std.Build, path: []const u8) std.Build.LazyPath {
    _ = b;
    return upstream.path(path);
}
