// Adapted from rai-solver-service-refactor/deps/highs.
const std = @import("std");
const manifest: Manifest = @import("build.zig.zon");

/// The package's version is the upstream release: the version macros and the
/// release URL follow from it, so an upgrade changes `.version`, `.url` and
/// `.hash` in build.zig.zon and nothing here.
const Manifest = struct {
    name: @EnumLiteral(),
    version: []const u8,
    fingerprint: u64,
    paths: []const []const u8,
    dependencies: struct { highs: struct { url: []const u8, hash: []const u8 } },
};
const version = std.SemanticVersion.parse(manifest.version) catch unreachable;
const tag = "v" ++ manifest.version;
comptime {
    if (!std.mem.endsWith(u8, manifest.dependencies.highs.url, "/" ++ tag ++ ".tar.gz")) {
        @compileError("build.zig.zon: the HiGHS release URL does not name " ++ tag);
    }
}

pub fn build(b: *std.Build) void {
    const upstream = b.dependency("highs", .{});
    const config = b.addConfigHeader(.{
        .style = .{ .cmake = source(upstream, b, "highs/HConfig.h.in") },
        .include_path = "HConfig.h",
    }, .{
        .FAST_BUILD = {},
        .HIGHS_VERSION_MAJOR = @as(i64, @intCast(version.major)),
        .HIGHS_VERSION_MINOR = @as(i64, @intCast(version.minor)),
        .HIGHS_VERSION_PATCH = @as(i64, @intCast(version.patch)),
        .GITHASH = tag,
        .CMAKE_BUILD_TYPE = "Release",
        .CUPDLP_CPU = {},
        .HIGHS_HAVE_BUILTIN_CLZ = {},
    });
    const target = b.standardTargetOptions(.{});
    const wasi = target.result.os.tag == .wasi;
    const module = b.createModule(.{
        .target = target,
        .optimize = b.standardOptimizeOption(.{}),
        .link_libcpp = true,
        // On WASI, libc++ declares threads only to multi-threaded code. HiGHS
        // runs with one thread there; `wasi/threads_stub.cpp` defines what it
        // references, as the program links the libc++ without threads.
        .single_threaded = if (wasi) false else null,
    });
    module.addConfigHeader(config);
    // WASI: see the comments of the files in `wasi/`.
    const shim = b.root.joinString(b.allocator, "wasi/fstream_shim.h") catch @panic("OOM");
    const cxx_extra: []const []const u8 = if (wasi) &.{ "-include", shim } else &.{};
    if (wasi) {
        module.addCMacro("_WASI_EMULATED_SIGNAL", "");
        module.linkSystemLibrary("wasi-emulated-signal", .{});
        module.addCSourceFile(.{ .file = b.path("wasi/cxa_stubs.c") });
        module.addCSourceFile(.{ .file = b.path("wasi/threads_stub.cpp"), .flags = &.{"-std=c++17"} });
    }
    for ([_][]const u8{ "highs", "extern", "highs/ipm/ipx", "highs/ipm/basiclu/include", "highs/pdlp/cupdlp" }) |dir|
        module.addIncludePath(source(upstream, b, dir));
    for ([_][]const u8{
        "highs/interfaces", "highs/io",   "highs/lp_data",  "highs/mip",      "highs/model",
        "highs/parallel",   "highs/pdlp", "highs/presolve", "highs/qpsolver", "highs/simplex",
        "highs/util",       "highs/ipm",
    }) |dir| addSources(b, module, upstream, dir, ".cpp", cxx_extra);
    for ([_][]const u8{ "highs", "extern", "highs/ipm/hipo/ipm", "highs/ipm/hipo/factorhighs", "highs/ipm/hipo/auxiliary" }) |dir|
        addSources(b, module, upstream, dir, ".cpp", cxx_extra);
    addSources(b, module, upstream, "highs/ipm/ipx", ".cc", cxx_extra);
    addSources(b, module, upstream, "highs/pdlp/hipdlp", ".cc", cxx_extra);
    addSources(b, module, upstream, "highs/ipm/basiclu", ".c", &.{});
    addSources(b, module, upstream, "highs/pdlp/cupdlp", ".c", &.{});
    const lib = b.addLibrary(.{ .name = "highs", .linkage = .static, .root_module = module });
    lib.installHeader(source(upstream, b, "highs/interfaces/highs_c_api.h"), "highs_c_api.h");
    lib.installHeader(source(upstream, b, "highs/lp_data/HighsCallbackStruct.h"), "lp_data/HighsCallbackStruct.h");
    lib.installHeader(source(upstream, b, "highs/util/HighsInt.h"), "util/HighsInt.h");
    lib.installHeader(source(upstream, b, "highs/util/HighsType.h"), "util/HighsType.h");
    lib.installConfigHeader(config);
    b.installArtifact(lib);
    // THIRD_PARTY_NOTICES in the repository root reproduces the licenses of
    // all code compiled above: HiGHS, cuPDLP-C and pdqsort, all MIT or zlib.
    // HIPO and zlib are off, so METIS and QDLDL (Apache-2.0), AMD (BSD-3),
    // RCM and zstr are not compiled. Turning either on, or
    // upgrading HiGHS, means updating that file.
}

/// `extra` follows the flags of every file.
fn addSources(b: *std.Build, module: *std.Build.Module, upstream: *std.Build.Dependency, dir: []const u8, ext: []const u8, extra: []const []const u8) void {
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
    const flags: []const []const u8 = if (std.mem.eql(u8, ext, ".c")) &.{"-DNDEBUG"} else if (std.mem.eql(u8, dir, "extern"))
        &.{ "-std=c++17", "-DNDEBUG", "-DHIGHS_EXTRAS_VERSION=\"" ++ manifest.version ++ "\"" }
    else
        &.{ "-std=c++17", "-DNDEBUG" };
    module.addCSourceFiles(.{
        .root = source(upstream, b, dir),
        .files = files.items,
        .flags = std.mem.concat(b.allocator, []const u8, &.{ flags, extra }) catch @panic("OOM"),
    });
}

fn source(upstream: *std.Build.Dependency, b: *std.Build, path: []const u8) std.Build.LazyPath {
    _ = b;
    return upstream.path(path);
}
