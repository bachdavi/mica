//! Differential check across generations: the same revision in a long-lived
//! project and in an empty directory. Keep the history short for --fuzz.
//! CACHE_HISTORIES=100 zig build test-fuzz-engine -Doptimize=ReleaseFast -Dtest-filter='random cache edits'
const std = @import("std");
const mica = @import("mica");
const DB = mica.DatabaseFile;
const io = std.testing.io;
const gpa = std.testing.allocator;

const Revision = struct {
    edge: u8 = 3,
    start: u8 = 1,
    weight: u8 = 1,
    cap: u8 = 2,
    price: u8 = 3,
    extra: bool = false,
    split: bool = false,
    prefix: bool = false,

    fn edit(r: *Revision, byte: u8) void {
        const n = byte / 10;
        switch (byte % 10) {
            0 => r.edge = 3 + n % 5,
            1 => r.start = 1 + n % 2,
            2 => r.weight = 1 + n % 4,
            3 => r.cap = 1 + n % 9,
            4 => r.price = 1 + n % 6,
            5 => r.extra = !r.extra,
            6 => r.split = !r.split,
            7 => r.prefix = !r.prefix,
            8 => r.* = .{},
            9 => {}, // comment-only edit
            else => unreachable,
        }
    }

    fn run(r: Revision, dir: std.Io.Dir, step: usize) !DB {
        var arena = std.heap.ArenaAllocator.init(gpa);
        defer arena.deinit();
        const a = arena.allocator();
        try dir.writeFile(io, .{ .sub_path = "mica.zon", .data =
            \\.{ .model = "model.mica", .warm_start = false, .external = .{ .csv = .{ .{ .name = "edges", .path = "edges.csv" } } } }
        });
        try dir.writeFile(io, .{ .sub_path = "edges.csv", .data = try std.fmt.allocPrint(a, "a,b\n1,2\n2,{d}\n3,4\n", .{r.edge}) });
        const text = try std.fmt.allocPrint(a,
            \\// edit {d}
            \\{s}
            \\define edge(a: i64, b: i64) {{ @"csv://edges"(a, b) }}
            \\define reach(a: i64, b: i64) {{ (a, b) in edge or exists m {{ (a, m) in reach and (m, b) in edge }} }}
            \\define eligible(i: i64) {{ ({d}, i) in reach }}
            \\choose take(i in eligible) -> binary;
            \\choose y -> (v: continuous) {{ v >= 0.0 and v <= 10.0 }}
            \\define used -> f64 {{ {d}.0 * std::sum {{ take[i] for i in take }} }}
            \\require cap {{ used <= {d}.0 {s} }}
            \\require other {{ y <= 9.0 }}
            \\{s}
            \\maximize total {{ {d}.0 * used + y }}
        , .{
            step,                                   if (r.prefix) "choose z -> binary;" else "",                   r.start, r.weight, r.cap,
            if (r.extra) "and used >= 0.0" else "", if (r.split) "require split { y <= 2.0 or y >= 9.5 }" else "", r.price,
        });
        try dir.writeFile(io, .{ .sub_path = "model.mica", .data = text });
        var input = std.Io.Reader.fixed("");
        var out = std.Io.Writer.Allocating.init(a);
        var err = std.Io.Writer.Allocating.init(a);
        const env: mica.cli.Env = .{
            .gpa = gpa,
            .arena = a,
            .io = io,
            .cwd = dir,
            .cwd_path = try dir.realPathFileAlloc(io, ".", a),
            .input = &input,
            .out = &out.writer,
            .err = &err.writer,
            .live_progress = false,
        };
        if (try mica.cli.run(&env, &.{"run"}) != 0) {
            std.debug.print("{s}\n{s}\n", .{ text, err.written() });
            return error.RunFailed;
        }
        return DB.open(gpa, io, try dir.realPathFileAlloc(io, DB.path, a));
    }
};

fn compare(fresh: *const DB, cached: *const DB) !void {
    // Ignore solver telemetry and the choice among tied optimal assignments.
    // Compare logical cells, not file offsets, string IDs or block versions.
    for (fresh.entries) |*expected| {
        const name = expected.name;
        if (expected.fingerprint == null and !std.mem.eql(u8, name, "run") and !std.mem.eql(u8, name, "objective_value")) continue;
        errdefer std.debug.print("relation: {s}\n", .{name});
        const actual = cached.find(name) orelse {
            std.debug.print("missing from generation {d}\n", .{cached.id});
            return error.MissingRelation;
        };
        try std.testing.expectEqualDeep(expected.fingerprint, actual.fingerprint);
        try std.testing.expectEqualDeep(expected.schema, actual.schema);
        try std.testing.expectEqual(expected.rows, actual.rows);
        var left = try fresh.load(gpa, expected);
        defer left.deinit(gpa);
        var right = try cached.load(gpa, actual);
        defer right.deinit(gpa);
        for (0..left.row_count) |row| for (0..left.schema.len) |col|
            try std.testing.expectEqualDeep(left.value(row, col), right.value(row, col));
    }
    for (cached.entries) |entry| if (entry.fingerprint != null and fresh.find(entry.name) == null) return error.StaleRelation;
}

fn history(edits: []const u8) !void {
    var project = std.testing.tmpDir(.{});
    defer project.cleanup();
    var revision: Revision = .{};
    for (0..edits.len + 1) |step| {
        if (step != 0) revision.edit(edits[step - 1]);
        errdefer std.debug.print("cache edits: {any}, revision: {any}\n", .{ edits[0..step], revision });
        var clean = std.testing.tmpDir(.{});
        defer clean.cleanup();
        var fresh = try revision.run(clean.dir, step);
        defer fresh.deinit();
        var cached = try revision.run(project.dir, step);
        defer cached.deinit();
        try compare(&fresh, &cached);
        try std.testing.expectEqual(step + 1, cached.find("solution").?.version);
        if (step > 0 and edits[step - 1] % 10 == 9)
            try std.testing.expect(cached.find("coefficient").?.version < step + 1);
    }
}

fn target(_: void, smith: *std.testing.Smith) !void {
    var edits: [5]u8 = undefined;
    for (&edits) |*edit| edit.* = smith.value(u8);
    try history(&edits);
}

test "fuzz cache edits" {
    try std.testing.fuzz({}, target, .{});
}

test "cache edits across shared definitions, recursion, layout changes and reverts" {
    try history(&.{ 9, 12, 33, 5, 14, 8, 20, 11, 7, 6, 8 });
    // Restore the original edges after a layout edit. The eligible relation
    // hits the original catalog, which must also supply its pruned input reach.
    try history(&.{ 10, 7, 100 });
}

test "random cache edits" {
    const count = std.process.Environ.getAlloc(std.testing.environ, gpa, "CACHE_HISTORIES") catch |e| switch (e) {
        error.EnvironmentVariableMissing => return error.SkipZigTest,
        else => return e,
    };
    defer gpa.free(count);
    var prng = std.Random.DefaultPrng.init(0xCA_C4_E5);
    for (0..try std.fmt.parseInt(usize, count, 10)) |_| {
        var edits: [10]u8 = undefined;
        prng.random().bytes(&edits);
        try history(&edits);
    }
}
