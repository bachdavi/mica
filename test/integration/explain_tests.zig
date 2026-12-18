//! Exercise the saved-run interface as a client: one session, many questions.
//! Discover declarations from the saved syntax independently of the query
//! catalog (which can itself be missing a declaration).
const std = @import("std");
const mica = @import("mica");
const Ast = mica.Ast;
const Text = []const u8;
const Allocator = std.mem.Allocator;
const Targets = std.StringArrayHashMapUnmanaged(?f64);

fn declarations(a: Allocator, tree: *const Ast, nodes: []const Ast.Node.Index, prefix: Text, targets: *Targets) !void {
    for (nodes) |id| switch (tree.nodeTag(id)) {
        .module_decl => {
            const m = tree.nodeData(id).module_decl;
            try declarations(a, tree, tree.span(m.declarations), try std.mem.concat(a, u8, &.{ prefix, tree.getNodeSource(m.name), "::" }), targets);
        },
        .definition, .entity_decl, .choose_decl, .require_decl, .expect_decl, .minimize_decl, .maximize_decl, .output_decl => {
            const name = tree.getNodeSource(tree.nodeData(id).definition.name);
            try targets.put(a, try std.mem.concat(a, u8, &.{ prefix, name }), null);
        },
        else => {},
    };
}

const Reply = struct {
    target: Text,
    run: u64,
    @"error": ?Text = null,
    nodes: []const struct { kind: Text, label: Text, value: ?f64 = null } = &.{},
};

fn invoke(a: Allocator, dir: std.Io.Dir, args: []const Text, questions: Text) !Text {
    var input = std.Io.Reader.fixed(questions);
    var out: std.Io.Writer.Allocating = .init(a);
    var err: std.Io.Writer.Allocating = .init(a);
    const env: mica.cli.Env = .{
        .gpa = std.testing.allocator,
        .arena = a,
        .io = std.testing.io,
        .cwd = dir,
        .cwd_path = try dir.realPathFileAlloc(std.testing.io, ".", a),
        .input = &input,
        .out = &out.writer,
        .err = &err.writer,
        .live_progress = false,
    };
    if (try mica.cli.run(&env, args) != 0) {
        std.debug.print("{s}\n", .{err.written()});
        return error.CommandFailed;
    }
    return out.written();
}

pub fn checkSaved(dir: std.Io.Dir, project: Text) !void {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const io = std.testing.io;
    var db = try mica.DatabaseFile.open(std.testing.allocator, io, try dir.realPathFileAlloc(io, mica.DatabaseFile.path, a));
    defer db.deinit();
    const tree = try Ast.parse(a, db.model);
    try std.testing.expectEqual(0, tree.errors.items.len);
    var targets: Targets = .empty;
    try declarations(a, &tree, tree.rootDecls(), "", &targets);
    try std.testing.expect(targets.count() != 0);
    var loaded = try mica.run_results.fromSnapshot(std.testing.allocator, &db);
    defer loaded.deinit();
    const r = &loaded.results;
    for (r.model.variables) |variable| {
        if (variable.origin != .decision) continue;
        const key = try mica.cli.explain.label(a, variable);
        try targets.put(a, key, if (r.has_primal) r.values[variable.id] else null);
    }
    for (r.model.roots) |root| {
        const key = try mica.cli.explain.label(a, root);
        if (!targets.contains(key)) try targets.put(a, key, null);
    }
    if (r.selected) |id| try targets.put(a, r.model.roots[@backingInt(id)].name, r.objective);
    if (!r.has_primal) try targets.put(a, "infeasibility", null);
    var input: std.Io.Writer.Allocating = .init(a);
    for (targets.keys()) |target| try input.writer.print("{s}\n", .{target});
    const output = try invoke(a, dir, &.{ "explain", "--jsonl", "--limit", "3" }, input.written());
    var lines = std.mem.tokenizeScalar(u8, output, '\n');
    var failures: usize = 0;
    for (targets.keys(), targets.values()) |target, expected| {
        const line = lines.next() orelse return error.MissingReply;
        const reply = try std.json.parseFromSliceLeaky(Reply, a, line, .{ .ignore_unknown_fields = true });
        try std.testing.expectEqualStrings(target, reply.target);
        try std.testing.expectEqual(db.id, reply.run);
        if (reply.@"error" != null or reply.nodes.len == 0 or reply.nodes[0].label.len == 0) {
            std.debug.print("{s}: {s}: {s}\n", .{ project, target, reply.@"error" orelse "empty answer" });
            failures += 1;
            continue;
        }
        if (expected) |value| {
            errdefer std.debug.print("{s}: {s}: {s}\n", .{ project, target, line });
            try std.testing.expectApproxEqAbs(value, reply.nodes[0].value orelse return error.MissingValue, 1e-7);
        }
    }
    try std.testing.expect(lines.next() == null);
    try std.testing.expectEqual(0, failures);
}

test "diagnostic skills install locally with an OpenCode command" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    const expected = try invoke(a, tmp.dir, &.{ "skill", "explain" }, "");
    for ([_]Text{ "opencode", "claude", "codex" }, [_]Text{ ".opencode", ".claude", ".agents" }) |agent, dir| {
        _ = try invoke(a, tmp.dir, &.{ "skill", "explain", "--install", "--local", "--agent", agent }, "");
        const path = try std.fs.path.join(a, &.{ dir, "skills/explain/SKILL.md" });
        try std.testing.expectEqualStrings(expected, try tmp.dir.readFileAlloc(std.testing.io, path, a, .unlimited));
    }
    const prompt = try tmp.dir.readFileAlloc(std.testing.io, ".opencode/commands/explain.md", a, .unlimited);
    try std.testing.expect(std.mem.indexOf(u8, prompt, "$ARGUMENTS") != null);
}

test "diagnostic verification counts survive an optimal solve that ignored a tiny coefficient" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(std.testing.io, .{ .sub_path = "mica.zon", .data = ".{ .model = \"model.mica\", .solver = .highs }" });
    try tmp.dir.writeFile(std.testing.io, .{ .sub_path = "model.mica", .data =
        \\choose x -> (v: continuous) { v >= 0.0 and v <= 1000000000.0 }
        \\require small { 0.0000000001 * x <= 0.01 }
        \\maximize z { x }
    });
    _ = try invoke(a, tmp.dir, &.{"run"}, "");
    const overview = try invoke(a, tmp.dir, &.{"query"}, "");
    try std.testing.expect(std.mem.indexOf(u8, overview, "Status: optimal") != null);
    try std.testing.expect(std.mem.indexOf(u8, overview, "verification_violations 1") != null);
    const failures = try invoke(a, tmp.dir, &.{ "query", "--csv", "solution::verificationFailures" }, "");
    try std.testing.expectEqual(2, std.mem.countScalar(u8, failures, '\n'));
    try std.testing.expect(std.mem.indexOf(u8, failures, "constraint,small") != null);
    const warnings = try invoke(a, tmp.dir, &.{ "query", "--csv", "solution::solverWarnings" }, "");
    try std.testing.expect(std.mem.indexOf(u8, warnings, "coefficient_range") != null);
}

test "diagnostic warnings survive log removal and binary controls navigate both ways" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(std.testing.io, .{ .sub_path = "mica.zon", .data = ".{ .model = \"model.mica\", .solver = .highs }" });
    try tmp.dir.writeFile(std.testing.io, .{ .sub_path = "model.mica", .data =
        \\choose x -> (v: continuous) { v >= 0.0 and v <= 1000000000.0 }
        \\choose b -> binary;
        \\require large { 10000000000.0 * x + b <= 10000000000.0 }
        \\require link { b >= 1 or x <= 0.0 }
        \\maximize z { x }
    });
    try std.testing.expectEqualStrings("", try invoke(a, tmp.dir, &.{"run"}, ""));
    try tmp.dir.deleteFile(std.testing.io, ".mica/runs/1/highs.log");
    const warnings = try invoke(a, tmp.dir, &.{ "query", "solution::solverWarnings" }, "");
    try std.testing.expect(std.mem.indexOf(u8, warnings, "large bounds") != null);
    const decision = try invoke(a, tmp.dir, &.{ "explain", "b" }, "");
    try std.testing.expect(std.mem.indexOf(u8, decision, "controls") != null);
    const requirement = try invoke(a, tmp.dir, &.{ "explain", "link" }, "");
    try std.testing.expect(std.mem.indexOf(u8, requirement, "active at 1") != null);
    try std.testing.expect(std.mem.indexOf(u8, requirement, "inactive") != null);
    const indicators = try invoke(a, tmp.dir, &.{ "query", "--csv", "solution::indicators" }, "");
    try std.testing.expect(std.mem.indexOf(u8, indicators, "decision") != null);
}

test "explain every declaration and instance, including constants, after a bad question" {
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const a = arena.allocator();
    try tmp.dir.writeFile(std.testing.io, .{ .sub_path = "mica.zon", .data = ".{ .model = \"model.mica\" }" });
    try tmp.dir.writeFile(std.testing.io, .{ .sub_path = "model.mica", .data =
        \\module source {
        \\    let weekDays = 7;
        \\    let fortnight: i64 = weekDays * 2;
        \\    define day { 1; 2 }
        \\}
        \\module plan {
        \\    choose work(i in source::day) -> binary;
        \\    require cap { work[1] + work[2] <= 1 }
        \\    maximize total { work[1] + work[2] }
        \\}
    });
    _ = try invoke(a, tmp.dir, &.{"run"}, "");
    try tmp.dir.deleteFile(std.testing.io, "model.mica");
    try checkSaved(tmp.dir, "constants");
    const output = try invoke(a, tmp.dir, &.{ "explain", "--jsonl" }, "weekDays\nsource::weekDays\nplan::work[\nsource::fortnight\n");
    var lines = std.mem.tokenizeScalar(u8, output, '\n');
    for ([_]?f64{ null, 7, null, 14 }) |expected| {
        const reply = try std.json.parseFromSliceLeaky(Reply, a, lines.next() orelse return error.MissingReply, .{ .ignore_unknown_fields = true });
        if (expected) |value| try std.testing.expectEqual(value, reply.nodes[0].value.?) else try std.testing.expect(reply.@"error" != null);
    }
    try std.testing.expect(lines.next() == null);
    const values = try invoke(a, tmp.dir, &.{ "query", "--csv", "source::weekDays" }, "");
    try std.testing.expectEqualStrings("value\n7\n", values);
}
