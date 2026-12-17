//! Drive the built binary through a pseudo-terminal, including raw mode,
//! editor redraws, history and the handoff to the query/explain engine.
const std = @import("std");
const builtin = @import("builtin");
const mica_binary = @import("mica_binary");
const testing = std.testing;
const io = testing.io;
const File = std.Io.File;
const Text = []const u8;

extern "c" fn openpty(master: *c_int, slave: *c_int, name: ?[*]u8, term: ?*const std.posix.termios, size: ?*const std.posix.winsize) c_int;

// Bracketed paste is enabled once per input, not on every repaint. Waiting
// for the prompt text alone could mistake a redraw for a completed command.
const ready = "\x1b[?2004h";
const submitted = "\x1b[?2004l";

const Terminal = struct {
    tmp: testing.TmpDir,
    master: File,
    slave: File,
    original: std.posix.termios,
    child: ?std.process.Child = null,
    buffer: std.ArrayList(u8) = .empty,

    fn init() !Terminal {
        var tmp = testing.tmpDir(.{});
        errdefer tmp.cleanup();
        try tmp.dir.writeFile(io, .{ .sub_path = "mica.zon", .data = ".{ .model = \"model.mica\" }" });
        try tmp.dir.writeFile(io, .{ .sub_path = "model.mica", .data =
            \\module plan {
            \\    define price -> i64 { 2 }
            \\    use std::sum;
            \\    define products { 1; 2 }
            \\    choose make(i in products) -> binary;
            \\    require hours { sum { make[i] for i in products } <= 1 }
            \\}
            \\module data { define price -> i64 { 1 } }
        });
        const binary = try std.Io.Dir.cwd().realPathFileAlloc(io, mica_binary.path, testing.allocator);
        defer testing.allocator.free(binary);
        const run = try std.process.run(testing.allocator, io, .{ .argv = &.{ binary, "run" }, .cwd = .{ .dir = tmp.dir } });
        defer testing.allocator.free(run.stdout);
        defer testing.allocator.free(run.stderr);
        if (!run.term.success()) {
            std.debug.print("{s}\n", .{run.stderr});
            return error.SolveFailed;
        }
        var master: File = .{ .handle = undefined, .flags = .{ .nonblocking = false } };
        var slave: File = .{ .handle = undefined, .flags = .{ .nonblocking = false } };
        const size: std.posix.winsize = .{ .row = 24, .col = 80, .xpixel = 0, .ypixel = 0 };
        if (openpty(&master.handle, &slave.handle, null, null, &size) != 0) return error.OpenPtyFailed;
        errdefer master.close(io);
        errdefer slave.close(io);
        return .{ .tmp = tmp, .master = master, .slave = slave, .original = try std.posix.tcgetattr(slave.handle) };
    }

    fn deinit(t: *Terminal) void {
        if (t.child) |*child| child.kill(io);
        t.master.close(io);
        t.slave.close(io);
        t.buffer.deinit(testing.allocator);
        t.tmp.cleanup();
    }

    fn start(t: *Terminal, command: Text, color: bool) !void {
        var arena = std.heap.ArenaAllocator.init(testing.allocator);
        defer arena.deinit();
        const a = arena.allocator();
        const binary = try std.Io.Dir.cwd().realPathFileAlloc(io, mica_binary.path, a);
        var env = std.process.Environ.Map.init(a);
        try env.put("HOME", try t.tmp.dir.realPathFileAlloc(io, ".", a));
        try env.put("TERM", "xterm-256color");
        if (!color) try env.put("NO_COLOR", "1");
        t.child = try std.process.spawn(io, .{
            .argv = &.{ binary, command },
            .cwd = .{ .dir = t.tmp.dir },
            .environ_map = &env,
            .stdin = .{ .file = t.slave },
            .stdout = .{ .file = t.slave },
            .stderr = .{ .file = t.slave },
        });
        try t.send("", ready);
    }

    fn stop(t: *Terminal) !void {
        try t.send("\x04", submitted);
        try testing.expect((try t.child.?.wait(io)).success());
        t.child = null;
        var restored = try std.posix.tcgetattr(t.slave.handle);
        // Darwin sets PENDIN when switching back to canonical input.
        if (builtin.os.tag == .macos) restored.lflag.PENDIN = t.original.lflag.PENDIN;
        try testing.expectEqualDeep(t.original, restored);
    }

    fn send(t: *Terminal, keys: Text, until: Text) !void {
        t.buffer.clearRetainingCapacity();
        if (keys.len != 0) try t.master.writeStreamingAll(io, keys);
        const started: std.Io.Timestamp = .now(io, .awake);
        var fds = [_]std.posix.pollfd{.{ .fd = t.master.handle, .events = std.posix.POLL.IN, .revents = 0 }};
        while (std.mem.indexOf(u8, t.buffer.items, until) == null) {
            const remaining = 5000 - started.untilNow(io, .awake).toMilliseconds();
            if (remaining <= 0 or try std.posix.poll(&fds, @intCast(remaining)) == 0) {
                std.debug.print("Timed out after keys {s}: {s}\n", .{ keys, t.buffer.items });
                return error.TerminalTimeout;
            }
            var bytes: [4096]u8 = undefined;
            const n = try t.master.readStreaming(io, &.{&bytes});
            if (n == 0) return error.EndOfStream;
            try t.buffer.appendSlice(testing.allocator, bytes[0..n]);
        }
    }

    fn expect(t: *Terminal, part: Text) !void {
        if (std.mem.indexOf(u8, t.buffer.items, part) == null) {
            std.debug.print("Expected {s} in terminal output:\n{s}\n", .{ part, t.buffer.items });
            return error.MissingOutput;
        }
    }

    fn enter(t: *Terminal, comptime keys: Text, expected: Text) !void {
        try t.send(keys ++ "\r", ready);
        try t.expect(expected);
    }
};

/// Exercise the same generated questions through the standalone command
/// and the editor. Only compare answers after the editor has stopped echoing.
/// Increase REPL_CASES for a campaign; REPL_SEED replays its input stream.
fn fuzzSetting(comptime key: Text, fallback: usize) !usize {
    const text = std.process.Environ.getAlloc(testing.environ, testing.allocator, key) catch |e| switch (e) {
        error.EnvironmentVariableMissing => return fallback,
        else => return e,
    };
    defer testing.allocator.free(text);
    return std.fmt.parseInt(usize, text, 10);
}

fn compareAnswer(t: *Terminal, a: std.mem.Allocator, binary: Text, command: Text, text: Text, keys: Text, expected: ?Text, flag: bool) !void {
    errdefer std.debug.print("mica {s} '{s}' keys={any}\n", .{ command, text, keys });
    const result = try std.process.run(a, io, .{
        .argv = if (flag and std.mem.eql(u8, command, "query")) &.{ binary, command, "--expr", text } else &.{ binary, command, text },
        .cwd = .{ .dir = t.tmp.dir },
        .timeout = .{ .duration = .{ .raw = .fromSeconds(5), .clock = .awake } },
    });
    errdefer std.debug.print("stdout: {s}\nstderr: {s}\n", .{ result.stdout, result.stderr });
    try t.send(keys, ready);
    const begin = std.mem.indexOf(u8, t.buffer.items, submitted) orelse return error.NoSubmission;
    const reply = t.buffer.items[begin + submitted.len ..];
    if (expected) |answer| {
        try testing.expect(result.term.success());
        try testing.expect(std.mem.indexOf(u8, result.stdout, answer) != null);
        const lines = try std.mem.replaceOwned(u8, a, result.stdout, "\n", "\r\n");
        try testing.expect(std.mem.indexOf(u8, reply, lines) != null);
    } else {
        try testing.expect(result.term == .exited and result.term.exited == 1);
        try testing.expect(std.mem.indexOf(u8, result.stderr, "error:") != null);
        try testing.expect(std.mem.indexOf(u8, reply, "error:") != null);
    }
}

test "fuzz REPL and one-shot query and explain" {
    const seed = try fuzzSetting("REPL_SEED", 20261217);
    const cases = try fuzzSetting("REPL_CASES", 4);
    var t = try Terminal.init();
    defer t.deinit();
    const binary = try std.Io.Dir.cwd().realPathFileAlloc(io, mica_binary.path, testing.allocator);
    defer testing.allocator.free(binary);
    for ([_]Text{ "query", "explain" }) |command| {
        const query = std.mem.eql(u8, command, "query");
        var prng = std.Random.DefaultPrng.init(seed);
        const random = prng.random();
        try t.start(command, false);
        for (0..cases) |i| {
            errdefer std.debug.print("REPL_SEED={d} case {d}\n", .{ seed, i });
            var arena = std.heap.ArenaAllocator.init(testing.allocator);
            defer arena.deinit();
            const a = arena.allocator();
            const fmt = std.fmt.allocPrint;
            const x = random.uintLessThan(usize, 100);
            const y = random.uintLessThan(usize, 9) + 1;
            const prefix: Text = if (query) "model::" else "";
            const price = try fmt(a, "{s}plan::price", .{prefix});
            const products = try fmt(a, "{s}plan::products", .{prefix});
            const bad = switch (random.uintLessThan(u8, 4)) {
                0 => try fmt(a, "{s} + missing{d}", .{ price, x }),
                1 => try fmt(a, "{s}plan::make[\"bad{d}\"]", .{ prefix, y }),
                2 => try fmt(a, "{d} + * {d}", .{ x, y }),
                else => try fmt(a, "({d} + {d}) ]", .{ x, y }),
            };
            try compareAnswer(&t, a, binary, command, bad, try fmt(a, "{s}\r", .{bad}), null, random.boolean());
            const expr, const value = switch (random.uintLessThan(u8, 4)) {
                0 => .{ try fmt(a, "({s} + {d}) * {d}", .{ price, x, y }), (2 + x) * y },
                1 => .{ try fmt(a, "std::sum {{ i * {d} for i in {s} }}", .{ y, products }), 3 * y },
                2 => .{ try fmt(a, "if {d} in {s} {{ {s} }} else {{ {d} }}", .{ y, products, price, x }), if (y <= 2) @as(usize, 2) else x },
                else => .{ try fmt(a, "{d} + {d} * ({s} + 1)", .{ x, y, price }), x + y * 3 },
            };
            const split = random.uintLessThan(usize, expr.len);
            const keys = switch (random.uintLessThan(u8, 4)) {
                0 => try fmt(a, "\x1b[200~{s}\x1b[201~\r", .{expr}),
                1 => try fmt(a, "{s}x\x7f{s}\r", .{ expr[0..split], expr[split..] }),
                2 => try fmt(a, "{s}\x01x\x7f\x05\r", .{expr}),
                else => try fmt(a, "discard\x15{s}\r", .{expr}),
            };
            const answer = if (query) try fmt(a, "\n{d}\n", .{value}) else try fmt(a, "value {s} = {d}\n", .{ expr, value });
            try compareAnswer(&t, a, binary, command, expr, keys, answer, random.boolean());
            if (query) {
                const projection = try fmt(a, "for i in 0..{d} {{ i, n: i * {d} }}", .{ x + 2, y });
                try compareAnswer(&t, a, binary, command, projection, try fmt(a, "{s}\r", .{projection}), try fmt(a, "({d} rows)", .{x + 2}), random.boolean());
            }
        }
        try t.stop();
    }
}

test "explain REPL completion, cancellation and error recovery" {
    var t = try Terminal.init();
    defer t.deinit();
    try t.start("explain", false);
    try t.send("pri\t", "data::price");
    try t.expect("plan::price");
    try t.send("\x03", ready);
    try t.enter("hours", "not in scope");
    try t.enter("hou\t", "requirement plan::hours");
    try t.expect("require hours");
    try t.enter("\x1b[A", "requirement plan::hours");
    try t.stop();
}

test "explain REPL highlights saved source and leaves input plain" {
    var t = try Terminal.init();
    defer t.deinit();
    try t.start("explain", true);
    try t.enter("plan::hours", "explain> \x1b[0mplan::hours");
    inline for (.{ "hours", "sum", "make" }) |name| try t.expect("\x1b[34m" ++ name);
    try t.expect("\x1b[0mi\x1b");
    try t.stop();
}

test "query REPL tables and programs" {
    var t = try Terminal.init();
    defer t.deinit();
    try t.start("query", false);
    try t.expect("Status: optimal");
    try t.enter("model::plan::pri\t", "model::plan::price:");
    try t.enter(":describe plan::price", "rows: 1");
    try t.enter(":list model::plan::price", "plan::price(value: i64)");
    try t.enter("output r { v: missing }", "error:");
    try t.enter("define doubled -> i64 { model::plan::price * 2 }", "Defined doubled");
    try t.enter("output r {\rv: doubled\r}", "\n4\r\n");
    try t.enter("doub\t", "\n4\r\n");
    try t.enter("doubled + 1", "\n5\r\n");
    try t.enter(":show", "define doubled");
    try t.enter(":reset", "Cleared session definitions");
    try t.enter("output r { v: doubled }", "error:");
    try t.enter("solution::status", "optimal");
    try t.stop();
}

test "query REPL lazy definitions and transactional replacement" {
    var t = try Terminal.init();
    defer t.deinit();
    try t.start("query", false);
    try t.enter("define xs {\r1; 2\r}", "Defined xs");
    try t.enter("define total -> i64 { std::sum { x for x in xs } }", "Defined total");
    try t.enter("total", "\n3\r\n");
    try t.enter("define xs { 3; 4 }", "Defined xs");
    try t.enter("total", "\n7\r\n");
    try t.enter("define xs { \"abc\"; \"def\" }", "error:");
    try t.enter("std::sum {\rx for x in xs\r}", "\n7\r\n");
    try t.enter("xs", "2 rows");
    try t.enter("let factor = 3;", "Defined factor");
    try t.enter("factor * total", "\n21\r\n");
    try t.stop();
}

test "query REPL evaluates values, formulas and projections without output declarations" {
    var t = try Terminal.init();
    defer t.deinit();
    try t.start("query", false);
    try t.enter("4", "\n4\r\n");
    try t.enter("for i in 1..3 { i, square: i * i }", "square");
    try t.expect("rows)");
    try t.enter("model::plan::price * 5", "\n10\r\n");
    try t.enter("2 in model::plan::products", "\ntrue\r\n");
    try t.enter("model::plan::price > 3", "\nfalse\r\n");
    try t.enter("for i in model::plan::products { i, square: i * i }", "2 rows");
    try t.expect("square");
    try t.enter("define xs { 1; 3 }", "Defined xs");
    try t.enter("for x in xs\rwhere x > 1 {\rresult: x * 3\r}", "\n9\r\n");
    try t.enter("for x in xs { v: missing }", "query:1:18: error:");
    try t.enter("for i in 0..3 { i, n: 6 / i }", "1 row of 'result'");
    try t.enter("std::sum { x for x in xs }", "\n4\r\n");
    try t.stop();
}

test "query REPL highlights pasted programs" {
    var t = try Terminal.init();
    defer t.deinit();
    try t.start("query", true);
    try t.enter("\x1b[200~output r {\n v: model::plan::price\n}\x1b[201~", "\n2\r\n");
    try t.expect("\x1b[35moutput");
    try t.expect("\x1b[34mprice");
    try t.stop();
}

test "explain REPL multiline paste and persistent history" {
    var t = try Terminal.init();
    defer t.deinit();
    try t.start("explain", false);
    try t.enter("1 +\r2", "Run ");
    try t.send("\x1b[200~plan::price +\r\n3\x1b[201~", "         3");
    try testing.expect(std.mem.indexOf(u8, t.buffer.items, ready) == null);
    try t.enter("", "Run ");
    try t.stop();
    const history = try t.tmp.dir.readFileAlloc(io, ".mica/explain.history", testing.allocator, .limited(4096));
    defer testing.allocator.free(history);
    try testing.expect(std.mem.endsWith(u8, history, "\"plan::price +\\n3\"\n"));
    try t.start("explain", false);
    try t.enter("\x12price\r", "Run ");
    try t.stop();
}
