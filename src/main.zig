//! The `mica` binary: makes the command's `Env` for this process (standard
//! output and error, the working directory, colors) and exits with the
//! status of `cli.run`, which does the rest.
const std = @import("std");
const builtin = @import("builtin");
const mica = @import("mica");
const cli = mica.cli;

pub fn main(init: std.process.Init) !void {
    const status = try run(init);
    if (status != 0) std.process.exit(status);
}

fn run(init: std.process.Init) !u8 {
    const io = init.io;
    var out_buffer: [4096]u8 = undefined;
    // On a terminal, standard output shares the screen with live progress.
    var out: cli.Output = .init(.stdout(), io, &out_buffer, std.Io.File.stdout().isTty(io) catch false);
    // Without a buffer of its own: diagnostics reach the terminal line by
    // line as they are written, so a warning never ends up behind (or
    // inside) later stdout.
    var err: cli.Output = .init(.stderr(), io, &.{}, true);
    errdefer out.interface.flush() catch {};
    defer err.interface.flush() catch {};
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    // WASI has no real paths; its host preopens the working directory as `/`.
    const cwd_path = if (builtin.os.tag == .wasi) "/" else std.Io.Dir.cwd().realPathFileAlloc(io, ".", a) catch |e| {
        try err.interface.print("Could not resolve the current directory: {s}\n", .{@errorName(e)});
        return 1;
    };
    const env: cli.Env = .{
        .gpa = init.gpa,
        .arena = a,
        .io = io,
        .cwd = .cwd(),
        .cwd_path = cwd_path,
        .home = init.environ_map.get("HOME"),
        .plain_terminal = std.mem.eql(u8, init.environ_map.get("TERM") orelse "", "dumb"),
        .out = &out.interface,
        .err = &err.interface,
        .color = (std.Io.File.stderr().isTty(io) catch false) and !std.process.Environ.containsConstant(init.minimal.environ, "NO_COLOR"),
    };
    const status = try cli.run(&env, args[1..]);
    try out.interface.flush();
    return status;
}
