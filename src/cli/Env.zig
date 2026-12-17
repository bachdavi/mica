//! What a command may touch: allocators, I/O, the directory it runs in, and
//! where it writes. `main.zig` makes one for the process; tests make one
//! for a temporary directory and capture what is written.
//!
//! Borrows everything; the arena lives for the whole command.
const std = @import("std");
const Env = @This();
const progress = @import("../diagnostics/progress.zig");

gpa: std.mem.Allocator,
/// Holds what a command allocates for its whole run.
arena: std.mem.Allocator,
io: std.Io,
/// The directory the command runs in: paths the user gives are relative to
/// it, and the project is found from it upward.
cwd: std.Io.Dir,
/// The absolute path of `cwd`, without symlinks.
cwd_path: []const u8,
/// Optional piped questions for an embedded CLI session.
input: ?*std.Io.Reader = null,
/// Standard output: what a command produces (outputs, listings, help).
out: *std.Io.Writer,
/// Standard error: diagnostics and run summaries.
err: *std.Io.Writer,
/// Diagnostics with ANSI colors.
color: bool = false,
home: ?[]const u8 = null,
plain_terminal: bool = false,
/// Draw live progress on standard error where the project turns it on
/// (`.progress` in mica.zon).
live_progress: bool = true,

/// A path the user gave, absolute: relative ones are relative to `cwd`.
/// Allocated in the arena unless it is absolute already.
pub fn userPath(self: *const Env, path: []const u8) ![]const u8 {
    if (std.fs.path.isAbsolute(path)) return path;
    return std.fs.path.resolveAlloc(self.arena, &.{ self.cwd_path, path });
}

/// The root of live progress on standard error when `enabled` and allowed,
/// installed as the parent of every `progress` scope; `.none` otherwise.
/// Pass it to `stopProgress` when the command finishes.
pub fn startProgress(self: *const Env, enabled: bool) std.Progress.Node {
    if (!enabled or !self.live_progress) return .none;
    const root = std.Progress.start(self.io, .{ .root_name = "mica" });
    progress.current = root;
    return root;
}

pub fn stopProgress(root: std.Progress.Node) void {
    progress.current = .none;
    root.end();
}
