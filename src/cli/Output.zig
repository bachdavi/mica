//! Standard output or error.
//!
//! Once its reader closes the pipe (`mica build run | head`), what is
//! written is discarded instead of failing the command: a run still
//! completes and is saved as it would be otherwise, and the exit status is
//! the command's own.
//!
//! With `lines`, it writes whole lines, each under the standard error lock
//! that live progress (`std.Progress`) draws under: progress is cleared
//! first and redrawn below, never inside a line.
const std = @import("std");
const assert = std.debug.assert;
const Output = @This();
const snaptest = @import("../testing/snaptest.zig");

/// Unbuffered; `interface` buffers.
file: std.Io.File.Writer,
lines: bool,
closed: bool = false,
/// With `lines`: the start of a line not yet ended. A longer line is
/// written in parts.
pending: [4096]u8 = undefined,
pending_len: usize = 0,
interface: std.Io.Writer,

pub fn init(file: std.Io.File, io: std.Io, buffer: []u8, lines: bool) Output {
    return .{
        .file = file.writerStreaming(io, &.{}),
        .lines = lines,
        .interface = .{ .buffer = buffer, .vtable = &.{ .drain = drain, .flush = flush } },
    };
}

fn drain(w: *std.Io.Writer, data: []const []const u8, splat: usize) std.Io.Writer.Error!usize {
    assert(data.len != 0);
    const self: *Output = @alignCast(@fieldParentPtr("interface", w));
    const buffered = w.buffered();
    w.end = 0;
    if (!self.closed) self.write(buffered, data, splat) catch try self.close();
    return std.Io.Writer.countSplat(data, splat);
}

fn flush(w: *std.Io.Writer) std.Io.Writer.Error!void {
    const self: *Output = @alignCast(@fieldParentPtr("interface", w));
    _ = try drain(w, &.{""}, 1);
    if (self.closed or self.pending_len == 0) return;
    self.writeLocked(&.{self.pending[0..self.pending_len]}) catch try self.close();
    self.pending_len = 0;
}

/// After a failed write: a closed pipe discards what follows; any other
/// error fails.
fn close(self: *Output) std.Io.Writer.Error!void {
    if ((self.file.err orelse return error.WriteFailed) != error.BrokenPipe) return error.WriteFailed;
    self.closed = true;
    self.pending_len = 0;
}

fn write(self: *Output, buffered: []const u8, data: []const []const u8, splat: usize) std.Io.Writer.Error!void {
    const last = data[data.len - 1];
    if (!self.lines) {
        const file = &self.file.interface;
        try file.writeAll(buffered);
        for (data[0 .. data.len - 1]) |bytes| try file.writeAll(bytes);
        return file.splatBytesAll(last, splat);
    }
    try self.emit(buffered);
    for (data[0 .. data.len - 1]) |bytes| try self.emit(bytes);
    for (0..splat) |_| try self.emit(last);
}

/// Writes the lines `bytes` ends, after `pending`, and keeps the rest.
fn emit(self: *Output, bytes: []const u8) std.Io.Writer.Error!void {
    assert(self.lines);
    const end = if (std.mem.lastIndexOfScalar(u8, bytes, '\n')) |index| index + 1 else 0;
    if (end != 0) {
        try self.writeLocked(&.{ self.pending[0..self.pending_len], bytes[0..end] });
        self.pending_len = 0;
    }
    const rest = bytes[end..];
    if (self.pending_len + rest.len > self.pending.len) {
        try self.writeLocked(&.{ self.pending[0..self.pending_len], rest });
        self.pending_len = 0;
        return;
    }
    @memcpy(self.pending[self.pending_len..][0..rest.len], rest);
    self.pending_len += rest.len;
}

fn writeLocked(self: *Output, parts: []const []const u8) std.Io.Writer.Error!void {
    const io = self.file.io;
    _ = io.lockStderr(&.{}, null) catch return error.WriteFailed;
    defer io.unlockStderr();
    for (parts) |part| try self.file.interface.writeAll(part);
}

test "output written by lines keeps a line's start until it ends" {
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    var log: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer log.deinit();
    for ([_]bool{ false, true }) |lines| {
        const file = try tmp.dir.createFile(io, "out.txt", .{ .read = true });
        defer file.close(io);
        var buffer: [8]u8 = undefined;
        var output: Output = .init(file, io, &buffer, lines);
        try output.interface.writeAll("one ");
        try output.interface.writeAll("line\nand the start of ");
        try log.writer.print("lines {}, before flush: {d} bytes\n", .{ lines, try file.length(io) });
        try output.interface.writeAll("another\n");
        try output.interface.flush();
        const text = try tmp.dir.readFileAlloc(io, "out.txt", std.testing.allocator, .unlimited);
        defer std.testing.allocator.free(text);
        try log.writer.print("after flush:\n{s}", .{text});
    }
    try snaptest.snap(@src(),
        \\lines false, before flush: 26 bytes
        \\after flush:
        \\one line
        \\and the start of another
        \\lines true, before flush: 9 bytes
        \\after flush:
        \\one line
        \\and the start of another
        \\
    ).diff(log.written());
}
