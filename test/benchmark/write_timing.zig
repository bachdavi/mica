//! Time synchronous file operations on the benchmark thread only. Keep the
//! original I/O userdata so every uninstrumented operation passes through.
const std = @import("std");
const Bench = @import("mica").Bench;
const File = std.Io.File;
const io = std.testing.io;

const Counter = struct {
    ns: u64 = 0,
    calls: usize = 0,

    fn record(self: *Counter, since: i128) void {
        self.ns += @intCast(now() - since);
        self.calls += 1;
    }
};

const Stats = struct {
    write: Counter = .{},
    extend: Counter = .{},
    lock: Counter = .{},
    sync: Counter = .{},
    largest_sync: u64 = 0,
};

threadlocal var stats: Stats = .{};
threadlocal var table: std.Io.VTable = undefined;

fn now() i128 {
    return std.Io.Timestamp.now(io, .awake).toNanoseconds();
}

pub fn start() std.Io {
    stats = .{};
    table = io.vtable.*;
    table.fileWritePositional = write;
    table.fileSetLength = extend;
    table.fileLock = lock;
    table.fileSync = sync;
    return .{ .vtable = &table, .userdata = io.userdata };
}

fn write(ctx: ?*anyopaque, file: File, header: []const u8, data: []const []const u8, splat: usize, offset: u64) File.WritePositionalError!usize {
    const t = now();
    defer stats.write.record(t);
    return io.vtable.fileWritePositional(ctx, file, header, data, splat, offset);
}

fn extend(ctx: ?*anyopaque, file: File, size: u64) File.SetLengthError!void {
    const t = now();
    defer stats.extend.record(t);
    return io.vtable.fileSetLength(ctx, file, size);
}

fn lock(ctx: ?*anyopaque, file: File, mode: File.Lock) File.LockError!void {
    const t = now();
    defer stats.lock.record(t);
    return io.vtable.fileLock(ctx, file, mode);
}

fn sync(ctx: ?*anyopaque, file: File) File.SyncError!void {
    const before = stats.sync.ns;
    const t = now();
    try io.vtable.fileSync(ctx, file);
    stats.sync.record(t);
    stats.largest_sync = @max(stats.largest_sync, stats.sync.ns - before);
}

pub fn report(bench: *Bench, elapsed: u64) void {
    var other = elapsed;
    inline for (.{ "write", "extend", "lock", "sync" }) |name| {
        const c = @field(stats, name);
        bench.info("  {s}: {d:.3} ms ({d} calls)", .{ name, Bench.toMs(c.ns), c.calls });
        other -= c.ns;
    }
    bench.info("  largest sync: {d:.3} ms", .{Bench.toMs(stats.largest_sync)});
    bench.info("  remaining time: {d:.3} ms", .{Bench.toMs(other)});
}
