//! Scoped, per-thread progress. Libraries stay silent until a caller attaches
//! a terminal node (`current`) or a span log (`spans`).
//!
//! A span log records every `start` scope as two JSON lines. Lines reach the
//! file in batches (see `Spans.flush_interval_us`), so it can be followed while
//! a command runs:
//!
//!   {"event":"begin","id":3,"parent":1,"name":"Planning","total":0,"t_us":1250}
//!   {"event":"end","id":3,"parent":1,"name":"Planning","t_us":9800,"duration_us":8550}
//!
//! `t_us` is microseconds since the log was created; `parent` 0 is the root.
//! Scopes begun with `startWith` or ended with `endWith` add a `data` object
//! (null fields omitted), e.g. a solve's size and its outcome.
const std = @import("std");
const assert = std.debug.assert;

pub threadlocal var current: std.Progress.Node = .none;
/// Omitted from events (see `emit_null_optional_fields`).
const no_data: ?struct {} = null;
threadlocal var current_span: u32 = 0;

/// The span log scopes write to, if any. Set and cleared by the owner of the
/// `Spans`, which must outlive every scope started while it is set.
pub var spans: ?*Spans = null;

/// Human-readable notices are independent of the live terminal display.
pub const Notices = struct { io: std.Io, err: *std.Io.Writer };
pub threadlocal var notices: ?Notices = null;
pub threadlocal var evaluation: ?*Evaluation = null;

pub const Evaluation = struct {
    name: []const u8,
    started: std.Io.Timestamp,
    calls: usize = 0,
    reported: bool = false,
    peak_join: u64 = 0,

    pub fn joined(self: *Evaluation, rows: u64) void {
        self.peak_join = @max(self.peak_join, rows);
    }

    pub fn retained(self: *Evaluation, rows: u64) void {
        const n = notices orelse return;
        if (self.peak_join < 10_000_000 or self.peak_join < rows *| 100) return;
        n.err.print("info: evaluating {s}: a join produced {d} intermediate rows; the stage kept {d}\n", .{ self.name, self.peak_join, rows }) catch {};
    }

    pub fn init(name: []const u8) Evaluation {
        return .{ .name = name, .started = if (notices) |n| .now(n.io, .awake) else .zero };
    }

    pub fn check(self: *Evaluation, finished: bool) void {
        const n = notices orelse return;
        if (self.reported) return;
        self.calls +%= 1;
        if (!finished and self.calls % 64 != 0) return;
        const ms = self.started.untilNow(n.io, .awake).toMilliseconds();
        if (ms < 2000) return;
        self.reported = true;
        n.err.print("info: {s} {s} ({d} ms)\n", .{ if (finished) "evaluated" else "still evaluating", self.name, ms }) catch {};
        flush();
    }

    pub fn crossProduct(self: *Evaluation, left: ?u64, right: ?u64) void {
        const n = notices orelse return;
        const l = left orelse return;
        const r = right orelse return;
        if (l <= 1 or r <= 1 or l *| r < 1_000_000) return;
        n.err.print("info: evaluating {s}: cross product of up to {d} × {d} rows ({d} pairs)\n", .{ self.name, l, r, l *| r }) catch {};
        flush();
    }
};

pub const Scope = struct {
    parent: std.Progress.Node,
    node: std.Progress.Node,
    /// Borrowed; must outlive the scope.
    name: []const u8,
    /// 0 for scopes not recorded in a span log.
    span: u32 = 0,
    parent_span: u32 = 0,
    started_us: u64 = 0,

    /// Batch counter updates to avoid an atomic operation per row/node.
    pub fn update(scope: Scope, completed: usize) void {
        if (completed % 1024 == 0) scope.node.setCompletedItems(completed);
    }

    pub fn end(scope: Scope) void {
        scope.endWith(no_data);
    }

    /// Ends the scope; `data` (a struct) is recorded with its span.
    pub fn endWith(scope: Scope, data: anytype) void {
        current = scope.parent;
        scope.node.end();
        if (scope.span == 0) return;
        current_span = scope.parent_span;
        if (spans) |log| log.endEvent(scope, data);
    }
};

/// A scope shown on the terminal and recorded in the span log.
pub fn start(name: []const u8, total: usize) Scope {
    return startWith(name, total, no_data);
}

/// Like `start`; `data` (a struct) is recorded with the span.
pub fn startWith(name: []const u8, total: usize, data: anytype) Scope {
    var scope = startTransient(name, total);
    if (spans) |log| log.beginEvent(&scope, total, data);
    return scope;
}

/// Pull-based operator lifetimes overlap across batches. Record their
/// spans as siblings without keeping them on the active scope stack.
pub const Stream = struct {
    scope: Scope,

    pub fn start(name: []const u8, data: anytype) ?Stream {
        const log = spans orelse return null;
        var scope: Scope = .{ .parent = .none, .node = .none, .name = name };
        log.beginEvent(&scope, 0, data);
        current_span = scope.parent_span;
        return .{ .scope = scope };
    }

    pub fn end(self: Stream, data: anytype) void {
        if (spans) |log| log.endEvent(self.scope, data);
    }
};

/// A scope shown on the terminal only, for work entered too often to record
/// (per batch, per declaration).
pub fn startTransient(name: []const u8, total: usize) Scope {
    const node = current.start(name, total);
    const scope: Scope = .{ .parent = current, .node = node, .name = name };
    current = node;
    return scope;
}

/// Writes buffered span events to the file now, for callers about to block
/// without starting or ending scopes (a solver call).
pub fn flush() void {
    const log = spans orelse return;
    log.mutex.lockUncancelable(log.io);
    defer log.mutex.unlock(log.io);
    log.flushLocked(log.elapsedUs());
}

/// Span events as JSON lines. Events are buffered in memory until `attach`
/// names their file (a run's directory exists only after the model plans);
/// afterwards they go through `buffer`, which is written when it fills, when an
/// event comes `flush_interval_us` after the last write, on `flush`, and on
/// `deinit`. Writing never fails a command: after an I/O error the log stops
/// recording.
pub const Spans = struct {
    pub const flush_interval_us = 100 * std.time.us_per_ms;

    io: std.Io,
    mutex: std.Io.Mutex = .init,
    epoch: std.Io.Timestamp,
    next_id: u32 = 1,
    /// Events before `attach`; empty afterwards.
    pending: std.Io.Writer.Allocating,
    file: ?std.Io.File = null,
    file_writer: std.Io.File.Writer = undefined,
    buffer: [64 * 1024]u8 = undefined,
    flushed_us: u64 = 0,
    failed: bool = false,

    /// `gpa` owns the pending events until `attach` or `deinit`.
    pub fn init(gpa: std.mem.Allocator, io: std.Io) Spans {
        return .{ .io = io, .epoch = .now(io, .awake), .pending = .init(gpa) };
    }

    /// Unsets `spans` if it points here; scopes still open are not ended.
    pub fn deinit(log: *Spans) void {
        if (spans == log) spans = null;
        if (log.file) |file| {
            log.flushLocked(log.elapsedUs());
            file.close(log.io);
        }
        log.pending.deinit();
        log.* = undefined;
    }

    /// Writes the pending events to `path` (truncated) and every later event as
    /// it happens. `log` must not move afterwards.
    pub fn attach(log: *Spans, dir: std.Io.Dir, path: []const u8) !void {
        log.mutex.lockUncancelable(log.io);
        defer log.mutex.unlock(log.io);
        assert(log.file == null);
        const file = try dir.createFile(log.io, path, .{});
        errdefer file.close(log.io);
        try file.writeStreamingAll(log.io, log.pending.written());
        log.pending.clearRetainingCapacity();
        log.file = file;
        log.file_writer = file.writerStreaming(log.io, &log.buffer);
        log.flushed_us = log.elapsedUs();
    }

    fn beginEvent(log: *Spans, scope: *Scope, total: usize, data: anytype) void {
        log.mutex.lockUncancelable(log.io);
        defer log.mutex.unlock(log.io);
        scope.span = log.next_id;
        log.next_id += 1;
        scope.parent_span = current_span;
        scope.started_us = log.elapsedUs();
        current_span = scope.span;
        log.emit(scope.started_us, .{ .event = "begin", .id = scope.span, .parent = scope.parent_span, .name = scope.name, .total = total, .t_us = scope.started_us, .data = data });
    }

    fn endEvent(log: *Spans, scope: Scope, data: anytype) void {
        log.mutex.lockUncancelable(log.io);
        defer log.mutex.unlock(log.io);
        const now = log.elapsedUs();
        assert(now >= scope.started_us);
        log.emit(now, .{ .event = "end", .id = scope.span, .parent = scope.parent_span, .name = scope.name, .t_us = now, .duration_us = now - scope.started_us, .data = data });
    }

    fn elapsedUs(log: *const Spans) u64 {
        return @intCast(@max(0, log.epoch.untilNow(log.io, .awake).toMicroseconds()));
    }

    /// Caller holds `mutex`; `now` is `elapsedUs()`.
    fn emit(log: *Spans, now: u64, event: anytype) void {
        if (log.failed) return;
        const writer = if (log.file != null) &log.file_writer.interface else &log.pending.writer;
        std.json.Stringify.value(event, .{ .emit_null_optional_fields = false }, writer) catch return log.fail();
        writer.writeByte('\n') catch return log.fail();
        if (log.file != null and now -| log.flushed_us >= flush_interval_us) log.flushLocked(now);
    }

    /// Caller holds `mutex`.
    fn flushLocked(log: *Spans, now: u64) void {
        if (log.failed or log.file == null) return;
        log.file_writer.interface.flush() catch return log.fail();
        log.flushed_us = now;
    }

    fn fail(log: *Spans) void {
        log.failed = true;
    }
};
