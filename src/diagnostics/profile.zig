const std = @import("std");
const builtin = @import("builtin");
const assert = std.debug.assert;
const config = @import("config");

pub const KiB = 1 << 10;
pub const MiB = 1 << 20;
pub const GiB = 1 << 30;

pub const SpanBlock = struct {
    start: u64,
    end: ?u64 = null,
    name: []const u8,
    index: SpanIndex,
    parent_index: ?SpanIndex = null,
    old_elapsed_inclusive: u64,
    start_page_fault_count: u64 = 0,
    old_page_fault_count: u64 = 0,
};

pub const Span = struct {
    name: []const u8,
    elapsed_exclusive: i64,
    elapsed_inclusive: u64,
    processed_byte_count: u64,
    /// Inclusive process-wide minor faults observed while this span is active.
    page_fault_count: u64,
    hit_count: u64,
};

const SpanIndex = enum(u32) {
    reserved = 0,
    _,
};

// Returns a unique struct specialized for the given `name`. In Zig
// structs are also modules that can have top-level declarations
// which we use to store the slot which this span has in the `spans`
// buffer below.
fn SpanSlot(comptime name: []const u8) type {
    return struct {
        const span_name = name;
        // This is a mutable top-level declaration in this specialized
        // struct.
        threadlocal var index: ?SpanIndex = null;
        threadlocal var generation: u64 = 0;
    };
}

// Per-thread statistics. Clear/report only between top-level profiled scopes.
threadlocal var spans: [4096]Span = undefined;
threadlocal var current_index: SpanIndex = .reserved;
threadlocal var current_parent_index: ?SpanIndex = null;
threadlocal var generation: u64 = 1;
pub const profiling_enabled = config.profiling_enabled;
pub const profiling_page_faults = profiling_enabled and config.profiling_page_faults;

// ── Profiling ───────────────────────────────────────────────────────────

pub inline fn beginBlock(comptime name: []const u8) SpanBlock {
    return beginBlockWithBandwidth(name, 0);
}
pub inline fn beginBlockWithBandwidth(comptime name: []const u8, byte_count: u64) SpanBlock {
    if (comptime !profiling_enabled) return .{ .start = 0, .name = "", .index = .reserved, .old_elapsed_inclusive = 0 };

    const Slot = SpanSlot(name);

    const span_index: SpanIndex = if (Slot.generation == generation) Slot.index.? else blk: {
        const next: SpanIndex = @fromBackingInt(@intCast(@backingInt(current_index) + 1));
        assert(@backingInt(next) < spans.len);

        Slot.index = next;
        Slot.generation = generation;

        current_index = next;

        var span_ptr = &spans[@backingInt(next)];
        span_ptr.name = name;
        span_ptr.hit_count = 0;
        span_ptr.processed_byte_count = 0;
        span_ptr.elapsed_exclusive = 0;
        span_ptr.elapsed_inclusive = 0;
        span_ptr.page_fault_count = 0;

        break :blk next;
    };

    const span_ptr = &spans[@backingInt(span_index)];
    span_ptr.processed_byte_count += byte_count;

    // Point this block to the current parent.
    const block: SpanBlock = .{
        .name = name,
        .index = span_index,
        .parent_index = current_parent_index,
        .start_page_fault_count = readMinPageFlts(),
        .old_page_fault_count = span_ptr.page_fault_count,
        .start = readCpuTimer(),
        .old_elapsed_inclusive = span_ptr.elapsed_inclusive,
    };

    // Then make the new span the parent.
    current_parent_index = span_index;

    return block;
}

pub inline fn endBlock(block: SpanBlock) void {
    if (!profiling_enabled) return;

    var span_ptr = &spans[@backingInt(block.index)];
    const elapsed = readCpuTimer() - block.start;
    // As with inclusive time, restore the entry total before adding the delta:
    // recursive invocations of the same span must not count faults twice.
    if (comptime profiling_page_faults)
        span_ptr.page_fault_count = block.old_page_fault_count + (readMinPageFlts() -| block.start_page_fault_count);

    span_ptr.elapsed_exclusive += @intCast(elapsed);
    span_ptr.elapsed_inclusive = block.old_elapsed_inclusive + elapsed;
    span_ptr.hit_count += 1;

    if (block.parent_index) |parent_index| {
        var parent = &spans[@backingInt(parent_index)];
        parent.elapsed_exclusive -= @intCast(elapsed);
    }
    current_parent_index = block.parent_index;
}

pub fn clearProfile() void {
    if (comptime !profiling_enabled) return;
    assert(current_parent_index == null);
    generation +%= 1;
    spans = undefined;
    current_index = .reserved;
    current_parent_index = null;
}

pub fn report() void {
    if (comptime !profiling_enabled) return;
    assert(current_parent_index == null);
    std.debug.print("\nProfile:\n", .{});
    if (profiling_page_faults) {
        std.debug.print("Minor faults are process-wide and inclusive; nested counts overlap.\n", .{});
        if (builtin.os.tag == .macos)
            std.debug.print("Approximate allocations = minor faults × 16 KiB (page-touch estimate, not allocator bytes).\n", .{});
    }
    for (spans[1 .. @backingInt(current_index) + 1]) |span| {
        std.debug.print("{s} [{d}]: {d} ticks ({d:.3} ms) ", .{
            span.name,
            span.hit_count,
            span.elapsed_inclusive,
            secondsFromElapsed(@floatFromInt(span.elapsed_inclusive)) * 1000,
        });
        if (span.elapsed_exclusive != span.elapsed_inclusive) {
            std.debug.print("exclusive: {d} ticks ({d:.3} ms) ", .{
                span.elapsed_exclusive,
                secondsFromElapsed(@floatFromInt(span.elapsed_exclusive)) * 1000,
            });
        }
        if (span.processed_byte_count != 0) {
            std.debug.print("{d:.3}mb at {d:.3}gb/s", .{
                @as(f64, @floatFromInt(span.processed_byte_count)) / @as(f64, @floatFromInt(MiB)),
                (@as(f64, @floatFromInt(span.processed_byte_count)) / @as(f64, @floatFromInt(GiB))) / secondsFromElapsed(@floatFromInt(span.elapsed_inclusive)),
            });
        }
        if (profiling_page_faults) {
            std.debug.print(" page_fault_count: {d}", .{span.page_fault_count});
            if (builtin.os.tag == .macos) {
                std.debug.print(" approx_allocated: {d:.3} MiB", .{
                    @as(f64, @floatFromInt(span.page_fault_count)) * (16 * KiB) / MiB,
                });
            }
        }
        std.debug.print("\n", .{});
    }
}

pub fn elapsedFromMs(ms: u64) u64 {
    return @intCast(@as(u128, ms) * readCpuFreq() / 1000);
}

pub fn secondsFromElapsed(elapsed: f64) f64 {
    return elapsed / @as(f64, @floatFromInt(readCpuFreq()));
}

// ── Pages ───────────────────────────────────────────────────────────

fn readMinPageFlts() u64 {
    if (comptime !profiling_page_faults) return 0;
    const rusage = std.posix.getrusage(0);
    return @intCast(rusage.minflt);
}

// ── RDTSC ───────────────────────────────────────────────────────────

pub fn readCpuFreq() u64 {
    if (comptime !profiling_enabled or builtin.cpu.arch != .aarch64) return std.time.ns_per_s;
    var val: u64 = undefined;

    asm volatile ("mrs %[val], cntfrq_el0"
        : [val] "=r" (val),
    );

    return val;
}

pub fn readCpuTimer() u64 {
    if (comptime !profiling_enabled) return 0;
    if (comptime builtin.cpu.arch != .aarch64)
        return @intCast(std.Io.Timestamp.now(std.Io.Threaded.global_single_threaded.io(), .awake).toNanoseconds());
    var val: u64 = undefined;

    asm volatile ("mrs %[val], cntpct_el0"
        : [val] "=r" (val),
    );

    return val;
}

// ── Tests ───────────────────────────────────────────────────────────

test "profile minor faults are inclusive without recursive double counting" {
    if (!profiling_page_faults) return error.SkipZigTest;
    clearProfile();
    defer clearProfile();
    const outer = beginBlock("page faults");
    const inner = beginBlock("page faults");
    const memory = try std.heap.page_allocator.alloc(u8, MiB);
    defer std.heap.page_allocator.free(memory);
    // Volatile writes force fresh anonymous pages to be physically touched.
    const bytes: [*]volatile u8 = memory.ptr;
    var offset: usize = 0;
    while (offset < memory.len) : (offset += 4096) bytes[offset] = 1;
    endBlock(inner);
    const inner_faults = spans[@backingInt(inner.index)].page_fault_count;
    endBlock(outer);
    const faults = spans[@backingInt(outer.index)].page_fault_count;
    try std.testing.expect(inner_faults > 0);
    try std.testing.expect(faults >= inner_faults);
    try std.testing.expect(faults <= readMinPageFlts() - outer.start_page_fault_count);
    const next = beginBlock("page faults");
    try std.testing.expectEqual(faults, next.old_page_fault_count);
    endBlock(next);
    clearProfile();
    const reset = beginBlock("page faults");
    try std.testing.expectEqual(@as(u64, 0), reset.old_page_fault_count);
    endBlock(reset);
}

test "profile" {
    if (!profiling_enabled) return error.SkipZigTest;
    clearProfile();
    defer clearProfile();

    const block = beginBlock("test");
    try std.testing.io.sleep(.fromMilliseconds(1), .awake);
    endBlock(block);

    try std.testing.expectEqual(1, @backingInt(block.index));
    const span = spans[1];
    try std.testing.expect(span.elapsed_exclusive > 0);
    try std.testing.expectEqual("test", span.name);
    try std.testing.expectEqual(1, span.hit_count);

    const block2 = beginBlock("test");
    endBlock(block2);
    try std.testing.expectEqual(1, @backingInt(block2.index));

    const span2 = spans[1];
    try std.testing.expect(span2.elapsed_exclusive >= span.elapsed_exclusive);
    try std.testing.expectEqual("test", span2.name);
    try std.testing.expectEqual(2, span2.hit_count);
}

test "profile recursive" {
    if (!profiling_enabled) return error.SkipZigTest;
    clearProfile();
    defer clearProfile();
    const io = std.testing.io;

    {
        const block = beginBlock("recursive");
        try io.sleep(.fromMilliseconds(1), .awake);
        defer endBlock(block);
        {
            const block2 = beginBlock("recursive");
            try io.sleep(.fromMilliseconds(1), .awake);
            defer endBlock(block2);
        }
    }

    const span = spans[1];
    try std.testing.expectEqual("recursive", span.name);
    try std.testing.expectEqual(2, span.hit_count);
    // The timer frequency on my Mac M2 chip is 24 MHz. That means in
    // 1 millisecond we expect ~ 24'000 ticks. If the recursive
    // handling is correct the inclusive time of `block` above should
    // be 2 millisecond, if recursive handling is incorrect we have 3
    // millies.
    try std.testing.expect(span.elapsed_inclusive >= elapsedFromMs(2));
    try std.testing.expect(span.elapsed_exclusive >= 0);
}

fn foo(n: u8) void {
    const block = beginBlock("foo");
    defer endBlock(block);
    std.testing.io.sleep(.fromMilliseconds(1), .awake) catch unreachable;
    if (n == 0) return;
    bar(n);
}

fn bar(n: u8) void {
    const block = beginBlock("bar");
    defer endBlock(block);
    std.testing.io.sleep(.fromMilliseconds(1), .awake) catch unreachable;
    if (n == 0) return;
    foo(n - 1);
}

test "profile cycle" {
    if (!profiling_enabled) return error.SkipZigTest;
    clearProfile();
    defer clearProfile();

    const n = 2;
    const m = n + 1;

    foo(n);

    const foo_span = spans[1];
    try std.testing.expectEqual("foo", foo_span.name);
    try std.testing.expectEqual(m, foo_span.hit_count);

    const bar_span = spans[2];
    try std.testing.expectEqual("bar", bar_span.name);
    try std.testing.expectEqual(n, bar_span.hit_count);
}

test "profile clears cached slots safely" {
    if (!profiling_enabled) return error.SkipZigTest;
    clearProfile();
    defer clearProfile();
    const first = beginBlock("resettable");
    endBlock(first);
    clearProfile();
    const other = beginBlock("different");
    endBlock(other);
    const second = beginBlock("resettable");
    endBlock(second);
    try std.testing.expect(first.index != second.index);
    try std.testing.expectEqualStrings("different", spans[@backingInt(other.index)].name);
    try std.testing.expectEqualStrings("resettable", spans[@backingInt(second.index)].name);
    try std.testing.expectEqual(@as(u64, 1), spans[@backingInt(second.index)].hit_count);
}

test "disabled profiling is a no-op" {
    if (profiling_enabled) return error.SkipZigTest;
    const block = beginBlock("disabled");
    endBlock(block);
    clearProfile();
    try std.testing.expectEqual(SpanIndex.reserved, block.index);
    try std.testing.expectEqual(SpanIndex.reserved, current_index);
}
