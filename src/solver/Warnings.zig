//! Run-owned callback storage. The collector stays at a stable address until
//! all backend instances have been destroyed. Inspect it between solves only.
const std = @import("std");
const Warnings = @This();
const capacity = 64;
const message_bytes = 1024;

pub const Entry = struct {
    round: u32,
    category: []const u8,
    message: []const u8,
    occurrences: u64,
};

lock: std.atomic.Mutex = .unlocked,
round: u32 = 1,
storage: [capacity][message_bytes]u8 = undefined,
entries: [capacity]Entry = undefined,
len: usize = 0,
dropped: u64 = 0,

pub fn items(self: *const Warnings) []const Entry {
    return self.entries[0..self.len];
}

fn classify(text: []const u8) []const u8 {
    inline for (.{
        .{ "constraint viol", "constraint_violation" },
        .{ "integrality viol", "integrality_violation" },
        .{ "int viol", "integrality_violation" },
        .{ "coefficient", "coefficient_range" },
        .{ "matrix contains", "coefficient_range" },
        .{ "large rhs", "coefficient_range" },
        .{ "large bounds", "scaling" },
        .{ "scal", "scaling" },
        .{ "numeric", "numerical_instability" },
    }) |pair| if (std.ascii.findIgnoreCase(text, pair[0]) != null) return pair[1];
    return "other";
}

/// HiGHS provides severity; Gurobi only supplies message text. No borrowed
/// solver memory, allocations or calls back into the solver escape this call.
pub fn capture(self: *Warnings, message: []const u8, typed_warning: bool) void {
    const text = std.mem.trim(u8, message, " \t\r\n");
    if (text.len == 0 or (!typed_warning and !std.ascii.startsWithIgnoreCase(text, "warning"))) return;
    while (!self.lock.tryLock()) std.atomic.spinLoopHint();
    defer self.lock.unlock();
    for (self.entries[0..self.len]) |*entry| {
        if (entry.round == self.round and std.mem.eql(u8, entry.message, text)) {
            entry.occurrences += 1;
            return;
        }
    }
    if (self.len == capacity or text.len > message_bytes or !std.unicode.utf8ValidateSlice(text)) {
        self.dropped += 1;
        return;
    }
    const copy = self.storage[self.len][0..text.len];
    @memcpy(copy, text);
    self.entries[self.len] = .{ .round = self.round, .category = classify(copy), .message = copy, .occurrences = 1 };
    self.len += 1;
}

pub fn show(entries: []const Entry, out: *std.Io.Writer) !void {
    for (entries[0..@min(3, entries.len)]) |entry| {
        try out.print("  Round {d}: {s}", .{ entry.round, entry.message });
        if (entry.occurrences > 1) try out.print(" ({d} occurrences)", .{entry.occurrences});
        try out.writeByte('\n');
    }
    if (entries.len > 3) try out.print("  ... {d} more warnings\n", .{entries.len - 3});
}
