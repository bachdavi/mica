//! Snapshot testing. Compares actual output against expected strings
//! embedded in the test source and can auto-update them in place.

const std = @import("std");
const assert = std.debug.assert;
const stdx = @import("../stdx.zig");
const builtin = @import("builtin");
const test_options = @import("test_options");
const SourceLocation = std.builtin.SourceLocation;

const Snap = struct {
    comptime {
        assert(builtin.is_test);
    }

    // Set to `true` to update all snapshots.
    pub var update_all: bool = false;

    module_path: []const u8,
    location: SourceLocation,
    text: []const u8,
    update_this: bool = false,

    /// To update a snapshot, use whichever you prefer:
    ///   - `.update()` method on a particular snap,
    ///   - `update_all` const in this file,
    ///   - `SNAP_UPDATE` env var.
    fn should_update(snapshot: *const Snap) bool {
        return snapshot.update_this or update_all or
            std.process.Environ.containsConstant(std.testing.environ, "SNAP_UPDATE");
    }

    // Compare the snapshot with a formatted string.
    pub fn diff_fmt(snapshot: *const Snap, comptime fmt: []const u8, fmt_args: anytype) !void {
        const got = try std.fmt.allocPrint(std.testing.allocator, fmt, fmt_args);
        defer std.testing.allocator.free(got);

        try snapshot.diff(got);
    }

    // Compare the snapshot with a given string.
    pub fn diff(snapshot: *const Snap, got: []const u8) !void {
        if (equal_excluding_ignored(got, snapshot.text)) return;

        std.debug.print(
            \\Snapshot differs.
            \\Want:
            \\----
            \\{s}
            \\----
            \\Got:
            \\----
            \\{s}
            \\----
            \\
        ,
            .{
                snapshot.text,
                got,
            },
        );

        if (!snapshot.should_update()) {
            std.debug.print(
                "Rerun with SNAP_UPDATE=1 environmental variable to update the snapshot.\n",
                .{},
            );
            return error.SnapDiff;
        }

        try snapshot.rewrite(got);
        return error.SnapUpdated;
    }

    /// Explicit updates (also used by the benchmark runner) share the
    /// moved-source guard and the line offsets of earlier edits.
    pub fn rewrite(snapshot: *const Snap, got: []const u8) !void {
        if (std.mem.eql(u8, got, snapshot.text)) return;
        var arena_instance = std.heap.ArenaAllocator.init(std.testing.allocator);
        defer arena_instance.deinit();

        const arena = arena_instance.allocator();
        const file_path_relative = try std.fs.path.join(
            arena,
            // The file location is relative to the module root path.
            &.{ snapshot.module_path, snapshot.location.file },
        );

        const file_text = try std.Io.Dir.cwd().readFileAlloc(std.testing.io, file_path_relative, arena, .limited(1 * stdx.MiB));
        var file_text_updated = try std.ArrayList(u8).initCapacity(arena, file_text.len);

        const line_zero_based = shifted(snapshot.location) - 1;
        const range = snap_range(file_text, line_zero_based) orelse return error.SnapMoved;

        const snapshot_prefix = file_text[0..range.start];
        const snapshot_text = file_text[range.start..range.end];
        const snapshot_suffix = file_text[range.end..];
        // Never overwrite a block that is not this snapshot.
        if (!std.mem.eql(u8, try decode(arena, snapshot_text), snapshot.text)) {
            std.debug.print("{s}:{d}: the snapshot moved since compiling; not updated\n", .{ file_path_relative, snapshot.location.line });
            return error.SnapMoved;
        }

        const indent = get_indent(snapshot_text);

        try file_text_updated.appendSlice(arena, snapshot_prefix);
        {
            var lines = std.mem.splitScalar(u8, got, '\n');
            while (lines.next()) |line| {
                try file_text_updated.print(arena, "{s}\\\\{s}\n", .{ indent, line });
            }
        }
        try file_text_updated.appendSlice(arena, snapshot_suffix);

        try std.Io.Dir.cwd().writeFile(std.testing.io, .{
            .sub_path = file_path_relative,
            .data = file_text_updated.items,
        });

        record(snapshot.location, @as(i64, @intCast(std.mem.count(u8, got, "\n") + 1)) - @as(i64, @intCast(std.mem.count(u8, snapshot_text, "\n"))));
        std.debug.print("Updated {s}\n", .{file_path_relative});
    }
};
/// Lines added (or removed) by updates earlier in this run, in the lines the
/// test binary was compiled with, so later snapshots of the same file are
/// still found after an update above them grew or shrank the file.
const Shift = struct { file: []const u8, line: u32, delta: i64 };
var shifts: [1024]Shift = undefined;
var shift_count: usize = 0;

fn record(location: SourceLocation, delta: i64) void {
    assert(shift_count < shifts.len);
    shifts[shift_count] = .{ .file = location.file, .line = location.line, .delta = delta };
    shift_count += 1;
}

/// `location.line` in the file as earlier updates of this run left it.
fn shifted(location: SourceLocation) u32 {
    var line: i64 = location.line;
    for (shifts[0..shift_count]) |shift| {
        if (shift.line < location.line and std.mem.eql(u8, shift.file, location.file)) line += shift.delta;
    }
    assert(line > 0);
    return @intCast(line);
}

/// The text of a block of `\\` lines, as the compiler reads it.
fn decode(arena: std.mem.Allocator, block: []const u8) ![]const u8 {
    var out: std.ArrayList(u8) = .empty;
    var lines = std.mem.splitScalar(u8, std.mem.trimEnd(u8, block, "\n"), '\n');
    var first = true;
    while (lines.next()) |line| {
        if (!first) try out.append(arena, '\n');
        first = false;
        const start = std.mem.indexOf(u8, line, "\\\\").?;
        try out.appendSlice(arena, line[start + 2 ..]);
    }
    return out.items;
}

fn equal_excluding_ignored(got: []const u8, snapshot: []const u8) bool {
    // Don't allow ignoring suffixes and prefixes, as that makes it easy to miss trailing or leading
    // data.
    assert(!std.mem.startsWith(u8, snapshot, "<snap:ignore>"));
    assert(!std.mem.endsWith(u8, snapshot, "<snap:ignore>"));

    var got_rest = got;
    var snapshot_rest = snapshot;
    while (true) {
        // Cut the part before the first ignore, it should be equal between two strings...
        const common_prefix, snapshot_rest = stdx.cut(snapshot_rest, "<snap:ignore>") orelse break;
        got_rest = stdx.cut_prefix(got_rest, common_prefix) orelse return false;

        // ...then find the next part that should match, and cut up to that.
        const common_middle, _ =
            stdx.cut(snapshot_rest, "<snap:ignore>") orelse .{ snapshot_rest, "" };
        assert(common_middle.len > 0);
        snapshot_rest = stdx.cut_prefix(snapshot_rest, common_middle).?;

        const ignored, got_rest = stdx.cut(got_rest, common_middle) orelse return false;
        // If <snap:ignore> matched an empty string, or several lines, report it as an error.
        if (ignored.len == 0) return false;
        if (std.mem.indexOfScalar(u8, ignored, '\n') != null) return false;
    }

    return std.mem.eql(u8, got_rest, snapshot_rest);
}

const Range = struct { start: usize, end: usize };

/// Extracts the range of the snapshot. Assumes that the snapshot is formatted as
///
/// ```
/// snap(@src(),
///     \\first line
///     \\second line
/// )
/// ```
///
/// We could make this more robust by using `std.zig.Ast`, but sticking to manual string processing
/// is simpler, and enforced consistent style of snapshots is a good thing.
///
/// While we expect to find a snapshot after a given line, this is not guaranteed (the file could
/// have been modified between compilation and running the test), but should be rare enough to
/// just fail with an assertion.
fn snap_range(text: []const u8, src_line: u32) ?Range {
    var offset: usize = 0;
    var line_number: u32 = 0;

    var lines = std.mem.splitScalar(u8, text, '\n');
    const snap_start = while (lines.next()) |line| : (line_number += 1) {
        if (line_number == src_line) {
            if (std.mem.indexOf(u8, line, "@src()") == null) return null;
        }
        if (line_number == src_line + 1) {
            if (!is_multiline_string(line)) return null;
            break offset;
        }
        offset += line.len + 1; // 1 for \n
    } else return null;

    lines = std.mem.splitScalar(u8, text[snap_start..], '\n');
    const snap_end = while (lines.next()) |line| {
        if (!is_multiline_string(line)) {
            break offset;
        }
        offset += line.len + 1; // 1 for \n
    } else return null;

    return Range{ .start = snap_start, .end = snap_end };
}

fn is_multiline_string(line: []const u8) bool {
    for (line, 0..) |c, i| {
        switch (c) {
            ' ' => {},
            '\\' => return (i + 1 < line.len and line[i + 1] == '\\'),
            else => return false,
        }
    }
    return false;
}

fn get_indent(line: []const u8) []const u8 {
    for (line, 0..) |c, i| {
        if (c != ' ') return line[0..i];
    }
    return line;
}

/// Compare and release text produced with std.testing.allocator, on success
/// or failure. This keeps ownership boilerplate out of rendering tests.
pub fn snapOwned(comptime location: SourceLocation, comptime expected: []const u8, actual: anyerror![]u8) !void {
    const text = try actual;
    defer std.testing.allocator.free(text);
    try snap(location, expected).diff(text);
}

pub fn snap(comptime src: SourceLocation, comptime text: []const u8) Snap {
    return .{
        // The directory of the module root that `src.file` is relative to.
        .module_path = test_options.source_root,
        .location = src,
        .text = text,
    };
}
