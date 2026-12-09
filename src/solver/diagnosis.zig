//! The infeasibility diagnosis as text, for `solution::diagnosis`: the
//! conflict's derivation (constant contradiction, bound propagation, or the
//! saved LP certificate), the source of each conflicting requirement, and
//! next steps. Reads the solver model and the run's source map.
const std = @import("std");
const Model = @import("Model.zig");
const Propagation = @import("Propagation.zig");
const Conflict = @import("Conflict.zig");
const profile = @import("../diagnostics/profile.zig");
const Inspection = @import("Inspection.zig");
const source_map = @import("../diagnostics/source_map.zig");
const Allocator = std.mem.Allocator;

/// Tolerances of every assignment check; requirement status and the query
/// views agree on them.
pub const absolute_tolerance: f64 = 1e-6;
pub const relative_tolerance: f64 = 1e-9;

pub fn tolerance(a: f64, b: f64) f64 {
    return absolute_tolerance + relative_tolerance * @max(@abs(a), @abs(b));
}

/// What `run` saved about the conflict (see `Conflict.analyze`); the cheap
/// steps are recomputed. Borrowed for the duration of `write`.
pub const Saved = struct {
    /// Per row: the LP certificate's multipliers.
    certificate: ?[]const f64 = null,
    /// The LP relaxation is feasible.
    integrality: bool = false,
    /// Why nothing was found.
    note: ?[]const u8 = null,
};

/// Writes the diagnosis of an infeasible run. `a` should be an arena: the
/// report's temporary text lives there.
/// `source_entries` is the run's source map, null for runs saved without one.
pub fn write(a: Allocator, source_entries: ?[]const source_map.Entry, out: *std.Io.Writer, model: *const Model, saved: Saved) !void {
    const block = profile.beginBlock("diagnosis.write");
    defer profile.endBlock(block);
    var report = try Inspection.init(a, source_entries, out);
    defer report.deinit();
    // Constants and propagation take milliseconds, so they are recomputed.
    var conflict = try Conflict.find(a, model);
    defer conflict.deinit(a);
    if (conflict.method == .none) {
        if (saved.certificate) |multipliers| conflict.adoptCertificate(a, model, try a.dupe(f64, multipliers));
        if (saved.integrality) conflict.method = .integrality;
    }
    try out.writeAll("Conflicting requirements and decision bounds:\n");
    switch (conflict.method) {
        .constant_contradiction => for (conflict.constant_rows) |row| {
            try out.writeAll("  ");
            try report.conflictRow(model, row, "constant contradiction");
        },
        .bound_propagation => try propagation(a, out, model, &conflict.propagation.?, conflict.explanation.?, &report),
        .lp_certificate => try certificate(a, out, model, conflict.certificate, &report),
        .integrality => try out.writeAll("  None without integrality: the LP relaxation (integer decisions may take fractional values) is feasible.\n"),
        .none => try out.print("  None found: {s}.\n", .{saved.note orelse "no step proved infeasibility"}),
    }
    if (source_entries) |entries| try sources(a, entries, out, model, conflict.affected, &report);
    try out.writeAll(switch (conflict.method) {
        .constant_contradiction => "\nA constant requirement is false, independently of any decisions.\n",
        .bound_propagation => if (conflict.integral)
            "\nEach step follows from the listed requirement and decision bounds after rounding integer decisions; the steps marked as rounded do not hold when integer decisions may take fractional values.\nThe displayed conflict is not necessarily the only conflict.\n"
        else
            "\nEach step follows from the listed requirement and decision bounds; these requirements conflict even when integer decisions may take fractional values.\nThe displayed conflict is not necessarily the only conflict.\n",
        .lp_certificate => "\nThe weights are a proof from the LP relaxation; the comparisons are not necessarily a minimal conflict, nor the only one.\n",
        .integrality, .none => "",
    });
    try hints(out, model, &conflict);
}

/// Next steps, named after the conflicting declarations.
fn hints(out: *std.Io.Writer, model: *const Model, conflict: *const Conflict) !void {
    try out.writeAll("\nNext steps:\n");
    if (conflict.count == 0) return out.writeAll("  Soften the requirements you suspect in a copy of the model; see \"Soft requirements\" in `mica docs --full`.\n");
    try out.writeAll("  Check the data behind it: evaluate the `model::` data relations these requirements read.\n");
    try out.writeAll("  Decide what may give: soften requirements in a copy of the model, e.g. ");
    var shown: usize = 0;
    var previous: ?u32 = null;
    for (model.roots, conflict.affected) |root, yes| {
        if (!yes or previous == root.declaration or shown == 3) continue;
        try out.print("{s}`{s}`", .{ if (shown == 0) "" else ", ", root.name });
        previous = root.declaration;
        shown += 1;
    }
    try out.writeAll("; see \"Soft requirements\" in `mica docs --full`.\n");
    if (conflict.method == .lp_certificate) try out.writeAll("  A minimal conflicting subset, if the certificate is large: `mica query solution::iis` (can take seconds).\n");
}

/// The certificate grouped by declaration and bound side, then the decision
/// bounds it uses and the contradiction: what the lower bounds need exceeds
/// what the upper bounds and decision bounds allow.
fn certificate(a: Allocator, out: *std.Io.Writer, model: *const Model, multipliers: []const f64, report: *Inspection) !void {
    const m = model.matrix;
    const Key = struct { declaration: u32, lower: bool };
    const Sum = struct { name: []const u8, count: usize = 0, total: f64 = 0, smallest: f64 = std.math.inf(f64), largest: f64 = 0, first: usize = 0 };
    var groups: std.AutoArrayHashMapUnmanaged(Key, Sum) = .empty;
    defer groups.deinit(a);
    // The combined row: each decision's summed weighted coefficient.
    const combined = try a.alloc(f64, model.variables.len);
    defer a.free(combined);
    @memset(combined, 0);
    var need: f64 = 0;
    var allow: f64 = 0;
    for (multipliers, 0..) |y, row| {
        if (y == 0) continue;
        const lower = y > 0;
        const bound = if (lower) m.lower[row] else m.upper[row];
        const root = model.roots[m.roots[row]];
        const entry = try groups.getOrPut(a, .{ .declaration = root.declaration, .lower = lower });
        if (!entry.found_existing) entry.value_ptr.* = .{ .name = root.name, .first = row };
        const group = entry.value_ptr;
        group.count += 1;
        group.total += @abs(y) * bound;
        group.smallest = @min(group.smallest, @abs(y));
        group.largest = @max(group.largest, @abs(y));
        if (lower) need += y * bound else allow += @abs(y) * bound;
        for (m.columns[m.starts[row]..m.starts[row + 1]], m.values[m.starts[row]..m.starts[row + 1]]) |col, value| combined[col] += y * value;
    }
    try out.writeAll("  Certificate from the LP relaxation: these comparisons, weighted and added up, contradict each other.\n");
    for (groups.keys(), groups.values()) |key, group| {
        try out.print("  {s} [{s}]: {d} instance{s}, ", .{ group.name, if (key.lower) "lower" else "upper", group.count, if (group.count == 1) "" else "s" });
        if (group.smallest == group.largest) {
            try out.print("bounds sum to {d}", .{group.total / group.largest});
            if (group.largest != 1) try out.print(" (weight {d})", .{group.largest});
        } else try out.print("weighted bounds sum to {d} (weights {d} to {d})", .{ group.total, group.smallest, group.largest });
        try out.writeAll(if (key.lower) ", needed at least\n" else ", allowed at most\n");
        if (group.count == 1) {
            try out.writeAll("     ");
            try report.conflictRow(model, group.first, if (key.lower) "lower" else "upper");
        }
    }
    // The combined row must reach `need`; decision bounds cap what it can.
    var reach: f64 = 0;
    var used: usize = 0;
    for (model.variables, combined) |v, z| {
        if (@abs(z) <= 1e-9) continue;
        const lo = if (v.kind == .binary) @max(0, v.lower) else v.lower;
        const hi = if (v.kind == .binary) @min(1, v.upper) else v.upper;
        reach += if (z > 0) z * hi else z * lo;
        used += 1;
    }
    if (used > 0) try out.print("  Decision bounds: {d} decision{s} can add at most {d}.\n", .{ used, if (used == 1) "" else "s", reach });
    try out.print("  Together: needed at least {d}, but at most {d} is possible (short by {d}).\n", .{ need, allow + reach, need - allow - reach });
    try out.writeAll("  Every comparison and its weight: `mica query solution::certificate`.\n");
}

const StepKey = struct { declaration: u32, side: Propagation.Bound, decision: u32, column: u32, bound: Propagation.Bound, value: u64, rounded: bool };
const DeclaredKey = struct { decision: u32, column: u32, bound: Propagation.Bound, value: u64 };

/// Members of a group are positions in its source list, linked in order
/// through a `next` slice owned by the caller (one entry per position).
const Group = struct {
    const end = std.math.maxInt(usize);
    count: usize = 0,
    first: usize = end,
    last: usize = end,

    fn add(group: *Group, next: []usize, position: usize) void {
        next[position] = end;
        if (group.count == 0) group.first = position else next[group.last] = position;
        group.last = position;
        group.count += 1;
    }

    /// Yields member positions in source order.
    const Iterator = struct {
        next: []const usize,
        position: usize,

        fn get(it: *Iterator) ?usize {
            if (it.position == end) return null;
            const position = it.position;
            it.position = it.next[position];
            return position;
        }
    };

    fn members(group: Group, next: []const usize) Iterator {
        return .{ .next = next, .position = group.first };
    }
};

/// Reductions grouped by requirement, decision field, and derived bound (they
/// repeat per key tuple), then the contradiction and the declared bounds used.
fn propagation(a: Allocator, out: *std.Io.Writer, model: *const Model, state: *const Propagation, explanation: Propagation.Explanation, report: *Inspection) !void {
    const m = model.matrix;
    const events = state.events.items;
    var steps: std.AutoArrayHashMapUnmanaged(StepKey, Group) = .empty;
    defer steps.deinit(a);
    try steps.ensureTotalCapacity(a, explanation.events.len);
    const step_next = try a.alloc(usize, explanation.events.len);
    defer a.free(step_next);
    for (explanation.events, 0..) |index, position| {
        const event = events[@backingInt(index)];
        const v = model.variables[event.column];
        const entry = steps.getOrPutAssumeCapacity(.{ .declaration = model.roots[m.roots[event.row]].declaration, .side = event.side, .decision = v.declaration, .column = v.column, .bound = event.bound, .value = @bitCast(event.value), .rounded = event.rounded });
        if (!entry.found_existing) entry.value_ptr.* = .{};
        entry.value_ptr.add(step_next, position);
    }
    if (explanation.events.len != 0) try out.print("  Derivation by bound propagation ({d} reductions in {d} group{s}):\n", .{ explanation.events.len, steps.count(), if (steps.count() == 1) "" else "s" });
    for (steps.keys(), steps.values(), 1..) |key, group, step| {
        const first = events[@backingInt(explanation.events[group.first])];
        try out.print("  {d}. {s} [{t}] implies ", .{ step, model.roots[m.roots[first.row]].name, key.side });
        try report.field(model.variables[first.column]);
        try out.print(" {s} {d}", .{ if (key.bound == .lower) ">=" else "<=", first.value });
        if (group.count > 1) try out.print(" for {d} decisions", .{group.count});
        try out.writeAll(if (key.rounded) "; rounded to an integer\n" else "\n");
        var previous_row: ?u32 = null;
        var it = group.members(step_next);
        while (it.get()) |position| {
            const event = events[@backingInt(explanation.events[position])];
            if (previous_row != event.row) {
                try out.writeAll("     ");
                try report.conflictRow(model, event.row, @tagName(event.side));
                previous_row = event.row;
            }
            try out.writeAll("       => ");
            try report.variable(model.variables[event.column]);
            try out.print(" {s} {d} (was {d})\n", .{ if (event.bound == .lower) ">=" else "<=", event.value, event.previous_value });
        }
    }
    try out.writeAll("  Contradiction: ");
    switch (state.conflict.?) {
        .row => |r| {
            const limit = if (r.side == .upper) m.upper[r.index] else m.lower[r.index];
            const shortfall = if (r.side == .upper) r.activity - limit else limit - r.activity;
            try report.conflictRow(model, r.index, @tagName(r.side));
            try out.print("     the {s} achievable activity is {d}, but the {t} bound is {d} (short by {d})\n", .{ if (r.side == .upper) "smallest" else "largest", r.activity, r.side, limit, shortfall });
        },
        .column => |col| {
            try report.variable(model.variables[col]);
            try out.print(" must be >= {d} and <= {d}\n", .{ state.lower[col], state.upper[col] });
        },
    }
    var declared: std.AutoArrayHashMapUnmanaged(DeclaredKey, Group) = .empty;
    defer declared.deinit(a);
    try declared.ensureTotalCapacity(a, explanation.declared.len);
    const declared_next = try a.alloc(usize, explanation.declared.len);
    defer a.free(declared_next);
    for (explanation.declared, 0..) |d, position| {
        const v = model.variables[d.column];
        const value = if (d.bound == .lower) state.declared_lower[d.column] else state.declared_upper[d.column];
        const entry = declared.getOrPutAssumeCapacity(.{ .decision = v.declaration, .column = v.column, .bound = d.bound, .value = @bitCast(value) });
        if (!entry.found_existing) entry.value_ptr.* = .{};
        entry.value_ptr.add(declared_next, position);
    }
    if (declared.count() > 0) try out.writeAll("  Declared decision bounds used:\n");
    for (declared.keys(), declared.values()) |key, group| {
        const v = model.variables[explanation.declared[group.first].column];
        try out.writeAll("    ");
        if (group.count == 1) try report.variable(v) else try report.field(v);
        try out.print(" {s} {d} ({t})", .{ if (key.bound == .lower) ">=" else "<=", @as(f64, @bitCast(key.value)), v.kind });
        if (group.count > 1) {
            try out.print(" for {d} decisions: ", .{group.count});
            var it = group.members(declared_next);
            var j: usize = 0;
            while (it.get()) |position| : (j += 1) {
                if (j > 0) try out.writeAll(", ");
                try report.variable(model.variables[explanation.declared[position].column]);
            }
        }
        try out.writeByte('\n');
    }
}

/// Instances named per source excerpt; the conflict relation has them all.
const source_examples = 5;

/// Each conflicting requirement declaration's source once, with a few of its
/// conflicting instances. Runs saved without a source map print none.
fn sources(a: Allocator, entries: []const source_map.Entry, out: *std.Io.Writer, model: *const Model, affected: []const bool, report: *Inspection) !void {
    var declarations: std.AutoArrayHashMapUnmanaged(u32, Group) = .empty;
    defer declarations.deinit(a);
    const next = try a.alloc(usize, model.roots.len);
    defer a.free(next);
    for (model.roots, affected, 0..) |root, yes, i| if (yes) {
        const entry = try declarations.getOrPut(a, root.declaration);
        if (!entry.found_existing) entry.value_ptr.* = .{};
        entry.value_ptr.add(next, i);
    };
    for (declarations.keys(), declarations.values()) |declaration, group| {
        const first = model.roots[group.first];
        for (entries) |source_entry| {
            if (source_entry.declaration != declaration) continue;
            var parsed = try std.json.parseFromSlice(std.json.Value, a, source_entry.json, .{});
            defer parsed.deinit();
            if (parsed.value != .object) return error.InvalidArtifact;
            const file = parsed.value.object.get("file") orelse return error.InvalidArtifact;
            const source_line = parsed.value.object.get("line") orelse return error.InvalidArtifact;
            const source_text = parsed.value.object.get("text") orelse return error.InvalidArtifact;
            if (file != .string or source_line != .integer or source_text != .string) return error.InvalidArtifact;
            try out.writeAll("\nSource for ");
            if (group.count == 1) {
                try report.identity(first.declaration, first.name, first.keys);
            } else {
                try out.print("{s} ({d} instances{s} ", .{ first.name, group.count, if (group.count > source_examples) ", e.g." else ":" });
                var it = group.members(next);
                var j: usize = 0;
                while (it.get()) |root| : (j += 1) {
                    if (j == source_examples) break;
                    if (j > 0) try out.writeAll(", ");
                    const metadata = model.roots[root];
                    try report.identity(metadata.declaration, metadata.name, metadata.keys);
                }
                if (group.count > source_examples) try out.print("; `solution::{s}::inConflict` lists all", .{first.name});
                try out.writeByte(')');
            }
            try out.print(":\n  {s}:{d}\n{s}\n", .{ file.string, source_line.integer, source_text.string });
        }
    }
}
