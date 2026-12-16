//! Fingerprint the lowered computation, not source positions. One key covers
//! a whole recursive component. A dependency outside it must already have a
//! key, so an uncacheable stage also excludes every stage that reads it.
//! Keys, names and hit flags live in the grounding scratch arena.
const std = @import("std");
const assert = std.debug.assert;
const Plan = @import("../planning/Plan.zig");
const Database = @import("Database.zig");
const evaluator = @import("evaluator.zig");
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const external = @import("../connector/external.zig");
const types = @import("../types.zig");
const Reuse = @This();
const Allocator = std.mem.Allocator;
const Fingerprint = DatabaseFile.Fingerprint;

keys: []?Fingerprint,
names: [][]const u8,
hits: []bool,
direct: []bool,

pub fn prepare(a: Allocator, gpa: Allocator, plan: *const Plan, state: *Database, db: *DatabaseFile) !Reuse {
    const n = plan.relations.len;
    const self: Reuse = .{
        .keys = try a.alloc(?Fingerprint, n),
        .names = try a.alloc([]const u8, n),
        .hits = try a.alloc(bool, n),
        .direct = try a.alloc(bool, n),
    };
    @memset(self.keys, null);
    @memset(self.hits, false);
    @memset(self.direct, false);
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    for (plan.stages) |stage| {
        _ = scratch.reset(.retain_capacity);
        const key = try self.fingerprint(scratch.allocator(), plan, stage, db) orelse continue;
        var hit = true;
        for (stage.relations) |id| {
            const name = try std.fmt.allocPrint(a, "derived/{s}", .{plan.relations[id].name});
            self.names[id] = name;
            self.keys[id] = key;
        }
        // A direct scan already reads a persisted block. Never serialize
        // its transient column descriptors as a second copy of that input.
        if (!stage.recursive and stage.initial_rules.len == 1 and evaluator.snapshotEntry(plan, state, stage.initial_rules[0]) != null) {
            self.direct[stage.relations[0]] = true;
            continue;
        }
        for (stage.relations) |id| {
            if (try db.cached(self.names[id], key) == null) hit = false;
        }
        if (!hit) continue;
        for (stage.relations) |id| {
            const entry = (try db.cached(self.names[id], key)).?;
            const target = &state.relations[id];
            if (!std.mem.eql(types.Type, target.schema, entry.schema)) return error.InvalidDatabase;
            const loaded = try db.load(gpa, entry);
            target.deinit(gpa);
            target.* = loaded;
            try db.reuse(entry);
            self.hits[id] = true;
        }
    }
    return self;
}

pub fn stageMisses(self: Reuse, state: *const Database, db: *DatabaseFile) !void {
    assert(state.relations.len == self.keys.len);
    for (state.relations, self.keys, self.hits, 0..) |*relation, key, hit, i| {
        if (hit or self.direct[i] or key == null) continue;
        try db.stage(self.names[i], relation, key);
    }
}

fn fingerprint(self: Reuse, a: Allocator, plan: *const Plan, stage: Plan.Stage, db: *const DatabaseFile) !?Fingerprint {
    if (stage.round or stage.initial_rules.len == 0) return null;
    var bytes = std.Io.Writer.Allocating.init(a);
    const w = &bytes.writer;
    // Bump this domain when operator semantics change.
    try w.writeAll("mica.evaluation.1");
    for (stage.relations) |id| {
        const r = plan.relations[id];
        if (r.kind != .relation or r.guarded or r.role == .results or std.mem.indexOfScalar(bool, r.symbolic, true) != null) return null;
        try std.json.Stringify.value(.{ r.name, r.columns, r.checked_key, r.read_prefix }, .{}, w);
    }
    for (stage.initial_rules) |rule_id| {
        const rule = plan.rules[rule_id];
        if (rule.sink != null or rule.changes.len != 0) return null;
        try std.json.Stringify.value(.{ plan.relations[rule.target].name, rule.root - rule.start, rule.end - rule.start }, .{}, w);
        for (plan.graph.operators[rule.start..rule.end]) |*op| {
            if (op.guarded or op.data == .decisions or op.data == .guard) return null;
            for (op.columns) |column| {
                if (column.symbolic) return null;
                try w.writeByte(@backingInt(column.type));
            }
            try w.writeByte(255);
            var data = op.data;
            // Global operator numbers can change when an unrelated definition
            // gains a rule. Edges here are local to the rule.
            switch (data) {
                .scan => |*scan| switch (scan.source) {
                    .relation => |id| {
                        try std.json.Stringify.value(plan.relations[id].name, .{}, w);
                        if (std.mem.indexOfScalar(Plan.RelationId, stage.relations, id) == null) {
                            const dep = self.keys[id] orelse return null;
                            try w.writeAll(std.mem.asBytes(&dep));
                        }
                        scan.source = .{ .relation = 0 };
                    },
                    .external => {
                        const source = external.ofScan(op, try a.alloc(types.Type, scan.arguments.len));
                        const entry = db.find(try external.entryName(a, source)) orelse return null;
                        const key = entry.fingerprint orelse return null;
                        try w.writeAll(std.mem.asBytes(&key));
                    },
                    else => {},
                },
                inline .join, .anti_join, .union_set => |*binary, tag| {
                    binary.left -= rule.start;
                    binary.right -= rule.start;
                    if (tag == .join) {
                        if (binary.provisional) |*range| {
                            range.start -= rule.start;
                            range.end -= rule.start;
                        }
                    }
                },
                inline .filter, .select, .extend, .project => |*unary| unary.input -= rule.start,
                .reduce => |*reduce| {
                    reduce.input -= rule.start;
                    if (reduce.domain) |*domain| domain.* -= rule.start;
                },
                .decisions, .guard => unreachable,
            }
            try std.json.Stringify.value(data, .{}, w);
        }
    }
    return DatabaseFile.digest(bytes.written());
}
