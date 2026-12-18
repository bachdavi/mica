//! Fingerprint the lowered computation, not source positions. One key covers
//! a whole recursive component. A dependency outside it must already have a
//! key, so an uncacheable stage also excludes every stage that reads it.
//! Keys, names and hit flags live in the grounding scratch arena.
const std = @import("std");
const SolverModel = @import("../solver/Model.zig");
const run_results = @import("../storage/run_results.zig");
const affine_cache = @import("../storage/affine_cache.zig");
const Plan = @import("../planning/Plan.zig");
const Air = @import("../language/Air.zig");
const GroundPlan = @import("../planning/GroundPlan.zig");
const model = @import("model.zig");
const Grounding = @import("Grounding.zig");
const Database = @import("Database.zig");
const evaluator = @import("evaluator.zig");
const MatrixFamily = @import("MatrixFamily.zig");
const Constraints = @import("../solver/Constraints.zig");
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const external = @import("../connector/external.zig");
const types = @import("../types.zig");
const Reuse = @This();
const Allocator = std.mem.Allocator;
const Fingerprint = DatabaseFile.Fingerprint;

keys: []?Fingerprint,
hits: []bool,
families: []?MatrixFamily,
symbolic: []bool,
graph: GroundPlan,
outputs: []Output,
cached: []bool,

const Output = struct {
    key: ?Fingerprint = null,
    names: []const []const u8 = &.{},
    entries: []const *const DatabaseFile.Entry = &.{},

    dynamic: bool = false,
};

const Lookup = struct {
    a: Allocator,
    db: *DatabaseFile,
    reuse: Reuse,

    /// Fixed schemas have one name per table. A variable-width result
    /// uses one mandatory table to locate all outputs from that execution.
    pub fn lookup(self: *Lookup, i: usize, node: GroundPlan.Node) !bool {
        const out = &self.reuse.outputs[i];
        const key = out.key orelse return false;
        if (out.names.len == 0) return false;
        if (out.dynamic) {
            const hit = try self.db.cachedWithCatalog(out.names[0], key) orelse return false;
            var entries: std.ArrayList(*const DatabaseFile.Entry) = .empty;
            for (hit.catalog) |*entry| {
                const saved = entry.fingerprint orelse continue;
                if (std.mem.eql(u64, &saved, &key)) try entries.append(self.a, entry);
            }
            out.entries = entries.items;
        } else {
            const entries = try self.a.alloc(*const DatabaseFile.Entry, out.names.len);
            // Different consumers can hit different generations.
            for (entries, out.names) |*entry, name| {
                entry.* = (if (node.needed) try self.db.cached(name, key) else self.db.cachedInMemory(name, key)) orelse return false;
            }
            out.entries = entries;
        }
        // Keep the saved run queryable even when no live operator needs
        // these bytes. Loading is deferred until after demand propagation.
        for (out.entries) |entry| try self.db.reuse(entry);
        self.reuse.cached[i] = true;
        return true;
    }
};

pub fn prepare(a: Allocator, gpa: Allocator, plan: *const Plan, air: *const Air, state: *Database, db: *DatabaseFile, policy: Constraints.Policy) !Reuse {
    const n = plan.relations.len;
    const graph = try GroundPlan.init(a, plan, air);
    const self: Reuse = .{
        .keys = try a.alloc(?Fingerprint, n),
        .hits = try a.alloc(bool, n),
        .families = try a.alloc(?MatrixFamily, n),
        .symbolic = try a.alloc(bool, n),
        .graph = graph,
        .outputs = try a.alloc(Output, graph.nodes.len),
        .cached = try a.alloc(bool, graph.nodes.len),
    };
    @memset(self.keys, null);
    @memset(self.hits, false);
    @memset(self.outputs, .{});
    @memset(self.cached, false);
    @memset(self.families, null);
    @memset(self.symbolic, false);
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    for (graph.nodes, self.outputs) |node, *out| {
        _ = scratch.reset(.retain_capacity);
        switch (node.op) {
            .evaluate => |i| {
                const stage = plan.stages[i];
                const key = try self.fingerprint(scratch.allocator(), plan, stage, db) orelse continue;
                out.key = key;
                for (stage.relations) |id| self.keys[id] = key;
                if (self.symbolic[stage.relations[0]] or stage.initial_rules.len == 0) continue;
                if (!stage.recursive and stage.initial_rules.len == 1 and evaluator.snapshotEntry(plan, state, stage.initial_rules[0]) != null) continue;
                const names = try a.alloc([]const u8, stage.relations.len);
                for (stage.relations, names) |id, *name| name.* = try std.fmt.allocPrint(a, "derived/{s}", .{plan.relations[id].name});
                out.names = names;
            },
            .layout => out.key = self.operatorKey(node, plan, policy),
            .constraint_rows, .objective_terms => |rule_id| {
                const id = plan.rules[rule_id].target;
                self.families[id] = .{};
                out.key = self.operatorKey(node, plan, policy);
                const names = try a.alloc([]const u8, 3);
                for (names, [_][]const u8{ "roots", "rows", "terms" }) |*name, part|
                    name.* = try std.fmt.allocPrint(a, "matrix/{s}/{s}", .{ part, plan.relations[id].name });
                out.names = names;
            },
            .assemble => {
                if (air.entity_literals.len != 0 or air.selections.len != 0) continue;
                out.key = self.operatorKey(node, plan, policy);
                out.names = &.{"declaration"};
                out.dynamic = true;
            },
        }
    }
    var lookup: Lookup = .{ .a = a, .db = db, .reuse = self };
    try graph.demand(&lookup);
    for (plan.stages, 0..) |stage, i| for (stage.relations) |id| {
        self.hits[id] = !graph.nodes[i].needed or self.cached[i];
    };
    return self;
}

pub fn deinit(self: Reuse, gpa: Allocator) void {
    for (self.families) |*family| if (family.*) |*f| f.deinit(gpa);
}

fn operatorKey(self: Reuse, node: GroundPlan.Node, plan: *const Plan, policy: Constraints.Policy) ?Fingerprint {
    var hash = std.crypto.hash.Blake3.init(.{});
    hash.update("mica.physical.1");
    hash.update(@tagName(node.op));
    if (node.op == .assemble) {
        hash.update(std.mem.asBytes(&run_results.format_version));
        hash.update(&.{@backingInt(policy)});
        if (policy == .native_from) hash.update(std.mem.asBytes(&policy.native_from));
        // Final roots refer to declaration numbers, unlike local families.
        for (plan.stages) |stage| for (stage.relations) |id| {
            hash.update(std.mem.asBytes(&id));
            const name = plan.relations[id].name;
            hash.update(std.mem.asBytes(&name.len));
            hash.update(name);
        };
    }
    for (node.inputs) |id| {
        const key = self.outputs[@backingInt(id)].key orelse return null;
        hash.update(std.mem.asBytes(&key));
    }
    var result: Fingerprint = undefined;
    hash.final(std.mem.asBytes(&result));
    return result;
}

pub fn restore(self: Reuse, gpa: Allocator, plan: *const Plan, state: *Database, db: *DatabaseFile) !?SolverModel {
    for (self.graph.nodes, self.outputs, self.cached) |node, out, cached| {
        if (!node.needed or !cached) continue;
        switch (node.op) {
            .evaluate => |i| for (plan.stages[i].relations, out.entries) |id, entry| {
                const target = &state.relations[id];
                if (!std.mem.eql(types.Type, target.schema, entry.schema)) return error.InvalidDatabase;
                const loaded = try db.load(gpa, entry);
                target.deinit(gpa);
                target.* = loaded;
            },
            .constraint_rows, .objective_terms => |rule_id| {
                const f = &self.families[plan.rules[rule_id].target].?;
                for (&f.tables, out.entries) |*table, entry| table.* = try db.load(gpa, entry);
            },
            .assemble => return try run_results.readModel(gpa, db),
            .layout => unreachable,
        }
    }
    return null;
}

/// Execute the matrix suffix of the same schedule after evaluation and
/// integrity checks. The family tables live through assembly and staging.
pub fn execute(self: Reuse, gpa: Allocator, plan: *const Plan, state: *const Database, grounding: *Grounding, options: model.Options, policy: Constraints.Policy) model.Error!SolverModel {
    for (self.graph.nodes, self.cached) |node, cached| {
        if (!node.needed or cached) continue;
        switch (node.op) {
            .constraint_rows, .objective_terms => |rule_id| {
                const rule = plan.rules[rule_id];
                try model.materializeFamily(gpa, plan, state, grounding, options, rule, &self.families[rule.target].?);
            },
            .assemble => {
                var assembly = options;
                assembly.families = self.families;
                return model.buildFor(gpa, plan, state, grounding, assembly, policy);
            },
            .evaluate, .layout => {},
        }
    }
    unreachable;
}

pub fn stageMisses(self: Reuse, gpa: Allocator, plan: *const Plan, state: *const Database, grounding: *const Grounding, result: *const SolverModel, db: *DatabaseFile) !void {
    for (self.graph.nodes, self.outputs, self.cached) |node, out, cached| {
        if (!node.needed or cached) continue;
        if (node.op != .assemble and (out.key == null or out.names.len == 0)) continue;
        switch (node.op) {
            .evaluate => |i| for (plan.stages[i].relations, out.names) |id, name| {
                try db.stage(name, &state.relations[id], out.key);
            },
            .constraint_rows, .objective_terms => |rule_id| {
                const f = &self.families[plan.rules[rule_id].target].?;
                if (f.pending.items.len != 0) continue;
                for (&f.tables, out.names) |*table, name| {
                    try table.*.?.freeze(gpa);
                    try db.stage(name, &table.*.?, out.key);
                }
            },
            .assemble => {
                // Lazy rounds and diagnostic-producing stages need live
                // state. In that case the final solve publishes the model.
                const key = if (result.drops.len == 0 and result.expect_failures.len == 0) out.key else null;
                try affine_cache.stage(gpa, db, plan, state, grounding, key);
                if (key != null) try run_results.stageModel(gpa, db, result, key);
            },
            .layout => unreachable,
        }
    }
}

fn fingerprint(self: Reuse, a: Allocator, plan: *const Plan, stage: Plan.Stage, db: *const DatabaseFile) !?Fingerprint {
    if (stage.round) return null;
    var bytes = std.Io.Writer.Allocating.init(a);
    const w = &bytes.writer;
    // Bump this domain when operator semantics change.
    try w.writeAll("mica.evaluation.2");
    var symbolic = false;
    for (stage.relations) |id| {
        const r = plan.relations[id];
        if (r.role == .results) return null;
        if (r.kind != .relation or r.guarded or std.mem.indexOfScalar(bool, r.symbolic, true) != null) symbolic = true;
        try std.json.Stringify.value(.{ r.name, r.columns, r.checked_key, r.read_prefix, r.kind, r.symbolic, r.guarded, r.role, r.entities, r.requires_binding }, .{}, w);
        if (r.role.choiceView()) |view| try std.json.Stringify.value(plan.relations[view].name, .{}, w);
    }
    for (stage.initial_rules) |rule_id| {
        const rule = plan.rules[rule_id];
        if (rule.changes.len != 0) return null;
        const domain: ?u32 = if (rule.domain == .op) rule.domain.op - rule.start else null;
        try std.json.Stringify.value(.{ plan.relations[rule.target].name, rule.root - rule.start, rule.end - rule.start, rule.sink, domain }, .{}, w);
        for (plan.graph.operators[rule.start..rule.end]) |*op| {
            if (op.guarded or op.data == .decisions or op.data == .guard) symbolic = true;
            try w.writeByte(@intFromBool(op.guarded));
            for (op.columns) |column| {
                if (column.symbolic) symbolic = true;
                try w.writeByte(@intFromBool(column.symbolic));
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
                            if (self.symbolic[id]) symbolic = true;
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
                inline .filter, .guard, .select, .extend, .project => |*unary| unary.input -= rule.start,
                .reduce => |*reduce| {
                    reduce.input -= rule.start;
                    if (reduce.domain) |*input| input.* -= rule.start;
                },
                .decisions => |*d| {
                    d.input -= rule.start;
                    try std.json.Stringify.value(plan.relations[d.relation].name, .{}, w);
                    d.relation = 0;
                },
            }
            try std.json.Stringify.value(data, .{}, w);
        }
    }
    for (stage.relations) |id| self.symbolic[id] = symbolic;
    return DatabaseFile.digest(bytes.written());
}
