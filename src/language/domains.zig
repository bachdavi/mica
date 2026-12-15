//! Prove coverage from the definitions, never from the promise alone.
//! One plain relation scan identifies a domain, with the entire tuple in
//! column order. All tables here are scratch, indexed by AIR relation ID.
const std = @import("std");
const Air = @import("Air.zig");
const Id = Air.RelationId;
const Ref = Air.Ref;
const Allocator = std.mem.Allocator;

const Coverage = struct {
    domain: Id,
    width: usize,
    within: bool = false,
    complete: bool = false,
};

/// Facts about a conjunction over one tuple of keys. A single subset
/// suffices to restrict a join; every lookup must be total to cover it.
const Proof = struct {
    air: *const Air,
    facts: []const ?Coverage,
    domain: Id,
    keys: []const Ref,
    /// Only fresh outputs may be bound. Reusing one is a filter.
    bound: *std.DynamicBitSetUnmanaged,
    within: bool = false,
    total: bool = true,

    fn bind(p: *Proof, ref: Ref) void {
        switch (p.air.instructions[ref].data) {
            .arg, .variable => {},
            else => return p.reject(),
        }
        if (p.bound.isSet(ref) or std.mem.indexOfScalar(Ref, p.keys, ref) != null) return p.reject();
        p.bound.set(ref);
    }

    fn reject(p: *Proof) void {
        p.total = false;
    }

    fn visit(p: *Proof, ref: Ref, head: bool) void {
        switch (p.air.instructions[ref].data) {
            .logical_and => |pair| {
                p.visit(pair.lhs, head);
                p.visit(pair.rhs, head);
            },
            .exists => |q| p.visit(q.body, head),
            .call => |call| {
                if (call.arguments.len < p.keys.len or !std.mem.eql(Ref, call.arguments[0..p.keys.len], p.keys)) return p.reject();
                if (call.relation == p.domain) {
                    p.within = true;
                    return;
                }
                const fact = p.facts[call.relation] orelse return p.reject();
                if (fact.domain != p.domain or fact.width != p.keys.len) return p.reject();
                p.within = p.within or fact.within;
                if (!fact.complete) return p.reject();
                for (call.arguments[p.keys.len..]) |arg| p.bind(arg);
            },
            .equal => |pair| {
                // A result or bound may copy a constant, key or earlier
                // lookup. Never treat a comparison on the key as a binding.
                if (!head) return p.reject();
                if (p.air.instructions[pair.rhs].data != .constant and !p.bound.isSet(pair.rhs) and
                    std.mem.indexOfScalar(Ref, p.keys, pair.rhs) == null) return p.reject();
                p.bind(pair.lhs);
            },
            else => p.reject(),
        }
    }
};

fn scan(air: *const Air, body: Ref, keys: []const Ref) ?Id {
    const data = air.instructions[body].data;
    if (data != .call or keys.len == 0 or !std.mem.eql(Ref, data.call.arguments, keys)) return null;
    const relation = air.relations[data.call.relation];
    if (relation.kind != .relation or relation.metadata.properties.reads_decisions or relation.metadata.properties.reads_results or
        relation.metadata.properties.requires_binding or relation.columns.len != keys.len) return null;
    return data.call.relation;
}

/// Clear `keep` for proven checks. The returned mask identifies contribution
/// sites where the projection alone already restricts rows to the binder.
pub fn analyze(a: Allocator, air: *const Air, keep: []bool) Allocator.Error!?[]const bool {
    const n = air.relations.len;
    for (air.relations) |r| {
        if (r.headDomain() != null) break;
    } else return null;
    const counts = try a.alloc(usize, n);
    for (counts, 0..) |*count, id| count.* = air.definitionCount(@intCast(id));
    for (air.changes) |change| counts[change.target] = 0;
    const facts = try a.alloc(?Coverage, n);
    @memset(facts, null);
    for (air.relations) |r| {
        const check = r.headDomain() orelse continue;
        if (!check.complete or counts[check.promised] != 1 or counts[check.target] != 1) continue;
        const promised = air.firstDefinition(check.promised).?;
        const domain = scan(air, promised.body, promised.parameters) orelse continue;
        const target = air.relations[check.target];
        if (target.choiceBits() != null or target.choiceView() != null or target.metadata.properties.reads_results or
            (target.kind != .variable and target.metadata.properties.reads_decisions)) continue;
        const width = promised.parameters.len;
        if (target.kind == .variable) {
            if (target.kind.variable.key_count != width) continue;
        } else {
            if (target.key.declared().len != width) continue;
            for (target.key.declared(), 0..) |col, i| {
                if (col != i) break;
            } else {
                facts[check.target] = .{ .domain = domain, .width = width };
            }
            continue;
        }
        facts[check.target] = .{ .domain = domain, .width = width };
    }
    var bound = try std.DynamicBitSetUnmanaged.initEmpty(a, air.instructions.len);
    // Facts only grow. A short chain of exact lookups is common; leave
    // longer chains checked rather than iterating without a bound.
    for (0..8) |_| {
        var changed = false;
        for (facts, 0..) |*slot, id| {
            const fact = if (slot.*) |*f| f else continue;
            if (fact.complete) continue;
            const d = air.firstDefinition(@intCast(id)).?;
            if (d.parameters.len < fact.width) continue;
            bound.setRangeValue(.{ .start = d.start, .end = d.end }, false);
            var p: Proof = .{ .air = air, .facts = facts, .domain = fact.domain, .keys = d.parameters[0..fact.width], .bound = &bound };
            p.visit(d.body, true);
            if (!p.within) continue;
            if (!fact.within or p.total) changed = true;
            fact.within = true;
            fact.complete = p.total;
        }
        if (!changed) break;
    }
    for (air.relations, 0..) |r, id| {
        const check = r.headDomain() orelse continue;
        const fact = facts[check.target] orelse continue;
        if (!(if (check.complete) fact.complete else fact.within)) continue;
        keep[id] = false;
        for (air.calls.callees.get(@intCast(id))) |dep| {
            if (air.relations[dep].metadata.role == .instances and air.calls.callers.get(dep).len == 1) keep[dep] = false;
        }
    }
    const elide = try a.alloc(bool, n);
    @memset(elide, false);
    // Bound expansion can share a report. Only optimize a unique site.
    for (air.instructions) |inst| if (inst.data == .reduce) {
        if (inst.data.reduce.coverage) |site| counts[site.report] += 1;
    };
    for (air.definitions) |d| for (air.instructions[d.start..d.end]) |inst| {
        if (inst.data != .reduce) continue;
        const reduce = inst.data.reduce;
        const site = reduce.coverage orelse continue;
        if (counts[site.report] != 2 or reduce.groups.len != 0) continue;
        const pair = air.instructions[reduce.input.?].data.logical_and;
        const keys = reduce.locals[0..site.keys];
        const domain = scan(air, pair.lhs, keys) orelse continue;
        bound.setRangeValue(.{ .start = d.start, .end = d.end }, false);
        var p: Proof = .{ .air = air, .facts = facts, .domain = domain, .keys = keys, .bound = &bound };
        p.visit(pair.rhs, false);
        if (p.total) keep[site.report] = false;
        elide[site.report] = p.within;
    };
    return elide;
}
