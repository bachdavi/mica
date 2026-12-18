//! Prove coverage from the definitions or independently checked inputs.
//! Plain scans identify a domain, with each tuple in column order.
//! All tables here are scratch, indexed by AIR relation ID.
const std = @import("std");
const Air = @import("Air.zig");
const Calls = @import("Calls.zig");
const Id = Air.RelationId;
const Ref = Air.Ref;
const Allocator = std.mem.Allocator;

const Coverage = struct {
    domain: Id,
    product: []const Id = &.{},
    width: usize,
    within: bool = false,
    complete: bool = false,
    /// Literal and external tables retain both checks. After solving we
    /// can also rely on data-only heads validated during grounding.
    checked_input: bool = false,
};

/// Facts about a conjunction over one tuple of keys. A single subset
/// suffices to restrict a join; every lookup must be total to cover it.
const Proof = struct {
    air: *const Air,
    facts: []const ?Coverage,
    domain: Id,
    product: []const Id = &.{},
    matched: usize = 0,
    arithmetic: bool = false,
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

    fn available(p: *const Proof, ref: Ref) bool {
        if (p.bound.isSet(ref) or std.mem.indexOfScalar(Ref, p.keys, ref) != null) return true;
        return switch (p.air.instructions[ref].data) {
            .constant => true,
            .add, .subtract, .multiply => |pair| p.arithmetic and p.available(pair.lhs) and p.available(pair.rhs),
            else => false,
        };
    }

    /// Match `x(k, v) or (not exists w { x(k, w) } and v = default)`.
    /// The absence test must cover exactly the same inputs, with a fresh
    /// witness in the output position. Neither branch supplies the key.
    fn defaulted(p: *Proof, some: Ref, missing: Ref) void {
        const insts = p.air.instructions;
        const call = switch (insts[some].data) {
            .call => |c| c,
            else => return p.reject(),
        };
        const branch = insts[missing].data;
        if (branch != .logical_and) return p.reject();
        const guard = insts[branch.logical_and.lhs].data;
        const fallback = insts[branch.logical_and.rhs].data;
        if (guard != .logical_not or fallback != .equal or !p.available(fallback.equal.rhs)) return p.reject();
        const witness = insts[guard.logical_not].data;
        if (witness != .exists or witness.exists.variables.len != 1) return p.reject();
        const row = insts[witness.exists.body].data;
        if (row != .call or row.call.relation != call.relation) return p.reject();
        var found = false;
        for (call.arguments, row.call.arguments) |arg, other| {
            if (other == witness.exists.variables[0]) {
                if (found or arg != fallback.equal.lhs) return p.reject();
                found = true;
            } else if (arg != other or !p.available(arg)) return p.reject();
        }
        if (!found) return p.reject();
        p.bind(fallback.equal.lhs);
    }

    fn visit(p: *Proof, ref: Ref, head: bool) void {
        switch (p.air.instructions[ref].data) {
            .logical_and => |pair| {
                p.visit(pair.lhs, head);
                p.visit(pair.rhs, head);
            },
            .exists => |q| p.visit(q.body, head),
            .logical_or => |pair| if (head) p.defaulted(pair.lhs, pair.rhs) else p.reject(),
            .reduce => |reduce| {
                if (!head or reduce.post != null) return p.reject();
                for (reduce.groups) |group| if (!p.available(group)) return p.reject();
                // Empty groups produce zero. Overflow still fails grounding
                // independently, so never remove the reduction itself.
                for (reduce.aggregates) |agg| {
                    if (agg.kind != .sum and agg.kind != .count) return p.reject();
                    p.bind(agg.result);
                }
            },
            .call => |call| {
                if (p.product.len != 0) {
                    var start: usize = 0;
                    for (p.product, 0..) |part, i| {
                        const end = start + p.air.relations[part].columns.len;
                        if (call.relation == part and std.mem.eql(Ref, call.arguments, p.keys[start..end])) {
                            p.matched |= @as(usize, 1) << @intCast(i);
                            if (@popCount(p.matched) == p.product.len) p.within = true;
                            return;
                        }
                        start = end;
                    }
                }
                if (call.arguments.len < p.keys.len or !std.mem.eql(Ref, call.arguments[0..p.keys.len], p.keys)) return p.reject();
                if (p.product.len == 0 and call.relation == p.domain) {
                    p.within = true;
                    return;
                }
                const fact = p.facts[call.relation] orelse return p.reject();
                if (fact.domain != p.domain or fact.width != p.keys.len or !std.mem.eql(Id, fact.product, p.product)) return p.reject();
                const checked = head and fact.checked_input;
                p.within = p.within or fact.within or checked;
                if (!fact.complete and !checked) return p.reject();
                for (call.arguments[p.keys.len..]) |arg| p.bind(arg);
            },
            .equal => |pair| {
                // A result or bound may copy a constant, key or earlier
                // lookup. Never treat a comparison on the key as a binding.
                if (!head) return p.reject();
                if (!p.available(pair.rhs)) return p.reject();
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

fn productScans(air: *const Air, body: Ref, keys: *[]const Ref, parts: *std.ArrayList(Id)) bool {
    switch (air.instructions[body].data) {
        .logical_and => |pair| return productScans(air, pair.lhs, keys, parts) and productScans(air, pair.rhs, keys, parts),
        .call => |call| {
            if (call.arguments.len > keys.len) return false;
            const id = scan(air, body, keys.*[0..call.arguments.len]) orelse return false;
            parts.appendBounded(id) catch return false;
            keys.* = keys.*[call.arguments.len..];
            return true;
        },
        else => return false,
    }
}

const Bounded = std.StringHashMapUnmanaged(void);

/// Conservative powers of two for a single f64 result. Only known data
/// and solved values (at most 2^64 in magnitude) can seed the proof.
/// A sum can have at most 2^64 contributions. Leave room for rounding;
/// an unknown operand or possible overflow keeps the runtime check.
fn magnitude(air: *const Air, d: *const Air.Definition, exponents: []const ?u16, powers: []?u16) ?u16 {
    @memset(powers[d.start..d.end], null);
    for (air.instructions[d.start..d.end], d.start..) |inst, i| switch (inst.data) {
        .arg, .variable => {},
        .constant => |v| if (v == .f64 and @abs(v.f64) <= Air.input_limit) {
            powers[i] = Air.input_exponent;
        },
        .call => |call| {
            const r = air.relations[call.relation];
            for (call.arguments, r.columns) |arg, ty| {
                if (ty != .f64) continue;
                if (air.instructions[arg].data != .variable) return null;
                powers[arg] = @max(powers[arg] orelse 0, exponents[call.relation] orelse return null);
            }
        },
        .add, .subtract, .multiply => |pair| {
            const left = powers[pair.lhs] orelse return null;
            const right = powers[pair.rhs] orelse return null;
            const exp = if (inst.data == .multiply) left + right + 1 else @max(left, right) + 2;
            if (exp > 1022) return null;
            powers[i] = exp;
        },
        .reduce => |reduce| for (reduce.aggregates) |agg| {
            if (agg.kind != .sum) return null;
            const exp = powers[agg.arguments[agg.arguments.len - 1]] orelse return null;
            if (exp > 956) return null;
            powers[agg.result] = exp + 66;
        },
        .equal => |pair| {
            const kind = air.instructions[pair.rhs].result_kind;
            if (kind != .scalar or kind.scalar != .f64) continue;
            const exp = powers[pair.rhs] orelse return null;
            if (air.instructions[pair.lhs].data != .arg and air.instructions[pair.lhs].data != .variable) return null;
            powers[pair.lhs] = @max(powers[pair.lhs] orelse 0, exp);
        },
        .logical_and, .logical_or, .logical_not, .exists, .less, .less_equal, .greater, .greater_equal, .not_equal => {},
        else => return null,
    };
    return powers[d.parameters[d.parameters.len - 1]];
}

fn magnitudes(a: Allocator, air: *const Air, counts: []const usize, bounded: *const Bounded) ![]const ?u16 {
    const exponents = try a.alloc(?u16, counts.len);
    @memset(exponents, null);
    const powers = try a.alloc(?u16, air.instructions.len);
    var pending = try Calls.Worklist.init(a, counts.len);
    for (air.relations, 0..) |r, i| {
        if (r.kind == .variable) {
            if (std.mem.indexOfScalar(Air.Type, r.columns[0..r.kind.variable.key_count], .f64) == null) exponents[i] = Air.input_exponent;
        } else if (!r.metadata.properties.reads_decisions and bounded.contains(r.name)) {
            exponents[i] = Air.input_exponent;
        } else if (r.metadata.properties.reads_decisions) pending.add(@intCast(i));
    }
    while (pending.pop()) |id| {
        if (exponents[id] != null or counts[id] != 1) continue;
        const d = air.firstDefinition(id).?;
        const r = air.relations[id];
        if (r.kind != .relation or r.metadata.properties.reads_results) continue;
        const cols = r.columns;
        if (cols.len == 0 or d.parameters.len != cols.len or cols[cols.len - 1] != .f64 or
            std.mem.countScalar(Air.Type, cols, .f64) != 1) continue;
        exponents[id] = magnitude(air, d, exponents, powers) orelse continue;
        for (air.calls.callers.get(id)) |caller| pending.add(caller);
    }
    return exponents;
}

fn prove(a: Allocator, air: *const Air, counts: []usize, bound: *std.DynamicBitSetUnmanaged, deferred: bool, bounded: ?*const Bounded) Allocator.Error![]?Coverage {
    const n = air.relations.len;
    for (counts, 0..) |*count, id| count.* = air.definitionCount(@intCast(id));
    for (air.changes) |change| counts[change.target] = 0;
    const facts = try a.alloc(?Coverage, n);
    @memset(facts, null);
    for (air.relations) |r| {
        const check = r.headDomain() orelse continue;
        if (!check.complete or counts[check.promised] != 1 or counts[check.target] != 1) continue;
        const promised = air.firstDefinition(check.promised).?;
        var storage: [@bitSizeOf(usize)]Id = undefined;
        var parts: std.ArrayList(Id) = .initBuffer(&storage);
        var remaining: []const Ref = promised.parameters;
        if (!productScans(air, promised.body, &remaining, &parts) or remaining.len != 0) continue;
        if (parts.items.len > 1 and bounded == null) continue;
        const target = air.relations[check.target];
        if (target.choiceBits() != null or target.choiceView() != null or target.metadata.properties.reads_results or
            (!deferred and target.kind != .variable and target.metadata.properties.reads_decisions)) continue;
        const width = promised.parameters.len;
        if (!target.identity().isPrefix(width)) continue;
        const body = air.firstDefinition(check.target).?.body;
        const input = switch (air.instructions[body].data) {
            .facts, .external => true,
            else => false,
        };
        facts[check.target] = .{
            .domain = parts.items[0],
            .product = if (parts.items.len > 1) try a.dupe(Id, parts.items) else &.{},
            .width = width,
            .checked_input = input or (deferred and !target.metadata.properties.reads_decisions),
        };
    }
    // Each fact grows at most twice: unknown -> within -> complete.
    // Revisit only its consumers, irrespective of declaration order.
    var pending = try Calls.Worklist.init(a, n);
    const exponents = if (bounded) |inputs| try magnitudes(a, air, counts, inputs) else null;
    for (facts, 0..) |fact, id| if (fact != null) pending.add(@intCast(id));
    while (pending.pop()) |id| {
        const fact = &facts[id].?;
        const d = air.firstDefinition(id).?;
        if (d.parameters.len < fact.width) continue;
        bound.setRangeValue(.{ .start = d.start, .end = d.end }, false);
        const arithmetic = exponents != null and exponents.?[id] != null;
        var p: Proof = .{
            .air = air,
            .facts = facts,
            .domain = fact.domain,
            .product = fact.product,
            .keys = d.parameters[0..fact.width],
            .bound = bound,
            .arithmetic = arithmetic,
        };
        p.visit(d.body, true);
        if (fact.product.len != 0 and !arithmetic) p.total = false;
        if (!p.within or (fact.within and !p.total)) continue;
        fact.within = true;
        fact.complete = p.total;
        for (air.calls.callers.get(id)) |caller| {
            if (facts[caller] != null and !facts[caller].?.complete) pending.add(caller);
        }
    }
    return facts;
}

/// Decision-dependent definitions are sliced out before the optimizer.
/// Prove their checks while their bodies and promised domains still exist.
pub fn redundantDeferred(a: Allocator, air: *const Air, bounded: ?*const Bounded) Allocator.Error![]const bool {
    var bound = try std.DynamicBitSetUnmanaged.initEmpty(a, air.instructions.len);
    const counts = try a.alloc(usize, air.relations.len);
    const facts = try prove(a, air, counts, &bound, true, bounded);
    const redundant = try a.alloc(bool, air.relations.len);
    @memset(redundant, false);
    for (air.relations, 0..) |r, id| {
        const check = r.headDomain() orelse continue;
        const fact = facts[check.target] orelse continue;
        redundant[id] = if (check.complete) fact.complete else fact.within;
    }
    return redundant;
}

/// Clear `keep` for proven checks. The returned mask identifies contribution
/// sites where the projection alone already restricts rows to the binder.
pub fn analyze(a: Allocator, air: *const Air, keep: []bool) Allocator.Error!?[]const bool {
    const n = air.relations.len;
    for (air.relations) |r| {
        if (r.headDomain() != null) break;
    } else return null;
    const counts = try a.alloc(usize, n);
    var bound = try std.DynamicBitSetUnmanaged.initEmpty(a, air.instructions.len);
    const facts = try prove(a, air, counts, &bound, false, null);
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
