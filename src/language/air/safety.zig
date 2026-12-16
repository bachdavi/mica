//! Finite binding analysis and safety checks.
const std = @import("std");
const Air = @import("../Air.zig");
const profile = @import("../../diagnostics/profile.zig");
const RefMask = @import("../RefMask.zig");
const progress = @import("../../diagnostics/progress.zig");
const Analyzer = @import("Analyzer.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const Definition = Air.Definition;
const Ref = Air.Ref;
const valueKnown = Air.valueKnown;

pub fn isVariable(a: *const Analyzer, ref: Ref) bool {
    return switch (a.builder.instructions.items[ref].data) {
        .arg, .variable => true,
        else => false,
    };
}

fn isBound(a: *const Analyzer, ref: Ref, bound: RefMask) bool {
    return valueKnown(a.builder.instructions.items, ref, bound);
}

pub fn bind(a: *const Analyzer, ref: Ref, bound: RefMask) bool {
    if (!isVariable(a, ref) or bound.get(ref)) return false;
    bound.set(ref, true);
    return true;
}

pub fn init(a: *Analyzer) Bindings {
    return .{ .a = a };
}

pub const Bindings = struct {
    a: *Analyzer,

    // Binding analysis is a monotone fixed point, independent of conjunction
    // order. OR exports only the intersection; NOT and forall export nothing.
    pub fn saturate(self: *const Bindings, ref: Ref, bound: RefMask) Allocator.Error!void {
        const a = self.a;
        // Expansion may append instructions while checks still use template refs.
        assert(bound.start + bound.bits.bit_length <= a.builder.instructions.items.len);
        assert(ref >= bound.start and ref - bound.start < bound.bits.bit_length);
        // Each successful round must bind at least one previously unbound ref.
        var rounds: usize = 0;
        while (try self.propagate(ref, bound)) {
            rounds += 1;
            assert(rounds <= bound.bits.bit_length);
        }
    }

    pub fn propagate(self: *const Bindings, ref: Ref, bound: RefMask) Allocator.Error!bool {
        const a = self.a;
        var changed = false;
        switch (a.builder.instructions.items[ref].data) {
            .reduce => |reduce| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                if (reduce.input) |input| try self.saturate(input, inner);
                if (!a.lowering.ranging_heads) for (reduce.groups) |group| if (inner.get(group)) {
                    changed = bind(a, group, bound) or changed;
                };
                for (reduce.aggregates) |agg| {
                    const ready = for (agg.arguments) |arg| {
                        if (!isBound(a, arg, inner)) break false;
                    } else true;
                    if (ready) changed = bind(a, agg.result, bound) or changed;
                }
            },
            .call => |call| {
                if (a.builder.relations.items[call.relation].metadata.properties.requires_binding) {
                    // A function never supplies its inputs, even if its
                    // implementation happens to enumerate them.
                    const last = call.arguments.len - 1;
                    for (call.arguments[0..last]) |arg| {
                        if (!isBound(a, arg, bound)) break;
                    } else changed = bind(a, call.arguments[last], bound);
                } else for (call.arguments) |arg| {
                    changed = bind(a, arg, bound) or changed;
                }
            },
            .external => |external| for (external.arguments) |arg| {
                changed = bind(a, arg, bound) or changed;
            },
            .equal => |b| {
                if (isBound(a, b.lhs, bound)) changed = bind(a, b.rhs, bound) or changed;
                if (isBound(a, b.rhs, bound)) changed = bind(a, b.lhs, bound) or changed;
            },
            .logical_and => |b| {
                // Branch-local reads cannot replace the domain that the
                // guard partitions, even if both branches mention the key.
                if (a.lowering.ranging_heads and a.builder.instructions.items[b.lhs].value_guard) return false;
                changed = try self.propagate(b.lhs, bound);
                changed = (try self.propagate(b.rhs, bound)) or changed;
            },
            .logical_or => |b| {
                const left = try bound.copy(a.scratch);
                defer left.deinit(a.scratch);
                const right = try bound.copy(a.scratch);
                defer right.deinit(a.scratch);
                try self.saturate(b.lhs, left);
                try self.saturate(b.rhs, right);
                left.intersect(right);
                changed = bound.merge(left) or changed;
            },
            .exists => |q| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                try self.saturate(q.body, inner);
                for (q.variables) |variable| inner.set(variable, false);
                changed = bound.merge(inner) or changed;
            },
            else => {},
        }
        return changed;
    }

    pub fn requireBound(self: *const Bindings, ref: Ref, bound: RefMask) Error!void {
        const a = self.a;
        switch (a.builder.instructions.items[ref].data) {
            .math => |math| return self.requireBound(math.input, bound),
            .convert => |conv| return self.requireBound(conv.input, bound),
            .builtin => |b| for (b.inputs) |input| try self.requireBound(input, bound),
            .string_match => |s| {
                try self.requireBound(s.lhs, bound);
                try self.requireBound(s.rhs, bound);
            },
            .add, .subtract, .multiply, .divide, .remainder => |pair| {
                try self.requireBound(pair.lhs, bound);
                return self.requireBound(pair.rhs, bound);
            },
            else => {},
        }
        if (isBound(a, ref, bound)) return;
        const inst = a.builder.instructions.items[ref];
        const name = switch (inst.data) {
            .arg, .variable => |name| name,
            else => unreachable,
        };
        const failure = a.failAt(.unsafe_variable, inst.location, "variable '{s}' has no finite range in this branch", .{name});
        if (failure == error.AnalysisFailed and inst.data == .arg)
            a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "Bind '{s}' to a finite domain, e.g. `{s} in r` in the body or `{s} in domain` in a keyed head. If the caller supplies it, declare a `function` returning one value.", .{ name, name, name });
        return failure;
    }

    /// Check free references under NOT/forall without mistaking locally
    /// quantified variables for inputs supplied by the enclosing scope.
    fn requireInputs(self: *const Bindings, ref: Ref, bound: RefMask) Error!void {
        const a = self.a;
        switch (a.builder.instructions.items[ref].data) {
            .math => |math| try self.requireInputs(math.input, bound),
            .convert => |conv| try self.requireInputs(conv.input, bound),
            .builtin => |b| for (b.inputs) |input| try self.requireInputs(input, bound),
            .string_match => |s| {
                try self.requireInputs(s.lhs, bound);
                try self.requireInputs(s.rhs, bound);
            },
            // Source restrictions are checked by lowerReducer. The generated
            // absence test can contain a nested contribution definition.
            .reduce => |reduce| for (reduce.groups) |group| try self.requireBound(group, bound),
            .arg, .variable => try self.requireBound(ref, bound),
            .call => |call| for (call.arguments) |arg| {
                try self.requireBound(arg, bound);
            },
            .external => |external| for (external.arguments) |arg| {
                try self.requireBound(arg, bound);
            },
            .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .logical_and, .logical_or => |b| {
                try self.requireInputs(b.lhs, bound);
                try self.requireInputs(b.rhs, bound);
            },
            .logical_not => |operand| try self.requireInputs(operand, bound),
            .exists => |q| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                for (q.variables) |variable| inner.set(variable, true);
                try self.requireInputs(q.body, inner);
            },
            .forall => |q| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                inner.set(q.variable, true);
                try self.requireInputs(q.body, inner);
            },
            else => {},
        }
    }

    fn validatePredicate(self: *const Bindings, ref: Ref, bound: RefMask) Error!void {
        try self.saturate(ref, bound);
        return self.validateSaturated(ref, bound);
    }

    /// `validatePredicate` with `bound` already saturated for `ref`: the
    /// fixed point of a conjunction holds for each of its conjuncts, so they
    /// are not saturated again (that would cost O(k²) for k conjuncts).
    fn validateSaturated(self: *const Bindings, ref: Ref, bound: RefMask) Error!void {
        const a = self.a;
        switch (a.builder.instructions.items[ref].data) {
            .call => |call| if (a.builder.relations.items[call.relation].metadata.properties.requires_binding) {
                for (call.arguments[0 .. call.arguments.len - 1]) |arg| try self.requireBound(arg, bound);
            },
            .external => |external| for (external.arguments) |arg| {
                try self.requireBound(arg, bound);
            },
            .reduce => |reduce| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                for (reduce.aggregates) |agg| inner.set(agg.result, false);
                if (reduce.input) |input| try self.validatePredicate(input, inner);
                for (reduce.locals) |local| try self.requireBound(local, inner);
                for (reduce.groups) |group| try self.requireBound(group, inner);
                for (reduce.aggregates) |agg| for (agg.arguments) |arg| {
                    try self.requireBound(arg, inner);
                };
                inner.clear();
                for (reduce.groups) |group| inner.set(group, true);
                for (reduce.aggregates) |agg| inner.set(agg.result, true);
                if (reduce.post) |post| try self.validatePredicate(post, inner);
            },
            .logical_and => |b| {
                try self.validateSaturated(b.lhs, bound);
                try self.validateSaturated(b.rhs, bound);
            },
            .logical_or => |b| {
                const left = try bound.copy(a.scratch);
                defer left.deinit(a.scratch);
                const right = try bound.copy(a.scratch);
                defer right.deinit(a.scratch);
                try self.validatePredicate(b.lhs, left);
                try self.validatePredicate(b.rhs, right);
            },
            .logical_not => |operand| {
                try self.requireInputs(operand, bound);
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                try self.validatePredicate(operand, inner);
            },
            .exists => |q| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                try self.validatePredicate(q.body, inner);
                if (a.builder.instructions.items[q.body].data != .reduce)
                    for (q.variables) |variable| try self.requireBound(variable, inner);
            },
            .forall => |q| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                inner.set(q.variable, true);
                try self.requireInputs(q.body, inner);
                try self.validatePredicate(q.body, inner);
            },
            .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |b| {
                try self.requireBound(b.lhs, bound);
                try self.requireBound(b.rhs, bound);
            },
            else => {},
        }
    }

    pub fn checkSafety(self: *const Bindings, definitions: []const Definition) Error!void {
        if (definitions.len == 0) return;
        const status = progress.start("Checking bindings", 0);
        defer status.end();
        const block = profile.beginBlock("air.check_safety");
        defer profile.endBlock(block);
        for (definitions) |def| try self.checkDefinition(def);
    }

    fn checkDefinition(self: *const Bindings, def: Definition) Error!void {
        const a = self.a;
        switch (a.builder.instructions.items[def.body].data) {
            .facts, .empty => return,
            else => {},
        }
        const bound = try RefMask.init(a.scratch, def.start, def.end);
        defer bound.deinit(a.scratch);
        const signature = a.builder.relations.items[def.relation];
        if (signature.metadata.properties.requires_binding) {
            for (signature.key.declared()) |key| bound.set(def.parameters[key], true);
        }
        try self.validatePredicate(def.body, bound);
        const parameters = if (signature.kind == .variable) def.parameters[0..signature.kind.variable.key_count] else def.parameters;
        for (parameters) |param| try self.requireBound(param, bound);
    }
};
