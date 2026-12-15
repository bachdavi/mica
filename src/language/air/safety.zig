//! Finite binding analysis, expansion of predicates requiring bound inputs and safety checks.
const std = @import("std");
const Air = @import("../Air.zig");
const profile = @import("../../diagnostics/profile.zig");
const RefMask = @import("../RefMask.zig");
const progress = @import("../../diagnostics/progress.zig");
const Analyzer = @import("Analyzer.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const Aggregate = Air.Aggregate;
const Definition = Air.Definition;
const Inst = Air.Inst;
const Ref = Air.Ref;
const RelationId = Air.RelationId;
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

/// Propagation during lowering has no templates. Validation keeps the
/// pre-expansion index only while inlining, and the diagnostic map until
/// the final safety check. No pass state is stored on the analyzer.
pub fn init(a: *Analyzer) Bindings {
    return .{ .a = a };
}

pub const Bindings = struct {
    a: *Analyzer,
    definition_index: Air.DefinitionIndex = .{},
    bound_relations: []bool = &.{},
    binding_active: []bool = &.{},
    expanded_formals: std.AutoHashMapUnmanaged(Ref, void) = .empty,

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
                if (self.bound_relations.len != 0 and self.bound_relations[call.relation]) {
                    changed = try self.propagateBoundCall(call.relation, call.arguments, bound);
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
        if (failure == error.AnalysisFailed and inst.data == .variable and self.expanded_formals.contains(ref))
            a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "'{s}' is a parameter of the helper called here, whose body computes from it and does not bind it; pass a value that is bound around the call.", .{name});
        if (failure == error.AnalysisFailed and inst.data == .arg)
            a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "'{s}' is a head parameter, and only an entity type ranges a parameter over its rows; a scalar type does not. Bind '{s}' in the body, e.g. `{s} in 1..10` or a relation call `r({s})`.", .{ name, name, name, name });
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

    /// Infer the bindings a symbolic call can produce from its caller's inputs.
    /// Every union branch must provide a finite binding for an exported column.
    fn propagateBoundCall(self: *const Bindings, relation_id: RelationId, arguments: []const Ref, bound: RefMask) Allocator.Error!bool {
        const a = self.a;
        assert(arguments.len == a.builder.relations.items[relation_id].columns.len);
        if (self.binding_active[relation_id]) return false;
        self.binding_active[relation_id] = true;
        defer self.binding_active[relation_id] = false;
        const outputs = try a.scratch.alloc(bool, arguments.len);
        defer a.scratch.free(outputs);
        @memset(outputs, true);
        for (self.definition_index.get(relation_id)) |index| {
            const definition = a.builder.definitions.items[index];
            switch (a.builder.instructions.items[definition.body].data) {
                .facts, .empty => continue,
                else => {},
            }
            const inner = try RefMask.init(a.scratch, definition.start, definition.end);
            defer inner.deinit(a.scratch);
            for (definition.parameters, arguments) |parameter, arg| inner.set(parameter, isBound(a, arg, bound));
            try self.saturate(definition.body, inner);
            for (definition.parameters, outputs) |parameter, *output| output.* = output.* and inner.get(parameter);
        }
        var changed = false;
        for (arguments, outputs) |arg, output| if (output) {
            changed = bind(a, arg, bound) or changed;
        };
        return changed;
    }

    /// Relations that cannot be enumerated independently become call-site
    /// predicates. This semantic expansion runs even with plan optimization off.
    pub fn inlineBoundRelations(self: *Bindings) Error!void {
        const a = self.a;
        const block = profile.beginBlock("air.inline_bound_relations");
        defer profile.endBlock(block);
        const has_predicates = for (a.builder.definitions.items) |definition| {
            switch (a.builder.instructions.items[definition.body].data) {
                .facts, .empty => {},
                else => break true,
            }
        } else false;
        if (!has_predicates) return;
        // Later checks see only finite calls. Keep the provenance needed
        // for diagnostics but never reuse pre-expansion definition indices.
        defer self.* = .{ .a = a, .expanded_formals = self.expanded_formals };
        self.definition_index = try .init(a.scratch, a.builder.relations.items.len, a.builder.definitions.items);
        self.bound_relations = try a.scratch.alloc(bool, a.builder.relations.items.len);
        self.binding_active = try a.scratch.alloc(bool, a.builder.relations.items.len);
        @memset(self.bound_relations, false);
        @memset(self.binding_active, false);
        while (true) {
            var changed = false;
            for (a.builder.definitions.items) |definition| {
                if (self.bound_relations[definition.relation] or a.builder.relations.items[definition.relation].kind != .relation) continue;
                // An expectation's instances are enumerated, never a predicate of
                // its callers: an unbounded one is an error (`checkSafety`).
                if (a.builder.relations.items[definition.relation].metadata.role == .instances) continue;
                switch (a.builder.instructions.items[definition.body].data) {
                    .facts, .empty => continue,
                    else => {},
                }
                const bound = try RefMask.init(a.scratch, definition.start, definition.end);
                defer bound.deinit(a.scratch);
                try self.saturate(definition.body, bound);
                for (definition.parameters) |parameter| if (!bound.get(parameter)) {
                    self.bound_relations[definition.relation] = true;
                    changed = true;
                    break;
                };
            }
            if (!changed) break;
        }
        if (std.mem.indexOfScalar(bool, self.bound_relations, true) == null) return;
        var expansion: BoundExpansion = .{
            .bindings = self,
            .a = a,
            .templates = try a.scratch.dupe(Definition, a.builder.definitions.items),
            .active = try a.scratch.alloc(bool, self.bound_relations.len),
            .used = try a.scratch.alloc(bool, self.bound_relations.len),
            .fact_relations = try a.scratch.alloc(?RelationId, a.builder.definitions.items.len),
        };
        @memset(expansion.active, false);
        @memset(expansion.used, false);
        @memset(expansion.fact_relations, null);
        for (expansion.templates) |definition| {
            if (self.bound_relations[definition.relation]) continue;
            if (!expansion.needsExpansion(definition.body)) {
                try expansion.definitions.append(a.gpa, definition);
                continue;
            }
            var mapping: std.AutoHashMapUnmanaged(Ref, Ref) = .empty;
            defer mapping.deinit(a.scratch);
            const start: Ref = @intCast(a.builder.instructions.items.len);
            const parameters = try expansion.refs(definition.parameters, &mapping);
            const body = try expansion.clone(definition.body, &mapping);
            const bounds = try a.gpa.dupe(Definition.Bound, definition.bounds);
            for (bounds) |*bound| bound.value = mapping.get(bound.value).?;
            try expansion.definitions.append(a.gpa, .{
                .relation = definition.relation,
                .parameters = parameters,
                .bounds = bounds,
                .start = start,
                .end = @intCast(a.builder.instructions.items.len),
                .body = body,
                .domain_columns = definition.domain_columns,
            });
        }
        // A standalone unsafe definition still has no caller supplying a domain.
        // Outputs are analyzed with the model later (`query.checkOutputs`):
        // one of them may be the caller, and that analysis checks the rest.
        // Callers first: a helper only another unused helper calls is not
        // the mistake (`define inv(x: f64) { double(x, 4.0) }` leaves `x` open).
        for ([_]bool{ false, true }) |called| for (expansion.templates) |definition| {
            if (a.mode.hasDeferredChecks()) break;
            if (!self.bound_relations[definition.relation] or expansion.used[definition.relation]) continue;
            const has_caller = for (a.builder.edges.items) |edge| {
                if (edge.to == definition.relation and edge.from != edge.to) break true;
            } else false;
            if (has_caller != called) continue;
            const bound = try RefMask.init(a.scratch, definition.start, definition.end);
            defer bound.deinit(a.scratch);
            try self.saturate(definition.body, bound);
            for (definition.parameters) |parameter| try self.requireBound(parameter, bound);
        };
        a.builder.definitions = expansion.definitions;
        for (self.bound_relations, a.builder.relations.items[0..self.bound_relations.len]) |symbolic, *signature|
            signature.metadata.properties.requires_binding = symbolic;
    }

    const BoundExpansion = struct {
        bindings: *Bindings,
        a: *Analyzer,
        templates: []const Definition,
        active: []bool,
        used: []bool,
        fact_relations: []?RelationId,
        definitions: std.ArrayList(Definition) = .empty,

        fn needsExpansion(e: *const BoundExpansion, ref: Ref) bool {
            return switch (e.a.builder.instructions.items[ref].data) {
                .call => |call| e.bindings.bound_relations[call.relation],
                .logical_and, .logical_or => |pair| e.needsExpansion(pair.lhs) or e.needsExpansion(pair.rhs),
                .logical_not => |operand| e.needsExpansion(operand),
                .exists => |q| e.needsExpansion(q.body),
                .forall => |q| e.bindings.bound_relations[q.relation] or e.needsExpansion(q.body),
                .reduce => |r| (if (r.input) |input| e.needsExpansion(input) else false) or (if (r.post) |post| e.needsExpansion(post) else false),
                else => false,
            };
        }

        fn emit(e: *BoundExpansion, original: Inst, data: Inst.Data) Allocator.Error!Ref {
            var inst = original;
            inst.data = data;
            return e.a.appendInstruction(inst, null);
        }

        fn refs(e: *BoundExpansion, source: []const Ref, mapping: *std.AutoHashMapUnmanaged(Ref, Ref)) Error![]const Ref {
            const result = try e.a.gpa.alloc(Ref, source.len);
            for (source, result) |ref, *dest| dest.* = try e.clone(ref, mapping);
            return result;
        }

        fn clone(e: *BoundExpansion, ref: Ref, mapping: *std.AutoHashMapUnmanaged(Ref, Ref)) Error!Ref {
            assert(ref < e.a.builder.instructions.items.len);
            if (mapping.get(ref)) |result| return result;
            const original = e.a.builder.instructions.items[ref];
            const data: Inst.Data = switch (original.data) {
                .arg, .variable, .constant, .empty, .unit => original.data,
                .external => |external| .{ .external = .{ .table = external.table, .width = external.width, .columns = external.columns, .arguments = try e.refs(external.arguments, mapping) } },
                .call => |call| blk: {
                    const args = try e.refs(call.arguments, mapping);
                    if (e.bindings.bound_relations[call.relation]) {
                        const result = try e.expand(call.relation, args, original);
                        try mapping.put(e.a.scratch, ref, result);
                        return result;
                    }
                    break :blk .{ .call = .{ .relation = call.relation, .arguments = args } };
                },
                inline .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .logical_and, .logical_or, .range => |pair, tag| @unionInit(Inst.Data, @tagName(tag), Inst.Binary{ .lhs = try e.clone(pair.lhs, mapping), .rhs = try e.clone(pair.rhs, mapping) }),
                .math => |math| .{ .math = .{ .function = math.function, .input = try e.clone(math.input, mapping) } },
                .convert => |conv| .{ .convert = .{ .function = conv.function, .input = try e.clone(conv.input, mapping) } },
                .builtin => |b| .{ .builtin = .{ .function = b.function, .inputs = try e.refs(b.inputs, mapping) } },
                .string_match => |s| .{ .string_match = .{ .function = s.function, .lhs = try e.clone(s.lhs, mapping), .rhs = try e.clone(s.rhs, mapping) } },
                .logical_not => |operand| .{ .logical_not = try e.clone(operand, mapping) },
                .exists => |q| .{ .exists = .{ .variables = try e.refs(q.variables, mapping), .body = try e.clone(q.body, mapping) } },
                .forall => |q| blk: {
                    if (e.bindings.bound_relations[q.relation]) return e.a.failAt(.unsafe_variable, original.location, "this forall needs a finite range, but '{s}' only filters values given to it; range over a relation with rows", .{e.a.builder.relations.items[q.relation].name});
                    break :blk .{ .forall = .{ .variable = try e.clone(q.variable, mapping), .relation = q.relation, .body = try e.clone(q.body, mapping) } };
                },
                .reduce => |r| blk: {
                    const aggregates = try e.a.gpa.alloc(Aggregate, r.aggregates.len);
                    for (r.aggregates, aggregates) |agg, *dest| dest.* = .{
                        .kind = agg.kind,
                        .arguments = try e.refs(agg.arguments, mapping),
                        .result = try e.clone(agg.result, mapping),
                        .location = agg.location,
                        .parameter = agg.parameter,
                        .default = agg.default,
                    };
                    break :blk .{ .reduce = .{
                        .input = if (r.input) |input| try e.clone(input, mapping) else null,
                        .post = if (r.post) |post| try e.clone(post, mapping) else null,
                        .groups = try e.refs(r.groups, mapping),
                        .locals = try e.refs(r.locals, mapping),
                        .coverage = r.coverage,
                        .aggregates = aggregates,
                    } };
                },
                .row => |values| .{ .row = try e.refs(values, mapping) },
                .facts => |rows| .{ .facts = try e.refs(rows, mapping) },
            };
            const result = try e.emit(original, data);
            try mapping.put(e.a.scratch, ref, result);
            return result;
        }

        fn expand(e: *BoundExpansion, relation_id: RelationId, args: []const Ref, call: Inst) Error!Ref {
            assert(e.bindings.bound_relations[relation_id]);
            assert(args.len == e.a.builder.relations.items[relation_id].columns.len);
            assert(e.templates.len == e.fact_relations.len);
            if (e.active[relation_id]) return e.a.failAt(.unsafe_variable, call.location, "'{s}' is recursive, so it needs its own range for these columns; it cannot take them from the caller", .{e.a.builder.relations.items[relation_id].name});
            e.active[relation_id] = true;
            e.used[relation_id] = true;
            defer e.active[relation_id] = false;
            var combined: ?Ref = null;
            for (e.bindings.definition_index.get(relation_id)) |index| {
                const definition = e.templates[index];
                const branch = if (e.a.builder.instructions.items[definition.body].data == .facts or e.a.builder.instructions.items[definition.body].data == .empty) blk: {
                    // Keep finite fact/range branches as ordinary scans, even
                    // when another definition makes their union symbolic.
                    const finite_id = e.fact_relations[index] orelse create: {
                        const id: RelationId = @intCast(e.a.builder.relations.items.len);
                        var signature = e.a.builder.relations.items[relation_id];
                        signature.name = try std.fmt.allocPrint(e.a.gpa, "$boundFacts{d}", .{index});
                        try e.a.builder.relations.append(e.a.gpa, signature);
                        var facts = definition;
                        facts.relation = id;
                        try e.definitions.append(e.a.gpa, facts);
                        e.fact_relations[index] = id;
                        break :create id;
                    };
                    break :blk try e.emit(call, .{ .call = .{ .relation = finite_id, .arguments = args } });
                } else blk: {
                    var mapping: std.AutoHashMapUnmanaged(Ref, Ref) = .empty;
                    defer mapping.deinit(e.a.scratch);
                    const formals = try e.a.gpa.alloc(Ref, definition.parameters.len);
                    for (definition.parameters, formals) |parameter, *formal| {
                        const inst = e.a.builder.instructions.items[parameter];
                        assert(inst.data == .arg);
                        // Located at the call: a parameter the call leaves
                        // without a finite range is reported there.
                        var located = inst;
                        located.location = call.location;
                        formal.* = try e.emit(located, .{ .variable = inst.data.arg });
                        try e.bindings.expanded_formals.put(e.a.scratch, formal.*, {});
                        try mapping.put(e.a.scratch, parameter, formal.*);
                    }
                    var body = try e.clone(definition.body, &mapping);
                    for (formals, args) |formal, arg| {
                        const equality = try e.emit(call, .{ .equal = .{ .lhs = formal, .rhs = arg } });
                        body = try e.emit(call, .{ .logical_and = .{ .lhs = equality, .rhs = body } });
                    }
                    break :blk try e.emit(call, .{ .exists = .{ .variables = formals, .body = body } });
                };
                combined = if (combined) |left| try e.emit(call, .{ .logical_or = .{ .lhs = left, .rhs = branch } }) else branch;
            }
            assert(combined != null);
            return combined.?;
        }
    };

    pub fn checkSafety(self: *const Bindings) Error!void {
        const a = self.a;
        const status = progress.start("Checking bindings", 0);
        defer status.end();
        const block = profile.beginBlock("air.check_safety");
        defer profile.endBlock(block);
        for (a.builder.definitions.items) |def| {
            switch (a.builder.instructions.items[def.body].data) {
                .facts, .empty => continue,
                else => {},
            }
            const bound = try RefMask.init(a.scratch, def.start, def.end);
            defer bound.deinit(a.scratch);
            try self.validatePredicate(def.body, bound);
            const signature = a.builder.relations.items[def.relation];
            const parameters = if (signature.kind == .variable) def.parameters[0..signature.kind.variable.key_count] else def.parameters;
            for (parameters) |param| try self.requireBound(param, bound);
        }
    }
};
