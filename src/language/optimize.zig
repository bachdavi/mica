//! AIR optimization passes (`Air.Options.optimize`). `Air.analyzeWithOptions` runs
//! them after analysis and all of its checks succeeded, so diagnostics never
//! depend on them. They preserve what is observable (`Air.observable`):
//! requirement instances, the solver model and solution, and which
//! declarations reach an undefined operation.
//!
//! Relations keep their IDs, names and columns. Definitions are rewritten or
//! dropped (an inlined relation has none left), and the instruction array is
//! rebuilt with one contiguous window
//! per kept definition (every ref a definition uses lies in its window, as
//! `Plan` requires); refs are renumbered.
//!
//! Domain proofs (`domains.zig`) can discharge generated checks and remove
//! redundant aggregate binders even in objectives. General simplification
//! is limited to ordinary relations independent of decisions
//! (`rewritableRelations`). Requirement bodies assert their
//! data comparisons (a false one is a false instance, not a missing one),
//! comparisons on decisions are constraints rather than filters or bindings,
//! and `choose` bodies carry bound refs; all of those keep the AIR analysis
//! produced.
//!
//! Rewrites never change where an undefined operation is reached
//! (`semantics/Mica/Reach.lean`): a partial operation is folded only where
//! it has a value and never moved, `always or φ` keeps its `or` when `φ` may
//! be undefined, and equalities propagate only variables that always have a
//! value (`partialVariables`). Aggregate scopes are copied unchanged: their
//! groups are anchored by the bindings around them, and their contributions
//! are exact sums converted once.
//!
//! The rows of ordinary relations are internal (`Air.Options.optimize`), so a
//! relation called once may be inlined into its caller (`Inlined`), which
//! then never materializes it. Only bodies without partial operations are
//! inlined: planning runs the caller's other clauses before a partial
//! operation of the body, so fewer rows would reach it.
//!
//! Lifetimes: the new instructions, definitions and sources are allocated in
//! the AIR arena (the old arrays stay there unreferenced until `Air.deinit`);
//! constants and names are shared with the analyzed instructions, which the
//! same arena owns. Per-definition windows live in a scratch arena that is
//! reset for every definition.
const std = @import("std");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Air = @import("Air.zig");
const EqualityClasses = @import("EqualityClasses.zig");
const Ast = @import("Ast.zig");
const types = @import("../types.zig");
const constant_fold = @import("constant_fold.zig");
const domains = @import("domains.zig");
const conversion = @import("../evaluation/conversion.zig");
const math = @import("../evaluation/math.zig");
const strings = @import("../evaluation/strings.zig");
const builtins = @import("../evaluation/builtins.zig");
const snaptest = @import("../testing/snaptest.zig");

const Ref = Air.Ref;
const Inst = Air.Inst;
const Value = types.Value;

/// Rewriting a definition repeats until nothing changes: a folded constant
/// can define a variable the next round propagates. Bounded, as a guard.
const max_rounds = 8;

/// Runs every pass over `air` when `air.optimized`, which must have analyzed
/// without diagnostics: drops what is not `Air.observable`, inlines
/// single-use definitions, then rewrites the rest (`transform`). `gpa` backs
/// temporary storage only.
pub fn run(gpa: Allocator, air: *Air) Allocator.Error!void {
    assert(air.diagnostics.len == 0);
    if (!air.optimized) return;
    var scratch_state = std.heap.ArenaAllocator.init(gpa);
    defer scratch_state.deinit();
    const scratch = scratch_state.allocator();
    if (air.unoptimized_sources.len == 0) air.unoptimized_sources = try externalSources(air.arena.allocator(), air);
    const keep = try air.observable(scratch);
    const redundant = try domains.analyze(scratch, air, keep);
    const rewritable = try rewritableRelations(scratch, air);
    const inlined: Inlined = try .find(scratch, air, keep, rewritable);
    try transform(gpa, air, keep, rewritable, inlined, redundant);
}

/// A query has already selected its own roots. Preserve each materialized
/// relation, but propagate equalities before planning joins, just as for
/// grounding. In particular, two reads through a key field share a key.
pub fn query(gpa: Allocator, air: *Air) Allocator.Error!void {
    assert(!air.optimized);
    const keep = try gpa.alloc(bool, air.relations.len);
    defer gpa.free(keep);
    @memset(keep, true);
    try transform(gpa, air, keep, keep, null, null);
    air.optimized = true;
}

/// Keeps the definitions of the relations in `keep`, replaces the calls of
/// `inlined` relations by their bodies, and rewrites each kept definition:
/// constant folding, equality propagation and formula simplification
/// (where `rewritable`), then keyed call merging.
fn transform(gpa: Allocator, air: *Air, keep: []const bool, rewritable: []const bool, inlined: ?Inlined, redundant: ?[]const bool) Allocator.Error!void {
    assert(keep.len == air.relations.len and rewritable.len == air.relations.len);
    const owned = air.arena.allocator();
    var instructions: std.ArrayList(Inst) = try .initCapacity(owned, air.instructions.len);
    var definitions: std.ArrayList(Air.Definition) = try .initCapacity(owned, air.definitions.len);
    var window_state = std.heap.ArenaAllocator.init(gpa);
    defer window_state.deinit();
    for (air.definitions) |definition| {
        if (!keep[definition.relation]) continue;
        // Its body replaces its only call.
        if (inlined) |set| if (set.definition[definition.relation] != null) continue;
        _ = window_state.reset(.retain_capacity);
        const local = window_state.allocator();
        var window = if (inlined) |set| (if (set.calls(air.instructions, definition))
            try Inliner.definition(local, air.instructions, air.definitions, set, definition)
        else
            try Window.extract(local, air.instructions, definition)) else try Window.extract(local, air.instructions, definition);
        if (redundant) |elide| {
            var changed = false;
            for (window.insts) |*inst| {
                if (inst.data != .reduce) continue;
                const reduce = &inst.data.reduce;
                const site = reduce.coverage orelse continue;
                if (!elide[site.report]) continue;
                reduce.input = window.insts[reduce.input.?].data.logical_and.rhs;
                reduce.coverage = null;
                changed = true;
            }
            if (changed) window = try window.compact(local);
        }
        if (rewritable[definition.relation] and window.formula()) window = try optimizeWindow(local, window);
        if (window.formula()) window = try mergeKeyedCalls(local, window, air.relations);
        definitions.appendAssumeCapacity(try window.commit(owned, &instructions, definition.relation));
    }
    try air.setDefinitions(definitions.items, instructions.items);
}

/// Relations whose definitions may be rewritten, indexed by relation ID:
/// ordinary relations that read no decision, so no decision value,
/// requirement or objective is involved.
fn rewritableRelations(scratch: Allocator, air: *const Air) Allocator.Error![]bool {
    const result = try scratch.alloc(bool, air.relations.len);
    for (air.relations, result) |relation, *ok| ok.* = relation.kind == .relation and !relation.metadata.properties.reads_decisions;
    return result;
}

/// Mandatory after binding and cycle checks, even without optimization.
/// Merge identical keyed calls *before* copying templates, so repeated
/// applications at each level of a function chain share the same witness.
pub fn expandFunctions(scratch: Allocator, owned: Allocator, relations: []const Air.Relation, definitions: *std.ArrayList(Air.Definition), instructions: *std.ArrayList(Inst)) Allocator.Error!void {
    for (relations) |relation| {
        if (relation.metadata.properties.requires_binding) break;
    } else return;
    const set = Inlined{ .definition = try scratch.alloc(?u32, relations.len), .mandatory = true };
    @memset(set.definition, null);
    const sources = try scratch.dupe(Air.Definition, definitions.items);
    for (sources, 0..) |source, i| {
        if (relations[source.relation].metadata.properties.requires_binding)
            set.definition[source.relation] = @intCast(i);
    }
    for (sources) |*source| {
        if (!set.calls(instructions.items, source.*)) continue;
        const window = try (try Window.extract(scratch, instructions.items, source.*)).compact(scratch);
        var merger = try Merger.init(scratch, window.insts, relations);
        merger.only = set;
        try merger.plan();
        if (merger.changed) {
            const shared = try merger.rewrite(window);
            source.* = try shared.commit(owned, instructions, source.relation);
        }
    }
    definitions.clearRetainingCapacity();
    for (sources) |source| {
        if (set.definition[source.relation] != null) continue;
        if (!set.calls(instructions.items, source)) {
            definitions.appendAssumeCapacity(source);
            continue;
        }
        const expanded = try Inliner.definition(scratch, instructions.items, sources, set, source);
        definitions.appendAssumeCapacity(try expanded.commit(owned, instructions, source.relation));
    }
}

/// Relations replaced by their bodies, indexed by relation ID.
const Inlined = struct {
    mandatory: bool = false,
    /// Indexed by relation ID: the index (into `Air.definitions`) of an
    /// inlined relation's only definition; null for relations kept as such.
    definition: []?u32,

    /// Inlined relations: ordinary relations without decisions
    /// (`rewritable`) whose rows a run does not check (no keys, not read by
    /// value, no entity-typed data), defined once by a formula over distinct parameters,
    /// not recursive, without partial operations (so every consumer row that
    /// reaches one of the consumer's operations reaches it as before, and no
    /// operation of the body is reached by fewer rows), and called exactly
    /// once among the `keep` definitions: by a `call` (not a `forall`
    /// domain), outside any aggregate scope, in the formula of another
    /// rewritable ordinary relation. Requirement, objective and `choose` bodies
    /// assert or constrain, so nothing is inlined into them.
    fn find(scratch: Allocator, air: *const Air, keep: []const bool, rewritable: []const bool) Allocator.Error!Inlined {
        const relations = air.relations.len;
        const uses = try scratch.alloc(u32, relations);
        @memset(uses, 0);
        const eligible = try scratch.alloc(bool, relations);
        @memset(eligible, false);
        const sites = try scratch.alloc(Site, relations);
        // AIR definitions own disjoint ref ranges. Only equalities from
        // their positive outer conjunctions enter these classes.
        const classes = try EqualityClasses.init(scratch, air.instructions.len);
        // Callees per definition, for the recursion check.
        const callees = try scratch.alloc(std.ArrayList(Air.RelationId), relations);
        for (callees) |*list| list.* = .empty;
        for (air.definitions) |definition| {
            if (!keep[definition.relation]) continue;
            const consumer = definition.relation;
            const into = rewritable[consumer] and air.relations[consumer].kind == .relation;
            if (into) collectEqualities(air, definition.body, classes);
            var walk: UseWalk = .{ .air = air, .uses = uses, .eligible = eligible, .sites = sites, .body = definition.body, .into = into, .consumer = consumer, .callees = &callees[consumer], .scratch = scratch };
            try walk.visit(definition.body, false);
            for (definition.parameters) |parameter| try walk.visit(parameter, false);
        }
        const result = try scratch.alloc(?u32, relations);
        @memset(result, null);
        const seen = try scratch.alloc(bool, relations);
        for (air.relations, 0..) |relation, id| {
            if (relation.kind != .relation or !rewritable[id] or relation.metadata.properties.requires_binding or relation.metadata.role == .instances) continue;
            // A run checks the rows of these (`Air.observable`), so they
            // stay materialized: a duplicate key, a second row of a relation
            // read by value, a value that is not a key of its entity.
            if (relation.key != .none or relation.metadata.entities.key_of.len != 0) continue;
            // Grounding reads both sides of a change (`Air.changes`).
            if (changed(air, @intCast(id))) continue;
            if (!keep[id] or uses[id] != 1 or !eligible[id]) continue;
            const indices = air.definitionsOf(@intCast(id));
            if (indices.len != 1) continue;
            const index = indices[0];
            const definition = air.definitions[index];
            if (definition.bounds.len != 0) continue;
            switch (air.instructions[definition.body].data) {
                .facts, .empty, .unit => continue,
                else => {},
            }
            if (!distinctArguments(air.instructions, definition.parameters)) continue;
            // A union or anti join captures the caller's entire prefix.
            // Keep a branch separate when it could force an independent
            // input into that prefix before a later join connects them.
            // A caller already joined on the branch's keys can inline it.
            if (callees[id].items.len > 1) {
                const barrier = for (air.instructions[definition.start..definition.end]) |inst| switch (inst.data) {
                    .logical_or, .logical_not => break true,
                    else => {},
                } else false;
                if (barrier and independentInput(air, sites[id].body, sites[id].call, classes)) continue;
            }
            const partial = for (air.instructions[definition.start..definition.end]) |inst| switch (inst.data) {
                .add, .subtract, .multiply, .divide, .remainder, .math, .convert, .builtin, .reduce => break true,
                else => {},
            } else false;
            if (partial) continue;
            @memset(seen, false);
            if (reaches(callees, seen, @intCast(id), @intCast(id))) continue;
            result[id] = index;
        }
        return .{ .definition = result };
    }

    fn changed(air: *const Air, id: Air.RelationId) bool {
        for (air.changes) |change| if (change.target == id or change.base == id) return true;
        // A run counts their rows to warn about a change that matches none.
        for (air.selections) |selection| if (selection.relation == id) return true;
        return false;
    }

    /// Whether `definition` calls a relation that is inlined.
    fn calls(set: Inlined, instructions: []const Inst, definition: Air.Definition) bool {
        for (instructions[definition.start..definition.end]) |inst| switch (inst.data) {
            .call => |call| if (set.definition[call.relation] != null) return true,
            else => {},
        };
        return false;
    }

    fn distinctArguments(insts: []const Inst, parameters: []const Ref) bool {
        for (parameters, 0..) |parameter, i| {
            if (insts[parameter].data != .arg) return false;
            if (std.mem.indexOfScalar(Ref, parameters[0..i], parameter) != null) return false;
        }
        return true;
    }

    /// Whether `target` is reachable from `from` along calls.
    fn reaches(callees: []const std.ArrayList(Air.RelationId), seen: []bool, from: Air.RelationId, target: Air.RelationId) bool {
        for (callees[from].items) |callee| {
            if (callee == target) return true;
            if (seen[callee]) continue;
            seen[callee] = true;
            if (reaches(callees, seen, callee, target)) return true;
        }
        return false;
    }

    const Site = struct { body: Ref, call: Ref };

    fn collectEqualities(air: *const Air, ref: Ref, classes: EqualityClasses) void {
        const inst = air.instructions[ref];
        if (inst.value_guard or inst.domain_projection) return;
        switch (inst.data) {
            .logical_and => |pair| {
                collectEqualities(air, pair.lhs, classes);
                collectEqualities(air, pair.rhs, classes);
            },
            .exists => |q| collectEqualities(air, q.body, classes),
            .equal => |pair| if (isVariable(air.instructions[pair.lhs].data) and isVariable(air.instructions[pair.rhs].data))
                classes.merge(pair.lhs, pair.rhs),
            else => {},
        }
    }

    /// Positive inputs in the same conjunction. A constant cannot carry a
    /// join key. Ignore inputs in other branches and aggregate scopes.
    fn independentInput(air: *const Air, ref: Ref, target: Ref, classes: EqualityClasses) bool {
        if (ref == target) return false;
        switch (air.instructions[ref].data) {
            .logical_and => |pair| return independentInput(air, pair.lhs, target, classes) or independentInput(air, pair.rhs, target, classes),
            .exists => |q| return independentInput(air, q.body, target, classes),
            .call => |other| {
                const args = air.instructions[target].data.call.arguments;
                var has_variable = false;
                for (other.arguments) |arg| {
                    if (!isVariable(air.instructions[arg].data)) continue;
                    for (args) |key| if (classes.find(key) == classes.find(arg)) return false;
                    has_variable = true;
                }
                return has_variable;
            },
            else => return false,
        }
    }

    /// Counts the calls of one definition's formula.
    const UseWalk = struct {
        air: *const Air,
        uses: []u32,
        eligible: []bool,
        sites: []Site,
        body: Ref,
        /// Whether the definition may receive inlined bodies.
        into: bool,
        consumer: Air.RelationId,
        callees: *std.ArrayList(Air.RelationId),
        scratch: Allocator,

        fn visit(w: *UseWalk, ref: Ref, protected: bool) Allocator.Error!void {
            const data = w.air.instructions[ref].data;
            switch (data) {
                .call => |call| {
                    w.sites[call.relation] = .{ .body = w.body, .call = ref };
                    try w.use(call.relation, w.into and !protected and call.relation != w.consumer);
                },
                .forall => |q| try w.use(q.relation, false),
                else => {},
            }
            const Visitor = struct {
                walk: *UseWalk,
                protected: bool,
                failed: ?Allocator.Error = null,
                fn visit(v: *@This(), operand: Ref) void {
                    if (v.failed != null) return;
                    v.walk.visit(operand, v.protected) catch |err| {
                        v.failed = err;
                    };
                }
            };
            // Candidate generation for `or` keeps calls but drops tests and
            // negations. Expanding a call here could therefore expose a
            // partial operation to rows excluded by the callee's filters.
            var visitor: Visitor = .{ .walk = w, .protected = protected or data == .reduce or
                (data == .logical_or and undefinable(w.air.instructions, ref)) };
            visitOperands(data, &visitor);
            if (visitor.failed) |err| return err;
        }

        fn use(w: *UseWalk, callee: Air.RelationId, ok: bool) Allocator.Error!void {
            w.uses[callee] += 1;
            w.eligible[callee] = w.uses[callee] == 1 and ok;
            try w.callees.append(w.scratch, callee);
        }
    };
};

/// Builds a definition's window with the bodies of inlined relations in
/// place of their calls. An inlined body is copied with its parameters
/// replaced by the call's arguments and with fresh variables; the variables
/// of its outermost `exists` join those of the enclosing conjunction (an
/// `exists` around it, or a new one), so the consumer plans one conjunction
/// across the former rule boundary. `A and exists w { B }` is
/// `exists w { A and B }` because `w` is fresh. Copies operands before their
/// users; everything is allocated in `local`.
const Inliner = struct {
    local: Allocator,
    instructions: []const Inst,
    definitions: []const Air.Definition,
    set: Inlined,
    out: std.ArrayList(Inst) = .empty,

    /// One copied window: refs `[start, start + map.len)` of the AIR and
    /// their copies (parameters of an inlined body map to the arguments).
    const Instance = struct { start: Ref, map: []?Ref };

    fn definition(local: Allocator, instructions: []const Inst, definitions: []const Air.Definition, set: Inlined, source: Air.Definition) Allocator.Error!Window {
        var inliner: Inliner = .{ .local = local, .instructions = instructions, .definitions = definitions, .set = set };
        try inliner.out.ensureTotalCapacity(local, source.end - source.start);
        var root = try inliner.instance(source);
        const parameters = try local.alloc(Ref, source.parameters.len);
        for (parameters, source.parameters) |*dest, ref| dest.* = try inliner.copy(&root, ref);
        const body = try inliner.copy(&root, source.body);
        const bounds = try local.dupe(Air.Definition.Bound, source.bounds);
        for (bounds) |*bound| bound.value = try inliner.copy(&root, bound.value);
        // Spliced bodies leave their `exists` and `and` unreferenced.
        const window: Window = .{ .insts = inliner.out.items, .parameters = parameters, .bounds = bounds, .body = body, .domain_columns = source.domain_columns };
        return window.compact(local);
    }

    fn instance(inliner: *Inliner, source: Air.Definition) Allocator.Error!Instance {
        const map = try inliner.local.alloc(?Ref, source.end - source.start);
        @memset(map, null);
        return .{ .start = source.start, .map = map };
    }

    fn emit(inliner: *Inliner, inst: Inst) Allocator.Error!Ref {
        const ref: Ref = @intCast(inliner.out.items.len);
        try inliner.out.append(inliner.local, inst);
        return ref;
    }

    /// The copy of AIR `ref` of `from`, emitted once per instance.
    fn copy(inliner: *Inliner, from: *Instance, ref: Ref) Allocator.Error!Ref {
        assert(ref >= from.start and ref - from.start < from.map.len);
        if (from.map[ref - from.start]) |done| return done;
        const inst = inliner.instructions[ref];
        const result = switch (inst.data) {
            .call => |call| if (inliner.set.definition[call.relation]) |index|
                try inliner.inlineCall(from, call.arguments, inliner.definitions[index])
            else
                try inliner.mapped(from, inst),
            // A reducer's coverage check owns the two sides of its input.
            // During analysis only splice inside a witness scope.
            .logical_and => if (inliner.set.mandatory) try inliner.mapped(from, inst) else try inliner.conjunction(from, ref, &.{}, inst),
            .exists => |q| if (!inst.domain_projection and (inliner.instructions[q.body].data == .logical_and or inliner.inlinedCall(q.body))) blk: {
                const variables = try inliner.local.alloc(Ref, q.variables.len);
                for (variables, q.variables) |*dest, variable| dest.* = try inliner.copy(from, variable);
                break :blk try inliner.conjunction(from, q.body, variables, inst);
            } else try inliner.mapped(from, inst),
            else => try inliner.mapped(from, inst),
        };
        from.map[ref - from.start] = result;
        return result;
    }

    fn inlinedCall(inliner: *const Inliner, ref: Ref) bool {
        return switch (inliner.instructions[ref].data) {
            .call => |call| inliner.set.definition[call.relation] != null,
            else => false,
        };
    }

    /// `inst` with its operands copied.
    fn mapped(inliner: *Inliner, from: *Instance, inst: Inst) Allocator.Error!Ref {
        var copied = inst;
        copied.data = try mapData(inliner.local, inst.data, Map{ .inliner = inliner, .from = from });
        return inliner.emit(copied);
    }

    const Map = struct {
        inliner: *Inliner,
        from: *Instance,
        fn map(m: Map, ref: Ref) Allocator.Error!Ref {
            return m.inliner.copy(m.from, ref);
        }
    };

    /// The body of `callee` for one call: its parameters are the call's
    /// (already copied) arguments.
    fn inlineCall(inliner: *Inliner, from: *Instance, arguments: []const Ref, callee: Air.Definition) Allocator.Error!Ref {
        assert(arguments.len == callee.parameters.len);
        var body = try inliner.instance(callee);
        for (arguments, callee.parameters) |argument, parameter| body.map[parameter - callee.start] = try inliner.copy(from, argument);
        return inliner.copy(&body, callee.body);
    }

    /// The conjunction at `ref` (flattened), with the `exists` of inlined
    /// clauses merged into one around it, together with `variables` (the
    /// copied variables of the `exists` whose body it is; `like` is that
    /// `exists`, or the conjunction itself when there is none).
    fn conjunction(inliner: *Inliner, from: *Instance, ref: Ref, variables: []const Ref, like: Inst) Allocator.Error!Ref {
        var clauses: std.ArrayList(Ref) = .empty;
        try inliner.flatten(ref, &clauses);
        var merged: std.ArrayList(Ref) = .empty;
        try merged.appendSlice(inliner.local, variables);
        var outputs: std.ArrayList(Ref) = try .initCapacity(inliner.local, clauses.items.len);
        for (clauses.items) |clause| {
            const output = try inliner.copy(from, clause);
            if (!inliner.inlinedCall(clause)) {
                try outputs.append(inliner.local, output);
                continue;
            }
            try inliner.splice(output, &merged, &outputs);
        }
        var combined: ?Ref = null;
        for (outputs.items) |output| {
            const location = inliner.out.items[output].location;
            combined = if (combined) |left| try inliner.emit(.{ .result_kind = .formula, .location = location, .data = .{ .logical_and = .{ .lhs = left, .rhs = output } } }) else output;
        }
        const body = combined.?;
        if (merged.items.len == 0) return body;
        return inliner.emit(.{ .result_kind = .formula, .location = like.location, .data = .{ .exists = .{ .variables = merged.items, .body = body } } });
    }

    /// Adds the clauses of an inlined body (output `ref`) to `outputs` and
    /// the variables of its outermost `exists` (not an aggregate scope) to
    /// `variables`.
    fn splice(inliner: *Inliner, ref: Ref, variables: *std.ArrayList(Ref), outputs: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (inliner.out.items[ref].data) {
            .exists => |q| if (!inliner.out.items[ref].domain_projection and inliner.out.items[q.body].data != .reduce) {
                try variables.appendSlice(inliner.local, q.variables);
                return inliner.splice(q.body, variables, outputs);
            },
            .logical_and => |pair| {
                try inliner.splice(pair.lhs, variables, outputs);
                return inliner.splice(pair.rhs, variables, outputs);
            },
            else => {},
        }
        try outputs.append(inliner.local, ref);
    }

    fn flatten(inliner: *Inliner, ref: Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (inliner.instructions[ref].data) {
            .logical_and => |pair| {
                try inliner.flatten(pair.lhs, out);
                try inliner.flatten(pair.rhs, out);
            },
            else => try out.append(inliner.local, ref),
        }
    }
};

/// Distinct external sources of `air`'s definitions, as the plan of the
/// unoptimized program scans them. Allocated in `owned`.
pub fn externalSources(owned: Allocator, air: *const Air) Allocator.Error![]const Air.ExternalSource {
    var result: std.ArrayList(Air.ExternalSource) = .empty;
    for (air.definitions) |definition| {
        for (air.instructions[definition.start..definition.end]) |inst| {
            const external = switch (inst.data) {
                .external => |external| external,
                else => continue,
            };
            const column_types = try owned.alloc(types.Type, external.arguments.len);
            for (external.arguments, column_types) |argument, *ty| ty.* = air.instructions[argument].result_kind.scalar;
            const seen = for (result.items) |source| {
                if (std.mem.eql(u8, source.table, external.table) and std.mem.eql(u32, source.columns, external.columns) and std.mem.eql(types.Type, source.types, column_types)) break true;
            } else false;
            if (seen) {
                owned.free(column_types);
                continue;
            }
            try result.append(owned, .{ .table = external.table, .width = external.width, .columns = external.columns, .types = column_types });
        }
    }
    return result.items;
}

/// Rewrites `window` until a round changes nothing (or `max_rounds`).
/// Returns `window` itself when no rewrite applies.
fn optimizeWindow(local: Allocator, window: Window) Allocator.Error!Window {
    var current = window;
    for (0..max_rounds) |_| {
        var rewriter = try Rewriter.init(local, current.insts);
        const next = try rewriter.definition(current);
        if (!rewriter.changed) break;
        current = try next.compact(local);
    }
    return current;
}

/// One definition's instructions with refs local to the window
/// (`0..insts.len`); every ref of an instruction, parameter, bound and the
/// body is below `insts.len`. Owned by the allocator that built it.
/// Keeps the definitions of relations with `keep[relation]` and rebuilds the
/// instruction array from their windows, copied unchanged apart from ref
/// renumbering (`Air.retainReachable`). New instructions and definitions live
/// in the AIR's arena; the result is `air.instructions`, which later passes
/// may rewrite in place.
pub fn retain(air: *Air, keep: []const bool) Allocator.Error![]Inst {
    assert(keep.len == air.relations.len);
    const owned = air.arena.allocator();
    var instruction_count: usize = 0;
    var definition_count: usize = 0;
    for (air.definitions) |definition| if (keep[definition.relation]) {
        instruction_count += definition.end - definition.start;
        definition_count += 1;
    };
    const instructions = try owned.alloc(Inst, instruction_count);
    const definitions = try owned.alloc(Air.Definition, definition_count);
    var next_instruction: Ref = 0;
    var next_definition: usize = 0;
    for (air.definitions) |definition| {
        if (!keep[definition.relation]) continue;
        const shift: Shift = .{ .start = definition.start, .end = definition.end, .to = next_instruction };
        const window = instructions[next_instruction..][0 .. definition.end - definition.start];
        for (window, air.instructions[definition.start..definition.end]) |*dest, source| {
            dest.* = source;
            dest.data = try mapData(owned, source.data, shift);
        }
        const parameters = try owned.alloc(Ref, definition.parameters.len);
        for (parameters, definition.parameters) |*dest, ref| dest.* = try shift.map(ref);
        const bounds = try owned.dupe(Air.Definition.Bound, definition.bounds);
        for (bounds) |*bound| bound.value = try shift.map(bound.value);
        definitions[next_definition] = .{
            .relation = definition.relation,
            .parameters = parameters,
            .bounds = bounds,
            .start = next_instruction,
            .end = next_instruction + @as(Ref, @intCast(window.len)),
            .body = try shift.map(definition.body),
            .domain_columns = try owned.dupe(u32, definition.domain_columns),
        };
        next_instruction += @intCast(window.len);
        next_definition += 1;
    }
    assert(next_instruction == instruction_count and next_definition == definition_count);
    try air.setDefinitions(definitions, instructions);
    return instructions;
}

const Window = struct {
    insts: []Inst,
    parameters: []Ref,
    bounds: []Air.Definition.Bound,
    body: Ref,
    /// `Air.Definition.domain_columns`: positions in `parameters`, which
    /// every rewrite keeps.
    domain_columns: []const u32,

    fn extract(local: Allocator, instructions: []const Inst, definition: Air.Definition) Allocator.Error!Window {
        assert(definition.start <= definition.end and definition.end <= instructions.len);
        const shift: Shift = .{ .start = definition.start, .end = definition.end, .to = 0 };
        const insts = try local.alloc(Inst, definition.end - definition.start);
        for (insts, instructions[definition.start..definition.end]) |*dest, source| {
            dest.* = source;
            dest.data = try mapData(local, source.data, shift);
        }
        const parameters = try local.alloc(Ref, definition.parameters.len);
        for (parameters, definition.parameters) |*dest, ref| dest.* = try shift.map(ref);
        const bounds = try local.dupe(Air.Definition.Bound, definition.bounds);
        for (bounds) |*bound| bound.value = try shift.map(bound.value);
        return .{ .insts = insts, .parameters = parameters, .bounds = bounds, .body = try shift.map(definition.body), .domain_columns = definition.domain_columns };
    }

    /// Whether the body is a formula (not literal rows, an empty or a unit
    /// body), which rewriting applies to.
    fn formula(window: Window) bool {
        return switch (window.insts[window.body].data) {
            .facts, .empty, .unit => false,
            else => true,
        };
    }

    /// Append the window to `list` (in `owned`) and return its definition.
    fn commit(window: Window, owned: Allocator, list: *std.ArrayList(Inst), relation: Air.RelationId) Allocator.Error!Air.Definition {
        const start: Ref = @intCast(list.items.len);
        const shift: Shift = .{ .start = 0, .end = @intCast(window.insts.len), .to = start };
        try list.ensureUnusedCapacity(owned, window.insts.len);
        for (window.insts) |inst| {
            var dest = inst;
            dest.data = try mapData(owned, inst.data, shift);
            list.appendAssumeCapacity(dest);
        }
        const parameters = try owned.alloc(Ref, window.parameters.len);
        for (parameters, window.parameters) |*dest, ref| dest.* = try shift.map(ref);
        const bounds = try owned.dupe(Air.Definition.Bound, window.bounds);
        for (bounds) |*bound| bound.value = try shift.map(bound.value);
        return .{
            .relation = relation,
            .parameters = parameters,
            .bounds = bounds,
            .start = start,
            .end = @intCast(list.items.len),
            .body = try shift.map(window.body),
            .domain_columns = try owned.dupe(u32, window.domain_columns),
        };
    }

    /// The instructions reachable from the body, parameters and bounds, in
    /// their current order.
    fn compact(window: Window, local: Allocator) Allocator.Error!Window {
        var reachable = try std.DynamicBitSetUnmanaged.initEmpty(local, window.insts.len);
        var stack: std.ArrayList(Ref) = try .initCapacity(local, window.insts.len);
        const Push = struct {
            reachable: *std.DynamicBitSetUnmanaged,
            stack: *std.ArrayList(Ref),
            fn visit(p: @This(), ref: Ref) void {
                if (p.reachable.isSet(ref)) return;
                p.reachable.set(ref);
                p.stack.appendAssumeCapacity(ref);
            }
        };
        const push: Push = .{ .reachable = &reachable, .stack = &stack };
        push.visit(window.body);
        for (window.parameters) |ref| push.visit(ref);
        for (window.bounds) |bound| push.visit(bound.value);
        while (stack.pop()) |ref| visitOperands(window.insts[ref].data, push);
        const index = try local.alloc(Ref, window.insts.len);
        var count: Ref = 0;
        for (index, 0..) |*dest, i| {
            dest.* = count;
            if (reachable.isSet(i)) count += 1;
        }
        const Renumber = struct {
            index: []const Ref,
            reachable: *const std.DynamicBitSetUnmanaged,
            fn map(r: @This(), ref: Ref) Allocator.Error!Ref {
                assert(r.reachable.isSet(ref));
                return r.index[ref];
            }
        };
        const renumber: Renumber = .{ .index = index, .reachable = &reachable };
        const insts = try local.alloc(Inst, count);
        for (window.insts, 0..) |inst, i| {
            if (!reachable.isSet(i)) continue;
            insts[index[i]] = inst;
            insts[index[i]].data = try mapData(local, inst.data, renumber);
        }
        for (window.parameters) |*ref| ref.* = index[ref.*];
        for (window.bounds) |*bound| bound.value = index[bound.value];
        return .{ .insts = insts, .parameters = window.parameters, .bounds = window.bounds, .body = index[window.body], .domain_columns = window.domain_columns };
    }
};

/// Moves refs of the window `[start, end)` to start at `to`.
const Shift = struct {
    start: Ref,
    end: Ref,
    to: Ref,

    fn map(shift: Shift, ref: Ref) Allocator.Error!Ref {
        assert(ref >= shift.start and ref < shift.end);
        return ref - shift.start + shift.to;
    }
};

/// `data` with every operand ref replaced by `ctx.map(ref)`; operand slices
/// are allocated in `a`, strings stay shared.
pub fn mapData(a: Allocator, data: Inst.Data, ctx: anytype) !Inst.Data {
    return switch (data) {
        .arg, .variable, .constant, .empty, .unit => data,
        .call => |call| .{ .call = .{ .relation = call.relation, .arguments = try mapRefs(a, call.arguments, ctx) } },
        .external => |external| .{ .external = .{ .table = external.table, .width = external.width, .columns = external.columns, .arguments = try mapRefs(a, external.arguments, ctx) } },
        .reduce => |reduce| blk: {
            const aggregates = try a.alloc(Air.Aggregate, reduce.aggregates.len);
            for (aggregates, reduce.aggregates) |*dest, aggregate| dest.* = try mapAggregate(a, aggregate, ctx);
            break :blk .{ .reduce = .{
                .input = if (reduce.input) |input| try ctx.map(input) else null,
                .post = if (reduce.post) |post| try ctx.map(post) else null,
                .groups = try mapRefs(a, reduce.groups, ctx),
                .locals = try mapRefs(a, reduce.locals, ctx),
                .aggregates = aggregates,
                .coverage = reduce.coverage,
            } };
        },
        inline .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .logical_and, .logical_or, .range => |pair, tag| @unionInit(Inst.Data, @tagName(tag), Inst.Binary{ .lhs = try ctx.map(pair.lhs), .rhs = try ctx.map(pair.rhs) }),
        .math => |m| .{ .math = .{ .function = m.function, .input = try ctx.map(m.input) } },
        .builtin => |b| .{ .builtin = .{ .function = b.function, .inputs = try mapRefs(a, b.inputs, ctx) } },
        .convert => |c| .{ .convert = .{ .function = c.function, .input = try ctx.map(c.input) } },
        .string_match => |s| .{ .string_match = .{ .function = s.function, .lhs = try ctx.map(s.lhs), .rhs = try ctx.map(s.rhs) } },
        .logical_not => |operand| .{ .logical_not = try ctx.map(operand) },
        .exists => |q| .{ .exists = .{ .variables = try mapRefs(a, q.variables, ctx), .body = try ctx.map(q.body) } },
        .forall => |q| .{ .forall = .{ .variable = try ctx.map(q.variable), .relation = q.relation, .body = try ctx.map(q.body) } },
        .row => |refs| .{ .row = try mapRefs(a, refs, ctx) },
        .facts => |refs| .{ .facts = try mapRefs(a, refs, ctx) },
    };
}

pub fn mapRefs(a: Allocator, refs: []const Ref, ctx: anytype) ![]const Ref {
    const result = try a.alloc(Ref, refs.len);
    for (result, refs) |*dest, ref| dest.* = try ctx.map(ref);
    return result;
}

fn mapAggregate(a: Allocator, aggregate: Air.Aggregate, ctx: anytype) !Air.Aggregate {
    return .{ .kind = aggregate.kind, .arguments = try mapRefs(a, aggregate.arguments, ctx), .result = try ctx.map(aggregate.result), .location = aggregate.location, .parameter = aggregate.parameter, .default = aggregate.default };
}

/// Calls `ctx.visit(ref)` for every operand ref of `data`.
pub fn visitOperands(data: Inst.Data, ctx: anytype) void {
    switch (data) {
        .arg, .variable, .constant, .empty, .unit => {},
        .call => |call| for (call.arguments) |ref| ctx.visit(ref),
        .external => |external| for (external.arguments) |ref| ctx.visit(ref),
        .reduce => |reduce| {
            if (reduce.input) |input| ctx.visit(input);
            if (reduce.post) |post| ctx.visit(post);
            for (reduce.groups) |ref| ctx.visit(ref);
            for (reduce.locals) |ref| ctx.visit(ref);
            for (reduce.aggregates) |aggregate| {
                for (aggregate.arguments) |ref| ctx.visit(ref);
                ctx.visit(aggregate.result);
            }
        },
        .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .logical_and, .logical_or, .range => |pair| {
            ctx.visit(pair.lhs);
            ctx.visit(pair.rhs);
        },
        .math => |m| ctx.visit(m.input),
        .convert => |c| ctx.visit(c.input),
        .builtin => |b| for (b.inputs) |input| ctx.visit(input),
        .string_match => |s| {
            ctx.visit(s.lhs);
            ctx.visit(s.rhs);
        },
        .logical_not => |operand| ctx.visit(operand),
        .exists => |q| {
            for (q.variables) |ref| ctx.visit(ref);
            ctx.visit(q.body);
        },
        .forall => |q| {
            ctx.visit(q.variable);
            ctx.visit(q.body);
        },
        .row, .facts => |refs| for (refs) |ref| ctx.visit(ref),
    }
}

fn isVariable(data: Inst.Data) bool {
    return data == .arg or data == .variable;
}

fn isLeaf(data: Inst.Data) bool {
    return isVariable(data) or data == .constant;
}

/// Whether scalar `ref` computes a partial operation, which may have no value.
fn partialValue(insts: []const Inst, ref: Ref) bool {
    return switch (insts[ref].data) {
        .add, .subtract, .multiply, .divide, .remainder, .math, .convert, .builtin => true,
        .string_match => |s| partialValue(insts, s.lhs) or partialValue(insts, s.rhs),
        else => false,
    };
}

/// Whether formula or value `ref` contains an operation that may have no
/// value: arithmetic, a math function, a conversion, or an aggregate.
fn undefinable(insts: []const Inst, ref: Ref) bool {
    const Search = struct {
        insts: []const Inst,
        found: *bool,
        fn visit(s: @This(), operand: Ref) void {
            if (s.found.*) return;
            switch (s.insts[operand].data) {
                .add, .subtract, .multiply, .divide, .remainder, .math, .convert, .builtin, .reduce => s.found.* = true,
                else => visitOperands(s.insts[operand].data, s),
            }
        }
    };
    var found = false;
    (Search{ .insts = insts, .found = &found }).visit(ref);
    return found;
}

/// Variables of `insts` whose value may be undefined in the Reach semantics,
/// indexed by ref: defined by an equality with a partial operation, the
/// result of an aggregate, or equal to such a variable. Propagation leaves
/// them alone, so substituting never changes which conjuncts read an
/// undefined value (and so guard its definition).
fn partialVariables(local: Allocator, insts: []const Inst) Allocator.Error![]bool {
    const result = try local.alloc(bool, insts.len);
    @memset(result, false);
    for (insts) |inst| switch (inst.data) {
        .equal => |pair| {
            if (isVariable(insts[pair.lhs].data) and partialValue(insts, pair.rhs)) result[pair.lhs] = true;
            if (isVariable(insts[pair.rhs].data) and partialValue(insts, pair.lhs)) result[pair.rhs] = true;
        },
        .reduce => |reduce| for (reduce.aggregates) |aggregate| {
            result[aggregate.result] = true;
        },
        else => {},
    };
    var changed = true;
    while (changed) {
        changed = false;
        for (insts) |inst| {
            const pair = switch (inst.data) {
                .equal => |pair| pair,
                else => continue,
            };
            if (!isVariable(insts[pair.lhs].data) or !isVariable(insts[pair.rhs].data)) continue;
            if (result[pair.lhs] == result[pair.rhs]) continue;
            result[pair.lhs] = true;
            result[pair.rhs] = true;
            changed = true;
        }
    }
    return result;
}

/// Value order as evaluation compares (`kernels.applyComparison`); null when
/// the types differ.
fn order(lhs: Value, rhs: Value) ?std.math.Order {
    if (std.meta.activeTag(lhs) != std.meta.activeTag(rhs)) return null;
    return switch (lhs) {
        .string => |v| std.mem.order(u8, v, rhs.string),
        .bool => |v| std.math.order(@intFromBool(v), @intFromBool(rhs.bool)),
        inline else => |v, tag| std.math.order(v, @field(rhs, @tagName(tag))),
    };
}

fn holds(tag: std.meta.Tag(Inst.Data), result: std.math.Order) bool {
    return switch (tag) {
        .equal => result == .eq,
        .not_equal => result != .eq,
        .less => result == .lt,
        .less_equal => result != .gt,
        .greater => result == .gt,
        .greater_equal => result != .lt,
        else => unreachable,
    };
}

/// A formula after rewriting: constantly true, constantly false, or the
/// output ref of the rewritten formula.
const Verdict = union(enum) {
    always,
    never,
    formula: Ref,

    fn of(truth: bool) Verdict {
        return if (truth) .always else .never;
    }
};

/// One round of rewriting a definition: reads `input` (window-local refs)
/// and emits the rewritten definition into `out`. Every operand is emitted
/// before its user. Output may contain instructions nothing reaches
/// (a subformula that folded away); `Window.compact` drops them.
const Rewriter = struct {
    local: Allocator,
    input: []const Inst,
    out: std.ArrayList(Inst) = .empty,
    /// Output ref of each input variable or constant, emitted once.
    leaves: []?Ref,
    /// Propagation: the input term (a constant or variable) a variable is
    /// replaced by within the conjunction that defined it. Acyclic: only a
    /// variable without a replacement gets one, and never itself.
    substitutes: []?Ref,
    partial: []const bool,
    changed: bool = false,

    fn init(local: Allocator, input: []const Inst) Allocator.Error!Rewriter {
        const leaves = try local.alloc(?Ref, input.len);
        @memset(leaves, null);
        const substitutes = try local.alloc(?Ref, input.len);
        @memset(substitutes, null);
        return .{
            .local = local,
            .input = input,
            .out = try .initCapacity(local, input.len),
            .leaves = leaves,
            .substitutes = substitutes,
            .partial = try partialVariables(local, input),
        };
    }

    fn definition(r: *Rewriter, window: Window) Allocator.Error!Window {
        assert(window.bounds.len == 0);
        const parameters = try r.local.alloc(Ref, window.parameters.len);
        for (parameters, window.parameters) |*dest, ref| dest.* = try r.leaf(ref);
        const location = r.input[window.body].location;
        const body = switch (try r.formula(window.body)) {
            .formula => |ref| ref,
            // A true body binds nothing, so the relation has no columns.
            .always => blk: {
                assert(parameters.len == 0);
                break :blk try r.emit(.{ .result_kind = .relation, .location = location, .data = .unit });
            },
            .never => try r.emit(.{ .result_kind = .relation, .location = location, .data = .empty }),
        };
        return .{ .insts = r.out.items, .parameters = parameters, .bounds = &.{}, .body = body, .domain_columns = window.domain_columns };
    }

    fn emit(r: *Rewriter, inst: Inst) Allocator.Error!Ref {
        const ref: Ref = @intCast(r.out.items.len);
        try r.out.append(r.local, inst);
        return ref;
    }

    /// Emit `like` (an input instruction) with new data.
    fn emitLike(r: *Rewriter, like: Inst, data: Inst.Data) Allocator.Error!Ref {
        var inst = like;
        inst.data = data;
        return r.emit(inst);
    }

    fn constant(r: *Rewriter, expression: Inst, result: Value) Allocator.Error!Ref {
        assert(expression.result_kind == .scalar);
        r.changed = true;
        // Evaluation never produces a negative zero.
        const normalized: Value = switch (result) {
            inline .f32, .f64 => |v, tag| if (v == 0) @unionInit(Value, @tagName(tag), 0) else result,
            else => result,
        };
        return r.emitLike(expression, .{ .constant = normalized });
    }

    fn constantOf(r: *const Rewriter, ref: Ref) ?Value {
        return switch (r.out.items[ref].data) {
            .constant => |v| v,
            else => null,
        };
    }

    fn leaf(r: *Rewriter, ref: Ref) Allocator.Error!Ref {
        assert(isLeaf(r.input[ref].data));
        if (r.leaves[ref]) |result| return result;
        const result = try r.emit(r.input[ref]);
        r.leaves[ref] = result;
        return result;
    }

    fn resolve(r: *const Rewriter, ref: Ref) Ref {
        var current = ref;
        var steps: usize = 0;
        while (r.substitutes[current]) |next| {
            current = next;
            steps += 1;
            assert(steps <= r.input.len);
        }
        return current;
    }

    /// The output of scalar `ref`, with its variables replaced (when
    /// `substitute`) and operations on constants folded where defined.
    fn value(r: *Rewriter, ref: Ref, substitute: bool) Allocator.Error!Ref {
        const inst = r.input[ref];
        switch (inst.data) {
            .arg, .variable => {
                const target = if (substitute) r.resolve(ref) else ref;
                if (target != ref) r.changed = true;
                return r.leaf(target);
            },
            .constant => return r.leaf(ref),
            inline .add, .subtract, .multiply, .divide, .remainder => |pair, tag| {
                const lhs = try r.value(pair.lhs, substitute);
                const rhs = try r.value(pair.rhs, substitute);
                if (r.constantOf(lhs)) |l| if (r.constantOf(rhs)) |v| {
                    if (constant_fold.arithmetic(inst.data, l, v)) |result| return r.constant(inst, result);
                };
                return r.emitLike(inst, @unionInit(Inst.Data, @tagName(tag), .{ .lhs = lhs, .rhs = rhs }));
            },
            .math => |m| {
                // Evaluation computes a function of a column with vector
                // kernels that may round differently from its constant
                // path, so nothing is substituted into the operand: only an
                // operand written as a constant folds, as evaluation would.
                const input = try r.value(m.input, false);
                if (r.constantOf(input)) |v| {
                    if (math.constant(m.function, v)) |result| return r.constant(inst, .{ .f64 = result });
                }
                return r.emitLike(inst, .{ .math = .{ .function = m.function, .input = input } });
            },
            .convert => |c| {
                const input = try r.value(c.input, substitute);
                if (r.constantOf(input)) |v| {
                    if (conversion.constant(c.function, v)) |result| return r.constant(inst, result);
                }
                return r.emitLike(inst, .{ .convert = .{ .function = c.function, .input = input } });
            },
            .string_match => |s| {
                const lhs = try r.value(s.lhs, substitute);
                const rhs = try r.value(s.rhs, substitute);
                if (r.constantOf(lhs)) |l| if (r.constantOf(rhs)) |v| {
                    return r.constant(inst, .{ .bool = strings.matches(s.function, l.string, v.string) });
                };
                return r.emitLike(inst, .{ .string_match = .{ .function = s.function, .lhs = lhs, .rhs = rhs } });
            },
            // Folded only to an integer or a bool (`builtins.constant`): a
            // string result would need storage owned by AIR.
            .builtin => |b| {
                const inputs = try r.local.alloc(Ref, b.inputs.len);
                for (inputs, b.inputs) |*dest, input| dest.* = try r.value(input, substitute);
                const values = try r.local.alloc(Value, inputs.len);
                const folded = for (inputs, values) |input, *dest| {
                    dest.* = r.constantOf(input) orelse break false;
                } else true;
                if (folded) if (try builtins.constant(r.local, b.function, values, inst.result_kind.scalar)) |result| return r.constant(inst, result);
                return r.emitLike(inst, .{ .builtin = .{ .function = b.function, .inputs = inputs } });
            },
            else => unreachable,
        }
    }

    fn formula(r: *Rewriter, ref: Ref) Allocator.Error!Verdict {
        const inst = r.input[ref];
        switch (inst.data) {
            .call => |call| {
                const arguments = try r.local.alloc(Ref, call.arguments.len);
                for (arguments, call.arguments) |*dest, argument| dest.* = try r.value(argument, true);
                return .{ .formula = try r.emitLike(inst, .{ .call = .{ .relation = call.relation, .arguments = arguments } }) };
            },
            .external => |external| {
                const arguments = try r.local.alloc(Ref, external.arguments.len);
                for (arguments, external.arguments) |*dest, argument| dest.* = try r.value(argument, true);
                return .{ .formula = try r.emitLike(inst, .{ .external = .{ .table = external.table, .width = external.width, .columns = external.columns, .arguments = arguments } }) };
            },
            inline .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |pair, tag| {
                if (isVariable(r.input[pair.lhs].data) and isVariable(r.input[pair.rhs].data)) {
                    const lhs = r.resolve(pair.lhs);
                    // A variable with a value equals itself (floats are finite).
                    if (lhs == r.resolve(pair.rhs) and isVariable(r.input[lhs].data) and !r.partial[lhs] and r.known(lhs)) {
                        r.changed = true;
                        return .of(holds(tag, .eq));
                    }
                }
                const lhs = try r.value(pair.lhs, true);
                const rhs = try r.value(pair.rhs, true);
                if (r.constantOf(lhs)) |l| if (r.constantOf(rhs)) |v| if (order(l, v)) |result| {
                    r.changed = true;
                    return .of(holds(tag, result));
                };
                return .{ .formula = try r.emitLike(inst, @unionInit(Inst.Data, @tagName(tag), .{ .lhs = lhs, .rhs = rhs })) };
            },
            .logical_and => return r.conjunction(ref, &.{}),
            .logical_or => |pair| {
                const lhs = try r.formula(pair.lhs);
                const rhs = try r.formula(pair.rhs);
                if (lhs == .never or rhs == .never) {
                    r.changed = true;
                    return if (lhs == .never) rhs else lhs;
                }
                if (lhs == .always and rhs == .always) {
                    r.changed = true;
                    return .always;
                }
                if (lhs == .always or rhs == .always) {
                    // `or` evaluates both branches, so an undefined value
                    // in the other one is still reached.
                    const other = if (lhs == .always) rhs.formula else lhs.formula;
                    if (!undefinable(r.out.items, other)) {
                        r.changed = true;
                        return .always;
                    }
                    const kept = if (lhs == .always) pair.lhs else pair.rhs;
                    const truth = try r.clone(kept);
                    return .{ .formula = try r.emitLike(inst, .{ .logical_or = if (lhs == .always) .{ .lhs = truth, .rhs = other } else .{ .lhs = other, .rhs = truth } }) };
                }
                return .{ .formula = try r.emitLike(inst, .{ .logical_or = .{ .lhs = lhs.formula, .rhs = rhs.formula } }) };
            },
            .logical_not => |operand| switch (try r.formula(operand)) {
                .always => {
                    r.changed = true;
                    return .never;
                },
                .never => {
                    r.changed = true;
                    return .always;
                },
                .formula => |inner| return .{ .formula = try r.emitLike(inst, .{ .logical_not = inner }) },
            },
            .exists => |q| {
                // An aggregate scope, copied unchanged.
                if (r.input[q.body].data == .reduce) return .{ .formula = try r.clone(ref) };
                const body = switch (try r.conjunction(q.body, q.variables)) {
                    .formula => |body| body,
                    else => |verdict| {
                        r.changed = true;
                        return verdict;
                    },
                };
                // Variables propagation eliminated no longer occur.
                const mentioned = try r.mentions(&.{body});
                var variables: std.ArrayList(Ref) = try .initCapacity(r.local, q.variables.len);
                for (q.variables) |variable| {
                    const output = r.leaves[variable] orelse continue;
                    if (mentioned.isSet(output)) variables.appendAssumeCapacity(output);
                }
                if (variables.items.len != q.variables.len) r.changed = true;
                if (variables.items.len == 0) return .{ .formula = body };
                return .{ .formula = try r.emitLike(inst, .{ .exists = .{ .variables = variables.items, .body = body } }) };
            },
            .forall => |q| switch (try r.conjunction(q.body, &.{})) {
                .always => {
                    r.changed = true;
                    return .always;
                },
                // No member of the domain satisfies the body: it is empty.
                .never => {
                    r.changed = true;
                    const member = try r.emit(r.input[q.variable]);
                    const call = try r.emitLike(inst, .{ .call = .{ .relation = q.relation, .arguments = try r.local.dupe(Ref, &.{member}) } });
                    const witness = try r.emitLike(inst, .{ .exists = .{ .variables = try r.local.dupe(Ref, &.{member}), .body = call } });
                    return .{ .formula = try r.emitLike(inst, .{ .logical_not = witness }) };
                },
                .formula => |body| return .{ .formula = try r.emitLike(inst, .{ .forall = .{ .variable = try r.leaf(q.variable), .relation = q.relation, .body = body } }) },
            },
            .reduce => return .{ .formula = try r.clone(ref) },
            .unit => return .always,
            .empty => return .never,
            else => unreachable,
        }
    }

    /// Whether variable `ref` has a known scalar type.
    fn known(r: *const Rewriter, ref: Ref) bool {
        return r.input[ref].result_kind == .scalar and r.input[ref].result_kind.scalar != .unknown;
    }

    /// Whether `variable = term` may define `variable` for propagation.
    fn propagates(r: *const Rewriter, variable: Ref, term: Ref) bool {
        if (!isVariable(r.input[variable].data) or r.partial[variable] or !r.known(variable)) return false;
        if (!std.meta.eql(r.input[variable].result_kind, r.input[term].result_kind)) return false;
        return switch (r.input[term].data) {
            .arg, .variable => !r.partial[term],
            // A negative zero compares equal to zero but renders apart.
            .constant => |v| switch (v) {
                inline .f32, .f64 => |number| !(number == 0 and std.math.signbit(number)),
                else => true,
            },
            else => false,
        };
    }

    const Definer = struct { clause: usize, variable: Ref, term: Ref };

    fn readsPartial(r: *const Rewriter, ref: Ref) bool {
        const Search = struct {
            r: *const Rewriter,
            found: bool = false,
            fn visit(s: *@This(), operand: Ref) void {
                if (s.found) return;
                if (s.r.partial[operand]) {
                    s.found = true;
                } else visitOperands(s.r.input[operand].data, s);
            }
        };
        var search: Search = .{ .r = r };
        search.visit(ref);
        return search.found;
    }

    /// Rewrite the conjunction at `ref` (a single clause when not an `and`).
    /// `locals` are the variables of the `exists` whose body it is, which
    /// propagation may eliminate.
    fn conjunction(r: *Rewriter, ref: Ref, locals: []const Ref) Allocator.Error!Verdict {
        var clauses: std.ArrayList(Ref) = .empty;
        try r.flatten(ref, &clauses);

        // Equalities defining a variable, in clause order. A later one may
        // define the term of an earlier one; `resolve` follows the chain.
        var definers: std.ArrayList(Definer) = .empty;
        var reads_partial: ?bool = null;
        defer for (definers.items) |definer| {
            r.substitutes[definer.variable] = null;
        };
        for (clauses.items, 0..) |clause, i| {
            const pair = switch (r.input[clause].data) {
                .equal => |pair| pair,
                else => continue,
            };
            const lhs = if (isVariable(r.input[pair.lhs].data)) r.resolve(pair.lhs) else pair.lhs;
            const rhs = if (isVariable(r.input[pair.rhs].data)) r.resolve(pair.rhs) else pair.rhs;
            if (lhs == rhs) continue;
            const both = isVariable(r.input[lhs].data) and isVariable(r.input[rhs].data);
            // Two variables: the local one is replaced, and so
            // eliminated (two outer variables stay as they are). Else
            // the variable is replaced by the constant.
            if (both and !contains(locals, lhs) and !contains(locals, rhs)) continue;
            const variable = if (both)
                (if (contains(locals, rhs)) rhs else lhs)
            else if (isVariable(r.input[lhs].data)) lhs else rhs;
            const term = if (variable == lhs) rhs else lhs;
            if (!r.propagates(variable, term)) continue;
            // A test of an outer variable in an existential that reads a
            // partial result is not a candidate generator. Substituting the
            // test into a scan would make it guard the outer operation.
            if (locals.len != 0 and !contains(locals, variable)) {
                if (reads_partial == null) reads_partial = r.readsPartial(ref);
                if (reads_partial.?) continue;
            }
            assert(r.substitutes[variable] == null and r.resolve(term) == term);
            r.substitutes[variable] = term;
            try definers.append(r.local, .{ .clause = i, .variable = variable, .term = term });
        }

        const results = try r.local.alloc(?Ref, clauses.items.len);
        @memset(results, null);
        var definer_index: usize = 0;
        for (clauses.items, results, 0..) |clause, *result, i| {
            if (definer_index < definers.items.len and definers.items[definer_index].clause == i) {
                definer_index += 1;
                continue;
            }
            switch (try r.formula(clause)) {
                .always => r.changed = true,
                .never => {
                    r.changed = true;
                    return .never;
                },
                .formula => |output| result.* = output,
            }
        }
        for (results, 0..) |first, i| {
            const kept = first orelse continue;
            if (undefinable(r.out.items, kept)) continue;
            for (results[i + 1 ..]) |*later| {
                const other = later.* orelse continue;
                if (!r.equivalent(kept, other)) continue;
                later.* = null;
                r.changed = true;
            }
        }

        // A definer stays unless it defines a local nothing reads anymore.
        // Its defined variable is written without replacement.
        var roots: std.ArrayList(Ref) = try .initCapacity(r.local, results.len);
        for (results) |result| if (result) |output| roots.appendAssumeCapacity(output);
        const mentioned = try r.mentions(roots.items);
        for (definers.items) |definer| {
            const output = r.leaves[definer.variable];
            const read = if (output) |o| o < mentioned.bit_length and mentioned.isSet(o) else false;
            if (contains(locals, definer.variable) and !read) {
                r.changed = true;
                continue;
            }
            const clause = r.input[clauses.items[definer.clause]];
            const variable = try r.leaf(definer.variable);
            const term = try r.value(definer.term, true);
            results[definer.clause] = try r.emitLike(clause, .{ .equal = .{ .lhs = variable, .rhs = term } });
        }

        var combined: ?Ref = null;
        for (results, clauses.items) |result, clause| {
            const output = result orelse continue;
            combined = if (combined) |left| try r.emitLike(r.input[clause], .{ .logical_and = .{ .lhs = left, .rhs = output } }) else output;
        }
        return if (combined) |output| .{ .formula = output } else .always;
    }

    fn flatten(r: *Rewriter, ref: Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (r.input[ref].data) {
            .logical_and => |pair| {
                try r.flatten(pair.lhs, out);
                try r.flatten(pair.rhs, out);
            },
            else => try out.append(r.local, ref),
        }
    }

    /// Output refs reachable from `roots`, as a set over the output so far.
    fn mentions(r: *Rewriter, roots: []const Ref) Allocator.Error!std.DynamicBitSetUnmanaged {
        var seen = try std.DynamicBitSetUnmanaged.initEmpty(r.local, r.out.items.len);
        var stack: std.ArrayList(Ref) = try .initCapacity(r.local, r.out.items.len);
        const Push = struct {
            seen: *std.DynamicBitSetUnmanaged,
            stack: *std.ArrayList(Ref),
            fn visit(p: @This(), ref: Ref) void {
                if (p.seen.isSet(ref)) return;
                p.seen.set(ref);
                p.stack.appendAssumeCapacity(ref);
            }
        };
        const push: Push = .{ .seen = &seen, .stack = &stack };
        for (roots) |root| push.visit(root);
        while (stack.pop()) |ref| visitOperands(r.out.items[ref].data, push);
        return seen;
    }

    /// Whether output formulas `a` and `b` are the same formula.
    fn equivalent(r: *const Rewriter, a: Ref, b: Ref) bool {
        if (a == b) return true;
        const x = r.out.items[a].data;
        const y = r.out.items[b].data;
        if (std.meta.activeTag(x) != std.meta.activeTag(y)) return false;
        return switch (x) {
            .constant => |v| std.meta.eql(r.out.items[a].result_kind, r.out.items[b].result_kind) and (order(v, y.constant) orelse return false) == .eq,
            .call => |call| call.relation == y.call.relation and r.allEquivalent(call.arguments, y.call.arguments),
            .external => |external| std.mem.eql(u8, external.table, y.external.table) and external.width == y.external.width and std.mem.eql(u32, external.columns, y.external.columns) and r.allEquivalent(external.arguments, y.external.arguments),
            inline .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .logical_and, .logical_or => |pair, tag| r.equivalent(pair.lhs, @field(y, @tagName(tag)).lhs) and r.equivalent(pair.rhs, @field(y, @tagName(tag)).rhs),
            .math => |m| m.function == y.math.function and r.equivalent(m.input, y.math.input),
            .builtin => |f| f.function == y.builtin.function and r.allEquivalent(f.inputs, y.builtin.inputs),
            .convert => |c| c.function == y.convert.function and r.equivalent(c.input, y.convert.input),
            .string_match => |s| s.function == y.string_match.function and r.equivalent(s.lhs, y.string_match.lhs) and r.equivalent(s.rhs, y.string_match.rhs),
            .logical_not => |operand| r.equivalent(operand, y.logical_not),
            else => false,
        };
    }

    fn allEquivalent(r: *const Rewriter, a: []const Ref, b: []const Ref) bool {
        if (a.len != b.len) return false;
        for (a, b) |x, y| if (!r.equivalent(x, y)) return false;
        return true;
    }

    /// Copy input `ref` and its operands unchanged: no replacement, no
    /// folding.
    fn clone(r: *Rewriter, ref: Ref) Allocator.Error!Ref {
        const inst = r.input[ref];
        if (isLeaf(inst.data)) return r.leaf(ref);
        return r.emitLike(inst, try mapData(r.local, inst.data, Clone{ .rewriter = r }));
    }

    const Clone = struct {
        rewriter: *Rewriter,
        fn map(c: Clone, ref: Ref) Allocator.Error!Ref {
            return c.rewriter.clone(ref);
        }
    };
};

fn contains(refs: []const Ref, ref: Ref) bool {
    return std.mem.indexOfScalar(Ref, refs, ref) != null;
}

/// Keyed call merging: `window` with the calls of each conjunction that read
/// the same row of a keyed relation merged into one. Returns the compacted
/// window when nothing merges. Unlike `Rewriter`, this applies to every
/// definition (requirements, objectives and decision domains included): it
/// only replaces atoms by an equivalent atom and never touches a comparison.
fn mergeKeyedCalls(local: Allocator, window: Window, relations: []const Air.Relation) Allocator.Error!Window {
    // Unreachable instructions must not unify variables the body reads.
    const compacted = try window.compact(local);
    var merger = try Merger.init(local, compacted.insts, relations);
    try merger.plan();
    if (!merger.changed) return compacted;
    return merger.rewrite(compacted);
}

/// Merges calls of a keyed relation (`Air.Key.columns`).
/// Such a relation has at most one row per key (evaluation fails on a
/// duplicate, and a keyed relation is always evaluated), so two calls with
/// equal key arguments in one conjunction read the same row:
///
///     E(k, a, _) and E(k, _, b)   becomes   E(k, a, b)
///
/// A call is an atom when it is a clause of the conjunction, bare or as the
/// whole body of an `exists` whose variables each occur once in it (its
/// unread columns, `_`), and all its arguments are variables or constants.
/// Per column, the merged call keeps the argument of whichever atom reads
/// the column. When both read it into different variables, the two are equal
/// in every row, so one is replaced by the other throughout the definition.
/// That needs the replaced variable's scope to be exactly the conjunction:
/// it must be declared by the `exists` or reducer whose body the conjunction
/// is (as the results of field reads are). Otherwise the atoms stay apart.
///
/// The merged call stands where the first atom stood and the others are
/// dropped. Conjunctions under `or`, `not` and nested quantifiers are
/// separate: only clauses of one `and` chain merge.
///
/// Two phases: `plan` reads the input and records what merges (nothing is
/// emitted, so a replacement found late still reaches every use), `rewrite`
/// copies the window with the plan applied. All memory is in `local`.
const Merger = struct {
    local: Allocator,
    input: []const Inst,
    relations: []const Air.Relation,
    partial: []const bool,
    /// The variable a variable is unified with, replacing it everywhere.
    /// Acyclic: only an unreplaced variable gets one, never itself.
    replace: []?Ref,
    /// Per call kept for several atoms: its arguments, as input refs.
    merged: []?[]const Ref,
    /// Calls already read as an atom, so a shared instruction merges once.
    claimed: std.DynamicBitSetUnmanaged,
    /// Clauses whose call another clause's call absorbed.
    dropped: std.DynamicBitSetUnmanaged,
    /// Conjunction roots with a dropped clause.
    touched: std.DynamicBitSetUnmanaged,
    out: std.ArrayList(Inst) = .empty,
    /// Output ref per input ref, emitted once.
    copies: []?Ref,
    changed: bool = false,
    only: ?Inlined = null,

    const Atom = struct {
        call: Ref,
        relation: Air.RelationId,
        /// Input refs, one per column; owned by the merger.
        arguments: []Ref,
        /// Per column: the argument is a variable only this atom's `exists`
        /// declares, so the atom does not read the column.
        wild: []bool,
    };

    const Unification = struct { victim: Ref, target: Ref };

    fn init(local: Allocator, input: []const Inst, relations: []const Air.Relation) Allocator.Error!Merger {
        const replace = try local.alloc(?Ref, input.len);
        @memset(replace, null);
        const merged = try local.alloc(?[]const Ref, input.len);
        @memset(merged, null);
        const copies = try local.alloc(?Ref, input.len);
        @memset(copies, null);
        return .{
            .local = local,
            .input = input,
            .relations = relations,
            .partial = try partialVariables(local, input),
            .replace = replace,
            .merged = merged,
            .claimed = try .initEmpty(local, input.len),
            .dropped = try .initEmpty(local, input.len),
            .touched = try .initEmpty(local, input.len),
            .copies = copies,
        };
    }

    fn plan(m: *Merger) Allocator.Error!void {
        // The variables whose scope is a conjunction, by its root, and the
        // `and`s that are not roots.
        var inner = try std.DynamicBitSetUnmanaged.initEmpty(m.local, m.input.len);
        const binders = try m.local.alloc([]const Ref, m.input.len);
        @memset(binders, &.{});
        for (m.input) |inst| switch (inst.data) {
            .logical_and => |pair| for ([_]Ref{ pair.lhs, pair.rhs }) |operand| {
                if (m.input[operand].data == .logical_and) inner.set(operand);
            },
            .exists => |q| binders[q.body] = q.variables,
            .reduce => |reduce| if (reduce.input) |input| {
                binders[input] = reduce.locals;
            },
            else => {},
        };
        for (m.input, 0..) |inst, ref| {
            if (inst.data == .logical_and and !inner.isSet(ref)) try m.conjunction(@intCast(ref), binders[ref]);
        }
    }

    /// Merge the atoms among the clauses of the conjunction at `root`;
    /// `locals` are the variables whose scope it is.
    fn conjunction(m: *Merger, root: Ref, locals: []const Ref) Allocator.Error!void {
        var clauses: std.ArrayList(Ref) = .empty;
        try m.flatten(root, &clauses);
        var groups: std.ArrayList(Atom) = try .initCapacity(m.local, clauses.items.len);
        for (clauses.items) |clause| {
            const candidate = (try m.atom(clause)) orelse continue;
            const absorbed = for (groups.items) |*group| {
                if (try m.absorb(group, candidate, locals)) break group;
            } else null;
            if (absorbed) |group| {
                m.merged[group.call] = group.arguments;
                m.dropped.set(clause);
                m.touched.set(root);
                m.changed = true;
            } else groups.appendAssumeCapacity(candidate);
        }
    }

    fn flatten(m: *const Merger, ref: Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (m.input[ref].data) {
            .logical_and => |pair| {
                try m.flatten(pair.lhs, out);
                try m.flatten(pair.rhs, out);
            },
            else => try out.append(m.local, ref),
        }
    }

    fn atom(m: *Merger, clause: Ref) Allocator.Error!?Atom {
        const call_ref: Ref, const unread: []const Ref = switch (m.input[clause].data) {
            .call => .{ clause, &.{} },
            .exists => |q| if (m.input[q.body].data == .call) .{ q.body, q.variables } else return null,
            else => return null,
        };
        const call = m.input[call_ref].data.call;
        const relation = m.relations[call.relation];
        if (m.only) |set| {
            // A zero-input function has an empty key, not an unknown key.
            if (set.definition[call.relation] == null) return null;
        } else if (relation.kind != .relation or relation.key.declared().len == 0) return null;
        if (m.claimed.isSet(call_ref)) return null;
        for (call.arguments) |argument| if (!isLeaf(m.input[argument].data)) return null;
        for (unread) |variable| if (std.mem.count(Ref, call.arguments, &.{variable}) != 1) return null;
        const wild = try m.local.alloc(bool, call.arguments.len);
        for (wild, call.arguments) |*w, argument| w.* = contains(unread, argument);
        for (relation.key.declared()) |column| if (wild[column]) return null;
        m.claimed.set(call_ref);
        return .{ .call = call_ref, .relation = call.relation, .arguments = try m.local.dupe(Ref, call.arguments), .wild = wild };
    }

    fn resolve(m: *const Merger, ref: Ref) Ref {
        var current = ref;
        var steps: usize = 0;
        while (m.replace[current]) |next| {
            current = next;
            steps += 1;
            assert(steps <= m.input.len);
        }
        return current;
    }

    /// Whether arguments `a` and `b` are the same variable or equal constants.
    fn same(m: *const Merger, a: Ref, b: Ref) bool {
        const x = m.resolve(a);
        const y = m.resolve(b);
        if (x == y) return true;
        const left = m.input[x];
        const right = m.input[y];
        if (left.data != .constant or right.data != .constant) return false;
        if (!std.meta.eql(left.result_kind, right.result_kind)) return false;
        return (order(left.data.constant, right.data.constant) orelse return false) == .eq;
    }

    /// How two different arguments of one column become one: a variable
    /// whose scope is the conjunction (`locals`) is replaced by the other.
    fn unification(m: *const Merger, a: Ref, b: Ref, locals: []const Ref) ?Unification {
        const x = m.resolve(a);
        const y = m.resolve(b);
        assert(x != y);
        if (!isVariable(m.input[x].data) or !isVariable(m.input[y].data)) return null;
        if (m.partial[x] or m.partial[y]) return null;
        if (!std.meta.eql(m.input[x].result_kind, m.input[y].result_kind)) return null;
        if (m.input[y].data == .variable and contains(locals, y)) return .{ .victim = y, .target = x };
        if (m.input[x].data == .variable and contains(locals, x)) return .{ .victim = x, .target = y };
        return null;
    }

    /// Merge `other` into `group` when both read the same row and their
    /// columns agree or unify. Nothing changes when it returns false.
    fn absorb(m: *Merger, group: *Atom, other: Atom, locals: []const Ref) Allocator.Error!bool {
        if (group.relation != other.relation) return false;
        for (m.relations[group.relation].key.declared()) |column| {
            if (!m.same(group.arguments[column], other.arguments[column])) return false;
        }
        var unifications: std.ArrayList(Unification) = try .initCapacity(m.local, group.arguments.len);
        for (group.arguments, other.arguments, group.wild, other.wild) |kept, read, kept_wild, read_wild| {
            if (kept_wild or read_wild or m.same(kept, read)) continue;
            const next = m.unification(kept, read, locals) orelse return false;
            // Each unification is decided on its own, so they must not
            // touch one another's variables.
            for (unifications.items) |earlier| {
                if (earlier.victim == next.victim or earlier.victim == next.target or earlier.target == next.victim) return false;
            }
            unifications.appendAssumeCapacity(next);
        }
        for (unifications.items) |pair| {
            assert(m.replace[pair.victim] == null and m.resolve(pair.target) == pair.target and pair.victim != pair.target);
            m.replace[pair.victim] = pair.target;
        }
        for (group.arguments, group.wild, other.arguments, other.wild) |*kept, *kept_wild, read, read_wild| {
            if (!kept_wild.* or read_wild) continue;
            kept.* = read;
            kept_wild.* = false;
        }
        return true;
    }

    fn rewrite(m: *Merger, window: Window) Allocator.Error!Window {
        m.out = try .initCapacity(m.local, m.input.len);
        const parameters = try m.local.alloc(Ref, window.parameters.len);
        for (parameters, window.parameters) |*dest, ref| dest.* = try m.map(ref);
        const bounds = try m.local.dupe(Air.Definition.Bound, window.bounds);
        for (bounds) |*bound| bound.value = try m.map(bound.value);
        const body = try m.map(window.body);
        return .{ .insts = m.out.items, .parameters = parameters, .bounds = bounds, .body = body, .domain_columns = window.domain_columns };
    }

    /// The output of input `ref`: its copy with the plan applied, every
    /// operand emitted before its user.
    fn map(m: *Merger, ref: Ref) Allocator.Error!Ref {
        const source = m.resolve(ref);
        if (m.copies[source]) |done| return done;
        const inst = m.input[source];
        const data: Inst.Data = switch (inst.data) {
            .logical_and => if (m.touched.isSet(source)) {
                var clauses: std.ArrayList(Ref) = .empty;
                try m.flatten(source, &clauses);
                var combined: ?Ref = null;
                for (clauses.items) |clause| {
                    if (m.dropped.isSet(clause)) continue;
                    const output = try m.map(clause);
                    combined = if (combined) |left| try m.emit(m.input[clause], .{ .logical_and = .{ .lhs = left, .rhs = output } }) else output;
                }
                // The call that absorbed the dropped clauses stays.
                m.copies[source] = combined.?;
                return combined.?;
            } else try mapData(m.local, inst.data, m),
            .call => |call| if (m.merged[source]) |arguments|
                .{ .call = .{ .relation = call.relation, .arguments = try mapRefs(m.local, arguments, m) } }
            else
                try mapData(m.local, inst.data, m),
            .exists => |q| blk: {
                // Without the variables unified away and the columns a
                // merged call now reads.
                var variables: std.ArrayList(Ref) = try .initCapacity(m.local, q.variables.len);
                for (q.variables) |variable| {
                    if (m.replace[variable] != null) continue;
                    if (m.merged[q.body]) |arguments| if (!contains(arguments, variable)) continue;
                    variables.appendAssumeCapacity(try m.map(variable));
                }
                const body = try m.map(q.body);
                if (variables.items.len == 0 and q.variables.len != 0) {
                    m.copies[source] = body;
                    return body;
                }
                break :blk .{ .exists = .{ .variables = variables.items, .body = body } };
            },
            .reduce => |reduce| blk: {
                var locals: std.ArrayList(Ref) = try .initCapacity(m.local, reduce.locals.len);
                for (reduce.locals) |variable| if (m.replace[variable] == null) locals.appendAssumeCapacity(variable);
                var kept = reduce;
                kept.locals = locals.items;
                break :blk try mapData(m.local, .{ .reduce = kept }, m);
            },
            else => try mapData(m.local, inst.data, m),
        };
        const output = try m.emit(inst, data);
        m.copies[source] = output;
        return output;
    }

    fn emit(m: *Merger, like: Inst, data: Inst.Data) Allocator.Error!Ref {
        var inst = like;
        inst.data = data;
        const ref: Ref = @intCast(m.out.items.len);
        try m.out.append(m.local, inst);
        return ref;
    }
};

/// Renders `source` analyzed and then rewritten by `transform` with every
/// definition kept, so the rewrites show on relations nothing observes
/// (`run` would drop them); with `inline_calls`, single-use relations are
/// inlined too. Caller owns the text.
fn renderRewritten(source: [:0]const u8, inline_calls: bool) ![]u8 {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    for (air.diagnostics) |diagnostic| std.debug.print("{s}\n", .{diagnostic.message});
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const keep = try scratch.allocator().alloc(bool, air.relations.len);
    @memset(keep, true);
    const rewritable = try rewritableRelations(scratch.allocator(), &air);
    const inlined: ?Inlined = if (inline_calls) try .find(scratch.allocator(), &air, keep, rewritable) else null;
    try transform(gpa, &air, keep, rewritable, inlined, null);
    return air.renderAlloc(gpa);
}

test "coverage propagates through a chain of total keyed reads" {
    const gpa = std.testing.allocator;
    var source: std.Io.Writer.Allocating = .init(gpa);
    defer source.deinit();
    try source.writer.writeAll("define site { 1..3 } define p0(i in site) -> i64 { i } ");
    for (1..17) |i| try source.writer.print("define p{d}(i in site) -> i64 {{ p{d}[i] }} ", .{ i, i - 1 });
    const text = try gpa.dupeSentinel(u8, source.written(), 0);
    defer gpa.free(text);
    var tree = try Ast.parse(gpa, text);
    defer tree.deinit(gpa);
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = true });
    defer air.deinit();
    try std.testing.expectEqual(0, air.diagnostics.len);
    try std.testing.expectEqual(18, air.definitions.len);
}

test "domain provenance: total keyed bounds and contributions only scan their inputs" {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa,
        \\define site { 0..10 }
        \\define price(i in site) -> f64 { 5.0 }
        \\choose ship(i in site) -> (v: continuous) { v >= 0.0 and v <= 1.0 }
        \\maximize volume { std::sum { ship[i] for i in site } }
        \\maximize priced { std::sum { price[i] * ship[i] for i in site } }
        \\choose other(i in site) -> (v: continuous) { v <= price[i] }
    );
    defer tree.deinit(gpa);
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = true });
    defer air.deinit();
    try std.testing.expectEqual(0, air.diagnostics.len);
    try std.testing.expectEqual(6, air.definitions.len);
    var calls: std.Io.Writer.Allocating = .init(gpa);
    defer calls.deinit();
    for (air.definitions) |d| {
        try calls.writer.print("{s}:", .{air.relations[d.relation].name});
        for (air.calls.callees.get(d.relation)) |dep| try calls.writer.print(" {s}", .{air.relations[dep].name});
        try calls.writer.writeByte('\n');
    }
    try snaptest.snap(@src(),
        \\site:
        \\price: site
        \\ship: site
        \\volume: ship
        \\priced: price ship
        \\other: price
        \\
    ).diff(calls.written());
}

test "domain provenance: solved sums over product keys, partial reads and overflow" {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa,
        \\define site { 1; 2 }
        \\define time { 0; 1 }
        \\choose x(i in site) -> binary;
        \\define total(i in site, t in time) -> f64 { std::sum { x[j] for j in site where j = i and j > t } }
        \\define twice(i in site, t in time) -> f64 { total[i,t] + total[i,t] }
        \\define huge(i in site, t in time) -> f64 { total[i,t] * 1e308 }
        \\define subset(i in site, t in time) -> (v: f64) { v = total[i,t] and v > 0.0 }
    );
    defer tree.deinit(gpa);
    const bounded: std.StringHashMapUnmanaged(void) = .empty;
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = true, .bounded_inputs = &bounded });
    defer air.deinit();
    try std.testing.expectEqual(0, air.diagnostics.len);
    var checks: std.Io.Writer.Allocating = .init(gpa);
    defer checks.deinit();
    for (air.after_solve) |name| try checks.writer.print("{s}\n", .{name});
    try snaptest.snap(@src(),
        \\huge::complete
        \\subset::complete
        \\
    ).diff(checks.written());
}

test "domain provenance: empty groups, defaults and exact reads preserve coverage" {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa,
        \\entity Period(id: i64);
        \\define Period { 1; 2 }
        \\define x(t: Period) -> i64 { (1, 5) }
        \\define discount(t in Period) -> i64 { x[t] orelse 0 }
        \\define copy(t in Period) -> i64 { discount[t] }
        \\define rate(t in Period) -> i64 { (1, 3); (2, 5) }
        \\define copiedRate(t in Period) -> i64 { rate[t] }
        \\define total(t in Period) -> i64 { std::sum { v for v where (t, v) in x } }
        \\define size(t in Period) -> u64 { std::count { for v where (t, v) in x } }
        \\define partial(t in Period) -> i64 { x[t] }
        \\define filtered(t in Period) -> (v: i64) { v = discount[t] and v > 0 }
        \\choose units(t in Period) -> binary;
        \\define selected(t in Period) -> f64 { std::sum { units[i] for i in Period where i = t } }
    );
    defer tree.deinit(gpa);
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = true });
    defer air.deinit();
    for (air.diagnostics) |diagnostic| std.debug.print("{s}\n", .{diagnostic.message});
    try std.testing.expectEqual(0, air.diagnostics.len);
    try std.testing.expectEqual(0, air.after_solve.len);
    var checks: std.Io.Writer.Allocating = .init(gpa);
    defer checks.deinit();
    for (air.definitions) |d| {
        const r = air.relations[d.relation];
        if (r.headDomain() != null) try checks.writer.print("{s}\n", .{r.name});
    }
    try snaptest.snap(@src(),
        \\rate::complete
        \\rate::withinDomain
        \\partial::complete
        \\partial::withinDomain
        \\filtered::complete
        \\
    ).diff(checks.written());
}

test "constant folding: comparisons, conversions and truth constants, defined values only" {
    const rendered = try renderRewritten(
        \\define p { 1; 2 }
        \\define kept(x: i64) { x in p and 1 < 2 }
        \\define branch(x: i64) { x in p and (2 < 1 or x > 1) }
        \\define refuted(x: i64) { x in p and not (1 = 1) }
        \\define converted(x: i64, f: f64) { x in p and f = 3 as f64 }
        \\define inexact(x: i64, i: i64) { x in p and i = 2.5 as i64 }
        \\define twice(x: i64) { x in p and x = 1 and x = 2 }
        \\define undefinedKept(x: i64) { x in p and ("ab" = "ab" or 1 / 0 = 1) }
        \\define text(x: i64) { x in p and std::string::startsWith("abc", "ab") }
        \\define dated(x: i64) { x in p and x < std::date::parseDate("1970-01-03") }
        \\define invalidDate(x: i64) { x in p and x < std::date::parseDate("1970-02-30") }
    , false);
    defer std.testing.allocator.free(rendered);
    try snaptest.snap(@src(),
        \\relation @0 p(i64)
        \\relation @1 kept(i64)
        \\relation @2 branch(i64)
        \\relation @3 refuted(i64)
        \\relation @4 converted(i64, f64)
        \\relation @5 inexact(i64, i64)
        \\relation @6 twice(i64)
        \\relation @7 undefinedKept(i64)
        \\relation @8 text(i64)
        \\relation @9 dated(i64)
        \\relation @10 invalidDate(i64)
        \\# Begin Relation AIR: p:
        \\  %0: i64 = arg("k0") // 1:1
        \\  %1: i64 = constant(1) // 1:12
        \\  %2: tuple = row(%1) // 1:12
        \\  %3: i64 = constant(2) // 1:15
        \\  %4: tuple = row(%3) // 1:15
        \\  %5: relation = facts(%2, %4) // 1:12
        \\  yield %5
        \\# End Relation AIR: p
        \\# Begin Relation AIR: kept:
        \\  %6: i64 = arg("x") // 2:13
        \\  %7: formula = call(@0, %6) // 2:28
        \\  yield %7
        \\# End Relation AIR: kept
        \\# Begin Relation AIR: branch:
        \\  %8: i64 = arg("x") // 3:15
        \\  %9: formula = call(@0, %8) // 3:30
        \\  %10: i64 = constant(1) // 3:50
        \\  %11: formula = greater(%8, %10) // 3:48
        \\  %12: formula = logical_and(%9, %11) // 3:43
        \\  yield %12
        \\# End Relation AIR: branch
        \\# Begin Relation AIR: refuted:
        \\  %13: i64 = arg("x") // 4:16
        \\  %14: relation = empty() // 4:33
        \\  yield %14
        \\# End Relation AIR: refuted
        \\# Begin Relation AIR: converted:
        \\  %15: i64 = arg("x") // 5:18
        \\  %16: f64 = arg("f") // 5:26
        \\  %17: formula = call(@0, %15) // 5:41
        \\  %18: f64 = constant(3) // 5:53
        \\  %19: formula = equal(%16, %18) // 5:49
        \\  %20: formula = logical_and(%17, %19) // 5:49
        \\  yield %20
        \\# End Relation AIR: converted
        \\# Begin Relation AIR: inexact:
        \\  %21: i64 = arg("x") // 6:16
        \\  %22: i64 = arg("i") // 6:24
        \\  %23: formula = call(@0, %21) // 6:39
        \\  %24: f64 = constant(2.5) // 6:49
        \\  %25: i64 = convert(%24 as i64) // 6:53
        \\  %26: formula = equal(%22, %25) // 6:47
        \\  %27: formula = logical_and(%23, %26) // 6:41
        \\  yield %27
        \\# End Relation AIR: inexact
        \\# Begin Relation AIR: twice:
        \\  %28: i64 = arg("x") // 7:14
        \\  %29: relation = empty() // 7:41
        \\  yield %29
        \\# End Relation AIR: twice
        \\# Begin Relation AIR: undefinedKept:
        \\  %30: i64 = arg("x") // 8:22
        \\  %31: formula = call(@0, %30) // 8:37
        \\  %32: string = constant("ab") // 8:44
        \\  %33: string = constant("ab") // 8:51
        \\  %34: i64 = constant(1) // 8:59
        \\  %35: i64 = constant(0) // 8:63
        \\  %36: i64 = divide(%34, %35) // 8:61
        \\  %37: i64 = constant(1) // 8:67
        \\  %38: formula = equal(%36, %37) // 8:65
        \\  %39: formula = equal(%32, %33) // 8:49
        \\  %40: formula = logical_or(%39, %38) // 8:56
        \\  %41: formula = logical_and(%31, %40) // 8:56
        \\  yield %41
        \\# End Relation AIR: undefinedKept
        \\# Begin Relation AIR: text:
        \\  %42: i64 = arg("x") // 9:13
        \\  %43: formula = call(@0, %42) // 9:28
        \\  yield %43
        \\# End Relation AIR: text
        \\# Begin Relation AIR: dated:
        \\  %44: i64 = arg("x") // 10:14
        \\  %45: formula = call(@0, %44) // 10:29
        \\  %46: i64 = constant(2) // 10:39
        \\  %47: formula = less(%44, %46) // 10:37
        \\  %48: formula = logical_and(%45, %47) // 10:37
        \\  yield %48
        \\# End Relation AIR: dated
        \\# Begin Relation AIR: invalidDate:
        \\  %49: i64 = arg("x") // 11:20
        \\  %50: formula = call(@0, %49) // 11:35
        \\  %51: string = constant("1970-02-30") // 11:66
        \\  %52: i64 = builtin(std::date::parseDate, %51) // 11:45
        \\  %53: formula = less(%49, %52) // 11:43
        \\  %54: formula = logical_and(%50, %53) // 11:37
        \\  yield %54
        \\# End Relation AIR: invalidDate
        \\
    ).diff(rendered);
}

test "equality propagation: constant scan arguments, eliminated locals, partial values left alone" {
    const rendered = try renderRewritten(
        \\define p { (1, 2); (2, 3); (3, 3) }
        \\define local(y: i64) { exists x { (x, y) in p and x = 1 } }
        \\define head(x: i64, y: i64) { (x, y) in p and x = 1 }
        \\define joined(x: i64, z: i64) { exists y { (x, y) in p and y = z and (z, z) in p } }
        \\define partial(x: i64, v: i64) { exists y { (x, y) in p and v = y + 1 and v = 3 } }
        \\define nested(x: i64) { exists y { (x, y) in p and y = 3 and not (y, x) in p } }
    , false);
    defer std.testing.allocator.free(rendered);
    try snaptest.snap(@src(),
        \\relation @0 p(i64, i64)
        \\relation @1 local(i64)
        \\relation @2 head(i64, i64)
        \\relation @3 joined(i64, i64)
        \\relation @4 partial(i64, i64)
        \\relation @5 nested(i64)
        \\# Begin Relation AIR: p:
        \\  %0: i64 = arg("k0") // 1:1
        \\  %1: i64 = arg("k1") // 1:1
        \\  %2: i64 = constant(1) // 1:13
        \\  %3: i64 = constant(2) // 1:16
        \\  %4: tuple = row(%2, %3) // 1:12
        \\  %5: i64 = constant(2) // 1:21
        \\  %6: i64 = constant(3) // 1:24
        \\  %7: tuple = row(%5, %6) // 1:20
        \\  %8: i64 = constant(3) // 1:29
        \\  %9: i64 = constant(3) // 1:32
        \\  %10: tuple = row(%8, %9) // 1:28
        \\  %11: relation = facts(%4, %7, %10) // 1:12
        \\  yield %11
        \\# End Relation AIR: p
        \\# Begin Relation AIR: local:
        \\  %12: i64 = arg("y") // 2:14
        \\  %13: i64 = constant(1) // 2:55
        \\  %14: formula = call(@0, %13, %12) // 2:45
        \\  yield %14
        \\# End Relation AIR: local
        \\# Begin Relation AIR: head:
        \\  %15: i64 = arg("x") // 3:13
        \\  %16: i64 = arg("y") // 3:21
        \\  %17: i64 = constant(1) // 3:51
        \\  %18: formula = call(@0, %17, %16) // 3:41
        \\  %19: formula = equal(%15, %17) // 3:49
        \\  %20: formula = logical_and(%18, %19) // 3:49
        \\  yield %20
        \\# End Relation AIR: head
        \\# Begin Relation AIR: joined:
        \\  %21: i64 = arg("x") // 4:15
        \\  %22: i64 = arg("z") // 4:23
        \\  %23: formula = call(@0, %21, %22) // 4:54
        \\  %24: formula = call(@0, %22, %22) // 4:80
        \\  %25: formula = logical_and(%23, %24) // 4:80
        \\  yield %25
        \\# End Relation AIR: joined
        \\# Begin Relation AIR: partial:
        \\  %26: i64 = arg("x") // 5:16
        \\  %27: i64 = arg("v") // 5:24
        \\  %28: i64 = variable("y") // 5:41
        \\  %29: formula = call(@0, %26, %28) // 5:55
        \\  %30: i64 = constant(1) // 5:69
        \\  %31: i64 = add(%28, %30) // 5:67
        \\  %32: formula = equal(%27, %31) // 5:63
        \\  %33: formula = logical_and(%29, %32) // 5:57
        \\  %34: i64 = constant(3) // 5:79
        \\  %35: formula = equal(%27, %34) // 5:77
        \\  %36: formula = logical_and(%33, %35) // 5:71
        \\  %37: formula = exists(%28; %36) // 5:34
        \\  yield %37
        \\# End Relation AIR: partial
        \\# Begin Relation AIR: nested:
        \\  %38: i64 = arg("x") // 6:15
        \\  %39: i64 = constant(3) // 6:56
        \\  %40: formula = call(@0, %38, %39) // 6:46
        \\  %41: formula = call(@0, %39, %38) // 6:76
        \\  %42: formula = logical_not(%41) // 6:62
        \\  %43: formula = logical_and(%40, %42) // 6:62
        \\  yield %43
        \\# End Relation AIR: nested
        \\
    ).diff(rendered);
}

test "propagation and folding: chains through arithmetic and contradictions" {
    const rendered = try renderRewritten(
        \\use std::{sum};
        \\define p { (1, 2); (2, 3) }
        \\define chain(y: i64, z: i64) { exists x { x = 2 and y = x + 1 and (y, z) in p } }
        \\define refuted(x: i64) { exists y { (x, y) in p and y = 2 and y = 3 } }
        \\define zero(x: i64, v: i64) { exists y { (x, _) in p and y = 0 and v = x / y } }
        \\define total(k: i64, t: i64) { k = 1 and t = sum { y for y where (k, y) in p } }
    , false);
    defer std.testing.allocator.free(rendered);
    try snaptest.snap(@src(),
        \\relation @0 p(i64, i64)
        \\relation @1 chain(i64, i64)
        \\relation @2 refuted(i64)
        \\relation @3 zero(i64, i64)
        \\relation @4 total(i64, i64)
        \\# Begin Relation AIR: p:
        \\  %0: i64 = arg("k0") // 2:1
        \\  %1: i64 = arg("k1") // 2:1
        \\  %2: i64 = constant(1) // 2:13
        \\  %3: i64 = constant(2) // 2:16
        \\  %4: tuple = row(%2, %3) // 2:12
        \\  %5: i64 = constant(2) // 2:21
        \\  %6: i64 = constant(3) // 2:24
        \\  %7: tuple = row(%5, %6) // 2:20
        \\  %8: relation = facts(%4, %7) // 2:12
        \\  yield %8
        \\# End Relation AIR: p
        \\# Begin Relation AIR: chain:
        \\  %9: i64 = arg("y") // 3:14
        \\  %10: i64 = arg("z") // 3:22
        \\  %11: i64 = constant(3) // 3:59
        \\  %12: formula = call(@0, %11, %10) // 3:77
        \\  %13: formula = equal(%9, %11) // 3:55
        \\  %14: formula = logical_and(%13, %12) // 3:77
        \\  yield %14
        \\# End Relation AIR: chain
        \\# Begin Relation AIR: refuted:
        \\  %15: i64 = arg("x") // 4:16
        \\  %16: relation = empty() // 4:26
        \\  yield %16
        \\# End Relation AIR: refuted
        \\# Begin Relation AIR: zero:
        \\  %17: i64 = arg("x") // 5:13
        \\  %18: i64 = arg("v") // 5:21
        \\  %19: i64 = variable("_") // 5:46
        \\  %20: formula = call(@0, %17, %19) // 5:52
        \\  %21: formula = exists(%19; %20) // 5:49
        \\  %22: i64 = constant(0) // 5:62
        \\  %23: i64 = divide(%17, %22) // 5:74
        \\  %24: formula = equal(%18, %23) // 5:70
        \\  %25: formula = logical_and(%21, %24) // 5:70
        \\  yield %25
        \\# End Relation AIR: zero
        \\# Begin Relation AIR: total:
        \\  %26: i64 = arg("k") // 6:14
        \\  %27: i64 = arg("t") // 6:22
        \\  %28: i64 = constant(1) // 6:36
        \\  %29: formula = equal(%26, %28) // 6:34
        \\  %30: i64 = variable("@sum") // 6:46
        \\  %31: i64 = variable("y") // 6:58
        \\  %32: formula = call(@0, %26, %31) // 6:76
        \\  %33: formula = reduce(groups=%26; input=%32; @sum -> %30) // 6:46
        \\  %34: formula = equal(%27, %30) // 6:44
        \\  %35: formula = logical_and(%33, %34) // 6:46
        \\  %36: formula = exists(%30; %35) // 6:46
        \\  %37: formula = logical_and(%29, %36) // 6:38
        \\  yield %37
        \\# End Relation AIR: total
        \\
    ).diff(rendered);
}

test "formula simplification: duplicate conjuncts and comparisons of a variable with itself" {
    const rendered = try renderRewritten(
        \\define p { (1, 2); (2, 3) }
        \\define twice(x: i64, y: i64) { (x, y) in p and x < y and (x, y) in p and x < y }
        \\define same(x: i64) { exists y { (x, y) in p and x = x and y <= y } }
        \\define never(x: i64) { (x, _) in p and x != x }
        \\define partial(x: i64, v: i64) { (x, _) in p and v = x / 0 and v = v }
    , false);
    defer std.testing.allocator.free(rendered);
    try snaptest.snap(@src(),
        \\relation @0 p(i64, i64)
        \\relation @1 twice(i64, i64)
        \\relation @2 same(i64)
        \\relation @3 never(i64)
        \\relation @4 partial(i64, i64)
        \\# Begin Relation AIR: p:
        \\  %0: i64 = arg("k0") // 1:1
        \\  %1: i64 = arg("k1") // 1:1
        \\  %2: i64 = constant(1) // 1:13
        \\  %3: i64 = constant(2) // 1:16
        \\  %4: tuple = row(%2, %3) // 1:12
        \\  %5: i64 = constant(2) // 1:21
        \\  %6: i64 = constant(3) // 1:24
        \\  %7: tuple = row(%5, %6) // 1:20
        \\  %8: relation = facts(%4, %7) // 1:12
        \\  yield %8
        \\# End Relation AIR: p
        \\# Begin Relation AIR: twice:
        \\  %9: i64 = arg("x") // 2:14
        \\  %10: i64 = arg("y") // 2:22
        \\  %11: formula = call(@0, %9, %10) // 2:42
        \\  %12: formula = less(%9, %10) // 2:50
        \\  %13: formula = logical_and(%11, %12) // 2:50
        \\  yield %13
        \\# End Relation AIR: twice
        \\# Begin Relation AIR: same:
        \\  %14: i64 = arg("x") // 3:13
        \\  %15: i64 = variable("y") // 3:30
        \\  %16: formula = call(@0, %14, %15) // 3:44
        \\  %17: formula = exists(%15; %16) // 3:23
        \\  yield %17
        \\# End Relation AIR: same
        \\# Begin Relation AIR: never:
        \\  %18: i64 = arg("x") // 4:14
        \\  %19: relation = empty() // 4:36
        \\  yield %19
        \\# End Relation AIR: never
        \\# Begin Relation AIR: partial:
        \\  %20: i64 = arg("x") // 5:16
        \\  %21: i64 = arg("v") // 5:24
        \\  %22: i64 = variable("_") // 5:38
        \\  %23: formula = call(@0, %20, %22) // 5:44
        \\  %24: formula = exists(%22; %23) // 5:41
        \\  %25: i64 = constant(0) // 5:58
        \\  %26: i64 = divide(%20, %25) // 5:56
        \\  %27: formula = equal(%21, %26) // 5:52
        \\  %28: formula = logical_and(%24, %27) // 5:46
        \\  %29: formula = equal(%21, %21) // 5:66
        \\  %30: formula = logical_and(%28, %29) // 5:60
        \\  yield %30
        \\# End Relation AIR: partial
        \\
    ).diff(rendered);
}

test "retainReachable keeps only what the roots call, unchanged" {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa,
        \\use std::{count};
        \\define node { 0..4 }
        \\define edge(x: i64, y: i64) { x in node and y in node and y = x + 1 }
        \\define path(x: i64, y: i64) { (x, y) in edge or exists z { (x, z) in path and (z, y) in edge } }
        \\define heavy(x: i64, n: u64) { x in node and n = count { for y where (x, y) in path } }
        \\define out(x: i64) { (x, 2) in edge }
    );
    defer tree.deinit(gpa);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    const output: Air.RelationId = for (air.relations, 0..) |relation, id| {
        if (std.mem.eql(u8, relation.name, "out")) break @intCast(id);
    } else unreachable;
    try air.retainReachable(gpa, &.{output});
    const rendered = try air.renderAlloc(gpa);
    defer gpa.free(rendered);
    try snaptest.snap(@src(),
        \\relation @0 node(i64)
        \\relation @1 edge(i64, i64)
        \\relation @2 path(i64, i64)
        \\relation @3 heavy(i64, u64)
        \\relation @4 out(i64)
        \\# Begin Relation AIR: node:
        \\  %0: i64 = arg("k0") // 2:1
        \\  %1: i64 = constant(0) // 2:15
        \\  %2: i64 = constant(4) // 2:18
        \\  %3: relation = range(%1, %2) // 2:16
        \\  %4: relation = facts(%3) // 2:15
        \\  yield %4
        \\# End Relation AIR: node
        \\# Begin Relation AIR: edge:
        \\  %5: i64 = arg("x") // 3:13
        \\  %6: i64 = arg("y") // 3:21
        \\  %7: formula = call(@0, %5) // 3:36
        \\  %8: formula = call(@0, %6) // 3:50
        \\  %9: formula = logical_and(%7, %8) // 3:41
        \\  %10: i64 = constant(1) // 3:67
        \\  %11: i64 = add(%5, %10) // 3:65
        \\  %12: formula = equal(%6, %11) // 3:61
        \\  %13: formula = logical_and(%9, %12) // 3:55
        \\  yield %13
        \\# End Relation AIR: edge
        \\# Begin Relation AIR: out:
        \\  %14: i64 = arg("x") // 6:12
        \\  %15: i64 = constant(2) // 6:26
        \\  %16: formula = call(@1, %14, %15) // 6:32
        \\  yield %16
        \\# End Relation AIR: out
        \\
    ).diff(rendered);
}

test "dead definitions are dropped; relations keep their IDs and external sources stay listed" {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa,
        \\define node { 0..4 }
        \\define live(x: i64) { x in node and x > 1 }
        \\define dead(x: i64) { @"duckdb://t"(x) and x in node }
        \\choose pick(x: i64) -> (v: binary) { x in live }
        \\require used { forall x where x in live { exists v { (x, v) in pick and v >= 1 } } }
    );
    defer tree.deinit(gpa);
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = true });
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    const rendered = try air.renderAlloc(gpa);
    defer gpa.free(rendered);
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    try out.writer.writeAll(rendered);
    for (air.unoptimized_sources) |source| {
        try out.writer.print("source {s}/{d}(", .{ source.table, source.width });
        for (source.columns, source.types, 0..) |column, ty, i| try out.writer.print("{s}{d}: {t}", .{ if (i == 0) "" else ", ", column, ty });
        try out.writer.writeAll(")\n");
    }
    try snaptest.snap(@src(),
        \\relation @0 node(i64)
        \\relation @1 live(i64)
        \\relation @2 dead(i64)
        \\variable @3 pick(i64, f64) keys=1 decisions=binary
        \\requirement @4 used(i64)
        \\relation @5 used$domain(i64)
        \\# Begin Relation AIR: node:
        \\  %0: i64 = arg("k0") // 1:1
        \\  %1: i64 = constant(0) // 1:15
        \\  %2: i64 = constant(4) // 1:18
        \\  %3: relation = range(%1, %2) // 1:16
        \\  %4: relation = facts(%3) // 1:15
        \\  yield %4
        \\# End Relation AIR: node
        \\# Begin Relation AIR: live:
        \\  %5: i64 = arg("x") // 2:13
        \\  %6: formula = call(@0, %5) // 2:28
        \\  %7: i64 = constant(1) // 2:41
        \\  %8: formula = greater(%5, %7) // 2:39
        \\  %9: formula = logical_and(%6, %8) // 2:33
        \\  yield %9
        \\# End Relation AIR: live
        \\# Begin Relation AIR: pick:
        \\  %10: i64 = arg("x") // 4:13
        \\  %11: f64 = arg("v") // 4:25
        \\  %12: formula = call(@1, %10) // 4:43
        \\  yield %12
        \\# End Relation AIR: pick
        \\# Begin Relation AIR: used$domain:
        \\  %13: i64 = arg("x") // 5:23
        \\  %14: formula = call(@1, %13) // 5:36
        \\  yield %14
        \\# End Relation AIR: used$domain
        \\# Begin Relation AIR: used:
        \\  %15: i64 = arg("x") // 5:23
        \\  %16: formula = call(@5, %15) // 5:1
        \\  %17: f64 = variable("v") // 5:50
        \\  %18: formula = call(@3, %15, %17) // 5:64
        \\  %19: f64 = constant(1) // 5:78
        \\  %20: formula = greater_equal(%17, %19) // 5:75
        \\  %21: formula = logical_and(%18, %20) // 5:69
        \\  %22: formula = exists(%17; %21) // 5:43
        \\  %23: formula = logical_and(%16, %22) // 5:1
        \\  yield %23
        \\# End Relation AIR: used
        \\source duckdb://t/1(0: i64)
        \\
    ).diff(out.written());
}

test "inlining: a branch can fuse with a keyed caller but stays separate from an independent input" {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa,
        \\define user { 1; 2 }
        \\define banned { 2 }
        \\define book { 10; 20 }
        \\define loan { (1, 10); (2, 20) }
        \\define eligible(u: i64) { u in user and not u in banned }
        \\define allowed(u: i64) { u in user and not u in banned }
        \\define borrowed(u: i64, b: i64) { b in book and u in eligible and (u, b) in loan }
        \\define reader(u: i64, b: i64) { (u, b) in loan and u in allowed }
        \\define permitted(u: i64) { u in user and not u in banned }
        \\define linked(u: i64, b: i64) { exists x, y { (u, b) in loan and y in permitted and y = x and x = u } }
    );
    defer tree.deinit(gpa);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    try std.testing.expectEqual(0, air.diagnostics.len);
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const scratch = arena.allocator();
    const keep = try scratch.alloc(bool, air.relations.len);
    @memset(keep, true);
    const inlined = try Inlined.find(scratch, &air, keep, try rewritableRelations(scratch, &air));
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    for (air.relations, inlined.definition) |relation, index| {
        if (index != null) try out.writer.print("inline {s}\n", .{relation.name});
    }
    try snaptest.snap(@src(),
        \\inline allowed
        \\inline permitted
        \\
    ).diff(out.written());
}

test "inlining: single-use bodies without partial operations replace their call" {
    const rendered = try renderRewritten(
        \\use std::{count};
        \\define edge { (1, 2); (2, 3) }
        \\define hop(x: i64, z: i64) { exists y { (x, y) in edge and (y, z) in edge } }
        \\define far(x: i64, z: i64) { exists w { (x, w) in hop and (w, z) in edge } and x < 2 }
        \\define twice(x: i64) { exists z { (x, z) in edge } }
        \\define a(x: i64) { x in twice }
        \\define b(x: i64) { x in twice }
        \\define ratio(x: i64, r: i64) { (x, r) in edge and r / x > 1 }
        \\define scaled(x: i64) { exists r { (x, r) in ratio } }
        \\define node { 1; 2; 3 }
        \\define counted(x: i64, n: u64) { x in node and n = count { for z where (x, z) in edge } }
        \\define total(n: u64) { exists x { (x, n) in counted } }
        \\define reach(x: i64, y: i64) { (x, y) in edge or exists z { (x, z) in reach and (z, y) in edge } }
        \\define fromOne(y: i64) { (1, y) in reach }
        \\define step(x: i64, y: i64) { (x, y) in edge and x != y }
        \\define constantStep(y: i64) { (1, y) in step or not (y, 1) in edge and (y, y) in edge }
    , true);
    defer std.testing.allocator.free(rendered);
    try snaptest.snap(@src(),
        \\relation @0 edge(i64, i64)
        \\relation @1 hop(i64, i64)
        \\relation @2 far(i64, i64)
        \\relation @3 twice(i64)
        \\relation @4 a(i64)
        \\relation @5 b(i64)
        \\relation @6 ratio(i64, i64)
        \\relation @7 scaled(i64)
        \\relation @8 node(i64)
        \\relation @9 counted(i64, u64)
        \\relation @10 total(u64)
        \\relation @11 reach(i64, i64)
        \\relation @12 fromOne(i64)
        \\relation @13 step(i64, i64)
        \\relation @14 constantStep(i64)
        \\# Begin Relation AIR: edge:
        \\  %0: i64 = arg("k0") // 2:1
        \\  %1: i64 = arg("k1") // 2:1
        \\  %2: i64 = constant(1) // 2:16
        \\  %3: i64 = constant(2) // 2:19
        \\  %4: tuple = row(%2, %3) // 2:15
        \\  %5: i64 = constant(2) // 2:24
        \\  %6: i64 = constant(3) // 2:27
        \\  %7: tuple = row(%5, %6) // 2:23
        \\  %8: relation = facts(%4, %7) // 2:15
        \\  yield %8
        \\# End Relation AIR: edge
        \\# Begin Relation AIR: far:
        \\  %9: i64 = arg("x") // 4:12
        \\  %10: i64 = arg("z") // 4:20
        \\  %11: i64 = variable("w") // 4:37
        \\  %12: i64 = variable("y") // 3:37
        \\  %13: formula = call(@0, %9, %12) // 3:51
        \\  %14: formula = call(@0, %12, %11) // 3:70
        \\  %15: formula = call(@0, %11, %10) // 4:69
        \\  %16: formula = logical_and(%13, %14) // 3:70
        \\  %17: formula = logical_and(%16, %15) // 4:69
        \\  %18: formula = exists(%11, %12; %17) // 4:30
        \\  %19: i64 = constant(2) // 4:84
        \\  %20: formula = less(%9, %19) // 4:82
        \\  %21: formula = logical_and(%18, %20) // 4:82
        \\  yield %21
        \\# End Relation AIR: far
        \\# Begin Relation AIR: twice:
        \\  %22: i64 = arg("x") // 5:14
        \\  %23: i64 = variable("z") // 5:31
        \\  %24: formula = call(@0, %22, %23) // 5:45
        \\  %25: formula = exists(%23; %24) // 5:24
        \\  yield %25
        \\# End Relation AIR: twice
        \\# Begin Relation AIR: a:
        \\  %26: i64 = arg("x") // 6:10
        \\  %27: formula = call(@3, %26) // 6:25
        \\  yield %27
        \\# End Relation AIR: a
        \\# Begin Relation AIR: b:
        \\  %28: i64 = arg("x") // 7:10
        \\  %29: formula = call(@3, %28) // 7:25
        \\  yield %29
        \\# End Relation AIR: b
        \\# Begin Relation AIR: ratio:
        \\  %30: i64 = arg("x") // 8:14
        \\  %31: i64 = arg("r") // 8:22
        \\  %32: formula = call(@0, %30, %31) // 8:42
        \\  %33: i64 = divide(%31, %30) // 8:53
        \\  %34: i64 = constant(1) // 8:59
        \\  %35: formula = greater(%33, %34) // 8:57
        \\  %36: formula = logical_and(%32, %35) // 8:47
        \\  yield %36
        \\# End Relation AIR: ratio
        \\# Begin Relation AIR: scaled:
        \\  %37: i64 = arg("x") // 9:15
        \\  %38: i64 = variable("r") // 9:32
        \\  %39: formula = call(@6, %37, %38) // 9:46
        \\  %40: formula = exists(%38; %39) // 9:25
        \\  yield %40
        \\# End Relation AIR: scaled
        \\# Begin Relation AIR: node:
        \\  %41: i64 = arg("k0") // 10:1
        \\  %42: i64 = constant(1) // 10:15
        \\  %43: tuple = row(%42) // 10:15
        \\  %44: i64 = constant(2) // 10:18
        \\  %45: tuple = row(%44) // 10:18
        \\  %46: i64 = constant(3) // 10:21
        \\  %47: tuple = row(%46) // 10:21
        \\  %48: relation = facts(%43, %45, %47) // 10:15
        \\  yield %48
        \\# End Relation AIR: node
        \\# Begin Relation AIR: counted:
        \\  %49: i64 = arg("x") // 11:16
        \\  %50: u64 = arg("n") // 11:24
        \\  %51: formula = call(@8, %49) // 11:39
        \\  %52: u64 = variable("@count") // 11:52
        \\  %53: i64 = variable("z") // 11:64
        \\  %54: formula = call(@0, %49, %53) // 11:82
        \\  %55: formula = reduce(groups=%49; input=%54; @count -> %52) // 11:52
        \\  %56: formula = equal(%50, %52) // 11:50
        \\  %57: formula = logical_and(%55, %56) // 11:52
        \\  %58: formula = exists(%52; %57) // 11:52
        \\  %59: formula = logical_and(%51, %58) // 11:44
        \\  yield %59
        \\# End Relation AIR: counted
        \\# Begin Relation AIR: total:
        \\  %60: u64 = arg("n") // 12:14
        \\  %61: i64 = variable("x") // 12:31
        \\  %62: formula = call(@9, %61, %60) // 12:45
        \\  %63: formula = exists(%61; %62) // 12:24
        \\  yield %63
        \\# End Relation AIR: total
        \\# Begin Relation AIR: reach:
        \\  %64: i64 = arg("x") // 13:14
        \\  %65: i64 = arg("y") // 13:22
        \\  %66: formula = call(@0, %64, %65) // 13:42
        \\  %67: i64 = variable("z") // 13:57
        \\  %68: formula = call(@11, %64, %67) // 13:71
        \\  %69: formula = call(@0, %67, %65) // 13:91
        \\  %70: formula = logical_and(%68, %69) // 13:77
        \\  %71: formula = exists(%67; %70) // 13:50
        \\  %72: formula = logical_or(%66, %71) // 13:47
        \\  yield %72
        \\# End Relation AIR: reach
        \\# Begin Relation AIR: fromOne:
        \\  %73: i64 = arg("y") // 14:16
        \\  %74: i64 = constant(1) // 14:27
        \\  %75: formula = call(@11, %74, %73) // 14:36
        \\  yield %75
        \\# End Relation AIR: fromOne
        \\# Begin Relation AIR: constantStep:
        \\  %76: i64 = arg("y") // 16:21
        \\  %77: i64 = constant(1) // 16:32
        \\  %78: formula = call(@0, %77, %76) // 15:41
        \\  %79: formula = not_equal(%77, %76) // 15:52
        \\  %80: formula = logical_and(%78, %79) // 15:52
        \\  %81: i64 = constant(1) // 16:57
        \\  %82: formula = call(@0, %76, %81) // 16:63
        \\  %83: formula = logical_not(%82) // 16:49
        \\  %84: formula = call(@0, %76, %76) // 16:82
        \\  %85: formula = logical_and(%83, %84) // 16:82
        \\  %86: formula = logical_or(%80, %85) // 16:46
        \\  yield %86
        \\# End Relation AIR: constantStep
        \\
    ).diff(rendered);
}

test "keyed call merging: calls of one conjunction with equal keys read one row" {
    const rendered = try renderRewritten(
        \\use std::{sum};
        \\entity Plant(id: string) { region: string, capacity: f64, cost: f64 }
        \\define Plant { ("a", "north", 10.0, 2.0) }
        \\define price(p: Plant, week: i64) -> (amount: f64, tax: f64) { ("a", 1, 5.0, 0.5) }
        \\define edge(x: i64, y: i64) { (1, 2) }
        \\define fields(p: Plant, r: string, c: f64) { (p, _, _, _) in Plant and r = p.region and c = p.capacity and p.cost > 1.0 }
        \\define repeated(p: Plant) { (p, _, _, _) in Plant and p.cost > 1.0 and p.cost < p.capacity }
        \\define written(p: Plant, r: string, c: f64) { (p, r, _, _) in Plant and (p, _, c, _) in Plant }
        \\define heads(p: Plant, c: f64, d: f64) { (p, _, c, _) in Plant and (p, _, d, _) in Plant }
        \\define constants(p: Plant) { (p, "north", _, _) in Plant and (p, "north", 10.0, _) in Plant and (p, "south", _, _) in Plant }
        \\define compound(p: Plant, w: i64, a: f64, t: f64) { (p, w, a, _) in price and (p, w, _, t) in price and (p, 1, _, _) in price }
        \\define apart(p: Plant, c: f64) { (p, _, _, _) in Plant and (c = p.capacity or not (p, "north", _, _) in Plant and c = p.cost) }
        \\define unkeyed(x: i64) { (x, _) in edge and (x, 2) in edge }
        \\define summed(p: Plant, t: f64) { (p, _, _, _) in Plant and t = sum { a * p.cost * p.capacity for w, a where (p, w, a, _) in price } }
        \\choose make(p: Plant) -> (q: continuous) { (p, _, _, _) in Plant and q >= 0.0 }
        \\require limit { forall p in Plant { exists q { (p, q) in make and q <= p.capacity and q * p.cost <= 100.0 } } }
        \\maximize total { sum { q * p.cost * p.capacity for p, q where (p, q) in make } }
    , false);
    defer std.testing.allocator.free(rendered);
    try snaptest.snap(@src(),
        \\relation @0 Plant(string, string, f64, f64)
        \\relation @1 price(string, i64, f64, f64)
        \\relation @2 edge(i64, i64)
        \\relation @3 fields(string, string, f64)
        \\relation @4 repeated(string)
        \\relation @5 written(string, string, f64)
        \\relation @6 heads(string, f64, f64)
        \\relation @7 constants(string)
        \\relation @8 compound(string, i64, f64, f64)
        \\relation @9 apart(string, f64)
        \\relation @10 unkeyed(i64)
        \\relation @11 summed(string, f64)
        \\variable @12 make(string, f64) keys=1 decisions=continuous
        \\requirement @13 limit(string)
        \\relation @14 limit$domain(string)
        \\maximize @15 total(f64)
        \\relation @16 Plant$keys(string)
        \\# Begin Relation AIR: Plant:
        \\  %0: string = arg("id") // 2:14
        \\  %1: string = arg("region") // 2:28
        \\  %2: f64 = arg("capacity") // 2:44
        \\  %3: f64 = arg("cost") // 2:59
        \\  %4: relation = empty() // 2:1
        \\  yield %4
        \\# End Relation AIR: Plant
        \\# Begin Relation AIR: Plant:
        \\  %5: string = arg("k0") // 3:1
        \\  %6: string = arg("k1") // 3:1
        \\  %7: f64 = arg("k2") // 3:1
        \\  %8: f64 = arg("k3") // 3:1
        \\  %9: string = constant("a") // 3:17
        \\  %10: string = constant("north") // 3:22
        \\  %11: f64 = constant(10) // 3:31
        \\  %12: f64 = constant(2) // 3:37
        \\  %13: tuple = row(%9, %10, %11, %12) // 3:16
        \\  %14: relation = facts(%13) // 3:16
        \\  yield %14
        \\# End Relation AIR: Plant
        \\# Begin Relation AIR: price:
        \\  %15: string = arg("p") // 4:14
        \\  %16: i64 = arg("week") // 4:24
        \\  %17: f64 = arg("amount") // 4:39
        \\  %18: f64 = arg("tax") // 4:52
        \\  %19: string = constant("a") // 4:65
        \\  %20: i64 = constant(1) // 4:70
        \\  %21: f64 = constant(5) // 4:73
        \\  %22: f64 = constant(0.5) // 4:78
        \\  %23: tuple = row(%19, %20, %21, %22) // 4:64
        \\  %24: relation = facts(%23) // 4:64
        \\  yield %24
        \\# End Relation AIR: price
        \\# Begin Relation AIR: edge:
        \\  %25: i64 = arg("x") // 5:13
        \\  %26: i64 = arg("y") // 5:21
        \\  %27: i64 = constant(1) // 5:32
        \\  %28: i64 = constant(2) // 5:35
        \\  %29: tuple = row(%27, %28) // 5:31
        \\  %30: relation = facts(%29) // 5:31
        \\  yield %30
        \\# End Relation AIR: edge
        \\# Begin Relation AIR: fields:
        \\  %31: string = arg("p") // 6:15
        \\  %32: string = arg("r") // 6:25
        \\  %33: f64 = arg("c") // 6:36
        \\  %34: f64 = variable("$field") // 6:109
        \\  %35: formula = call(@0, %31, %32, %33, %34) // 6:77
        \\  %36: f64 = constant(1) // 6:117
        \\  %37: formula = greater(%34, %36) // 6:115
        \\  %38: formula = logical_and(%35, %37) // 6:115
        \\  %39: formula = exists(%34; %38) // 6:77
        \\  yield %39
        \\# End Relation AIR: fields
        \\# Begin Relation AIR: repeated:
        \\  %40: string = arg("p") // 7:17
        \\  %41: f64 = variable("$field") // 7:56
        \\  %42: f64 = variable("$field") // 7:82
        \\  %43: string = variable("_") // 7:56
        \\  %44: formula = call(@0, %40, %43, %42, %41) // 7:56
        \\  %45: formula = exists(%43; %44) // 7:56
        \\  %46: f64 = constant(1) // 7:64
        \\  %47: formula = greater(%41, %46) // 7:62
        \\  %48: formula = logical_and(%45, %47) // 7:62
        \\  %49: formula = less(%41, %42) // 7:79
        \\  %50: formula = logical_and(%48, %49) // 7:79
        \\  %51: formula = exists(%41, %42; %50) // 7:56
        \\  yield %51
        \\# End Relation AIR: repeated
        \\# Begin Relation AIR: written:
        \\  %52: string = arg("p") // 8:16
        \\  %53: string = arg("r") // 8:26
        \\  %54: f64 = arg("c") // 8:37
        \\  %55: f64 = variable("_") // 8:57
        \\  %56: formula = call(@0, %52, %53, %54, %55) // 8:63
        \\  %57: formula = exists(%55; %56) // 8:60
        \\  yield %57
        \\# End Relation AIR: written
        \\# Begin Relation AIR: heads:
        \\  %58: string = arg("p") // 9:14
        \\  %59: f64 = arg("c") // 9:24
        \\  %60: f64 = arg("d") // 9:32
        \\  %61: string = variable("_") // 9:46
        \\  %62: f64 = variable("_") // 9:52
        \\  %63: formula = call(@0, %58, %61, %59, %62) // 9:58
        \\  %64: formula = exists(%61, %62; %63) // 9:55
        \\  %65: string = variable("_") // 9:72
        \\  %66: f64 = variable("_") // 9:78
        \\  %67: formula = call(@0, %58, %65, %60, %66) // 9:84
        \\  %68: formula = exists(%65, %66; %67) // 9:81
        \\  %69: formula = logical_and(%64, %68) // 9:64
        \\  yield %69
        \\# End Relation AIR: heads
        \\# Begin Relation AIR: constants:
        \\  %70: string = arg("p") // 10:18
        \\  %71: f64 = variable("_") // 10:46
        \\  %72: string = constant("north") // 10:34
        \\  %73: f64 = constant(10) // 10:75
        \\  %74: formula = call(@0, %70, %72, %73, %71) // 10:52
        \\  %75: formula = exists(%71; %74) // 10:49
        \\  %76: f64 = variable("_") // 10:110
        \\  %77: f64 = variable("_") // 10:113
        \\  %78: string = constant("south") // 10:101
        \\  %79: formula = call(@0, %70, %78, %76, %77) // 10:119
        \\  %80: formula = exists(%76, %77; %79) // 10:116
        \\  %81: formula = logical_and(%75, %80) // 10:116
        \\  yield %81
        \\# End Relation AIR: constants
        \\# Begin Relation AIR: compound:
        \\  %82: string = arg("p") // 11:17
        \\  %83: i64 = arg("w") // 11:27
        \\  %84: f64 = arg("a") // 11:35
        \\  %85: f64 = arg("t") // 11:43
        \\  %86: formula = call(@1, %82, %83, %84, %85) // 11:69
        \\  %87: f64 = variable("_") // 11:112
        \\  %88: f64 = variable("_") // 11:115
        \\  %89: i64 = constant(1) // 11:109
        \\  %90: formula = call(@1, %82, %89, %87, %88) // 11:121
        \\  %91: formula = exists(%87, %88; %90) // 11:118
        \\  %92: formula = logical_and(%86, %91) // 11:118
        \\  yield %92
        \\# End Relation AIR: compound
        \\# Begin Relation AIR: apart:
        \\  %93: string = arg("p") // 12:14
        \\  %94: f64 = arg("c") // 12:24
        \\  %95: string = variable("_") // 12:38
        \\  %96: f64 = variable("_") // 12:41
        \\  %97: f64 = variable("_") // 12:44
        \\  %98: formula = call(@0, %93, %95, %96, %97) // 12:50
        \\  %99: formula = exists(%95, %96, %97; %98) // 12:47
        \\  %100: string = variable("_") // 12:66
        \\  %101: f64 = variable("_") // 12:66
        \\  %102: formula = call(@0, %93, %100, %94, %101) // 12:66
        \\  %103: formula = exists(%100, %101; %102) // 12:66
        \\  %104: string = variable("_") // 12:120
        \\  %105: f64 = variable("_") // 12:120
        \\  %106: formula = call(@0, %93, %104, %105, %94) // 12:120
        \\  %107: formula = exists(%104, %105; %106) // 12:120
        \\  %108: string = constant("north") // 12:87
        \\  %109: f64 = variable("_") // 12:96
        \\  %110: f64 = variable("_") // 12:99
        \\  %111: formula = call(@0, %93, %108, %109, %110) // 12:105
        \\  %112: formula = exists(%109, %110; %111) // 12:102
        \\  %113: formula = logical_not(%112) // 12:79
        \\  %114: formula = logical_and(%107, %113) // 12:79
        \\  %115: formula = logical_or(%103, %114) // 12:76
        \\  %116: formula = logical_and(%99, %115) // 12:76
        \\  yield %116
        \\# End Relation AIR: apart
        \\# Begin Relation AIR: unkeyed:
        \\  %117: i64 = arg("x") // 13:16
        \\  %118: i64 = variable("_") // 13:30
        \\  %119: formula = call(@2, %117, %118) // 13:36
        \\  %120: formula = exists(%118; %119) // 13:33
        \\  %121: i64 = constant(2) // 13:49
        \\  %122: formula = call(@2, %117, %121) // 13:55
        \\  %123: formula = logical_and(%120, %122) // 13:41
        \\  yield %123
        \\# End Relation AIR: unkeyed
        \\# Begin Relation AIR: summed:
        \\  %124: string = arg("p") // 14:15
        \\  %125: f64 = arg("t") // 14:25
        \\  %126: string = variable("_") // 14:39
        \\  %127: f64 = variable("_") // 14:42
        \\  %128: f64 = variable("_") // 14:45
        \\  %129: formula = call(@0, %124, %126, %127, %128) // 14:51
        \\  %130: formula = exists(%126, %127, %128; %129) // 14:48
        \\  %131: f64 = variable("@sum") // 14:65
        \\  %132: i64 = variable("w") // 14:99
        \\  %133: f64 = variable("a") // 14:102
        \\  %134: f64 = variable("$field") // 14:76
        \\  %135: f64 = multiply(%133, %134) // 14:73
        \\  %136: f64 = variable("$field") // 14:85
        \\  %137: f64 = multiply(%135, %136) // 14:82
        \\  %138: f64 = variable("_") // 14:120
        \\  %139: formula = call(@1, %124, %132, %133, %138) // 14:126
        \\  %140: formula = exists(%138; %139) // 14:123
        \\  %141: string = variable("_") // 14:76
        \\  %142: formula = call(@0, %124, %141, %136, %134) // 14:76
        \\  %143: formula = exists(%141; %142) // 14:76
        \\  %144: formula = logical_and(%140, %143) // 14:76
        \\  %145: formula = reduce(groups=%124; input=%144; @sum -> %131) // 14:65
        \\  %146: formula = equal(%125, %131) // 14:63
        \\  %147: formula = logical_and(%145, %146) // 14:65
        \\  %148: formula = exists(%131; %147) // 14:65
        \\  %149: formula = logical_and(%130, %148) // 14:57
        \\  yield %149
        \\# End Relation AIR: summed
        \\# Begin Relation AIR: make:
        \\  %150: string = arg("p") // 15:13
        \\  %151: f64 = arg("q") // 15:27
        \\  %152: string = variable("_") // 15:48
        \\  %153: f64 = variable("_") // 15:51
        \\  %154: f64 = variable("_") // 15:54
        \\  %155: formula = call(@0, %150, %152, %153, %154) // 15:60
        \\  %156: formula = exists(%152, %153, %154; %155) // 15:57
        \\  %157: f64 = constant(0) // 15:75
        \\  %158: f64 = variable("$bound") // 15:72
        \\  %159: formula = equal(%158, %157) // 15:72
        \\  %160: formula = logical_and(%156, %159) // 15:66
        \\  yield %160
        \\# End Relation AIR: make
        \\# Begin Relation AIR: limit$domain:
        \\  %161: string = arg("p") // 16:24
        \\  %162: formula = call(@16, %161) // 16:29
        \\  yield %162
        \\# End Relation AIR: limit$domain
        \\# Begin Relation AIR: limit:
        \\  %163: string = arg("p") // 16:24
        \\  %164: formula = call(@14, %163) // 16:1
        \\  %165: f64 = variable("q") // 16:44
        \\  %166: f64 = variable("$field") // 16:73
        \\  %167: f64 = variable("$field") // 16:92
        \\  %168: string = variable("_") // 16:73
        \\  %169: formula = call(@0, %163, %168, %166, %167) // 16:73
        \\  %170: formula = exists(%168; %169) // 16:73
        \\  %171: formula = call(@12, %163, %165) // 16:58
        \\  %172: formula = logical_and(%170, %171) // 16:58
        \\  %173: formula = less_equal(%165, %166) // 16:69
        \\  %174: formula = logical_and(%172, %173) // 16:69
        \\  %175: f64 = multiply(%165, %167) // 16:89
        \\  %176: f64 = constant(100) // 16:101
        \\  %177: formula = less_equal(%175, %176) // 16:98
        \\  %178: formula = logical_and(%174, %177) // 16:98
        \\  %179: formula = exists(%166, %167; %178) // 16:73
        \\  %180: formula = exists(%165; %179) // 16:37
        \\  %181: formula = logical_and(%164, %180) // 16:1
        \\  yield %181
        \\# End Relation AIR: limit
        \\# Begin Relation AIR: total:
        \\  %182: f64 = arg("value") // 17:1
        \\  %183: string = variable("p") // 17:52
        \\  %184: f64 = variable("q") // 17:55
        \\  %185: f64 = variable("$field") // 17:29
        \\  %186: f64 = multiply(%184, %185) // 17:26
        \\  %187: f64 = variable("$field") // 17:38
        \\  %188: f64 = multiply(%186, %187) // 17:35
        \\  %189: formula = call(@12, %183, %184) // 17:73
        \\  %190: string = variable("_") // 17:29
        \\  %191: formula = call(@0, %183, %190, %187, %185) // 17:29
        \\  %192: formula = exists(%190; %191) // 17:29
        \\  %193: formula = logical_and(%189, %192) // 17:29
        \\  %194: formula = reduce(groups=; input=%193; @sum -> %182) // 17:18
        \\  yield %194
        \\# End Relation AIR: total
        \\# Begin Relation AIR: Plant$keys:
        \\  %195: string = arg("$key") // 6:62
        \\  %196: string = variable("$other") // 6:62
        \\  %197: f64 = variable("$other") // 6:62
        \\  %198: f64 = variable("$other") // 6:62
        \\  %199: formula = call(@0, %195, %196, %197, %198) // 6:62
        \\  %200: formula = exists(%196, %197, %198; %199) // 6:62
        \\  yield %200
        \\# End Relation AIR: Plant$keys
        \\
    ).diff(rendered);
}
