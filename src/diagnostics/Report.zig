//! What a run reports about a model's data and its grounded solver model, at
//! the declarations in the source: operations without a result, values that
//! are not keys, requirement instances that are false before solving,
//! grounding failures, and the like. Each report writes errors or warnings
//! to `err`; those that make the run fail return whether they found any.
//!
//! Borrows everything it reports from: the sources, the plan, and the
//! writer outlive it.
const std = @import("std");
const assert = std.debug.assert;
const Report = @This();
const Air = @import("../language/Air.zig");
const Plan = @import("../planning/Plan.zig");
const SolverModel = @import("../solver/Model.zig");
const Database = @import("../evaluation/Database.zig");
const evaluator = @import("../evaluation/evaluator.zig");
const undefined_rows = @import("../evaluation/undefined.zig");
const types = @import("../types.zig");
const SourceSet = @import("SourceSet.zig");
const snaptest = @import("../testing/snaptest.zig");

err: *std.Io.Writer,
sources: *const SourceSet,
plan: *const Plan,
color: bool,

const Severity = enum { warning, err };

/// Big-M coefficients beyond this make a disjunction's relaxation weak and
/// numerically fragile (solvers accept integrality within 1e-5, so an
/// indicator that close to on loosens its rows by `M · 1e-5`).
pub const large_big_m = 1e6;

/// At most this many requirement instances or decisions are reported one by
/// one; the rest are counted.
const report_limit = 5;

/// A planning failure with its source excerpt and explanation when known.
pub fn planFailure(err: *std.Io.Writer, sources: *const SourceSet, e: anyerror, diagnostic: *const Plan.Diagnostic, color: bool) !void {
    if (diagnostic.len == 0) return err.print("{s}: planning failed: {s}\n", .{ sources.paths[0], @errorName(e) });
    try sources.render(err, diagnostic.location.start, diagnostic.location.end, diagnostic.message(), color);
}

/// The location of the first rule that defines `declaration`; null for a
/// declaration without rules (data, for example).
fn declarationLocation(plan: *const Plan, declaration: Plan.RelationId) ?Air.Location {
    for (plan.rules) |rule| {
        if (rule.target == declaration) return plan.graph.get(rule.root).location;
    }
    return null;
}

/// `message` at the definition of `declaration`, or on a line of its own
/// when it has none.
fn atDeclaration(self: Report, declaration: Plan.RelationId, severity: Severity, message: []const u8) !void {
    const location = declarationLocation(self.plan, declaration) orelse {
        const prefix = switch (severity) {
            .warning => "warning",
            .err => "error",
        };
        return self.err.print("{s}: {s}\n", .{ prefix, message });
    };
    switch (severity) {
        .warning => try self.sources.warn(self.err, location.start, location.end, message, self.color),
        .err => try self.sources.render(self.err, location.start, location.end, message, self.color),
    }
}

/// Whether the plan evaluates `relation` (some stage computes it).
fn evaluated(plan: *const Plan, relation: Plan.RelationId) bool {
    for (plan.stages) |stage| {
        if (std.mem.indexOfScalar(Plan.RelationId, stage.relations, relation) != null) return true;
    }
    return false;
}

/// `name(k1, "k2", ...)`, with strings quoted.
fn writeTuple(w: *std.Io.Writer, name: []const u8, keys: []const types.Value) !void {
    try w.print("{s}(", .{name});
    for (keys, 0..) |key, i| {
        if (i != 0) try w.writeAll(", ");
        switch (key) {
            .string => |text| try w.print("\"{s}\"", .{text}),
            inline else => |value| try w.print("{any}", .{value}),
        }
    }
    try w.writeByte(')');
}

/// One error per operation without a result for some rows, at its source
/// location. `counts` holds the rows of each plan operator.
pub fn undefinedOperations(self: Report, gpa: std.mem.Allocator, counts: []const u64) !void {
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    for (try undefined_rows.sites(a, self.plan, counts)) |site| {
        const op = self.plan.graph.get(site.op);
        const message = try undefined_rows.message(a, self.plan, site);
        try self.sources.render(self.err, op.location.start, op.location.end, message, self.color);
    }
}

/// Decisions whose bounds no value satisfies (a key of the `choose` domain
/// whose body is false or undefined there): the model is infeasible before
/// solving.
pub fn falseBounds(self: Report, model: *const SolverModel) !void {
    var count: usize = 0;
    var message: std.Io.Writer.Allocating = .init(std.heap.page_allocator);
    defer message.deinit();
    for (model.variables) |variable| {
        if (!(variable.lower > variable.upper) or variable.column != 0) continue;
        count += 1;
        if (count > report_limit) continue;
        message.clearRetainingCapacity();
        try message.writer.writeAll("decision ");
        try writeTuple(&message.writer, variable.name, variable.keys);
        try message.writer.writeAll(" has no value that satisfies its bounds: its declaration's body does not hold for these keys, so the model is infeasible");
        try self.atDeclaration(variable.declaration, .warning, message.written());
    }
    if (count > report_limit) try self.err.print("warning: {d} more decisions have bounds no value satisfies\n", .{count - report_limit});
}

/// Requirement instances that hold for no assignment, before solving: their
/// data is missing or false (for example, a bound on an empty sum).
pub fn falseInstances(self: Report, model: *const SolverModel) !void {
    var count: usize = 0;
    var previous: ?u64 = null;
    var message: std.Io.Writer.Allocating = .init(std.heap.page_allocator);
    defer message.deinit();
    for (model.matrix.roots, 0..) |root, row| {
        if (!model.matrix.contradicts(row) or previous == root) continue;
        previous = root;
        count += 1;
        if (count > report_limit) continue;
        const instance = model.roots[root];
        message.clearRetainingCapacity();
        if (self.plan.relations[instance.declaration].role.choiceView() != null) {
            try message.writer.writeAll("choice ");
            try writeTuple(&message.writer, instance.name, instance.keys);
            try message.writer.writeAll(" has no admissible candidate, so the model is infeasible");
            try self.atDeclaration(instance.declaration, .warning, message.written());
            continue;
        }
        try message.writer.writeAll("requirement ");
        try writeTuple(&message.writer, instance.name, instance.keys);
        try message.writer.writeAll(" is false before solving, so the model is infeasible: no assignment of the decisions satisfies it (usually its body reads data or a decision that has no row for this instance, or a comparison is constant and false)");
        try self.atDeclaration(instance.declaration, .warning, message.written());
    }
    if (count > report_limit) try self.err.print("warning: {d} more requirement instances are false before solving\n", .{count - report_limit});
}

/// A change (`insert`, `remove`, `update`) to a recursive relation applies
/// after its fixed point: the relation's own rules do not see it, so it does
/// not flow through the recursion. Usually the input should change.
pub fn recursiveChanges(self: Report, air: *const Air) !void {
    for (air.changes) |change| {
        const recursive = for (self.plan.stages) |stage| {
            if (stage.recursive and std.mem.indexOfScalar(Plan.RelationId, stage.relations, change.base) != null) break true;
        } else false;
        if (!recursive) continue;
        var buffer: [512]u8 = undefined;
        const name = self.plan.relations[change.target].name;
        const message = std.fmt.bufPrint(&buffer, "'{s}' is recursive, and changes to it apply after its fixed point: its own rules do not see them, so they do not flow through the recursion; to change what it derives, change the relations it is computed from", .{name}) catch continue;
        try self.atDeclaration(change.target, .warning, message);
    }
}

/// A requirement whose selecting part holds for no key tuple constrains
/// nothing, which a requirement rarely means to do (a filter that is always
/// false, data missing).
pub fn emptyRequirements(self: Report, model: *const SolverModel, allowed: []const []const u8) !void {
    const plan = self.plan;
    for (plan.rules, 0..) |rule, i| {
        if (rule.sink != .requirement or plan.relations[rule.target].role == .expectation) continue;
        // A lazy requirement selects its instances after each solve.
        if (plan.relations[rule.target].round) continue;
        const repeated = for (plan.rules[0..i]) |earlier| {
            if (earlier.target == rule.target) break true;
        } else false;
        if (repeated) continue;
        const instances = for (model.roots) |root| {
            if (root.declaration == rule.target) break true;
        } else false;
        if (instances) continue;
        const optional = for (allowed) |name| {
            if (std.mem.eql(u8, name, plan.relations[rule.target].name)) break true;
        } else false;
        if (optional) continue;
        var buffer: [512]u8 = undefined;
        const message = std.fmt.bufPrint(&buffer, "requirement {s} has no instances: nothing satisfies the part that selects them, so it constrains nothing", .{plan.relations[rule.target].name}) catch continue;
        const location = plan.graph.get(rule.root).location;
        try self.sources.warn(self.err, location.start, location.end, message, self.color);
    }
}

/// Warns when a disjunctive requirement needed a big-M coefficient beyond
/// `large_big_m`, at that requirement.
pub fn largeBigM(self: Report, model: *const SolverModel) !void {
    const largest = model.largest_big_m;
    if (!(largest.value > large_big_m) or largest.root >= model.roots.len) return;
    const root = model.roots[largest.root];
    var buffer: [512]u8 = undefined;
    const message = std.fmt.bufPrint(&buffer, "requirement {s} needs a big-M of {e:.1} to state its alternatives (its decisions' bounds are wide), which weakens the relaxation and is fragile numerically; tighter bounds in the `choose` declarations help", .{ root.name, largest.value }) catch return;
    try self.atDeclaration(root.declaration, .warning, message);
}

/// The failing instances of each `expect`, as errors. True when any
/// expectation fails.
pub fn expectFailures(self: Report, model: *const SolverModel) !bool {
    var message: std.Io.Writer.Allocating = .init(std.heap.page_allocator);
    defer message.deinit();
    for (model.expect_failures) |failure| {
        message.clearRetainingCapacity();
        const relation = self.plan.relations[failure.declaration];
        const entity: ?[]const u8 = if (relation.role.expectation.entity) |id| self.plan.relations[id].name else null;
        try failure.write(&message.writer, relation.names, entity);
        try self.atDeclaration(failure.declaration, .err, message.written());
        try failure.writeTable(std.heap.page_allocator, self.err, relation.names);
    }
    return model.expect_failures.len != 0;
}

/// Requirement instances a what-if's `insert`/`remove` took away: the
/// requirement no longer constrains those keys, which a data change rarely
/// means to do.
pub fn drops(self: Report, model: *const SolverModel) !void {
    var message: std.Io.Writer.Allocating = .init(std.heap.page_allocator);
    defer message.deinit();
    for (model.drops) |drop| {
        message.clearRetainingCapacity();
        const w = &message.writer;
        switch (drop.kind) {
            .instances => {
                try w.print("the changes to '{s}' drop {d} instance{s} of requirement '{s}', so it no longer constrains ", .{ drop.changed, drop.count, plural(drop.count), drop.requirement });
                for (drop.samples, 0..) |keys, i| {
                    if (i != 0) try w.writeAll(", ");
                    try writeTuple(w, drop.requirement, keys);
                }
                if (drop.count > drop.samples.len) try w.print(" and {d} more", .{drop.count - drop.samples.len});
            },
            .rows => try w.print("the changes to '{s}' remove {d} of its row{s}, which requirement '{s}' reads through derived relations; some of its instances may be gone", .{ drop.changed, drop.count, plural(drop.count), drop.requirement }),
        }
        try self.atDeclaration(drop.declaration, .warning, message.written());
    }
}

/// Reports errors about values in entity-typed columns of data relations
/// that are not keys of their entity: such a row joins no row of the entity,
/// which is usually a typo in the data. Entities the plan does not evaluate
/// are not compared. True when there are any.
fn missingKeys(sink: anytype, gpa: std.mem.Allocator, plan: *const Plan, state: *const Database) !bool {
    const is_evaluated = try gpa.alloc(bool, plan.relations.len);
    defer gpa.free(is_evaluated);
    @memset(is_evaluated, false);
    for (plan.stages) |stage| for (stage.relations) |id| {
        is_evaluated[id] = true;
    };
    var any = false;
    for (plan.relations, 0..) |relation, id| {
        if (!is_evaluated[id]) continue;
        const groups = try gpa.alloc(Air.KeyGroup, relation.entities.key_of.len + relation.entities.key_groups.len);
        defer gpa.free(groups);
        var count: usize = 0;
        for (relation.entities.key_of, 0..) |maybe_entity, column| if (maybe_entity) |entity| {
            groups[count] = .{ .column = @intCast(column), .entity = entity };
            count += 1;
        };
        for (relation.entities.key_groups) |group| {
            groups[count] = group;
            count += 1;
        }
        for (groups[0..count]) |group| {
            const entity = group.entity;
            const column = group.column;
            if (!is_evaluated[entity]) continue;
            const keys = plan.relations[entity].checked_key.?;
            const columns = try gpa.alloc(u32, keys.len);
            defer gpa.free(columns);
            for (columns, 0..) |*target, i| target.* = column + @as(u32, @intCast(i));
            const missing = try evaluator.missingKeys(gpa, &state.relations[id], columns, &state.relations[entity], keys) orelse continue;
            defer gpa.free(missing.sample);
            any = true;
            var buffer: [512]u8 = undefined;
            var place: [32]u8 = undefined;
            const columns_text = (if (keys.len == 1) std.fmt.bufPrint(&place, "column {d}", .{column + 1}) else std.fmt.bufPrint(&place, "columns {d} to {d}", .{ column + 1, column + keys.len })) catch continue;
            const message = std.fmt.bufPrint(&buffer, "{d} value{s} in {s} of '{s}' {s} not a key of '{s}', e.g. {s}; {s} no row of it", .{
                missing.count,
                plural(missing.count),
                columns_text,
                relation.name,
                if (missing.count == 1) "is" else "are",
                plan.relations[entity].name,
                missing.sample,
                if (missing.count == 1) "it joins" else "they join",
            }) catch continue;
            try sink.integrityError(declarationLocation(plan, @intCast(id)), message);
        }
    }
    return any;
}

pub const IntegrityFailure = enum { key, contribution };

/// Check all data obligations after grounding, including lazy rounds.
pub fn integrity(self: Report, gpa: std.mem.Allocator, air: *const Air, state: *const Database) !?IntegrityFailure {
    return checkIntegrity(self, gpa, self.plan, air, state);
}

fn integrityError(self: Report, location: ?Air.Location, message: []const u8) !void {
    const loc = location orelse return self.err.print("error: {s}\n", .{message});
    try self.sources.render(self.err, loc.start, loc.end, message, self.color);
}

/// Queries and runs use different source maps. Both check the same data
/// and report the same counterexamples, at their original source locations.
pub fn checkIntegrity(sink: anytype, gpa: std.mem.Allocator, plan: *const Plan, air: *const Air, state: *const Database) !?IntegrityFailure {
    var keys = try missingKeys(sink, gpa, plan, state);
    var contributions = false;
    for (air.integrity_checks) |check| {
        const message = try integrityMessage(gpa, plan, state, check) orelse continue;
        defer gpa.free(message);
        switch (check.kind) {
            .cast => keys = true,
            .contribution => contributions = true,
        }
        try sink.integrityError(check.location, message);
    }
    if (keys) return .key;
    if (contributions) return .contribution;
    return null;
}

/// Shared by grounding and saved-run queries, which map locations differently.
/// The caller owns the message.
fn integrityMessage(gpa: std.mem.Allocator, plan: *const Plan, state: *const Database, read: Air.IntegrityCheck) !?[]const u8 {
    if (!evaluated(plan, read.report)) return null;
    const missing = &state.relations[read.report];
    if (missing.row_count == 0) return null;
    const columns = try gpa.alloc(u32, plan.relations[read.report].columns.len);
    defer gpa.free(columns);
    for (columns, 0..) |*column, i| column.* = @intCast(i);
    const sample = try evaluator.renderKey(gpa, missing, 0, columns);
    defer gpa.free(sample);
    if (read.kind == .cast) return try std.fmt.allocPrint(gpa, "{d} value{s} cast to '{s}' {s} not a key of it, e.g. {s}; the cast has no result for {s}", .{
        missing.row_count,
        plural(missing.row_count),
        plan.relations[read.kind.cast].name,
        if (missing.row_count == 1) "is" else "are",
        sample,
        if (missing.row_count == 1) "it" else "them",
    });
    return try std.fmt.allocPrint(gpa, "the contribution has no row for {d} key{s} the aggregate's `in` or `where` ranges, e.g. {s}; give missing reads a default with `orelse`, or range only the bindings that have a value", .{
        missing.row_count,
        plural(missing.row_count),
        if (columns.len == 1) sample[1 .. sample.len - 1] else sample,
    });
}

/// Literals in formulas used as keys of an entity that are not keys of it
/// (`Air.entity_literals`), such as a misspelled id: the equality or call
/// never holds for them. Warnings only: a literal may be a sentinel on
/// purpose. Skipped for an entity without rows.
pub fn entityLiterals(self: Report, air: *const Air, state: *const Database) !void {
    try checkEntityLiterals(self, self.plan, air, state, false);
}

pub fn literalWarning(self: Report, location: Air.Location, message: []const u8) !void {
    try self.sources.warn(self.err, location.start, location.end, message, self.color);
}

pub fn checkEntityLiterals(sink: anytype, plan: *const Plan, air: *const Air, state: *const Database, outputs: bool) !void {
    for (air.entity_literals) |literal| {
        if ((literal.output != null) != outputs) continue;
        if (literal.output) |id| if (!evaluated(plan, id)) continue;
        const keys = plan.relations[literal.entity].checked_key.?;
        if (keys.len != 1) continue;
        if (!evaluated(plan, literal.entity)) continue;
        const relation = &state.relations[literal.entity];
        if (relation.row_count == 0) continue;
        const found = for (0..relation.row_count) |row| {
            const value = relation.value(row, keys[0]);
            const same = switch (value) {
                .string => |text| literal.value == .string and std.mem.eql(u8, text, literal.value.string),
                else => std.meta.eql(value, literal.value),
            };
            if (same) break true;
        } else false;
        if (found) continue;
        var buffer: [512]u8 = undefined;
        var shown: [256]u8 = undefined;
        const text = switch (literal.value) {
            .string => |v| std.fmt.bufPrint(&shown, "\"{s}\"", .{v}) catch v,
            inline else => |v| std.fmt.bufPrint(&shown, "{any}", .{v}) catch "?",
        };
        const message = std.fmt.bufPrint(&buffer, "{s} is not a key of '{s}' (a misspelled key?): it matches no row of it", .{ text, plan.relations[literal.entity].name }) catch continue;
        try sink.literalWarning(literal.location, message);
    }
}

/// The `remove` and `update` declarations (indices into `Air.selections`)
/// that match no row of the relation they change. Owned by `a`.
pub fn findIdleChanges(a: std.mem.Allocator, plan: *const Plan, air: *const Air, state: *const Database) ![]const u32 {
    var idle: std.ArrayList(u32) = .empty;
    try idle.ensureTotalCapacity(a, air.selections.len);
    for (air.selections, 0..) |selection, index| {
        if (evaluated(plan, selection.relation) and state.relations[selection.relation].row_count == 0) idle.appendAssumeCapacity(@intCast(index));
    }
    return idle.items;
}

/// Warns about each `remove` and `update` that matches no row of the
/// relation it changes (a misspelled key, usually): the what-if then runs
/// the unchanged model without saying so. `idle` is `findIdleChanges`.
pub fn idleChanges(self: Report, air: *const Air, idle: []const u32) !void {
    for (idle) |index| {
        if (index >= air.selections.len) continue;
        const selection = air.selections[index];
        var buffer: [512]u8 = undefined;
        const message = std.fmt.bufPrint(&buffer, "this `{t}` changes nothing: it matches no row of '{s}'{s}", .{
            selection.kind,
            self.plan.relations[selection.target].name,
            if (selection.kind == .update) " (an update replaces rows by key and never adds one; `insert` adds rows)" else "",
        }) catch continue;
        try self.sources.warn(self.err, selection.location.start, selection.location.end, message, self.color);
    }
}

/// Why grounding failed with `e`, for the user.
fn groundingReason(e: anyerror) []const u8 {
    return switch (e) {
        error.UnresolvedType => "a column's type could not be inferred; add typed data or a typed literal",
        error.ObjectiveNotUnique => "an objective must ground to exactly one value; with this data it has none or several rows",
        error.InexactObjectiveValue => "an integer objective value is too large to be represented exactly as f64",
        error.UnboundedDisjunct => "with this data, an alternative of this requirement (a side of `or`, or a negated comparison) constrains decisions without a finite bound, so no big-M can switch it off; bound those decisions in their `choose` declarations",
        error.InexactStrictComparison => "with this data, a strict comparison of this requirement (written, or from negating a comparison) has fractional coefficients or bounds the solver cannot tighten exactly; LP/MIP solvers state only <=, >= and =, so compare integer decisions with integral coefficients, or state the other side with a margin",
        error.TooManyAlternatives => "with this data, an instance of this requirement holds under more than 1024 alternatives (combinations of `or`, negations and witnesses of an `exists`), each a binary decision; split the requirement or key the witnesses",
        error.AmbiguousDecisionBounds => "with this data, a decision of this declaration gets its bounds from several rows with different limits (an implicit 'or' of bounds); make the limit unique per key, e.g. by declaring the data's keys with `->`, or state which applies, e.g. `v <= min { l for l where limit(k, l) } orelse 0.0`",
        error.UndefinedOperation => "operations without a result (see above) are errors; guard them (e.g. `c != 0.0 and r = l / c`)",
        error.DuplicateKey => "two rows have the same key, but a keyed relation has one row per key",
        error.MissingKey => "values that are not keys of their entity (see above) are errors",
        error.MissingRead => "reads without a row in an aggregate's domain (see above) are errors",
        error.LazyAlternatives => "an instance of this requirement holds under several alternatives (`or`, `implies`, `not`, or several witnesses of an `exists` over decision values), which a requirement that reads the run's results cannot add between solves; state one conjunction of comparisons",
        else => @errorName(e),
    };
}

/// A grounding failure with its explanation; for non-affine models, the
/// construct and why.
/// `failed` is the relation a data-dependent error is about, if known; the
/// error is shown at its definition. `duplicates` are the keyed relations
/// of a `DuplicateKey` failure, each shown at its definition.
pub fn groundingFailure(self: Report, e: anyerror, failed: ?Plan.RelationId, duplicates: []const evaluator.Duplicate) !void {
    const plan = self.plan;
    const path = self.sources.paths[0];
    if (e == error.UnsupportedAffineModel) if (plan.affine.ineligible) |ineligible| {
        var buffer: [512]u8 = undefined;
        const message = std.fmt.bufPrint(&buffer, "Cannot ground this affine model: {s}", .{ineligible.reason}) catch ineligible.reason;
        if (ineligible.op) |op| {
            const location = plan.graph.get(op).location;
            return self.sources.render(self.err, location.start, location.end, message, self.color);
        }
        return self.err.print("{s}: {s}\n", .{ path, message });
    };
    const reason = groundingReason(e);
    // Evaluation collects duplicate keys across stages. They can also
    // cause a downstream decision to see several bounds for one key.
    if ((e == error.DuplicateKey or e == error.AmbiguousDecisionBounds) and duplicates.len != 0) {
        for (duplicates) |duplicate| {
            var buffer: [512]u8 = undefined;
            const message = duplicateMessage(&buffer, plan, duplicate) catch reason;
            if (declarationLocation(plan, duplicate.relation)) |location| {
                try self.sources.render(self.err, location.start, location.end, message, self.color);
            } else try self.err.print("{s}: {s}\n", .{ path, message });
        }
        return;
    }
    if (failed) |id| if (declarationLocation(plan, id)) |location| {
        var buffer: [512]u8 = undefined;
        const message = std.fmt.bufPrint(&buffer, "grounding failed: {s}", .{reason}) catch reason;
        return self.sources.render(self.err, location.start, location.end, message, self.color);
    };
    try self.err.print("{s}: grounding failed: {s}\n", .{ path, reason });
}

/// Why `duplicate`'s relation cannot have its rows, and what to do; in
/// `buffer`.
pub fn duplicateMessage(buffer: []u8, plan: *const Plan, duplicate: evaluator.Duplicate) ![]const u8 {
    const name = plan.relations[duplicate.relation].name;
    // A changed relation's own rows are in `<name>$base` (`Air.changes`):
    // its duplicates come from the changes.
    var base_buffer: [512]u8 = undefined;
    const base_name = std.fmt.bufPrint(&base_buffer, "{s}$base", .{name}) catch "";
    const changed = for (plan.relations) |relation| {
        if (std.mem.eql(u8, relation.name, base_name)) break true;
    } else false;
    const advice = if (changed)
        "its `insert` and `update` declarations give that key different rows: an `insert` of a key the relation has, or two updates of one row; keep one"
    else if (duplicate.count == 1)
        "keep one"
    else
        "keep one per key";
    const prefix = plan.relations[duplicate.relation].read_prefix;
    if (prefix == 0)
        // Read by value (`Air.Key.prefix`): a key of no columns.
        return std.fmt.bufPrint(buffer, "grounding failed: '{s}' has several rows, but it is read as a value (`{s}`), which needs at most one; keep one result or define a set and match it with `v in {s}`", .{ name, name, name });
    if (prefix) |width| {
        // Read by a prefix of its columns: a key of them.
        if (duplicate.count == 1)
            return std.fmt.bufPrint(buffer, "grounding failed: '{s}' has several rows with {s} in its {f}, but `{s}[...]` needs at most one row per key; keep one result per key or define a set and match full rows with `(...) in {s}`", .{ name, duplicate.key, FirstColumns{ .count = width }, name, name });
        return std.fmt.bufPrint(buffer, "grounding failed: '{s}' has several rows for {d} values of its {f}, e.g. {s}, but `{s}[...]` needs at most one row per key; keep one result per key or define a set and match full rows with `(...) in {s}`", .{ name, duplicate.count, FirstColumns{ .count = width }, duplicate.key, name, name });
    }
    if (duplicate.count == 1)
        return std.fmt.bufPrint(buffer, "grounding failed: '{s}' has two rows with key {s}, but a keyed relation has one row per key; {s}", .{ name, duplicate.key, advice });
    return std.fmt.bufPrint(buffer, "grounding failed: '{s}' has {d} keys with several rows, e.g. {s}, but a keyed relation has one row per key; {s}", .{ name, duplicate.count, duplicate.key, advice });
}

fn plural(count: u64) []const u8 {
    return if (count == 1) "" else "s";
}

/// "first column" or "first 3 columns", for a message about a prefix read.
const FirstColumns = struct {
    count: u32,

    pub fn format(self: FirstColumns, w: *std.Io.Writer) std.Io.Writer.Error!void {
        if (self.count == 1) return w.writeAll("first column");
        try w.print("first {d} columns", .{self.count});
    }
};

test "tuples quote strings and prefix reads name their columns" {
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try writeTuple(&out.writer, "ship", &.{ .{ .string = "north" }, .{ .i64 = 3 } });
    try out.writer.writeByte('\n');
    try writeTuple(&out.writer, "total", &.{});
    try out.writer.print("\n{f}, {f}\n", .{ FirstColumns{ .count = 1 }, FirstColumns{ .count = 3 } });
    try snaptest.snap(@src(),
        \\ship("north", 3)
        \\total()
        \\first column, first 3 columns
        \\
    ).diff(out.written());
}
