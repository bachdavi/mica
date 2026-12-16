//! Affine recognition over the relational plan.
//! Forms reference columns in their operator's input scope. All expressions and
//! slices are owned by the Plan arena; no AIR or evaluator storage is borrowed.
const std = @import("std");
const profile = @import("../diagnostics/profile.zig");
const assert = std.debug.assert;
const Plan = @import("Plan.zig");
const Properties = @import("Properties.zig");
const types = @import("../types.zig");
const Ast = @import("../language/Ast.zig");
const Air = @import("../language/Air.zig");
const A = std.mem.Allocator;
/// Coefficients are concrete f64 expressions. checked_number preserves the
/// source type and requires finite, exactly representable input conversion.
/// Children share immutable arena-owned nodes; zero/one need no allocation.
pub const Expr = union(enum) {
    zero,
    one,
    checked_number: struct { value: Plan.Scalar, type: types.Type },
    negate: *const Expr,
    add: Pair,
    subtract: Pair,
    multiply: Pair,
    divide: Pair,
    pub const Pair = struct { lhs: *const Expr, rhs: *const Expr };
};
pub const Term = struct { variable: u32, coefficient: Expr };
pub const Form = struct { offset: Expr, terms: []const Term, sources: []const Term = &.{} };
pub const Constraint = struct { form: Form, comparison: Plan.Comparison };
pub const Ineligible = struct { op: ?Plan.OpId, reason: []const u8 };
pub const Analysis = struct {
    /// Why the model is not affine-eligible: the first offending operator (if
    /// one is to blame) and a message for people. Null when eligible.
    ineligible: ?Ineligible = null,
    guards: []?Constraint,
    /// Producers whose consumers are all covered by these affine recipes, so
    /// the evaluator need not materialize them.
    covered: []bool,
    values: []?Form,
    reductions: []?[]?Form,
};

pub fn analyze(a: A, plan: *const Plan) !Analysis {
    const guards = try a.alloc(?Constraint, plan.graph.operators.len);
    const elide = try a.alloc(bool, plan.graph.operators.len);
    const values = try a.alloc(?Form, plan.graph.operators.len);
    const reductions = try a.alloc(?[]?Form, plan.graph.operators.len);
    @memset(values, null);
    @memset(reductions, null);
    @memset(guards, null);
    @memset(elide, false);
    const init_span = profile.beginBlock("affine.init");
    var builder = try Builder.init(a, plan);
    profile.endBlock(init_span);
    const forms_span = profile.beginBlock("affine.forms");
    for (plan.rules) |rule| {
        for (rule.start..rule.end) |i| {
            const op = plan.graph.operators[i];
            if (op.data == .extend and op.columns[op.columns.len - 1].symbolic) values[i] = try builder.build(@intCast(i), .{ .column = @intCast(op.columns.len - 1) });
            if (op.data == .reduce and !plan.graph.get(op.data.reduce.input).guarded) {
                const r = op.data.reduce;
                const forms = try a.alloc(?Form, r.aggregates.len);
                @memset(forms, null);
                for (r.aggregates, 0..) |agg, j| {
                    if (!op.columns[r.groups.len + j].symbolic or (agg.kind != .sum and agg.kind != .avg)) continue;
                    forms[j] = try builder.build(r.input, agg.arguments[agg.arguments.len - 1]);
                }
                reductions[i] = forms;
            }
        }
        if (rule.sink == null or rule.sink.? != .requirement) continue;
        for (rule.start..rule.end) |i| {
            const op = plan.graph.operators[i];
            switch (op.data) {
                .guard => |g| {
                    const columns = plan.graph.get(g.input).columns;
                    if ((g.lhs == .constant or !columns[g.lhs.column].symbolic) and (g.rhs == .constant or !columns[g.rhs.column].symbolic)) continue;
                    const left = (try builder.build(g.input, g.lhs)) orelse continue;
                    const right = (try builder.build(g.input, g.rhs)) orelse continue;
                    guards[i] = .{ .form = try combine(a, left, right, true), .comparison = g.op };
                },
                else => {},
            }
        }
    }
    profile.endBlock(forms_span);
    var result: Analysis = .{ .guards = guards, .covered = elide, .values = values, .reductions = reductions };
    {
        const span = profile.beginBlock("affine.cover");
        defer profile.endBlock(span);
        try cover(a, plan, &result);
    }
    {
        const span = profile.beginBlock("affine.whole_model");
        defer profile.endBlock(span);
        result.ineligible = try wholeModel(a, plan, result);
    }
    return result;
}

/// Column-level demand for materialized affine handles. Recipes consume their
/// leaf/source columns directly; they do not need handles for every intermediate
/// arithmetic node. Set operations and relation outputs still require real
/// canonical handles wherever they inspect or expose symbolic values.
const Demand = struct {
    plan: *const Plan,
    offsets: []const usize,
    needed: []bool,
    pending: std.ArrayList(struct { op: Plan.OpId, col: u32 }),

    fn mark(d: *Demand, id: Plan.OpId, col: u32) void {
        assert(col < d.plan.graph.get(id).columns.len);
        if (!d.plan.graph.get(id).columns[col].symbolic) return;
        const index = d.offsets[id] + col;
        if (d.needed[index]) return;
        d.needed[index] = true;
        d.pending.appendAssumeCapacity(.{ .op = id, .col = col });
    }
    fn form(d: *Demand, id: Plan.OpId, f: Form) void {
        for (f.terms) |term| d.mark(id, term.variable);
        for (f.sources) |source| d.mark(id, source.variable);
    }
    fn all(d: *Demand, id: Plan.OpId) void {
        for (d.plan.graph.get(id).columns, 0..) |_, col| d.mark(id, @intCast(col));
    }
};

fn cover(a: A, plan: *const Plan, analysis: *Analysis) !void {
    // Arena-owned scratch. Each column enters the worklist at most once, and
    // passthrough edges are followed iteratively rather than recursively.
    const offsets = try a.alloc(usize, plan.graph.operators.len + 1);
    offsets[0] = 0;
    var symbolic_count: usize = 0;
    for (plan.graph.operators, 0..) |op, i| {
        offsets[i + 1] = offsets[i] + op.columns.len;
        for (op.columns) |col| if (col.symbolic) {
            symbolic_count += 1;
        };
    }
    if (symbolic_count == 0) return;
    const needed = try a.alloc(bool, offsets[offsets.len - 1]);
    @memset(needed, false);
    var d: Demand = .{ .plan = plan, .offsets = offsets, .needed = needed, .pending = .empty };
    try d.pending.ensureTotalCapacity(a, symbolic_count);
    for (plan.rules) |rule| d.all(rule.root);
    for (plan.graph.operators, 0..) |op, id| switch (op.data) {
        .filter, .guard => |f| {
            if (analysis.guards[id]) |constraint| {
                d.form(f.input, constraint.form);
            } else {
                if (f.lhs == .column) d.mark(f.input, f.lhs.column);
                if (f.rhs == .column) d.mark(f.input, f.rhs.column);
            }
        },
        .reduce => |r| {
            if (analysis.reductions[id]) |forms| for (forms) |f| {
                if (f) |recipe| d.form(r.input, recipe) else d.all(r.input);
            } else d.all(r.input);
        },
        .project => |p| {
            if (!Properties.preserves(plan.properties.operators[p.input].key, p.indices)) {
                for (p.indices) |col| d.mark(p.input, col);
            }
        },
        .union_set => |u| {
            d.all(u.left);
            d.all(u.right);
        },
        // Matching decision values compares their forms' handles.
        .anti_join => |j| for (j.keys) |key| {
            d.mark(j.left, key.left);
            d.mark(j.right, key.right);
        },
        else => {},
    };
    while (d.pending.pop()) |item| {
        const op = plan.graph.get(item.op);
        switch (op.data) {
            .extend => |e| {
                if (item.col < plan.graph.get(e.input).columns.len) {
                    d.mark(e.input, item.col);
                } else if (analysis.values[item.op]) |recipe| d.form(e.input, recipe) else d.all(e.input);
            },
            .project => |p| d.mark(p.input, p.indices[item.col]),
            .filter, .guard => |f| d.mark(f.input, item.col),
            .select => |s| d.mark(s.input, item.col),
            .join => |j| {
                const width = plan.graph.get(j.left).columns.len;
                if (item.col < width) d.mark(j.left, item.col) else d.mark(j.right, j.right_columns[item.col - width]);
            },
            .anti_join => |j| d.mark(j.left, item.col),
            .union_set => |u| {
                d.mark(u.left, item.col);
                d.mark(u.right, item.col);
            },
            .scan, .decisions, .reduce => {},
        }
    }
    for (plan.graph.operators, 0..) |op, id| {
        if (op.data == .extend and analysis.values[id] != null) analysis.covered[id] = !needed[offsets[id + 1] - 1];
    }
}

/// Null when every operator has an affine form, otherwise the first
/// operator that does not and why.
fn wholeModel(a: A, plan: *const Plan, analysis: Analysis) !?Ineligible {
    for (plan.stages) |stage| if (stage.recursive) {
        for (stage.relations) |id| {
            const reason: Ineligible = .{ .op = null, .reason = "a recursive relation cannot be decision-dependent" };
            if (plan.relations[id].guarded) return reason;
            for (plan.relations[id].symbolic) |symbolic| if (symbolic) return reason;
        }
    };
    // Rules per target relation, counted once instead of per sink rule.
    const definitions = try a.alloc(u32, plan.relations.len);
    defer a.free(definitions);
    @memset(definitions, 0);
    for (plan.rules) |rule| definitions[rule.target] += 1;
    for (plan.rules) |rule| {
        if (rule.sink) |sink| {
            if (sink != .requirement and plan.graph.get(rule.root).guarded) {
                // Point at the cause, often in a definition the objective reads,
                // rather than at the objective that inherits its guard.
                const cause = guardSource(plan, rule.root, 256) orelse return .{ .op = rule.root, .reason = "an objective cannot depend on a comparison of decision-dependent values" };
                return .{ .op = cause, .reason = "an objective cannot depend on this comparison of decision-dependent values; constrain decisions in a `require` instead" };
            }
            // Multiple definitions can disjoin witnesses, even with equal keys.
            assert(definitions[rule.target] >= 1);
            if (definitions[rule.target] > 1) return .{ .op = rule.root, .reason = "a requirement or objective must have a single definition; combine the definitions into one body" };
        }
    }
    // A call that matches decision values guards the relation it is in;
    // name the call rather than a later scan of that relation.
    for (plan.graph.operators, 0..) |op, index| {
        const id: Plan.OpId = @intCast(index);
        if (op.data != .scan or op.data.scan.source != .relation) continue;
        const scan = op.data.scan;
        const rel = plan.relations[scan.source.relation];
        for (scan.arguments, 0..) |arg, i| {
            if (rel.symbolic[i] and arg != .column) return .{ .op = id, .reason = "this call matches a decision-dependent value against a constant, and a decision value selects no row; give it its own variable and compare the two, e.g. `r[k] = c` or `exists t { r(k, t) and t = c }` rather than `r(k, c)`" };
            if (arg != .column) continue;
            for (scan.arguments[0..i], rel.symbolic[0..i]) |prev, prev_symbolic| {
                if (prev == .column and prev.column == arg.column and (rel.symbolic[i] or prev_symbolic)) return .{ .op = id, .reason = "the same variable is passed for a decision-dependent value and another column of one call; compare them in a `require` instead" };
            }
        }
    }
    const in_requirement = try requirementOperators(a, plan);
    defer a.free(in_requirement);
    for (plan.graph.operators, 0..) |op, index| {
        const id: Plan.OpId = @intCast(index);
        switch (op.data) {
            .extend => if (op.columns[op.columns.len - 1].symbolic and analysis.values[id] == null) return .{ .op = id, .reason = "this expression is not linear in the decisions (e.g. a product of decisions or a decision inside a function); only linear expressions are supported" },
            .filter, .guard => |f| {
                const cols = plan.graph.get(f.input).columns;
                const symbolic = (f.lhs == .column and cols[f.lhs.column].symbolic) or (f.rhs == .column and cols[f.rhs.column].symbolic);
                if (symbolic and (op.data != .guard or !in_requirement[id])) return .{ .op = id, .reason = "a comparison of decision-dependent values constrains them, so it belongs in a `require` body, not a `define`" };
                if (symbolic and analysis.guards[id] == null) return .{ .op = id, .reason = "this comparison of decision-dependent values is not linear; compare linear expressions" };
            },
            // Projection checks witness agreement during grounding when source
            // schemas do not supply enough uniqueness information to prove it.
            .project => {},
            // A union of guarded sides and an anti-join whose negated side
            // adds a guard make disjunctions: a requirement instance with
            // several alternatives, lowered with indicator binaries
            // (`evaluation/model.zig`).
            .anti_join => |j| {
                // A correlated negation (`anti_join(L, join(L, ...))`) matches
                // the left row's own columns, decision values included: the
                // same forms, so identity. Matching a decision value against
                // other values would test it.
                for (j.keys) |key| {
                    const symbolic = plan.graph.get(j.left).columns[key.left].symbolic or plan.graph.get(j.right).columns[key.right].symbolic;
                    if (symbolic and !passesThrough(plan.graph, j.right, key.right, j.left, key.left, 64)) return .{ .op = id, .reason = "`not` cannot match on decision-dependent values" };
                }
            },
            .join => |j| for (j.keys) |key| {
                if (plan.graph.get(j.left).columns[key.left].symbolic or plan.graph.get(j.right).columns[key.right].symbolic) return .{ .op = id, .reason = "this matches a decision-dependent value against another value of the same variable, and a decision value selects no row; give it its own variable and compare the two, e.g. `r[k] = v` or `exists t { r(k, t) and t = v }` rather than `r(k, v)`" };
            },
            .reduce => |r| {
                if (plan.graph.get(r.input).guarded) return .{ .op = id, .reason = "which contributions an aggregate has must be data, but this filter compares decision-dependent values" };
                for (r.aggregates, 0..) |agg, i| {
                    if (op.columns[r.groups.len + i].symbolic and (analysis.reductions[id] == null or analysis.reductions[id].?[i] == null)) return .{ .op = id, .reason = "this aggregate of decision-dependent values is not linear; only sum and avg of linear contributions are supported" };
                    for (agg.arguments[0 .. agg.arguments.len - 1]) |arg| if (arg == .column and plan.graph.get(r.input).columns[arg.column].symbolic) return .{ .op = id, .reason = "the `for` variables of an aggregate must be data, but this one is decision-dependent" };
                }
            },
            .scan => |scan| {
                if (scan.source != .relation) continue;
                if (plan.relations[scan.source.relation].guarded) return .{ .op = id, .reason = "which rows this relation has depends on a comparison of decision-dependent values, so it is not data and cannot be read as data" };
            },
            else => {},
        }
    }
    return null;
}

/// Whether operator `id` is lowered for a requirement's rule.
/// Per operator, whether it is lowered for a requirement's rule (the
/// first rule whose range holds it). Allocated in `a`, owned by the caller.
fn requirementOperators(a: A, plan: *const Plan) ![]bool {
    const result = try a.alloc(bool, plan.graph.operators.len);
    @memset(result, false);
    const seen = try a.alloc(bool, plan.graph.operators.len);
    defer a.free(seen);
    @memset(seen, false);
    for (plan.rules) |rule| for (rule.start..rule.end) |i| {
        if (seen[i]) continue;
        seen[i] = true;
        result[i] = rule.sink != null and rule.sink.? == .requirement;
    };
    return result;
}

fn numeric(value: Plan.Scalar, ty: types.Type) ?Expr {
    if (!ty.isNumeric()) return null;
    return .{ .checked_number = .{ .value = value, .type = ty } };
}

/// Whether the negated side `id` of an anti-join adds a guard to its left
/// side `left` (from which it is lowered): a guard it only inherits holds for
/// the left row anyway, so negating the witness stays linear.
pub fn addsGuard(graph: Plan.Graph, id: Plan.OpId, left: Plan.OpId, depth: usize) bool {
    if (id == left or !graph.get(id).guarded) return false;
    if (depth == 0) return true;
    return switch (graph.get(id).data) {
        .guard => true,
        .filter => |f| addsGuard(graph, f.input, left, depth - 1),
        .select => |s| addsGuard(graph, s.input, left, depth - 1),
        .project => |p| addsGuard(graph, p.input, left, depth - 1),
        .extend => |e| addsGuard(graph, e.input, left, depth - 1),
        .union_set => |u| addsGuard(graph, u.left, left, depth - 1) or addsGuard(graph, u.right, left, depth - 1),
        .join => |j| addsGuard(graph, j.left, left, depth - 1) or addsGuard(graph, j.right, left, depth - 1),
        // A negation adds the guards its own negated side adds.
        .anti_join => |j| addsGuard(graph, j.left, left, depth - 1) or addsGuard(graph, j.right, j.left, depth - 1),
        else => true,
    };
}

/// Whether column `col` of operator `id` is column `target_col` of operator
/// `target`, passed through unchanged (by filters, guards, extends,
/// projections, unions on both sides, and the left side of joins).
pub fn passesThrough(graph: Plan.Graph, id: Plan.OpId, col: u32, target: Plan.OpId, target_col: u32, depth: usize) bool {
    if (id == target) return col == target_col;
    if (depth == 0) return false;
    return switch (graph.get(id).data) {
        .filter, .guard => |f| passesThrough(graph, f.input, col, target, target_col, depth - 1),
        .select => |s| passesThrough(graph, s.input, col, target, target_col, depth - 1),
        .extend => |e| col < graph.get(e.input).columns.len and passesThrough(graph, e.input, col, target, target_col, depth - 1),
        .project => |p| passesThrough(graph, p.input, p.indices[col], target, target_col, depth - 1),
        .union_set => |u| passesThrough(graph, u.left, col, target, target_col, depth - 1) and passesThrough(graph, u.right, col, target, target_col, depth - 1),
        .join => |j| col < graph.get(j.left).columns.len and passesThrough(graph, j.left, col, target, target_col, depth - 1),
        .anti_join => |j| passesThrough(graph, j.left, col, target, target_col, depth - 1),
        else => false,
    };
}

/// The operator that introduces the guard of guarded operator `id`: one that
/// compares decision values (or matches them in a call). Follows guarded
/// inputs, and from a scan of a guarded relation into that relation's rules
/// (a relation is guarded exactly when one of its rules' roots is,
/// `Plan.lowerRules`). Null when `id` is not guarded or no cause is found
/// within `depth` steps (recursive relations are rejected before this is
/// asked).
fn guardSource(plan: *const Plan, id: Plan.OpId, depth: usize) ?Plan.OpId {
    const op = plan.graph.get(id);
    if (!op.guarded or depth == 0) return null;
    const here = id;
    return switch (op.data) {
        .guard => |g| guardSource(plan, g.input, depth - 1) orelse here,
        .filter => |f| guardSource(plan, f.input, depth - 1),
        .select => |s| guardSource(plan, s.input, depth - 1),
        .project => |p| guardSource(plan, p.input, depth - 1),
        .extend => |e| guardSource(plan, e.input, depth - 1),
        .reduce => |r| guardSource(plan, r.input, depth - 1) orelse here,
        .anti_join => |j| guardSource(plan, j.left, depth - 1) orelse here,
        .union_set => |u| guardSource(plan, u.left, depth - 1) orelse guardSource(plan, u.right, depth - 1),
        .join => |j| guardSource(plan, j.left, depth - 1) orelse guardSource(plan, j.right, depth - 1) orelse here,
        .scan => |s| blk: {
            if (s.source != .relation) break :blk here;
            const relation = s.source.relation;
            if (!plan.relations[relation].guarded) break :blk here;
            for (plan.rules) |rule| {
                if (rule.target != relation) continue;
                if (guardSource(plan, rule.root, depth - 1)) |cause| break :blk cause;
            }
            break :blk here;
        },
        .decisions => null,
    };
}

fn owned(a: A, value: Expr) !*const Expr {
    const node = try a.create(Expr);
    node.* = value;
    return node;
}

fn binary(a: A, comptime tag: std.meta.Tag(Expr), lhs: Expr, rhs: Expr) !Expr {
    return @unionInit(Expr, @tagName(tag), .{ .lhs = try owned(a, lhs), .rhs = try owned(a, rhs) });
}

const Origin = struct { relation: Plan.RelationId, column: usize, scan: Plan.OpId };
fn variableOrigin(plan: *const Plan, id: Plan.OpId, col: u32, depth: usize) ?Origin {
    if (depth == 0) return null;
    const op = plan.graph.get(id);
    switch (op.data) {
        .decisions => |d| return if (col >= d.key_count) .{ .relation = d.relation, .column = col - d.key_count, .scan = id } else null,
        .scan => |s| {
            if (s.source != .relation) return null;
            const rel = plan.relations[s.source.relation];
            if (rel.kind != .variable) return null;
            for (s.arguments, 0..) |arg, i| if (arg == .column and arg.column == col) return if (i >= rel.kind.variable.key_count) .{ .relation = s.source.relation, .column = i - rel.kind.variable.key_count, .scan = id } else null;
            return null;
        },
        .project => |p| return variableOrigin(plan, p.input, p.indices[col], depth - 1),
        .filter, .guard => |g| return variableOrigin(plan, g.input, col, depth - 1),
        .select => |s| return variableOrigin(plan, s.input, col, depth - 1),
        .extend => |e| return if (col < plan.graph.get(e.input).columns.len) variableOrigin(plan, e.input, col, depth - 1) else null,
        .join => |j| {
            const width = plan.graph.get(j.left).columns.len;
            return if (col < width) variableOrigin(plan, j.left, col, depth - 1) else variableOrigin(plan, j.right, j.right_columns[col - width], depth - 1);
        },
        else => return null,
    }
}

/// Builds affine forms of plan columns. Each (operator, column) is built at
/// most once: the form of a column does not depend on who asks for it, and
/// forms are immutable and arena-owned, so consumers share them. Without the
/// memo, each summand of `z = t0 + ... + tn` re-walks the extends and joins
/// below it, which is quadratic in the number of summands.
const Builder = struct {
    a: A,
    plan: *const Plan,
    /// Start of each operator's columns in `memo`.
    offsets: []const usize,
    memo: []State,

    /// Forms larger than this are treated as not affine, which bounds the
    /// size of forms that double at each step (`y = x + x`).
    const max_terms = 1 << 16;

    const State = union(enum) {
        unknown,
        /// Being built: reaching it again means a cycle through a recursive
        /// relation, which cannot carry decision values.
        pending,
        done: ?Form,
    };

    fn init(a: A, plan: *const Plan) A.Error!Builder {
        const offsets = try a.alloc(usize, plan.graph.operators.len + 1);
        offsets[0] = 0;
        for (plan.graph.operators, 0..) |op, i| offsets[i + 1] = offsets[i] + op.columns.len;
        const memo = try a.alloc(State, offsets[offsets.len - 1]);
        @memset(memo, .unknown);
        return .{ .a = a, .plan = plan, .offsets = offsets, .memo = memo };
    }

    fn build(b: *Builder, id: Plan.OpId, scalar: Plan.Scalar) A.Error!?Form {
        if (scalar == .constant) {
            return .{ .offset = numeric(scalar, scalar.constant.ty()) orelse return null, .terms = &.{} };
        }
        assert(scalar.column < b.plan.graph.get(id).columns.len);
        const state = &b.memo[b.offsets[id] + scalar.column];
        switch (state.*) {
            .unknown => {},
            .pending => return null,
            .done => |form| return form,
        }
        state.* = .pending;
        const form = try b.compute(id, scalar.column);
        b.memo[b.offsets[id] + scalar.column] = .{ .done = form };
        return form;
    }

    /// Whether column `col` of `id` has an affine form.
    fn affine(b: *Builder, id: Plan.OpId, col: u32) A.Error!bool {
        return try b.build(id, .{ .column = col }) != null;
    }

    fn compute(b: *Builder, id: Plan.OpId, col: u32) A.Error!?Form {
        const a = b.a;
        const plan = b.plan;
        const op = plan.graph.get(id);
        if (!op.columns[col].symbolic) return .{ .offset = numeric(.{ .column = col }, op.columns[col].type) orelse return null, .terms = &.{} };
        if (variableOrigin(plan, id, col, 64) != null) {
            const terms = try a.alloc(Term, 1);
            terms[0] = .{ .variable = col, .coefficient = .one };
            return .{ .offset = .zero, .terms = terms };
        }
        switch (op.data) {
            .scan => |scan| {
                if (scan.source != .relation) return null;
                const source_col = for (scan.arguments, 0..) |arg, i| {
                    if (arg == .column and arg.column == col) break i;
                } else return null;
                var found = false;
                for (plan.rules) |rule| {
                    if (rule.target != scan.source.relation) continue;
                    // A decision value read through a relation (`define s(v) { q(v) }`)
                    // is a handle of its rows like any other affine column.
                    // The rule sink lifts a concrete numeric branch into a
                    // constant form when another branch is symbolic.
                    if (!try b.affine(rule.root, @intCast(source_col))) return null;
                    found = true;
                }
                if (found) return try sourceForm(a, col);
                return null;
            },
            .filter, .guard => |f| return b.build(f.input, .{ .column = col }),
            .select => |s| return b.build(s.input, .{ .column = col }),
            // An anti-join keeps the left rows as they are, like a filter.
            .anti_join => |j| return b.build(j.left, .{ .column = col }),
            // Projection/join can hide the operands of a computed value. Keep
            // its intermediate value and refer to its already-flat form.
            // A data column projected as decision-valued (a constant branch of
            // a union, e.g. a reducer's `else`) is lifted to constant forms
            // by the evaluator's projection (`operators.Project.lifts`).
            .project => |p| {
                const input = plan.graph.get(p.input).columns[p.indices[col]];
                if (!input.symbolic) return if (input.type.isNumeric()) try sourceForm(a, col) else null;
                if (!try b.affine(p.input, p.indices[col])) return null;
                return try sourceForm(a, col);
            },
            .join => |j| {
                const width = plan.graph.get(j.left).columns.len;
                const child: Plan.OpId, const child_col = if (col < width) .{ j.left, col } else .{ j.right, j.right_columns[col - width] };
                if (!plan.graph.get(child).columns[child_col].symbolic) return null;
                if (!try b.affine(child, child_col)) return null;
                return try sourceForm(a, col);
            },
            .reduce => |r| {
                if (col < r.groups.len or plan.graph.get(r.input).guarded) return null;
                const agg = r.aggregates[col - r.groups.len];
                if (agg.kind != .sum and agg.kind != .avg) return null;
                if (try b.build(r.input, agg.arguments[agg.arguments.len - 1]) == null) return null;
                return try sourceForm(a, col);
            },
            .extend => |e| {
                if (col < plan.graph.get(e.input).columns.len) return b.build(e.input, .{ .column = col });
                if (e.operation == .identity) return b.build(e.input, e.value);
                if (e.operation != .arithmetic) return null;
                const arithmetic = e.operation.arithmetic;
                const l = (try b.build(e.input, e.value)) orelse return null;
                const r = (try b.build(e.input, arithmetic.rhs)) orelse return null;
                if (l.terms.len + r.terms.len > max_terms or l.sources.len + r.sources.len > max_terms) return null;
                return switch (arithmetic.op) {
                    .add, .subtract => try combine(a, l, r, arithmetic.op == .subtract),
                    .multiply => if (l.terms.len == 0 and l.sources.len == 0) try scale(a, r, l.offset, false) else if (r.terms.len == 0 and r.sources.len == 0) try scale(a, l, r.offset, false) else null,
                    .divide => if (r.terms.len == 0 and r.sources.len == 0 and op.columns[col].type.isFloat()) try scale(a, l, r.offset, true) else null,
                    .remainder => null,
                };
            },
            // Each side's rows keep their own handles; a union only collects them.
            .union_set => |u| {
                if (!try b.affine(u.left, col) or !try b.affine(u.right, col)) return null;
                return try sourceForm(a, col);
            },
            .decisions => return null,
        }
    }
};

fn combine(a: A, l: Form, r: Form, subtract: bool) !Form {
    const terms = try a.alloc(Term, l.terms.len + r.terms.len);
    @memcpy(terms[0..l.terms.len], l.terms);
    for (r.terms, terms[l.terms.len..]) |term, *dest| dest.* = .{ .variable = term.variable, .coefficient = if (subtract) .{ .negate = try owned(a, term.coefficient) } else term.coefficient };
    const sources = try a.alloc(Term, l.sources.len + r.sources.len);
    @memcpy(sources[0..l.sources.len], l.sources);
    for (r.sources, sources[l.sources.len..]) |term, *dest| dest.* = .{ .variable = term.variable, .coefficient = if (subtract) .{ .negate = try owned(a, term.coefficient) } else term.coefficient };
    return .{ .offset = if (subtract) try binary(a, .subtract, l.offset, r.offset) else try binary(a, .add, l.offset, r.offset), .terms = terms, .sources = sources };
}
fn sourceForm(a: A, col: u32) !Form {
    const sources = try a.alloc(Term, 1);
    sources[0] = .{ .variable = col, .coefficient = .one };
    return .{ .offset = .zero, .terms = &.{}, .sources = sources };
}
fn scale(a: A, form: Form, factor: Expr, divide: bool) !Form {
    const terms = try a.alloc(Term, form.terms.len);
    for (form.terms, terms) |term, *dest| dest.* = .{ .variable = term.variable, .coefficient = if (divide) try binary(a, .divide, term.coefficient, factor) else try binary(a, .multiply, term.coefficient, factor) };
    const sources = try a.alloc(Term, form.sources.len);
    for (form.sources, sources) |term, *dest| dest.* = .{ .variable = term.variable, .coefficient = if (divide) try binary(a, .divide, term.coefficient, factor) else try binary(a, .multiply, term.coefficient, factor) };
    return .{ .offset = if (divide) try binary(a, .divide, form.offset, factor) else try binary(a, .multiply, form.offset, factor), .terms = terms, .sources = sources };
}

// Independent numeric interpretation for testing the backend-neutral recipes.
fn testEvaluate(expr: Expr) anyerror!f64 {
    return switch (expr) {
        .zero => 0,
        .one => 1,
        .checked_number => |number| switch (number.value) {
            .column => error.UnexpectedColumn,
            .constant => |value| value.toF64() orelse error.UnexpectedType,
        },
        .negate => |value| -(try testEvaluate(value.*)),
        .add => |p| try testEvaluate(p.lhs.*) + try testEvaluate(p.rhs.*),
        .subtract => |p| try testEvaluate(p.lhs.*) - try testEvaluate(p.rhs.*),
        .multiply => |p| try testEvaluate(p.lhs.*) * try testEvaluate(p.rhs.*),
        .divide => |p| try testEvaluate(p.lhs.*) / try testEvaluate(p.rhs.*),
    };
}

test "Plan owns typed affine recipes after source and AIR teardown" {
    const a = std.testing.allocator;
    var plan = blk: {
        const source = try a.dupeSentinel(u8, "choose x -> (v: continuous); require bound { exists v { v in x and (2.0*v+3.0)/2.0 <= 9.0 } }", 0);
        defer a.free(source);
        var tree = try Ast.parse(a, source);
        defer tree.deinit(a);
        var air = try Air.analyze(a, &tree);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
        break :blk try Plan.init(a, &air);
    };
    defer plan.deinit();
    var recognized: usize = 0;
    var fallback: usize = 0;
    for (plan.graph.operators, 0..) |op, i| {
        if (op.data != .guard) continue;
        if (plan.affine.guards[i]) |constraint| {
            recognized += 1;
            try std.testing.expectEqual(Plan.Comparison.less_equal, constraint.comparison);
            try std.testing.expectEqual(@as(usize, 1), constraint.form.terms.len);
            try std.testing.expectEqual(@as(usize, 0), constraint.form.sources.len);
            try std.testing.expectEqual(@as(f64, 1), try testEvaluate(constraint.form.terms[0].coefficient));
            try std.testing.expectEqual(@as(f64, -7.5), try testEvaluate(constraint.form.offset));
            try std.testing.expect(variableOrigin(&plan, op.data.guard.input, constraint.form.terms[0].variable, 64) != null);
            try std.testing.expect(op.location.end > op.location.start);
        } else fallback += 1;
    }
    try std.testing.expectEqual(@as(usize, 1), recognized);
    try std.testing.expectEqual(@as(usize, 0), fallback);
}
