//! Entity cast checks and integrity reports for casts and aggregate coverage.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const RefMask = @import("../RefMask.zig");
const optimize = @import("../optimize.zig");
const Analyzer = @import("Analyzer.zig");
const Lowering = @import("Lowering.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const entity_analysis = @import("entities.zig");
const recursion = @import("recursion.zig");
const safety = @import("safety.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const TypeVar = Types.TypeVar;
const no_entity = Analyzer.no_entity;
const Declaration = Names.Declaration;
const bit = Types.bit;
const Inst = Air.Inst;
const Ref = Air.Ref;
const RelationId = Air.RelationId;
const Type = Air.Type;

pub const State = struct {
    /// Unused local expressions still need type validation, but only
    /// instantiated casts have checks that may need rewriting.
    constraints: std.ArrayList(struct { lhs: TypeVar, rhs: TypeVar, token: Ast.TokenIndex, site: ?u32 = null }) = .empty,
    checks: std.ArrayList(CastCheck) = .empty,
    sites: std.ArrayList(CastSite) = .empty,
    has_coverage: bool = false,
};

pub const CastCheck = struct { site: u32, formula: Ref };

/// A cast `x as E` to an entity: `check` holds the keys of `E`
/// (`{E}$as{n}`), and the cast lowers to `r = x and check(r)`.
/// `report` (`{E}$as{n}$missing`) holds the values that reach the cast
/// and are not keys of `E` (`buildCastReports`). A redundant cast, of a
/// value already of type `E`, keeps neither.
pub const CastSite = struct { node: Ast.Node.Index, entity: u32, check: RelationId, report: RelationId, token: Ast.TokenIndex, redundant: bool = false };

/// Declares the key relation and the report of a cast to an entity
/// (`CastSite`) in declaration `holder`. A cast to a scalar type has
/// neither, nor has one in a definition of the entity's own rows,
/// which makes its keys.
pub fn declareCastSite(a: *Analyzer, node: Ast.Node.Index, type_node: Ast.Node.Index, holder: Declaration) Error!void {
    const entity = entity_analysis.findEntity(a, entity_analysis.typeText(a, type_node)) orelse return;
    const e = a.entities.types.items[entity];
    const definition = a.tree.fullDefinition(holder.node).?;
    if (definition.body) |body| if (a.tree.nodeTag(body) == .rows) return;
    if (a.names.relations.get(try Names.headName(a, definition.name))) |defined| if (defined == e.relation) return;
    const number = a.casts.sites.items.len;
    const ids = [2]RelationId{ @intCast(a.builder.relations.items.len), @intCast(a.builder.relations.items.len + 1) };
    for (ids, [_][]const u8{ "", "$missing" }) |id, suffix| {
        assert(id == a.builder.relations.items.len);
        try a.addRelation(try a.scratch.dupe(TypeVar, a.inference.columns.items[e.relation][e.key..][0..e.width]), .{ .name = try std.fmt.allocPrint(a.gpa, "{s}$as{d}{s}", .{ e.name, number, suffix }), .columns = &.{} });
    }
    try a.casts.sites.append(a.scratch, .{ .node = node, .entity = entity, .check = ids[0], .report = ids[1], .token = a.tree.nodeMainToken(node) });
}

pub fn castSite(a: *const Analyzer, node: Ast.Node.Index) ?u32 {
    for (a.casts.sites.items, 0..) |site, i| if (site.node == node) return @intCast(i);
    return null;
}

/// `x as T`: a fresh result of type `T` (an entity or a scalar type)
/// equal to `x`, the formula waiting in `pending`. Both must resolve to
/// the same scalar type (`checkCasts`); only their nominal types differ.
/// To an entity `E` the cast is checked: `r = x and E$as{n}(r)`, so a
/// value that is not a key of `E` has no result, and `buildCastReports`
/// reports it. A cast of a value already of type `E` is the identity.
pub fn lowerCast(a: *Analyzer, index: Ast.Node.Index) Error!Ref {
    const n = a.tree.node(index);
    const token = n.main_token;
    if (entity_analysis.compositeType(a, n.data.node_and_node[1])) |entity| {
        const e = a.entities.types.items[entity];
        return a.fail(.type_mismatch, token, "a key of {s} is {d} values, not one; pass it whole to a relation, compare it, or read a field, e.g. `(({s}) as {s}).{s}`", .{ e.name, e.width, try entity_analysis.keyFieldNames(a, entity), e.name, entity_analysis.entityFields(a, entity)[e.key] });
    }
    const operand = try Lowering.lowerTerm(a, n.data.node_and_node[0]);
    const type_node = n.data.node_and_node[1];
    const ty = try Types.newType(a);
    if (scalarTarget(a, type_node)) |target| {
        // `x as f64`, `s as i64`, `n as string`: a conversion, which
        // keeps the value or has none (`evaluation/conversion.zig`).
        // A value already of a `string` or `bool` type, such as an
        // entity's key, is cast as to an entity: it keeps its value
        // and loses the entity.
        const operand_mask = a.inference.info(a.inference.inst_types.items[operand].?).mask;
        const entity_key = a.inference.info(a.inference.inst_types.items[operand].?).entity != no_entity;
        if (a.lowering.evaluating_constant or operand_mask != bit(target) or (target.isNumeric() and !entity_key)) {
            try Types.annotate(a, ty, type_node, null);
            return a.emit(token, .{ .convert = .{ .function = .into(target), .input = operand } }, ty);
        }
    }
    try Types.annotate(a, ty, type_node, null);
    const operand_type = a.inference.inst_types.items[operand].?;
    try Types.constrain(a, ty, a.inference.info(operand_type).mask, token);
    try Types.constrain(a, operand_type, a.inference.info(ty).mask, token);
    const result = try a.emit(token, .{ .variable = "$cast" }, ty);
    var formula = try a.emit(token, .{ .equal = .{ .lhs = result, .rhs = operand } }, null);
    const site = castSite(a, index);
    if (site) |i| {
        const id = a.casts.sites.items[i].check;
        try Lowering.dependency(a, id, false, token);
        const check = try a.emit(token, .{ .call = .{ .relation = id, .arguments = try a.gpa.dupe(Ref, &.{result}) } }, null);
        formula = try a.emit(token, .{ .logical_and = .{ .lhs = formula, .rhs = check } }, null);
        try a.casts.checks.append(a.scratch, .{ .site = i, .formula = formula });
    }
    try a.casts.constraints.append(a.scratch, .{ .lhs = ty, .rhs = operand_type, .token = token, .site = site });
    try a.lowering.pending.append(a.scratch, .{ .formula = formula, .result = result, .token = token, .floats = true });
    return result;
}

/// The scalar type a cast's `type_node` names, unless an entity of
/// that name is in scope.
pub fn scalarTarget(a: *const Analyzer, type_node: Ast.Node.Index) ?Type {
    const text = entity_analysis.typeText(a, type_node);
    if (entity_analysis.findEntity(a, text) != null) return null;
    const ty = std.meta.stringToEnum(Type, text) orelse return null;
    return if (ty == .unknown) null else ty;
}

/// After inference: `as` to an entity, or of a `string` or `bool` to
/// its own type, keeps a value's scalar type (other casts convert). To
/// an entity, it converts a scalar value; a value already of that
/// entity needs no check (the cast is the identity), and one of another
/// entity is an error, since the keys of two entities are unrelated.
pub fn checkCasts(a: *Analyzer) Error!void {
    for (a.casts.constraints.items) |cast| {
        const lhs = try Types.resolvedType(a, cast.lhs, a.locations[cast.token]);
        const rhs = try Types.resolvedType(a, cast.rhs, a.locations[cast.token]);
        if (lhs != rhs) return a.fail(.type_mismatch, cast.token, "a key of this entity is {t}, not {t}; convert the value first: `x as {t} as ...`", .{ lhs, rhs, lhs });
        const index = cast.site orelse {
            // A key value of `(a, b) as E` may be of its column's entity.
            const into = a.inference.info(cast.lhs).entity;
            const from = a.inference.info(cast.rhs).entity;
            if (into != no_entity and from != no_entity and into != from)
                return a.fail(.type_mismatch, cast.token, "`as` does not turn a key of {s} into a key of {s}; convert through its scalar type: `x as {t} as {s}`", .{ a.entities.types.items[from].name, a.entities.types.items[into].name, rhs, a.entities.types.items[into].name });
            continue;
        };
        const site = &a.casts.sites.items[index];
        const from = a.inference.info(cast.rhs).entity;
        if (from == no_entity) continue;
        if (from != site.entity) return a.fail(.type_mismatch, cast.token, "`as` does not turn a key of {s} into a key of {s}; convert through its scalar type: `x as {t} as {s}`", .{ a.entities.types.items[from].name, a.entities.types.items[site.entity].name, rhs, a.entities.types.items[site.entity].name });
        site.redundant = true;
    }
    for (a.casts.checks.items) |cast| {
        if (!a.casts.sites.items[cast.site].redundant) continue;
        // `r = x and check(r)` becomes `r = x`; the call is unused.
        const pair = a.builder.instructions.items[cast.formula].data.logical_and;
        const equation = a.builder.instructions.items[pair.lhs].data;
        a.builder.instructions.items[cast.formula].data = equation;
        a.builder.instructions.items[pair.rhs].data = equation;
    }
    var kept: usize = 0;
    for (a.builder.definitions.items) |definition| {
        const unused = for (a.casts.sites.items) |site| {
            if (site.redundant and site.check == definition.relation) break true;
        } else false;
        if (unused) continue;
        a.builder.definitions.items[kept] = definition;
        kept += 1;
    }
    a.builder.definitions.shrinkRetainingCapacity(kept);
}

/// Per relation: whether it reads a decision, through any number of
/// calls (`edges`).
fn decisionReaders(a: *Analyzer) Allocator.Error![]bool {
    var decisions: std.ArrayList(RelationId) = .empty;
    for (a.builder.relations.items, 0..) |signature, id| {
        if (signature.kind == .variable) try decisions.append(a.scratch, @intCast(id));
    }
    if (decisions.items.len == 0) {
        const reads = try a.scratch.alloc(bool, a.builder.relations.items.len);
        @memset(reads, false);
        return reads;
    }
    const callers = try recursion.dependencies(a, true);
    return callers.reach(a.scratch, decisions.items);
}

/// Cast and contribution checks share the enclosing data bindings.
/// For each checked cast `r = x as E` (`CastSite`), its report: the
/// values of `x` that reach the cast and are not keys of `E`, so a run
/// reports them as errors. The report of a
/// cast in definition `d` is `report(v) { exists vs { context and v =
/// x and not check(v) } }`, where the context holds the conjuncts that
/// guard the cast as they guard a partial operation (`undefined.zig`):
/// those of every conjunction around it, through `not`, its branch of
/// `or`, quantifiers (a `forall`'s domain included) and reducers. A
/// conjunct that reads the cast's result, or a decision, does not
/// guard it, nor does one left reading a variable that no remaining
/// conjunct binds. Built after functions are expanded, so a cast
/// in a helper is reported in the context of each caller.
pub fn buildCastReports(a: *Analyzer) Error!void {
    if (a.casts.sites.items.len == 0 and !a.casts.has_coverage) return;
    const owners = try a.scratch.alloc(std.ArrayList(RelationId), a.builder.relations.items.len);
    @memset(owners, .empty);
    var reports: CastReports = .{ .a = a, .decisions = try decisionReaders(a), .owners = owners };
    const count = a.builder.definitions.items.len;
    for (0..count) |i| {
        const definition = a.builder.definitions.items[i];
        switch (a.builder.instructions.items[definition.body].data) {
            .facts, .empty, .unit => continue,
            else => {},
        }
        reports.path.clearRetainingCapacity();
        reports.owner = definition.relation;
        reports.start = definition.start;
        reports.end = definition.end;
        try reports.find(definition.body);
    }
    for (a.builder.integrity_checks.items) |*check| check.owners = try a.gpa.dupe(RelationId, owners[check.report].items);
}

const CastReports = struct {
    a: *Analyzer,
    owner: RelationId = 0,
    owners: []std.ArrayList(RelationId),
    decisions: []const bool,
    start: Ref = 0,
    end: Ref = 0,
    path: std.ArrayList(Ref) = .empty,

    /// A conjunct of a cast's context: a formula of the definition,
    /// or the domain `relation(variable)` of a `forall` around it.
    const Atom = struct {
        formula: ?Ref = null,
        binder: bool = false,
        domain: RelationId = 0,
        variable: Ref = 0,
        free: []const Ref = &.{},
        kept: bool = true,
    };

    fn castSiteFor(r: *const CastReports, id: RelationId) ?*const CastSite {
        for (r.a.casts.sites.items) |*s| if (s.check == id and !s.redundant) return s;
        return null;
    }

    /// A report per checked cast or exact contribution in the formula.
    fn find(r: *CastReports, ref: Ref) Error!void {
        try r.path.append(r.a.scratch, ref);
        defer _ = r.path.pop();
        switch (r.a.builder.instructions.items[ref].data) {
            .call => |call| if (r.castSiteFor(call.relation)) |s| {
                try r.build(s.*);
            },
            .logical_and, .logical_or => |pair| {
                try r.find(pair.lhs);
                try r.find(pair.rhs);
            },
            .logical_not => |operand| try r.find(operand),
            .exists => |q| try r.find(q.body),
            .forall => |q| try r.find(q.body),
            .reduce => |reduce| {
                if (reduce.coverage != null) try r.coverage(reduce);
                if (reduce.input) |input| try r.find(input);
                if (reduce.post) |post| try r.find(post);
            },
            else => {},
        }
    }

    /// The conjuncts of the formula at `ref`, through `and`.
    fn conjuncts(r: *CastReports, ref: Ref, atoms: *std.ArrayList(Atom)) Error!void {
        switch (r.a.builder.instructions.items[ref].data) {
            .logical_and => |pair| {
                try r.conjuncts(pair.lhs, atoms);
                try r.conjuncts(pair.rhs, atoms);
            },
            else => try atoms.append(r.a.scratch, .{ .formula = ref }),
        }
    }

    /// The conjuncts around the call that ends `path`: those of every
    /// conjunction on the path, the domains of `forall`s, and a
    /// reducer's input around its `post`.
    fn context(r: *CastReports) Error!std.ArrayList(Atom) {
        const insts = r.a.builder.instructions.items;
        const path = r.path.items;
        var atoms: std.ArrayList(Atom) = .empty;
        for (path[0 .. path.len - 1], path[1..]) |ref, child| switch (insts[ref].data) {
            .logical_and => |pair| try r.conjuncts(if (pair.lhs == child) pair.rhs else pair.lhs, &atoms),
            .forall => |q| try atoms.append(r.a.scratch, .{ .domain = q.relation, .variable = q.variable }),
            .reduce => |reduce| if (reduce.post == child) if (reduce.input) |input| try r.conjuncts(input, &atoms),
            else => {},
        };
        return atoms;
    }

    /// The report of the cast whose check call ends `path`, in
    /// `definition`.
    fn build(r: *CastReports, s: CastSite) Error!void {
        const a = r.a;
        const insts = a.builder.instructions.items;
        const target = r.path.items[r.path.items.len - 1];
        // One result per key column of the entity.
        const results = insts[target].data.call.arguments;
        const atoms = try r.context();
        // The cast's own equations `r = x` are replaced by `v = x`.
        const values = try a.scratch.alloc(Ref, results.len);
        for (results, values) |result, *value| {
            value.* = for (atoms.items) |*atom| {
                const formula = atom.formula orelse continue;
                if (insts[formula].data != .equal or insts[formula].data.equal.lhs != result) continue;
                atom.kept = false;
                break insts[formula].data.equal.rhs;
            } else return;
        }
        try r.report(atoms.items, results, values, .{ .relation = s.check }, s.report, s.token);
    }

    /// Domain minus the keys of the inline definition. The reverse
    /// inclusion holds by construction: its input starts with the domain.
    /// Keep the outer group in the key, even for repeated inner bindings.
    fn coverage(r: *CastReports, reduce: @FieldType(Inst.Data, "reduce")) Error!void {
        const a = r.a;
        const site = reduce.coverage.?;
        const pair = a.builder.instructions.items[reduce.input.?].data.logical_and;
        var atoms = try r.context();
        // The binder selects contributions, including a decision's key
        // projection. It is not an optional guard of the surrounding rule.
        try atoms.append(a.scratch, .{ .formula = pair.lhs, .binder = true });
        const keys = try a.scratch.alloc(Ref, reduce.groups.len + site.positions.len);
        @memcpy(keys[0..reduce.groups.len], reduce.groups);
        for (keys[reduce.groups.len..], site.positions) |*key, i| key.* = reduce.locals[i];
        const projection = Check{ .projection = .{ .body = pair.rhs, .locals = reduce.locals[site.keys..] } };
        try r.report(atoms.items, &.{reduce.aggregates[0].result}, keys, projection, site.report, site.token);
    }

    const Check = union(enum) {
        relation: RelationId,
        projection: struct { body: Ref, locals: []const Ref },
    };

    /// Defines `report($value, ...)`: the `values` that reach a site in
    /// the context `atoms` and fail `check`. A conjunct that reads a
    /// result of the site (`results`) or a decision is no context.
    fn report(r: *CastReports, atoms: []Atom, results: []const Ref, values: []const Ref, test_for: Check, report_id: RelationId, token: Ast.TokenIndex) Error!void {
        const a = r.a;
        const insts = a.builder.instructions.items;
        // Emitting below may move the instructions. A parameter has the
        // type of the check's column: a cast's result, else the value.
        const at = insts[r.path.items[r.path.items.len - 1]];
        const typed = try a.scratch.alloc(Inst, values.len);
        for (typed, values, 0..) |*inst, value, i| inst.* = insts[if (test_for == .relation) results[i] else value];
        for (atoms) |*atom| {
            if (!atom.kept) continue;
            if (atom.formula) |formula| {
                var free: std.ArrayList(Ref) = .empty;
                var inner: std.ArrayList(Ref) = .empty;
                try r.variables(formula, &free, &inner);
                for (inner.items) |variable| removeRef(&free, variable);
                atom.free = free.items;
                const reads_result = for (results) |result| {
                    if (contains(atom.free, result)) break true;
                } else false;
                if (reads_result or (!atom.binder and r.readsDecisions(formula))) atom.kept = false;
            } else {
                atom.free = try a.scratch.dupe(Ref, &.{atom.variable});
                if (r.decisions[atom.domain]) atom.kept = false;
            }
        }
        // Drop conjuncts reading a variable no kept conjunct binds,
        // until none does.
        const bound = try RefMask.init(a.scratch, r.start, r.end);
        defer bound.deinit(a.scratch);
        while (true) {
            // Use the same binding rules as the original formula, including
            // variables bound on both sides of a disjunction.
            bound.clear();
            var grew = true;
            while (grew) {
                grew = false;
                for (atoms) |atom| {
                    if (!atom.kept) continue;
                    const added = if (atom.formula) |f| try safety.init(a).propagate(f, bound) else safety.bind(a, atom.variable, bound);
                    grew = grew or added;
                }
            }
            var changed = false;
            for (atoms) |*atom| {
                if (!atom.kept) continue;
                for (atom.free) |variable| if (!bound.get(variable)) {
                    atom.kept = false;
                    changed = true;
                    break;
                };
            }
            if (!changed) break;
        }
        var operand_variables: std.ArrayList(Ref) = .empty;
        var ignored: std.ArrayList(Ref) = .empty;
        for (values) |value| try r.variables(value, &operand_variables, &ignored);
        for (operand_variables.items) |variable| if (!bound.get(variable)) return;

        const owners = &r.owners[report_id];
        if (owners.items.len == 0) try a.builder.integrity_checks.append(a.gpa, .{
            .report = report_id,
            .location = a.locations[token],
            .kind = switch (test_for) {
                .relation => |id| .{ .cast = a.entities.types.items[r.castSiteFor(id).?.entity].relation },
                .projection => .contribution,
            },
            .owners = &.{},
        });
        if (std.mem.indexOfScalar(RelationId, owners.items, r.owner) == null) try owners.append(a.scratch, r.owner);
        a.lowering.relation = report_id;
        const start: Ref = @intCast(a.builder.instructions.items.len);
        var mapping: std.AutoHashMapUnmanaged(Ref, Ref) = .empty;
        const parameters = try a.gpa.alloc(Ref, values.len);
        for (parameters, typed) |*parameter, inst| parameter.* = try r.emit(inst, .{ .arg = "$value" });
        var outer: std.ArrayList(Ref) = .empty;
        for (atoms) |atom| if (atom.kept) for (atom.free) |variable| try r.hoist(variable, &mapping, &outer);
        for (operand_variables.items) |variable| try r.hoist(variable, &mapping, &outer);
        var formula: ?Ref = null;
        for (atoms) |atom| {
            if (!atom.kept) continue;
            const conjunct = if (atom.formula) |f| try r.clone(f, &mapping) else blk: {
                try Lowering.dependency(a, atom.domain, false, token);
                break :blk try r.emit(at, .{ .call = .{ .relation = atom.domain, .arguments = try a.gpa.dupe(Ref, &.{mapping.get(atom.variable).?}) } });
            };
            formula = if (formula) |lhs| try r.emit(at, .{ .logical_and = .{ .lhs = lhs, .rhs = conjunct } }) else conjunct;
        }
        for (parameters, values) |parameter, value| {
            const equation = try r.emit(at, .{ .equal = .{ .lhs = parameter, .rhs = try r.clone(value, &mapping) } });
            formula = if (formula) |lhs| try r.emit(at, .{ .logical_and = .{ .lhs = lhs, .rhs = equation } }) else equation;
        }
        const check = switch (test_for) {
            .relation => |id| blk: {
                try Lowering.dependency(a, id, true, token);
                break :blk try r.emit(at, .{ .call = .{ .relation = id, .arguments = parameters } });
            },
            .projection => |p| blk: {
                const locals = try a.gpa.alloc(Ref, p.locals.len);
                for (locals, p.locals) |*dest, local| dest.* = try r.clone(local, &mapping);
                const body = try r.clone(p.body, &mapping);
                break :blk try r.emit(at, .{ .exists = .{ .variables = locals, .body = body } });
            },
        };
        const missing = try r.emit(at, .{ .logical_not = check });
        var body = try r.emit(at, .{ .logical_and = .{ .lhs = formula.?, .rhs = missing } });
        if (outer.items.len != 0) body = try r.emit(at, .{ .exists = .{ .variables = try a.gpa.dupe(Ref, outer.items), .body = body } });
        try a.builder.definitions.append(a.gpa, .{ .relation = report_id, .parameters = parameters, .start = start, .end = @intCast(a.builder.instructions.items.len), .body = body });
    }

    fn contains(refs: []const Ref, ref: Ref) bool {
        return std.mem.indexOfScalar(Ref, refs, ref) != null;
    }

    fn removeRef(list: *std.ArrayList(Ref), ref: Ref) void {
        var i: usize = 0;
        while (i < list.items.len) {
            if (list.items[i] == ref) _ = list.swapRemove(i) else i += 1;
        }
    }

    /// The variables `ref` mentions (`free`, once each) and those it
    /// quantifies (`inner`).
    fn variables(r: *CastReports, ref: Ref, free: *std.ArrayList(Ref), inner: *std.ArrayList(Ref)) Error!void {
        const data = r.a.builder.instructions.items[ref].data;
        switch (data) {
            .arg, .variable => if (!contains(free.items, ref)) try free.append(r.a.scratch, ref),
            .exists => |q| try inner.appendSlice(r.a.scratch, q.variables),
            .forall => |q| try inner.append(r.a.scratch, q.variable),
            .reduce => |reduce| {
                try inner.appendSlice(r.a.scratch, reduce.locals);
                for (reduce.aggregates) |aggregate| try inner.append(r.a.scratch, aggregate.result);
            },
            else => {},
        }
        const Visit = struct {
            r: *CastReports,
            free: *std.ArrayList(Ref),
            inner: *std.ArrayList(Ref),
            failed: ?Error = null,
            pub fn visit(v: *@This(), operand: Ref) void {
                if (v.failed != null) return;
                v.r.variables(operand, v.free, v.inner) catch |err| {
                    v.failed = err;
                };
            }
        };
        var visit: Visit = .{ .r = r, .free = free, .inner = inner };
        optimize.visitOperands(data, &visit);
        if (visit.failed) |err| return err;
    }

    fn readsDecisions(r: *const CastReports, ref: Ref) bool {
        const Search = struct {
            r: *const CastReports,
            found: bool = false,
            pub fn visit(s: *@This(), operand: Ref) void {
                if (!s.found) s.found = s.r.readsDecisions(operand);
            }
        };
        const data = r.a.builder.instructions.items[ref].data;
        switch (data) {
            .call => |call| if (r.decisions[call.relation]) return true,
            .forall => |q| if (r.decisions[q.relation]) return true,
            else => {},
        }
        var search: Search = .{ .r = r };
        optimize.visitOperands(data, &search);
        return search.found;
    }

    /// A variable of the report's outer `exists` for `variable`.
    fn hoist(r: *CastReports, variable: Ref, mapping: *std.AutoHashMapUnmanaged(Ref, Ref), outer: *std.ArrayList(Ref)) Error!void {
        if (mapping.contains(variable)) return;
        const inst = r.a.builder.instructions.items[variable];
        const name = switch (inst.data) {
            .arg => |text| text,
            .variable => |text| text,
            else => unreachable,
        };
        const copy = try r.emit(inst, .{ .variable = name });
        try mapping.put(r.a.scratch, variable, copy);
        try outer.append(r.a.scratch, copy);
    }

    fn emit(r: *CastReports, like: Inst, data: Inst.Data) Allocator.Error!Ref {
        var inst = like;
        inst.data = data;
        if (data != .arg and data != .variable and data != .constant and !isTerm(data)) inst.result_kind = .formula;
        return r.a.appendInstruction(inst, null);
    }

    fn isTerm(data: Inst.Data) bool {
        return switch (data) {
            .add, .subtract, .multiply, .divide, .remainder, .math, .convert, .builtin, .string_match => true,
            else => false,
        };
    }

    /// A copy of the formula or term at `ref`; variables it quantifies
    /// are copied too, those in `mapping` are replaced.
    fn clone(r: *CastReports, ref: Ref, mapping: *std.AutoHashMapUnmanaged(Ref, Ref)) Error!Ref {
        if (mapping.get(ref)) |done| return done;
        const inst = r.a.builder.instructions.items[ref];
        const Map = struct {
            r: *CastReports,
            mapping: *std.AutoHashMapUnmanaged(Ref, Ref),
            pub fn map(m: @This(), operand: Ref) Allocator.Error!Ref {
                return m.r.clone(operand, m.mapping) catch |err| switch (err) {
                    error.OutOfMemory => error.OutOfMemory,
                    error.AnalysisFailed => unreachable,
                };
            }
        };
        switch (inst.data) {
            .call => |call| try Lowering.dependency(r.a, call.relation, false, 0),
            .forall => |q| try Lowering.dependency(r.a, q.relation, false, 0),
            else => {},
        }
        const data = try optimize.mapData(r.a.gpa, inst.data, Map{ .r = r, .mapping = mapping });
        const copy = try r.emit(inst, data);
        try mapping.put(r.a.scratch, ref, copy);
        return copy;
    }
};
