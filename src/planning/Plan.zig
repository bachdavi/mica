//! Owned relational operator graph and execution schedule, compiled from Core
//! (`language/Core.zig`, the elaboration of AIR shared with the Lean oracle).
//!
//! Every operator has relational semantics and a typed output layout. Operators are
//! topologically ordered within each rule; column positions, join keys, and
//! relation IDs are resolved here, not rediscovered by the evaluator.
//!
//! Execution contract:
//! 1. Execute stages in order. Earlier stages are complete and immutable.
//! 2. Evaluate every initial rule against one snapshot, union its output into
//!    its target relation, and commit all targets together (deduplicated).
//! 3. For a recursive stage, initially delta contains all its known tuples.
//!    Evaluate iteration variants against the same known/delta snapshot. A
//!    delta_scan overrides exactly that scan; all other scans read known rows.
//!    Union candidates per target, subtract known tuples, then commit the new
//!    deltas together. Stop when all new deltas are empty.
//! 4. A variant with no delta_scan recomputes the full rule. This is required
//!    for recursive universal quantification and nested negation: replacing a
//!    witness relation with only its delta is not generally distributive.
//!
//! Physical cursors may stream duplicates; normalize at relation commits.
//! Planning owns no database state.
//! Returned storage is independent of AIR; temporary binding state uses scratch.
const std = @import("std");
const Properties = @import("Properties.zig");
const Calls = @import("../language/Calls.zig");
const RefMask = @import("../language/RefMask.zig");
const Affine = @import("affine.zig");
const assert = std.debug.assert;
const Air = @import("../language/Air.zig");
const Core = @import("../language/Core.zig");
const types = @import("../types.zig");
const Allocator = std.mem.Allocator;
const Plan = @This();
const profile = @import("../diagnostics/profile.zig");
const progress = @import("../diagnostics/progress.zig");
const Ast = @import("../language/Ast.zig");
const snaptest = @import("../testing/snaptest.zig");

pub const RelationId = Air.RelationId;
pub const OpId = u32;
pub const RuleId = u32;
/// Logical variable identity inherited from AIR; distinct quantifier scopes
/// have distinct IDs, even when their variable names are the same.
pub const VariableId = Air.Ref;
/// Symbolic columns carry affine-form IDs, not numeric solution values.
pub const Column = struct { variable: VariableId, type: types.Type, symbolic: bool = false };
pub const Relation = struct {
    name: []const u8,
    columns: []const types.Type,
    kind: Air.Relation.Kind,
    /// The exact columns evaluation must check. Planning can rely on
    /// these only because a failed check invalidates the run.
    checked_key: ?[]const u32 = null,
    read_prefix: ?u32 = null,
    role: Air.RelationMetadata.Role = .ordinary,
    entities: Air.RelationMetadata.Entities = .{},
    names: []const []const u8 = &.{},
    requires_binding: bool = false,
    symbolic: []const bool,
    guarded: bool,
    /// Whether its rows depend on the latest solve: it belongs to a stage
    /// that is evaluated again after each solve (`Stage.round`). A
    /// requirement that does is lazy: each round adds the instances its
    /// rules select then.
    round: bool = false,
};
/// A column of the input or a constant. As a source argument, a constant
/// matches the source column and a column binds or checks an output column.
pub const Scalar = union(enum) { column: u32, constant: types.Value };
pub const Arithmetic = enum { add, subtract, multiply, divide, remainder };
pub const Comparison = enum { equal, not_equal, less, less_equal, greater, greater_equal };
pub const Key = struct { left: u32, right: u32 };
/// A half-open range of operators.
pub const OpRange = struct { start: OpId, end: OpId };

pub const Operator = struct {
    columns: []const Column,
    location: Air.Location,
    /// Rows carry a hidden constraint-set ID when guarded. Join ANDs
    /// guards (including symbolic key comparisons); union/projection OR witness
    /// guards on deduplication. Anti-join conjoins NOT(OR matching witnesses).
    /// False symbolic guards remain rows until the model sink is generated.
    guarded: bool = false,
    data: Data,

    pub const Join = struct {
        left: OpId,
        right: OpId,
        keys: []const Key,
        /// Natural join output is all left columns followed by these right
        /// columns. Empty keys mean a Cartesian product.
        right_columns: []const u32,
        /// The right side is an aggregate computed on its own stream (it
        /// reads nothing bound outside it), lowered as these operators. Rows
        /// they find without a result are reported only if the left side has
        /// a row: an empty left side is a false conjunct, which guards them
        /// (`Mica.Reach`; see `evaluation/undefined.zig`).
        provisional: ?OpRange = null,
        /// A key reads a value computed with a partial operation (or from
        /// one), so an empty side is not a guard of that operation
        /// (`Mica.Reach`, reached definitions): evaluation still reads the
        /// other side to count its rows without a result.
        partial_keys: bool = false,
    };
    pub const Literals = struct { values: []const types.Value, row_count: usize };
    pub const Range = struct { start: types.Value, end: types.Value };
    pub const Scan = struct {
        pub const Source = union(enum) {
            relation: RelationId,
            /// Argument i reads column `columns[i]` of the `width` columns
            /// of the source `table`.
            external: struct { table: []const u8, width: u32, columns: []const u32 },
            range: Range,
            literals: Literals,
            /// One zero-column tuple, the join identity.
            unit,
            empty,
        };
        source: Source,
        arguments: []const Scalar = &.{},
        delta_eligible: bool = false,
    };
    pub const AntiJoin = struct { left: OpId, right: OpId, keys: []const Key };
    pub const Filter = struct { input: OpId, op: Comparison, lhs: Scalar, rhs: Scalar };
    /// Keep the rows that pass `formula`: comparisons of data columns and
    /// constants combined by `and` and `or`, in postfix (`Test`). The
    /// lowering of an `or` that binds nothing (`Builder.testable`): one
    /// pass over the input, where a union of its branches would read the
    /// input once per branch.
    pub const Select = struct { input: OpId, formula: []const Test };
    /// `all` and `any` combine the last `n` results.
    pub const Test = union(enum) {
        compare: struct { op: Comparison, lhs: Scalar, rhs: Scalar },
        all: u32,
        any: u32,
    };
    /// Enumerate distinct concrete keys, emit one variable row and variable-leaf
    /// expression per decision column, then append their expression handles.
    /// Integer/real bounds are free; binary bounds are [0,1]. Requirements can
    /// impose tighter bounds without changing the variable's stable identity.
    pub const Decisions = struct {
        pub const Bound = struct { decision: usize, lower: bool, upper: bool };
        input: OpId,
        relation: RelationId,
        key_count: usize,
        /// Endpoint columns follow the keys in input, in bound order.
        bounds: []const Bound = &.{},
    };
    pub const Extend = struct {
        input: OpId,
        value: Scalar,
        operation: union(enum) {
            identity,
            arithmetic: struct { op: Arithmetic, rhs: Scalar },
            math: types.MathFunction,
            convert: types.Conversion,
            string_match: struct { function: types.StringFunction, rhs: Scalar },
            /// `value` is the first input; `rest` holds the others.
            builtin: struct { function: types.Builtin, rest: []const Scalar },
        } = .identity,
    };
    /// Select/reorder columns; output variables may rename the selected inputs.
    /// `unguard` drops the input's hidden guard column (the rows' constraint
    /// sets): a correlated aggregate computes its groups over the unguarded
    /// rows and is joined back to the guarded ones.
    /// `distinct`: rows repeat once the projection drops columns (an
    /// `exists` quantifying them away); later joins would multiply the
    /// repeats, so evaluation removes them first, unless the input's
    /// properties show none (`Properties.distinctOn`). Data streams only.
    pub const Project = struct { input: OpId, indices: []const u32, unguard: bool = false, distinct: bool = false };
    pub const Union = struct { left: OpId, right: OpId };
    pub const Reduce = struct {
        /// `default`: the value of a group without contributions (`else`),
        /// typed as the result; `sum` and `count` have 0 instead.
        pub const Aggregate = struct { kind: Air.Aggregate.Kind, arguments: []const Scalar, type: types.Type, parameter: ?types.Value = null, default: ?types.Value = null };
        input: OpId,
        groups: []const u32,
        aggregates: []const Aggregate,
        /// Enclosing concrete bindings anchor empty correlated groups: 0 for
        /// sum and count, an aggregate's `default` for the others.
        domain: ?OpId = null,
        // Symbolic inputs become affine forms during evaluation.
        // Conditional members are selected by their row guard; count sums these
        // guards, sum adds guarded values, avg divides sum by guarded count.
        // Groups must be concrete. Empty global sum/count are zero; min/max/avg
        // retain the language's empty-input semantics.
    };
    pub const Data = union(enum) {
        /// Match constants and repeated variables in source columns, then emit
        /// distinct variables in first-occurrence order. No runtime name lookup.
        scan: Scan,
        join: Join,
        /// Keep left tuples without any matching right tuple. Right columns
        /// not in keys are existentially quantified. Empty keys test emptiness.
        anti_join: AntiJoin,
        filter: Filter,
        select: Select,
        /// Retain the candidate row, conjoining this comparison with its hidden
        /// Boolean expression guard. This is not concrete row filtering.
        guard: Filter,
        decisions: Decisions,
        /// Copy input and append one bound variable, described by columns[-1].
        extend: Extend,
        /// Reorder/drop columns. Deduplication is deferred to the target sink.
        project: Project,
        /// Inputs have identical ordered layouts. Stream both into the set sink.
        union_set: Union,
        reduce: Reduce,
    };

    /// Display/benchmark classification includes each kind of virtual scan.
    pub const Kind = enum { unit, empty, literals, range, external, scan, join, anti_join, filter, select, guard, decisions, extend, project, union_set, reduce };
    pub fn kind(op: Operator) Kind {
        if (op.data == .scan) return switch (op.data.scan.source) {
            .relation => .scan,
            inline else => |_, tag| @field(Kind, @tagName(tag)),
        };
        return switch (op.data) {
            inline else => |_, tag| @field(Kind, @tagName(tag)),
        };
    }
};

/// Immutable logical graph. Input edges reference operators by their stable IDs.
pub const Graph = struct {
    operators: []const Operator,

    pub fn get(graph: Graph, id: OpId) *const Operator {
        return &graph.operators[id];
    }
};

pub const Rule = struct {
    target: RelationId,
    root: OpId,
    /// Half-open range of graph nodes owned by this rule; root is its output.
    start: OpId,
    end: OpId,
    /// A model sink consumes this rule's rows and generates metadata roots.
    /// Requirements consume the hidden guard; objectives consume their sole
    /// numeric column. Ordinary relations and variable families have no sink.
    sink: ?enum { requirement, minimize, maximize } = null,
    /// The instances a requirement states, or the decision keys of a `choose`
    /// rule (`Core.Domain`).
    domain: Domain = .rows,
    /// The changes (`Air.changes`) whose targets a requirement's `.op`
    /// domain reads, directly or through derived relations, and those
    /// derived relations (`recompute`, the relations between the domain's
    /// calls and the targets). Grounding evaluates the domain once more over
    /// each change's base, with `recompute` evaluated again over the bases,
    /// and reports the instances the changes dropped (`SolverModel.Drop`).
    changes: []const Air.Change = &.{},
    recompute: []const RelationId = &.{},
};
/// Where a rule's instances come from.
pub const Domain = union(enum) {
    /// The rule's own rows: not a requirement or `choose` rule, a `choose` body of
    /// calls that all bind keys (its rows are its domain), or a domain that
    /// leaves a key unbound.
    rows,
    /// This operator's rows, the key columns in order, owned by the rule.
    op: OpId,
};
pub const Iteration = struct { rule: RuleId, delta_scan: ?OpId };
pub const Stage = struct {
    relations: []const RelationId,
    initial_rules: []const RuleId,
    recursive: bool,
    iterations: []const Iteration,
    /// Whether a rule of the stage scans the run's results
    /// (`Air.isResultsTable`) or a relation of such a stage. These stages
    /// are evaluated again after each solve, in order; no other stage
    /// reads them.
    round: bool = false,
};

arena: std.heap.ArenaAllocator,
relations: []const Relation,
graph: Graph,
rules: []const Rule,
stages: []const Stage,
properties: Properties.Result,
affine: Affine.Analysis,
/// Whether the compilation optimizes, from `Air.optimized`; plan rewrites
/// and evaluation read it here.
optimized: bool,
/// `Air.unoptimized_sources`: with optimizations, the external sources the
/// unoptimized program reads, which a run snapshots even when no scan of
/// this plan reads them (`connector/external.zig`).
unoptimized_sources: []const Air.ExternalSource,

pub const Error = Allocator.Error || error{ InvalidAir, UnplannablePredicate, SymbolicRecursion, SymbolicGroupingKey, ConditionalDecisionDomain, InvalidModelRoot };

/// All strings, schemas, constants, and schedules are owned independently of AIR.
/// Why planning failed: where (the AIR location of the construct) and a message
/// for people. Fixed storage, so it outlives the failed plan's arena.
pub const Diagnostic = struct {
    location: Air.Location = .{ .line = 0, .column = 0, .start = 0, .end = 0 },
    buffer: [512]u8 = undefined,
    len: usize = 0,

    pub fn message(self: *const Diagnostic) []const u8 {
        return self.buffer[0..self.len];
    }
};

pub fn init(gpa: Allocator, air: *const Air) Error!Plan {
    return initWithDiagnostic(gpa, air, null);
}

/// Like `init`; on a planning error, `diagnostic` (if given) explains it.
pub fn initWithDiagnostic(gpa: Allocator, air: *const Air, diagnostic: ?*Diagnostic) Error!Plan {
    const status = progress.start("Planning", 0);
    defer status.end();
    const block = profile.beginBlock("plan.build");
    defer profile.endBlock(block);
    if (air.diagnostics.len != 0) return error.InvalidAir;
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const elaborate_span = profile.beginBlock("plan.elaborate");
    var core = try Core.elaborate(gpa, air);
    profile.endBlock(elaborate_span);
    defer core.deinit();
    var builder: Builder = .{ .gpa = arena.allocator(), .scratch = scratch.allocator(), .air = air, .core = &core, .diagnostic = diagnostic };
    try builder.lowerRules();
    const copy_span = profile.beginBlock("plan.copy_relations");
    const relations = try builder.gpa.alloc(Relation, air.relations.len);
    for (air.relations, relations, 0..) |source, *dest, id| {
        const names = try builder.gpa.alloc([]const u8, source.metadata.names.len);
        for (names, source.metadata.names) |*name, text| name.* = try builder.gpa.dupe(u8, text);
        dest.* = .{
            .name = try builder.gpa.dupe(u8, source.name),
            .columns = try builder.gpa.dupe(types.Type, source.columns),
            .names = names,
            .requires_binding = source.metadata.properties.requires_binding,
            .kind = switch (source.kind) {
                .variable => |v| .{ .variable = .{
                    .key_count = v.key_count,
                    .decisions = try builder.gpa.dupe(Air.DecisionType, v.decisions),
                } },
                else => source.kind,
            },
            .symbolic = blk: {
                // The plan's facts are those of its operators: exact, after
                // the planner's own simplifications. Analysis (`decisions`)
                // decided what the model may do from facts that cover them.
                for (builder.symbolic_columns[id], source.metadata.properties.symbolic) |planned, analyzed| assert(!planned or analyzed);
                assert(!builder.guarded_relations[id] or source.metadata.properties.guarded or source.kind == .requirement);
                break :blk try builder.gpa.dupe(bool, builder.symbolic_columns[id]);
            },
            .guarded = builder.guarded_relations[id],
            .checked_key = if (builder.guarded_relations[id]) null else try source.key.copyColumns(builder.gpa),
            .read_prefix = source.key.readPrefix(),
            .entities = .{
                .key_of = try builder.gpa.dupe(?RelationId, source.metadata.entities.key_of),
                .key_groups = try builder.gpa.dupe(Air.KeyGroup, source.metadata.entities.key_groups),
            },
            .role = source.metadata.role,
        };
    }
    profile.endBlock(copy_span);
    const stages = try builder.schedule();
    for (stages) |*stage| {
        // Stages are in dependency order, so the relations a rule scans
        // are marked before it.
        const round = for (stage.initial_rules) |rule_id| {
            const rule = builder.rules.items[rule_id];
            const reads = for (builder.ops.items[rule.start..rule.end]) |op| {
                if (op.data != .scan) continue;
                switch (op.data.scan.source) {
                    .external => |source| if (Air.isResultsTable(source.table)) break true,
                    .relation => |id| if (relations[id].round) break true,
                    else => {},
                }
            } else false;
            if (reads) break true;
        } else false;
        stage.round = round;
        if (round) for (stage.relations) |id| {
            relations[id].round = true;
        };
    }
    for (stages) |stage| if (stage.recursive) {
        for (stage.relations) |id| {
            if (relations[id].guarded or std.mem.indexOfScalar(bool, relations[id].symbolic, true) != null) {
                const body = air.firstDefinition(id).?.body;
                return builder.fail(error.SymbolicRecursion, body, "recursive relation '{s}' depends on decision values; recursion is supported over data only", .{relations[id].name});
            }
        }
    };
    var result: Plan = .{
        .arena = arena,
        .relations = relations,
        .graph = .{ .operators = builder.ops.items },
        .rules = builder.rules.items,
        .stages = stages,
        .properties = undefined,
        .affine = undefined,
        .optimized = air.optimized,
        .unoptimized_sources = try copySources(builder.gpa, air.unoptimized_sources),
    };
    {
        const span = profile.beginBlock("plan.properties");
        defer profile.endBlock(span);
        result.properties = try Properties.run(arena.allocator(), &result);
    }
    {
        const span = profile.beginBlock("plan.affine");
        defer profile.endBlock(span);
        result.affine = try Affine.analyze(arena.allocator(), &result);
    }
    result.arena = arena;
    return result;
}

fn copySources(a: Allocator, sources: []const Air.ExternalSource) Allocator.Error![]const Air.ExternalSource {
    const result = try a.alloc(Air.ExternalSource, sources.len);
    for (result, sources) |*dest, source| {
        dest.* = .{ .table = try a.dupe(u8, source.table), .width = source.width, .columns = try a.dupe(u32, source.columns), .types = try a.dupe(types.Type, source.types) };
    }
    return result;
}

pub fn deinit(plan: *Plan) void {
    plan.arena.deinit();
    plan.* = undefined;
}

const Builder = struct {
    gpa: Allocator,
    scratch: Allocator,
    air: *const Air,
    /// The elaboration of `air`, borrowed for the build.
    core: *const Core,
    ops: std.ArrayList(Operator) = .empty,
    rules: std.ArrayList(Rule) = .empty,
    non_distributive_depth: usize = 0,
    /// Lowering candidates (`generate`): a test may supply a value there.
    generating: bool = false,
    symbolic_columns: [][]bool = &.{},
    guarded_relations: []bool = &.{},
    requirement: bool = false,
    /// Key variables of the requirement being lowered (borrowed from AIR).
    keys: []const Air.Ref = &.{},
    definition_start: Air.Ref = 0,
    definition_end: Air.Ref = 0,
    diagnostic: ?*Diagnostic = null,
    /// Indexed by relation: whether its definitions reach a change's target
    /// (`Air.changes`), the targets included. Built on first use.
    change_readers: ?[]const bool = null,
    /// While `lowerReduces` lowers fused aggregates: a sibling's own
    /// variable and the variable whose column it reads (`scalar`).
    renames: []const Rename = &.{},
    /// The body of the relation being lowered, when it is an ordinary
    /// relation (`lowerRule`), and the variables its head reads: its
    /// conjunction drops every other variable once no pending clause
    /// mentions it (`prune`).
    body: ?*const Core.Formula = null,
    head: []const Air.Ref = &.{},

    const Rename = struct { from: Air.Ref, to: Air.Ref };

    fn renamed(b: *const Builder, ref: Air.Ref) Air.Ref {
        for (b.renames) |rename| if (rename.from == ref) return rename.to;
        return ref;
    }

    /// Records the first failure's location and explanation, then returns `err`.
    fn fail(b: *Builder, err: Error, ref: Air.Ref, comptime format: []const u8, args: anytype) Error {
        if (b.diagnostic) |diagnostic| if (diagnostic.len == 0) {
            diagnostic.location = b.air.instructions[ref].location;
            const written = std.fmt.bufPrint(&diagnostic.buffer, format, args) catch @as([]u8, &diagnostic.buffer);
            diagnostic.len = written.len;
        };
        return err;
    }

    /// Source name of a variable, for messages.
    fn nameOf(b: *const Builder, ref: Air.Ref) []const u8 {
        return switch (b.air.instructions[ref].data) {
            .arg, .variable => |text| text,
            else => "an expression",
        };
    }

    /// Whether the value `ref` mentions variable `target`.
    fn references(b: *const Builder, ref: Air.Ref, target: Air.Ref) bool {
        if (ref == target) return true;
        return switch (b.air.instructions[ref].data) {
            .add, .subtract, .multiply, .divide, .remainder => |pair| b.references(pair.lhs, target) or b.references(pair.rhs, target),
            .math => |math| b.references(math.input, target),
            .convert => |convert| b.references(convert.input, target),
            .builtin => |f| for (f.inputs) |input| {
                if (b.references(input, target)) break true;
            } else false,
            else => false,
        };
    }

    fn isComparison(f: *const Core.Formula) bool {
        return switch (f.*) {
            .cmp, .bind, .bound => true,
            else => false,
        };
    }

    /// Whether `columns` hold every variable of `variables`.
    fn boundAll(columns: []const Column, variables: []const Air.Ref) bool {
        for (variables) |v| if (position(columns, v) == null) return false;
        return true;
    }

    /// Whether operator `domain` has a column for each of `groups` (indices
    /// into the columns of `input`).
    fn binds(b: *const Builder, domain: OpId, input: OpId, groups: []const u32) bool {
        const columns = b.ops.items[domain].columns;
        for (groups) |group| {
            if (position(columns, b.ops.items[input].columns[group].variable) == null) return false;
        }
        return true;
    }

    /// Whether the value `ref` computes a partial operation (arithmetic, a
    /// math function, a conversion), which may have no result for a row.
    fn partial(b: *const Builder, ref: Air.Ref) bool {
        return switch (b.air.instructions[ref].data) {
            .add, .subtract, .multiply, .divide, .remainder, .math, .convert, .builtin => true,
            .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |pair| b.partial(pair.lhs) or b.partial(pair.rhs),
            .string_match => |s| b.partial(s.lhs) or b.partial(s.rhs),
            else => false,
        };
    }

    /// Whether formula `f` computes a partial operation.
    fn partialFormula(b: *const Builder, f: *const Core.Formula) bool {
        return switch (f.*) {
            .cmp, .bind, .bound => b.partial(f.ref()),
            .conj => |c| for (c.items) |item| {
                if (b.partialFormula(item)) break true;
            } else false,
            .disj => |pair| b.partialFormula(pair.lhs) or b.partialFormula(pair.rhs),
            .neg => |n| b.partialFormula(n.inner),
            .exists => |q| b.partialFormula(q.body),
            .forall => |q| b.partialFormula(q.body),
            .reduce => |r| blk: {
                if (r.input) |input| if (b.partialFormula(input)) break :blk true;
                if (r.post) |post| if (b.partialFormula(post)) break :blk true;
                for (r.aggregates) |agg| for (agg.arguments) |arg| if (b.partial(arg)) break :blk true;
                // A total out of range has no result. Run after the other
                // clauses, an aggregate that reads nothing bound outside it
                // is joined provisionally (`Join.provisional`): its rows
                // without a result count only if the conjunction has a row.
                for (r.aggregates) |agg| if (agg.kind.partial()) break :blk true;
                break :blk false;
            },
            .tt, .ff, .atom => false,
        };
    }

    /// Whether comparison `ref` reads only keys of the requirement being
    /// lowered and constants, and at least one key.
    fn keysOnly(b: *const Builder, ref: Air.Ref) bool {
        var keyed = false;
        return b.keyTerm(ref, &keyed) and keyed;
    }

    fn keyTerm(b: *const Builder, ref: Air.Ref, keyed: *bool) bool {
        return switch (b.air.instructions[ref].data) {
            .constant => true,
            .arg, .variable => blk: {
                keyed.* = true;
                break :blk std.mem.indexOfScalar(Air.Ref, b.keys, ref) != null;
            },
            .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |pair| b.keyTerm(pair.lhs, keyed) and b.keyTerm(pair.rhs, keyed),
            .math => |math| b.keyTerm(math.input, keyed),
            .convert => |convert| b.keyTerm(convert.input, keyed),
            .builtin => |f| for (f.inputs) |input| {
                if (!b.keyTerm(input, keyed)) break false;
            } else true,
            .string_match => |m| b.keyTerm(m.lhs, keyed) and b.keyTerm(m.rhs, keyed),
            else => false,
        };
    }

    /// Whether clause `f` of a requirement body lowers to a guard (an
    /// assertion, see `lower`): a comparison with both sides bound that is
    /// not among keys only, or a conjunction or `exists` containing a
    /// comparison.
    fn assertion(b: *const Builder, f: *const Core.Formula, columns: []const Column) bool {
        if (!b.requirement) return false;
        return switch (f.*) {
            .cmp, .bind, .bound => switch (b.air.instructions[f.ref()].data) {
                .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |pair| b.valueReady(pair.lhs, columns) and b.valueReady(pair.rhs, columns) and !b.keysOnly(f.ref()),
                else => unreachable,
            },
            .conj, .exists => compares(f),
            else => false,
        };
    }

    fn compares(f: *const Core.Formula) bool {
        return switch (f.*) {
            .cmp, .bind, .bound => true,
            .conj => |c| for (c.items) |item| {
                if (compares(item)) break true;
            } else false,
            .exists => |q| compares(q.body),
            else => false,
        };
    }

    /// Whether clause `f` calls a decision relation or reads a decision
    /// value of `columns`. Such clauses run after the data clauses of their
    /// conjunction: a stream carrying decisions or guarded by a constraint on
    /// them cannot pass through an `or` over data (a union), so the data part
    /// goes first.
    fn decisionClause(b: *const Builder, f: *const Core.Formula, columns: []const Column) bool {
        return switch (f.*) {
            .atom => |atom| switch (atom.source) {
                .relation => |relation| std.mem.indexOfScalar(bool, b.symbolic_columns[relation], true) != null,
                .external => false,
            },
            .conj => |c| for (c.items) |item| {
                if (b.decisionClause(item, columns)) break true;
            } else false,
            .disj => |pair| b.decisionClause(pair.lhs, columns) or b.decisionClause(pair.rhs, columns),
            .neg => |n| b.decisionClause(n.inner, columns),
            .exists => |q| b.decisionClause(q.body, columns),
            .reduce => |r| blk: {
                if (r.input) |input| if (b.decisionClause(input, columns)) break :blk true;
                if (r.post) |post| if (b.decisionClause(post, columns)) break :blk true;
                break :blk false;
            },
            .cmp, .bind, .bound => b.readsDecision(f.ref(), columns),
            .tt, .ff, .forall => false,
        };
    }

    fn readsDecision(b: *const Builder, ref: Air.Ref, columns: []const Column) bool {
        if (position(columns, ref)) |index| return columns[index].symbolic;
        return switch (b.air.instructions[ref].data) {
            .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |pair| b.readsDecision(pair.lhs, columns) or b.readsDecision(pair.rhs, columns),
            else => false,
        };
    }

    /// Lower every declaration, dependencies first, and derive each
    /// relation's facts from its lowered rules: a column is symbolic when
    /// some rule's root column is, and a relation guarded when some rule's
    /// root is (requirements always are). The facts of a relation are final
    /// before any rule scanning it is lowered, so operators compute exact
    /// guards and symbolic columns (`add`). Inside a recursive component the
    /// members read each other as data and unguarded; a member that turns
    /// out symbolic or guarded is an error (`SymbolicRecursion`), so nothing
    /// lowered on that assumption is used.
    fn lowerRules(b: *Builder) Error!void {
        const block = profile.beginBlock("plan.lower_rules");
        defer profile.endBlock(block);
        const relations = b.air.relations;
        b.symbolic_columns = try b.scratch.alloc([]bool, relations.len);
        b.guarded_relations = try b.scratch.alloc(bool, relations.len);
        for (relations, b.symbolic_columns, b.guarded_relations) |relation, *columns, *guarded| {
            columns.* = try b.scratch.alloc(bool, relation.columns.len);
            @memset(columns.*, false);
            if (relation.kind == .variable) @memset(columns.*[relation.kind.variable.key_count..], true);
            guarded.* = relation.kind == .requirement;
        }
        // Core elaborates one declaration per AIR definition, in the same order.
        assert(b.core.declarations.len == b.air.definitions.len);
        const components = try Calls.components(b.scratch, b.air.calls.callees);
        for (components.members) |members| {
            const first_rule = b.rules.items.len;
            for (members) |id| for (b.air.definitionsOf(id)) |i| {
                assert(b.core.declarations[i].definition.relation == id);
                try b.lowerRule(b.core.declarations[i]);
            };
            for (b.rules.items[first_rule..]) |rule| {
                const root = b.ops.items[rule.root];
                if (root.guarded) b.guarded_relations[rule.target] = true;
                const columns = b.symbolic_columns[rule.target];
                assert(root.columns.len == columns.len);
                for (root.columns, columns) |column, *symbolic| symbolic.* = symbolic.* or column.symbolic;
            }
        }
    }

    fn add(b: *Builder, ref: Air.Ref, columns: []const Column, data: Operator.Data) Allocator.Error!OpId {
        const id: OpId = @intCast(b.ops.items.len);
        const schema = try b.gpa.dupe(Column, columns);
        var guarded = false;
        switch (data) {
            .scan => |scan_data| if (scan_data.source == .relation) {
                const rel = scan_data.source.relation;
                guarded = b.guarded_relations[rel];
                for (scan_data.arguments, b.symbolic_columns[rel], 0..) |arg, symbolic, index| {
                    if (arg == .column) schema[arg.column].symbolic = schema[arg.column].symbolic or symbolic;
                    if (symbolic and arg == .constant) guarded = true;
                    if (arg == .column) for (scan_data.arguments[0..index], b.symbolic_columns[rel][0..index]) |previous, previous_symbolic| {
                        if (previous == .column and previous.column == arg.column and (symbolic or previous_symbolic)) guarded = true;
                    };
                }
            },
            .decisions => |d| {
                assert(!b.ops.items[d.input].guarded);
                for (schema[d.key_count..]) |*col| col.symbolic = true;
            },
            .guard => guarded = true,
            .filter => |f| guarded = b.ops.items[f.input].guarded,
            .select => |s| guarded = b.ops.items[s.input].guarded,
            .extend => |e| {
                guarded = b.ops.items[e.input].guarded;
                var symbolic = b.symbolicScalar(e.input, e.value);
                switch (e.operation) {
                    .arithmetic => |a| symbolic = symbolic or b.symbolicScalar(e.input, a.rhs),
                    .string_match => |s| symbolic = symbolic or b.symbolicScalar(e.input, s.rhs),
                    .builtin => |f| for (f.rest) |input| {
                        symbolic = symbolic or b.symbolicScalar(e.input, input);
                    },
                    else => {},
                }
                schema[schema.len - 1].symbolic = symbolic;
            },
            .project => |p| {
                guarded = !p.unguard and b.ops.items[p.input].guarded;
                for (schema, p.indices) |*col, index| col.symbolic = col.symbolic or b.ops.items[p.input].columns[index].symbolic;
            },
            .union_set => |u| {
                guarded = b.ops.items[u.left].guarded or b.ops.items[u.right].guarded;
                for (schema, b.ops.items[u.right].columns) |*col, other| col.symbolic = col.symbolic or other.symbolic;
            },
            .join => |j| {
                guarded = b.ops.items[j.left].guarded or b.ops.items[j.right].guarded;
                for (j.keys) |key| guarded = guarded or b.ops.items[j.left].columns[key.left].symbolic or b.ops.items[j.right].columns[key.right].symbolic;
            },
            // A negated side's guard makes the negation a disjunction; the
            // keys of a correlated negation match the left row's own forms.
            .anti_join => |j| guarded = b.ops.items[j.left].guarded or b.ops.items[j.right].guarded,
            .reduce => |r| {
                for (r.aggregates, schema[r.groups.len..]) |agg, *col| {
                    col.symbolic = b.ops.items[r.input].guarded;
                    for (agg.arguments) |arg| col.symbolic = col.symbolic or b.symbolicScalar(r.input, arg);
                }
            },
        }
        try b.ops.append(b.gpa, .{ .columns = schema, .guarded = guarded, .location = b.air.instructions[ref].location, .data = data });
        return id;
    }

    fn symbolicScalar(b: *const Builder, input: OpId, scalar_value: Scalar) bool {
        return switch (scalar_value) {
            .constant => false,
            .column => |index| b.ops.items[input].columns[index].symbolic,
        };
    }

    fn variable(b: *const Builder, ref: Air.Ref) Column {
        return .{ .variable = ref, .type = b.air.instructions[ref].result_kind.scalar };
    }

    fn copyValue(b: *Builder, value: types.Value) Allocator.Error!types.Value {
        return switch (value) {
            .string => |text| .{ .string = try b.gpa.dupe(u8, text) },
            else => value,
        };
    }

    fn position(columns: []const Column, ref: VariableId) ?u32 {
        for (columns, 0..) |col, i| if (col.variable == ref) return @intCast(i);
        return null;
    }

    fn scalar(b: *Builder, ref: Air.Ref, input: OpId) Error!Scalar {
        return switch (b.air.instructions[ref].data) {
            .constant => |value| .{ .constant = try b.copyValue(value) },
            .arg, .variable => .{ .column = position(b.ops.items[input].columns, b.renamed(ref)) orelse return b.fail(error.UnplannablePredicate, ref, "'{s}' is not bound where it is used; bind it with a data call, range, or equality", .{b.nameOf(ref)}) },
            .add, .subtract, .multiply, .divide, .remainder, .math, .convert, .string_match, .builtin => .{ .column = position(b.ops.items[input].columns, ref) orelse return b.fail(error.UnplannablePredicate, ref, "'{s}' is not bound where it is used; bind it with a data call, range, or equality", .{b.nameOf(ref)}) },
            else => unreachable,
        };
    }

    fn lowerRule(b: *Builder, declaration: Core.Declaration) Error!void {
        const definition = declaration.definition;
        const status = progress.start(b.air.relations[definition.relation].name, 0);
        defer status.end();
        const block = profile.beginBlock("plan.lower_rule");
        defer profile.endBlock(block);
        const relation = b.air.relations[definition.relation];
        b.definition_start = definition.start;
        b.definition_end = definition.end;
        b.requirement = relation.kind == .requirement;
        defer b.requirement = false;
        b.keys = if (b.requirement) definition.parameters else &.{};
        defer b.keys = &.{};
        const start: OpId = @intCast(b.ops.items.len);
        const columns = try b.gpa.alloc(Column, definition.parameters.len);
        for (columns, definition.parameters, b.symbolic_columns[definition.relation]) |*col, ref, symbolic| {
            col.* = b.variable(ref);
            col.symbolic = symbolic;
        }
        const root = if (relation.kind == .variable) variable: {
            const unit = try b.add(definition.body, &.{}, .{ .scan = .{ .source = .unit } });
            const domain = try b.lower(declaration.body.?, unit);
            const inputs = try b.scratch.alloc(Column, relation.kind.variable.key_count + definition.bounds.len);
            @memcpy(inputs[0..relation.kind.variable.key_count], columns[0..relation.kind.variable.key_count]);
            const bounds = try b.gpa.alloc(Operator.Decisions.Bound, definition.bounds.len);
            for (definition.bounds, inputs[relation.kind.variable.key_count..], bounds) |bound, *input, *out| {
                input.* = b.variable(bound.value);
                out.* = .{ .decision = bound.decision, .lower = bound.side == .lower or bound.side == .fixed, .upper = bound.side == .upper or bound.side == .fixed };
            }
            const keys = try b.project(definition.body, domain, inputs);
            if (b.ops.items[keys].guarded) return b.fail(error.ConditionalDecisionDomain, definition.body, "the domain of decision '{s}' depends on a comparison of decision values; derive decision keys from data only", .{relation.name});
            for (b.ops.items[keys].columns, 0..) |col, i| if (col.symbolic) {
                if (i >= relation.kind.variable.key_count) return b.fail(error.ConditionalDecisionDomain, col.variable, "decision bounds must be data", .{});
                return b.fail(error.ConditionalDecisionDomain, definition.body, "decision '{s}' has key '{s}' bound to a decision value; keys must be data", .{ relation.name, b.nameOf(col.variable) });
            };
            break :variable try b.add(definition.body, columns, .{ .decisions = .{ .input = keys, .relation = definition.relation, .key_count = relation.kind.variable.key_count, .bounds = bounds } });
        } else switch (b.air.instructions[definition.body].data) {
            .facts => |rows| blk: {
                const has_ranges = for (rows) |row| {
                    if (b.air.instructions[row].data == .range) break true;
                } else false;
                if (has_ranges) {
                    var combined: ?OpId = null;
                    for (rows) |row| {
                        const source = b.air.instructions[row].data;
                        const next = if (source == .range)
                            try b.add(row, columns, .{ .scan = .{ .source = .{ .range = .{
                                .start = b.air.instructions[source.range.lhs].data.constant,
                                .end = b.air.instructions[source.range.rhs].data.constant,
                            } } } })
                        else row_blk: {
                            const values = try b.gpa.alloc(types.Value, source.row.len);
                            for (source.row, values) |ref, *value| value.* = try b.copyValue(b.air.instructions[ref].data.constant);
                            break :row_blk try b.add(row, columns, .{ .scan = .{ .source = .{ .literals = .{ .values = values, .row_count = 1 } } } });
                        };
                        combined = if (combined) |left| try b.add(row, columns, .{ .union_set = .{ .left = left, .right = next } }) else next;
                    }
                    break :blk combined.?;
                }
                var values: std.ArrayList(types.Value) = .empty;
                for (rows) |row| for (b.air.instructions[row].data.row) |ref| {
                    try values.append(b.gpa, try b.copyValue(b.air.instructions[ref].data.constant));
                };
                break :blk try b.add(definition.body, columns, .{ .scan = .{ .source = .{ .literals = .{ .values = values.items, .row_count = rows.len } } } });
            },
            .empty => try b.add(definition.body, columns, .{ .scan = .{ .source = .empty } }),
            .unit => blk: {
                assert(columns.len == 0);
                break :blk try b.add(definition.body, columns, .{ .scan = .{ .source = .unit } });
            },
            else => blk: {
                const unit = try b.add(definition.body, &.{}, .{ .scan = .{ .source = .unit } });
                if (relation.kind == .relation) {
                    b.body = declaration.body.?;
                    b.head = definition.parameters;
                }
                defer {
                    b.body = null;
                    b.head = &.{};
                }
                const body = try b.lower(declaration.body.?, unit);
                break :blk try b.project(definition.body, body, columns);
            },
        };
        if (relation.kind == .requirement) {
            for (b.ops.items[root].columns) |col| if (col.symbolic) return b.fail(error.InvalidModelRoot, definition.body, "requirement '{s}' has key '{s}' bound to a decision value; requirement keys must be data", .{ relation.name, b.nameOf(col.variable) });
        }
        // A requirement's instances (`{name}$domain`) are the same under
        // every assignment: they may read which keys a decision has, never
        // its values.
        if (relation.metadata.role == .instances) {
            const name = relation.name[0 .. relation.name.len - "$domain".len];
            for (b.ops.items[root].columns) |col| if (col.symbolic) return b.fail(error.ConditionalDecisionDomain, definition.body, "requirement '{s}' has key '{s}' bound to a decision value; write `_` for decision columns where the instances are selected", .{ name, b.nameOf(col.variable) });
            if (b.ops.items[root].guarded) return b.fail(error.ConditionalDecisionDomain, definition.body, "the instances of requirement '{s}' depend on a comparison of decision values; select instances from data and the keys of decisions, and compare decision values in the body", .{name});
        }
        if (relation.kind == .minimize or relation.kind == .maximize) {
            if (columns.len != 1) return b.fail(error.InvalidModelRoot, definition.body, "objective '{s}' must have exactly one column, its value", .{relation.name});
        }
        var domain: Domain = .rows;
        var changes: []const Air.Change = &.{};
        var recompute: []const RelationId = &.{};
        switch (declaration.domain) {
            // A `choose` body with an `or` where its domain is read: its rows
            // give the decisions.
            .none, .unsupported => {},
            .formula => |formula| {
                const keys = definition.parameters[0..if (relation.kind == .variable) relation.kind.variable.key_count else definition.parameters.len];
                if (relation.kind == .requirement or !try b.callsOnly(declaration.body.?, formula)) {
                    // Without one, the rows give the instances.
                    if (try b.lowerDomain(formula, keys)) |op| domain = .{ .op = op };
                }
                if (relation.kind == .requirement and domain == .op and b.air.changes.len != 0) {
                    try b.changeReads(formula, &changes, &recompute);
                }
            },
        }
        try b.rules.append(b.gpa, .{ .target = definition.relation, .root = root, .start = start, .end = @intCast(b.ops.items.len), .sink = switch (relation.kind) {
            .requirement => .requirement,
            .minimize => .minimize,
            .maximize => .maximize,
            else => null,
        }, .domain = domain, .changes = changes, .recompute = recompute });
    }

    /// The changes (`Air.changes`) whose targets the calls of `domain` read,
    /// directly or not, and the relations between those calls and the
    /// targets (`Rule.recompute`).
    fn changeReads(b: *Builder, domain: *const Core.Formula, changes: *[]const Air.Change, recompute: *[]const RelationId) Error!void {
        const readers = try b.changeReaders();
        var atoms: std.ArrayList(*const Core.Formula) = .empty;
        var conditions: std.ArrayList(*const Core.Formula) = .empty;
        _ = try b.domainParts(domain, &atoms, &conditions);
        var roots: std.ArrayList(RelationId) = .empty;
        for (atoms.items) |f| switch (f.atom.source) {
            .relation => |relation| if (readers[relation]) try roots.append(b.scratch, relation),
            .external => {},
        };
        if (roots.items.len == 0) return;
        const reached = try b.air.reachable(b.scratch, roots.items);
        var found: std.ArrayList(Air.Change) = .empty;
        for (b.air.changes) |change| if (reached[change.target]) try found.append(b.gpa, change);
        var between: std.ArrayList(RelationId) = .empty;
        for (reached, readers, 0..) |is_reached, reads, id| {
            if (!is_reached or !reads) continue;
            const target = for (b.air.changes) |change| {
                if (change.target == id) break true;
            } else false;
            if (!target) try between.append(b.gpa, @intCast(id));
        }
        assert(found.items.len != 0);
        changes.* = found.items;
        recompute.* = between.items;
    }

    fn changeReaders(b: *Builder) Allocator.Error![]const bool {
        if (b.change_readers) |readers| return readers;
        var targets: std.ArrayList(RelationId) = .empty;
        for (b.air.changes) |change| try targets.append(b.scratch, change.target);
        const readers = try b.air.calls.callers.reach(b.scratch, targets.items);
        b.change_readers = readers;
        return readers;
    }

    /// Whether `body` is calls only (in `and` and `exists`), each also in
    /// `domain`: then its rows are its domain.
    fn callsOnly(b: *Builder, body: *const Core.Formula, domain: *const Core.Formula) Allocator.Error!bool {
        var body_atoms: std.ArrayList(*const Core.Formula) = .empty;
        var domain_atoms: std.ArrayList(*const Core.Formula) = .empty;
        var conditions: std.ArrayList(*const Core.Formula) = .empty;
        if (!try b.domainParts(body, &body_atoms, &conditions) or conditions.items.len != 0) return false;
        _ = try b.domainParts(domain, &domain_atoms, &conditions);
        for (body_atoms.items) |atom| if (std.mem.indexOfScalar(*const Core.Formula, domain_atoms.items, atom) == null) return false;
        return true;
    }

    /// The calls and the comparisons or definitions of a formula of `and`
    /// and `exists`; false if it has anything else.
    fn domainParts(b: *Builder, f: *const Core.Formula, atoms: *std.ArrayList(*const Core.Formula), conditions: *std.ArrayList(*const Core.Formula)) Allocator.Error!bool {
        switch (f.*) {
            .tt => return true,
            .atom => try atoms.append(b.scratch, f),
            // Parts that read no decision (`Core`): comparisons and their
            // combinations, negated calls, aggregates of data, `forall`.
            .cmp, .bind, .disj, .neg, .reduce, .forall => try conditions.append(b.scratch, f),
            .conj => |c| {
                var only = true;
                for (c.items) |item| only = (try b.domainParts(item, atoms, conditions)) and only;
                return only;
            },
            .exists => |q| return b.domainParts(q.body, atoms, conditions),
            else => return false,
        }
        return true;
    }

    /// A scan of `atom`: of a `choose` relation, its key columns only.
    fn domainScan(b: *Builder, atom: Core.Atom) Error!OpId {
        const relation = switch (atom.source) {
            .external => return b.external(atom.ref),
            .relation => |relation| relation,
        };
        if (!b.core.keyCall(atom)) return b.scan(atom.ref, relation, atom.args);
        // Decision columns get columns of their own, projected away: a
        // constant there would be a test of the decision, not of the keys.
        const key_count = b.air.relations[relation].kind.variable.key_count;
        const arguments = try b.gpa.alloc(Scalar, atom.args.len);
        var columns: std.ArrayList(Column) = .empty;
        for (atom.args, arguments, 0..) |arg, *dest, i| {
            if (i >= key_count) {
                dest.* = .{ .column = @intCast(columns.items.len) };
                try columns.append(b.gpa, .{ .variable = arg, .type = b.air.relations[relation].columns[i] });
                continue;
            }
            switch (b.air.instructions[arg].data) {
                .constant => |value| dest.* = .{ .constant = try b.copyValue(value) },
                else => dest.* = .{ .column = position(columns.items, arg) orelse blk: {
                    try columns.append(b.gpa, b.variable(arg));
                    break :blk @intCast(columns.items.len - 1);
                } },
            }
        }
        const scanned = try b.add(atom.ref, columns.items, .{ .scan = .{ .source = .{ .relation = relation }, .arguments = arguments } });
        var keys: std.ArrayList(Column) = .empty;
        for (b.ops.items[scanned].columns) |column| if (!column.symbolic) try keys.append(b.gpa, column);
        return b.project(atom.ref, scanned, keys.items);
    }

    /// Lower a domain (`Core.Domain`): its calls joined, then its
    /// definitions and comparisons among keys, projected on `keys`. Null when
    /// it leaves a key unbound.
    fn lowerDomain(b: *Builder, domain: *const Core.Formula, keys: []const Air.Ref) Error!?OpId {
        var atoms: std.ArrayList(*const Core.Formula) = .empty;
        var conditions: std.ArrayList(*const Core.Formula) = .empty;
        const parts = try b.domainParts(domain, &atoms, &conditions);
        assert(parts);
        // Calls and conditions that share no variable with the keys, even
        // through others, only test whether their part holds: they are
        // evaluated apart and projected on no column, so they never multiply
        // the instances.
        var reached: std.ArrayList(Air.Ref) = .empty;
        try reached.appendSlice(b.scratch, keys);
        const keyed_atoms = try b.scratch.alloc(bool, atoms.items.len);
        const keyed_conditions = try b.scratch.alloc(bool, conditions.items.len);
        @memset(keyed_atoms, false);
        @memset(keyed_conditions, false);
        var grew = true;
        while (grew) {
            grew = false;
            for (atoms.items, keyed_atoms) |atom, *keyed| if (!keyed.*) {
                if (try b.meets(atom, reached.items)) {
                    keyed.* = true;
                    grew = true;
                    try b.domainVariables(atom, &reached);
                }
            };
            for (conditions.items, keyed_conditions) |condition, *keyed| if (!keyed.*) {
                if (try b.meets(condition, reached.items)) {
                    keyed.* = true;
                    grew = true;
                    try b.domainVariables(condition, &reached);
                }
            };
        }
        var current = try b.domainPart(domain.ref(), atoms.items, keyed_atoms, conditions.items, keyed_conditions, true) orelse return null;
        if (std.mem.indexOfScalar(bool, keyed_atoms, false) != null or std.mem.indexOfScalar(bool, keyed_conditions, false) != null) {
            const detached = try b.domainPart(domain.ref(), atoms.items, keyed_atoms, conditions.items, keyed_conditions, false) orelse return null;
            const exists = try b.project(domain.ref(), detached, &.{});
            current = try b.join(domain.ref(), current, exists, false);
        }
        for (keys) |key| if (position(b.ops.items[current].columns, key) == null) return null;
        const columns = try b.gpa.alloc(Column, keys.len);
        for (columns, keys) |*column, key| column.* = b.variable(key);
        return try b.project(domain.ref(), current, columns);
    }

    /// The calls of `atoms` and conditions of `conditions` whose `keyed`
    /// flag is `want`, joined and filtered; null if a condition's values
    /// are never bound.
    fn domainPart(b: *Builder, ref: Air.Ref, atoms: []const *const Core.Formula, keyed_atoms: []const bool, conditions: []const *const Core.Formula, keyed_conditions: []const bool, want: bool) Error!?OpId {
        var current: ?OpId = null;
        for (atoms, keyed_atoms) |atom, keyed| {
            if (keyed != want) continue;
            const scanned = try b.domainScan(atom.atom);
            current = if (current) |c| try b.join(atom.ref(), c, scanned, false) else scanned;
        }
        const input = current orelse try b.add(ref, &.{}, .{ .scan = .{ .source = .unit } });
        var selected: std.ArrayList(*const Core.Formula) = .empty;
        for (conditions, keyed_conditions) |condition, keyed| if (keyed == want) try selected.append(b.scratch, condition);
        return b.applyConditions(input, selected.items);
    }

    /// Whether the variables of a domain call or condition meet `vars`.
    fn meets(b: *Builder, f: *const Core.Formula, vars: []const Air.Ref) Allocator.Error!bool {
        var own: std.ArrayList(Air.Ref) = .empty;
        try b.domainVariables(f, &own);
        for (own.items) |v| if (std.mem.indexOfScalar(Air.Ref, vars, v) != null) return true;
        return false;
    }

    /// The variables of a domain call (its arguments) or condition.
    fn domainVariables(b: *Builder, f: *const Core.Formula, out: *std.ArrayList(Air.Ref)) Allocator.Error!void {
        switch (f.*) {
            .atom => |atom| for (atom.args) |arg| if (b.air.instructions[arg].data != .constant) try out.append(b.scratch, arg),
            .cmp => |c| {
                try b.termVariables(c.lhs, out);
                try b.termVariables(c.rhs, out);
            },
            .bind => |d| {
                try out.append(b.scratch, d.variable);
                try b.termVariables(d.value, out);
            },
            .disj => |o| {
                try b.domainVariables(o.lhs, out);
                try b.domainVariables(o.rhs, out);
            },
            .neg => |n| try b.domainVariables(n.inner, out),
            .conj => |c| for (c.items) |item| try b.domainVariables(item, out),
            .exists => |q| try b.domainVariables(q.body, out),
            .forall => |q| try b.domainVariables(q.body, out),
            .reduce => |r| {
                for (r.groups) |group| try out.append(b.scratch, group);
                for (r.aggregates) |agg| try out.append(b.scratch, agg.result);
            },
            else => {},
        }
    }

    fn termVariables(b: *Builder, ref: Air.Ref, out: *std.ArrayList(Air.Ref)) Allocator.Error!void {
        switch (b.air.instructions[ref].data) {
            .arg, .variable => try out.append(b.scratch, ref),
            .add, .subtract, .multiply, .divide, .remainder => |pair| {
                try b.termVariables(pair.lhs, out);
                try b.termVariables(pair.rhs, out);
            },
            .math => |math| try b.termVariables(math.input, out),
            .convert => |convert| try b.termVariables(convert.input, out),
            .builtin => |f| for (f.inputs) |input| try b.termVariables(input, out),
            .string_match => |m| {
                try b.termVariables(m.lhs, out);
                try b.termVariables(m.rhs, out);
            },
            else => {},
        }
    }

    /// Apply definitions and comparisons once their values are bound in
    /// `input`; null if some never are.
    fn applyConditions(b: *Builder, input: OpId, conditions: []const *const Core.Formula) Error!?OpId {
        var current = input;
        const done = try b.scratch.alloc(bool, conditions.len);
        @memset(done, false);
        var remaining = conditions.len;
        while (remaining != 0) {
            const previous = remaining;
            for (conditions, done) |condition, *finished| {
                if (finished.*) continue;
                const columns = b.ops.items[current].columns;
                switch (condition.*) {
                    .cmp => |c| {
                        if (!b.valueReady(c.lhs, columns) or !b.valueReady(c.rhs, columns)) continue;
                        current = try b.compare(c.ref, current, c.op, c.lhs, c.rhs);
                    },
                    .disj, .neg, .reduce, .forall => {
                        if (!try b.ready(condition, columns)) continue;
                        // Data comparisons in a domain select: filters, not guards.
                        const requirement = b.requirement;
                        b.requirement = false;
                        defer b.requirement = requirement;
                        current = try b.lower(condition, current);
                    },
                    .bind => |d| {
                        if (!b.valueReady(d.value, columns)) continue;
                        if (position(columns, d.variable) != null) {
                            current = try b.compare(d.ref, current, .equal, d.variable, d.value);
                        } else {
                            current = try b.materialize(d.value, current);
                            const source = b.ops.items[current].columns;
                            const extended = try b.gpa.alloc(Column, source.len + 1);
                            @memcpy(extended[0..source.len], source);
                            extended[source.len] = b.variable(d.variable);
                            current = try b.add(d.ref, extended, .{ .extend = .{ .input = current, .value = try b.scalar(d.value, current) } });
                        }
                    },
                    else => unreachable,
                }
                finished.* = true;
                remaining -= 1;
            }
            if (remaining == previous) return null;
        }
        return current;
    }

    /// A concrete filter `lhs op rhs`, its values materialized.
    fn compare(b: *Builder, ref: Air.Ref, input: OpId, op: Core.Comparison, lhs: Air.Ref, rhs: Air.Ref) Error!OpId {
        var current = try b.materialize(lhs, input);
        current = try b.materialize(rhs, current);
        return b.add(ref, b.ops.items[current].columns, .{ .filter = .{
            .input = current,
            .op = switch (op) {
                inline else => |tag| @field(Comparison, @tagName(tag)),
            },
            .lhs = try b.scalar(lhs, current),
            .rhs = try b.scalar(rhs, current),
        } });
    }

    fn project(b: *Builder, ref: Air.Ref, input: OpId, columns: []const Column) Error!OpId {
        const source = b.ops.items[input].columns;
        const indices = try b.gpa.alloc(u32, columns.len);
        var identity = source.len == columns.len;
        for (columns, indices, 0..) |col, *index, i| {
            index.* = position(source, col.variable) orelse return b.fail(error.UnplannablePredicate, ref, "'{s}' is not bound by this formula; bind it with a data call, range, or equality", .{b.nameOf(col.variable)});
            // `add` keeps a symbolic input column symbolic, so a data column
            // requested over it changes nothing.
            identity = identity and index.* == i and (!col.symbolic or source[index.*].symbolic);
        }
        if (identity) return input;
        return b.add(ref, columns, .{ .project = .{ .input = input, .indices = indices } });
    }

    /// `project`, marked `distinct` when it drops a column of a data stream
    /// (neither guarded nor symbolic).
    fn projectDistinct(b: *Builder, ref: Air.Ref, input: OpId, columns: []const Column) Error!OpId {
        const result = try b.project(ref, input, columns);
        if (result == input) return result;
        const op = &b.ops.items[result];
        if (op.guarded) return result;
        for (b.ops.items[input].columns) |col| if (col.symbolic) return result;
        op.data.project.distinct = true;
        return result;
    }

    /// `witnesses` (lowered from `f` over an input with `input_cols`)
    /// projected on the input columns `f` mentions: the keys on which a
    /// negation matches its input. The other input columns only ride along,
    /// so matching on them would change nothing but would compare decision
    /// values (`affine.wholeModel` rejects anti-joins keyed on them).
    fn projectMentioned(b: *Builder, ref: Air.Ref, witnesses: OpId, f: *const Core.Formula, input_cols: []const Column) Error!OpId {
        var keys: std.ArrayList(Column) = .empty;
        try keys.ensureTotalCapacity(b.gpa, input_cols.len);
        for (input_cols) |col| if (b.mentions(f, col.variable)) keys.appendAssumeCapacity(col);
        return b.project(ref, witnesses, keys.items);
    }

    fn join(b: *Builder, ref: Air.Ref, left: OpId, right: OpId, anti: bool) Allocator.Error!OpId {
        const left_cols = b.ops.items[left].columns;
        const right_cols = b.ops.items[right].columns;
        var keys: std.ArrayList(Key) = .empty;
        var extra: std.ArrayList(u32) = .empty;
        var columns: std.ArrayList(Column) = .empty;
        try columns.appendSlice(b.gpa, left_cols);
        for (right_cols, 0..) |col, i| {
            if (position(left_cols, col.variable)) |left_index| {
                try keys.append(b.gpa, .{ .left = left_index, .right = @intCast(i) });
            } else {
                try extra.append(b.gpa, @intCast(i));
                try columns.append(b.gpa, col);
            }
        }
        if (anti) return b.add(ref, left_cols, .{ .anti_join = .{ .left = left, .right = right, .keys = keys.items } });
        if (b.ops.items[left].kind() == .unit) return right;
        var partial_keys = false;
        for (keys.items) |key| {
            partial_keys = partial_keys or b.computedPartially(left, key.left, max_trace) or b.computedPartially(right, key.right, max_trace);
        }
        return b.add(ref, columns.items, .{ .join = .{ .left = left, .right = right, .keys = keys.items, .right_columns = extra.items, .partial_keys = partial_keys } });
    }

    /// Operators traced back by `computedPartially` before it assumes a
    /// partial operation.
    const max_trace = 64;

    /// Whether column `column` of `id` holds a value computed by an
    /// operation that may have no result, directly or from such a value.
    /// Conservatively true past `depth` operators.
    fn computedPartially(b: *const Builder, id: OpId, column: u32, depth: u32) bool {
        if (depth == 0) return true;
        const op = b.ops.items[id];
        return switch (op.data) {
            .scan => false,
            .extend => |extend| {
                const width = b.ops.items[extend.input].columns.len;
                if (column < width) return b.computedPartially(extend.input, column, depth - 1);
                return switch (extend.operation) {
                    .arithmetic, .math, .convert, .builtin => true,
                    .identity => b.scalarPartially(extend.input, extend.value, depth - 1),
                    .string_match => |match| b.scalarPartially(extend.input, extend.value, depth - 1) or
                        b.scalarPartially(extend.input, match.rhs, depth - 1),
                };
            },
            .project => |p| b.computedPartially(p.input, p.indices[column], depth - 1),
            .join => |j| {
                const width = b.ops.items[j.left].columns.len;
                if (column < width) return b.computedPartially(j.left, column, depth - 1);
                return b.computedPartially(j.right, j.right_columns[column - width], depth - 1);
            },
            .anti_join => |j| b.computedPartially(j.left, column, depth - 1),
            .filter, .guard => |f| b.computedPartially(f.input, column, depth - 1),
            .select => |s| b.computedPartially(s.input, column, depth - 1),
            .union_set => |u| b.computedPartially(u.left, column, depth - 1) or b.computedPartially(u.right, column, depth - 1),
            // A total may be out of range.
            .reduce => |r| column >= r.groups.len or b.computedPartially(r.input, r.groups[column], depth - 1),
            .decisions => |d| column < d.key_count and b.computedPartially(d.input, column, depth - 1),
        };
    }

    fn scalarPartially(b: *const Builder, input: OpId, value: Scalar, depth: u32) bool {
        return switch (value) {
            .constant => false,
            .column => |column| b.computedPartially(input, column, depth),
        };
    }

    fn scan(b: *Builder, ref: Air.Ref, relation: RelationId, args: []const Air.Ref) Allocator.Error!OpId {
        return b.scanSource(ref, .{ .relation = relation }, args);
    }

    fn external(b: *Builder, ref: Air.Ref) Allocator.Error!OpId {
        const source = b.air.instructions[ref].data.external;
        return b.scanSource(ref, .{ .external = .{ .table = try b.gpa.dupe(u8, source.table), .width = source.width, .columns = try b.gpa.dupe(u32, source.columns) } }, source.arguments);
    }

    fn scanSource(b: *Builder, ref: Air.Ref, source: Operator.Scan.Source, args: []const Air.Ref) Allocator.Error!OpId {
        const arguments = try b.gpa.alloc(Scalar, args.len);
        var columns: std.ArrayList(Column) = .empty;
        for (args, arguments) |arg, *dest| switch (b.air.instructions[arg].data) {
            .constant => |value| dest.* = .{ .constant = try b.copyValue(value) },
            .arg, .variable => {
                const index = position(columns.items, arg) orelse blk: {
                    const index: u32 = @intCast(columns.items.len);
                    try columns.append(b.gpa, b.variable(arg));
                    break :blk index;
                };
                dest.* = .{ .column = index };
            },
            else => unreachable,
        };
        const output_count = columns.items.len;
        // A constant in a decision column of a `choose` call tests the decision,
        // `exists f { r(..., f, ...) and f = c }` (as the Lean export encodes
        // it): a temporary column, compared by a guard and projected away
        // below. A constant in another decision-dependent column stays a
        // match, which `affine.wholeModel` rejects.
        if (source == .relation and b.air.relations[source.relation].kind == .variable) {
            const key_count = b.air.relations[source.relation].kind.variable.key_count;
            try columns.ensureTotalCapacity(b.gpa, output_count + args.len);
            for (args, arguments, b.symbolic_columns[source.relation], 0..) |arg, *argument, symbolic, i| {
                if (i < key_count or !symbolic or argument.* != .constant) continue;
                argument.* = .{ .column = @intCast(columns.items.len) };
                columns.appendAssumeCapacity(b.variable(arg));
            }
        }
        var result = try b.add(ref, columns.items, .{ .scan = .{
            .source = source,
            .arguments = arguments,
            .delta_eligible = b.non_distributive_depth == 0,
        } });
        for (args, arguments) |arg, argument| {
            if (argument != .column or argument.column < output_count) continue;
            result = try b.add(ref, b.ops.items[result].columns, .{ .guard = .{
                .input = result,
                .lhs = .{ .column = argument.column },
                .rhs = .{ .constant = try b.copyValue(b.air.instructions[arg].data.constant) },
                .op = .equal,
            } });
        }
        if (columns.items.len == output_count) return result;
        const indices = try b.gpa.alloc(u32, output_count);
        for (indices, 0..) |*index, i| index.* = @intCast(i);
        return b.add(ref, b.ops.items[result].columns[0..output_count], .{ .project = .{ .input = result, .indices = indices } });
    }

    fn isExpression(b: *const Builder, ref: Air.Ref) bool {
        return switch (b.air.instructions[ref].data) {
            .add, .subtract, .multiply, .divide, .remainder, .math, .convert, .string_match, .builtin => true,
            else => false,
        };
    }

    fn valueReady(b: *const Builder, ref: Air.Ref, columns: []const Column) bool {
        const Held = struct {
            columns: []const Column,
            pub fn get(held: @This(), column: Air.Ref) bool {
                return position(held.columns, column) != null;
            }
        };
        return Air.valueKnown(b.air.instructions, ref, Held{ .columns = columns });
    }

    /// Lower a scalar tree to a sequence of typed batch operations, never a
    /// per-row interpreter. Each intermediate occupies a temporary column.
    fn materialize(b: *Builder, ref: Air.Ref, input: OpId) Error!OpId {
        if (!b.isExpression(ref) or position(b.ops.items[input].columns, ref) != null) return input;
        switch (b.air.instructions[ref].data) {
            .convert => |conv| {
                const current = try b.materialize(conv.input, input);
                const source = b.ops.items[current].columns;
                const columns = try b.gpa.alloc(Column, source.len + 1);
                @memcpy(columns[0..source.len], source);
                columns[source.len] = b.variable(ref);
                return b.add(ref, columns, .{ .extend = .{
                    .input = current,
                    .value = try b.scalar(conv.input, current),
                    .operation = .{ .convert = conv.function },
                } });
            },
            .math => |math| {
                const current = try b.materialize(math.input, input);
                const source = b.ops.items[current].columns;
                const columns = try b.gpa.alloc(Column, source.len + 1);
                @memcpy(columns[0..source.len], source);
                columns[source.len] = b.variable(ref);
                return b.add(ref, columns, .{ .extend = .{
                    .input = current,
                    .value = try b.scalar(math.input, current),
                    .operation = .{ .math = math.function },
                } });
            },
            .builtin => |f| {
                var current = input;
                for (f.inputs) |operand| current = try b.materialize(operand, current);
                const source = b.ops.items[current].columns;
                const columns = try b.gpa.alloc(Column, source.len + 1);
                @memcpy(columns[0..source.len], source);
                columns[source.len] = b.variable(ref);
                const rest = try b.gpa.alloc(Scalar, f.inputs.len - 1);
                for (rest, f.inputs[1..]) |*dest, operand| dest.* = try b.scalar(operand, current);
                return b.add(ref, columns, .{ .extend = .{
                    .input = current,
                    .value = try b.scalar(f.inputs[0], current),
                    .operation = .{ .builtin = .{ .function = f.function, .rest = rest } },
                } });
            },
            .string_match => |s| {
                const source = b.ops.items[input].columns;
                const columns = try b.gpa.alloc(Column, source.len + 1);
                @memcpy(columns[0..source.len], source);
                columns[source.len] = b.variable(ref);
                return b.add(ref, columns, .{ .extend = .{
                    .input = input,
                    .value = try b.scalar(s.lhs, input),
                    .operation = .{ .string_match = .{ .function = s.function, .rhs = try b.scalar(s.rhs, input) } },
                } });
            },
            .add, .subtract, .multiply, .divide, .remainder => |pair, tag| {
                var current = try b.materialize(pair.lhs, input);
                current = try b.materialize(pair.rhs, current);
                const source = b.ops.items[current].columns;
                const columns = try b.gpa.alloc(Column, source.len + 1);
                @memcpy(columns[0..source.len], source);
                columns[source.len] = b.variable(ref);
                return b.add(ref, columns, .{ .extend = .{
                    .input = current,
                    .value = try b.scalar(pair.lhs, current),
                    .operation = .{ .arithmetic = .{ .op = switch (tag) {
                        .add => .add,
                        .subtract => .subtract,
                        .multiply => .multiply,
                        .divide => .divide,
                        .remainder => .remainder,
                        else => unreachable,
                    }, .rhs = try b.scalar(pair.rhs, current) } },
                } });
            },
            else => unreachable,
        }
    }

    fn lower(b: *Builder, f: *const Core.Formula, input: OpId) Error!OpId {
        const ref = f.ref();
        const result = try b.lowerInner(f, input);
        const has_temporaries = for (b.ops.items[result].columns) |col| {
            if (b.isExpression(col.variable)) break true;
        } else false;
        if (!has_temporaries) return result;
        var columns: std.ArrayList(Column) = .empty;
        for (b.ops.items[result].columns) |col| {
            if (!b.isExpression(col.variable)) try columns.append(b.gpa, col);
        }
        return b.project(ref, result, columns.items);
    }

    fn lowerInner(b: *Builder, f: *const Core.Formula, input: OpId) Error!OpId {
        const ref = f.ref();
        const input_cols = b.ops.items[input].columns;
        switch (f.*) {
            .reduce => |reduce| {
                // In a requirement, a comparison on data asserts (a false one
                // makes a false instance); inside an aggregate it only selects
                // contributions, so it is a filter.
                // An aggregate that reads nothing bound outside it is computed
                // on its own (then joined): on the outer stream it would group
                // by every outer column and inherit the stream's guards, so an
                // assertion planned before it would read as a filter by
                // decisions.
                // (A stream without columns has nothing to inherit.)
                var correlated = b.ops.items[input].columns.len == 0;
                for (b.ops.items[input].columns) |col| correlated = correlated or b.readsVariable(reduce, col.variable);
                const base = if (!correlated)
                    try b.add(ref, &.{}, .{ .scan = .{ .source = .unit } })
                else
                    try b.outline(ref, input, reduce);
                const requirement = b.requirement;
                b.requirement = false;
                const lowered = if (reduce.input) |r| b.lower(r, base) else base;
                b.requirement = requirement;
                var source = try lowered;
                var columns: std.ArrayList(Column) = .empty;
                var groups: std.ArrayList(u32) = .empty;
                // Decision values bound outside the aggregate cannot group it.
                // The aggregate does not depend on them, so group by the data
                // columns only; the join with `input` below restores them.
                var outer_decisions: std.ArrayList(Air.Ref) = .empty;
                for (b.ops.items[source].columns, 0..) |col, i| {
                    if (std.mem.indexOfScalar(Air.Ref, reduce.locals, col.variable) != null) continue;
                    const is_result = for (reduce.aggregates) |agg| {
                        if (agg.result == col.variable) break true;
                    } else false;
                    if (is_result) continue;
                    if (col.symbolic) {
                        try outer_decisions.append(b.scratch, col.variable);
                        continue;
                    }
                    try columns.append(b.gpa, col);
                    try groups.append(b.gpa, @intCast(i));
                }
                for (reduce.aggregates) |agg| for (agg.arguments) |arg| for (outer_decisions.items) |outer| {
                    if (b.references(arg, outer)) return b.fail(error.SymbolicGroupingKey, ref, "this reducer's contribution uses '{s}', a decision value bound outside it; a reducer can only group by data. Compute the reducer in its own define over data keys, then combine it with '{s}' outside", .{ b.nameOf(outer), b.nameOf(outer) });
                };
                const aggregates = try b.gpa.alloc(Operator.Reduce.Aggregate, reduce.aggregates.len);
                for (reduce.aggregates) |agg| for (agg.arguments) |arg| {
                    source = try b.materialize(arg, source);
                };
                for (reduce.aggregates, aggregates) |agg, *dest| {
                    const args = try b.gpa.alloc(Scalar, agg.arguments.len);
                    for (agg.arguments, args) |arg, *value| value.* = try b.scalar(arg, source);
                    dest.* = .{
                        .kind = agg.kind,
                        .arguments = args,
                        .type = b.air.instructions[agg.result].result_kind.scalar,
                        .parameter = if (agg.parameter) |p| try b.copyValue(p) else null,
                        .default = if (agg.default) |d| try b.copyValue(d) else null,
                    };
                    try columns.append(b.gpa, b.variable(agg.result));
                }
                // Groups come from the enclosing bindings (`Core` checks that
                // they bind every group), and are bound by now (`unanchors`
                // waits). An uncorrelated reduce has no groups.
                const anchored = correlated and b.binds(base, source, groups.items);
                assert(anchored or groups.items.len == 0);
                const reduced = try b.add(ref, columns.items, .{ .reduce = .{
                    .input = source,
                    .groups = groups.items,
                    .aggregates = aggregates,
                    .domain = if (anchored) base else null,
                } });
                // An enclosing conjunction may already have constrained an
                // output (e.g. s = 10). Preserve that constraint as a post-join,
                // rather than silently replacing the binding with the sum.
                const result = try b.join(ref, input, reduced, false);
                if (!correlated and result != reduced) b.ops.items[result].data.join.provisional = .{ .start = base, .end = reduced + 1 };
                return if (reduce.post) |post| b.lower(post, result) else result;
            },
            .atom => |atom| return b.join(ref, input, switch (atom.source) {
                .relation => |relation| try b.scan(ref, relation, atom.args),
                .external => try b.external(ref),
            }, false),
            .tt => return input,
            // Analysis admits `empty` only as a relation's body (facts).
            .ff => unreachable,
            .cmp, .bind, .bound => return b.lowerComparison(f, input),
            .conj => |conj| {
                const clauses = conj.items;
                const done = try b.scratch.alloc(bool, clauses.len);
                defer b.scratch.free(done);
                @memset(done, false);
                var remaining = done.len;
                var current = input;
                // Plans must not depend on the written order. Postpone (unless
                // nothing else can run) a clause whose reduce would group by a
                // variable another pending clause binds, since groups bound
                // outside a reduce scope anchor it; and an equality that would
                // bind a variable a pending decision call binds, so that
                // `v = 1.0 and x(v)` guards the decision like `x(v) and v = 1.0`.
                //
                // Clauses with a partial operation run after every other clause
                // that can: a row the others discard never reaches the
                // operation, so guards hold wherever they are written, and
                // rows without a result are reported only where reached
                // (see `evaluation/undefined.zig`). So do decision calls and
                // comparisons on decisions (`decisionClause`). Data assertions
                // of a requirement (lowered as guards) run after the other data
                // clauses but before partial ones: an aggregate lowered on a
                // guarded stream would read as filtered by decisions, and a
                // false assertion must still guard a partial operation.
                var pass: ClausePass = .data;
                while (remaining != 0) {
                    const previous = remaining;
                    for (clauses, done, 0..) |clause, *finished, index| {
                        if (finished.*) continue;
                        // `x = e` with `e` computable and `x` an argument of a
                        // pending call: computed, then looked up (`keyedEquality`).
                        const keyed = try b.keyedEquality(index, clauses, done, b.ops.items[current].columns);
                        if (keyed == null and !try b.ready(clause, b.ops.items[current].columns)) continue;
                        const columns = b.ops.items[current].columns;
                        if (pass != .relaxed and pass != .decisions and b.decisionClause(clause, columns)) continue;
                        if (pass != .relaxed and b.awaitsDecision(clause, clause, columns, clauses, done)) continue;
                        if ((pass == .data or pass == .assertions) and b.partialFormula(clause)) continue;
                        if (pass == .data and b.assertion(clause, columns)) continue;
                        // A reduce waits for its groups, however long: its
                        // siblings or the context bind them (`Core`).
                        if (clause.* == .reduce and !boundAll(columns, clause.reduce.groups)) continue;
                        if (pass != .relaxed and try b.unanchors(clause, columns)) continue;
                        if (pass != .relaxed and keyed == null and try b.awaitsEquality(index, clauses, done, columns)) continue;
                        if (clause.* == .reduce) if (b.body) |body| if (f == body or (body.* == .exists and body.exists.body == f)) {
                            current = try b.prune(ref, current, clauses, done);
                        };
                        if (clause.* == .bind and b.partial(clause.bind.value) and !b.requirement and
                            !b.ops.items[current].guarded and position(columns, clause.bind.variable) == null)
                        {
                            // An existential or disjunction may need this value
                            // to test a comparison, yet have no candidate.
                            // Filter on the candidates first, keeping the full
                            // test pending until the value exists (Lean guardOf).
                            for (clauses, done) |other, complete| {
                                if (complete or (other.* != .disj and other.* != .exists) or !b.mentions(other, clause.bind.variable)) continue;
                                if (!b.candidateCalls(other, clause.bind.variable)) continue;
                                const candidates = try b.generateMode(other, current, true);
                                current = try b.projectDistinct(ref, candidates, columns);
                            }
                        }
                        if (keyed) |call| {
                            current = try b.lowerKeyedEquality(clause, clauses[call], current);
                            done[call] = true;
                            remaining -= 1;
                        } else if (clause.* == .reduce) {
                            // Sibling aggregates over the same rows share one reduce.
                            current = try b.lowerReduces(index, clauses, done, &remaining, current);
                        } else if ((clause.* == .exists or clause.* == .disj) and b.partialFormula(clause)) {
                            // An inferred key may first appear inside a nested
                            // branch. Apply its filter there, before computing
                            // the value, rather than after the projection.
                            const guarded = try b.pushValueGuards(clause, clauses, done, &remaining, columns);
                            current = try b.lower(guarded, current);
                        } else current = try b.lower(clause, current);
                        finished.* = true;
                        remaining -= 1;
                        pass = .data;
                    }
                    if (remaining != previous) continue;
                    pass = switch (pass) {
                        .data => .assertions,
                        .assertions => .partial,
                        .partial => .decisions,
                        .decisions => .relaxed,
                        .relaxed => blk: {
                            current = try b.generateCandidates(ref, current, clauses, done);
                            break :blk .relaxed;
                        },
                    };
                }
                return current;
            },
            .disj => |pair| {
                if (!try b.ready(f, input_cols)) return b.fail(error.UnplannablePredicate, ref, "both sides of 'or' need their variables bound beforehand; bind them in the surrounding conjunction", .{});
                if (!b.requirement and !b.ops.items[input].guarded and b.testable(f, input_cols)) {
                    var formula: std.ArrayList(Operator.Test) = .empty;
                    try b.lowerTest(f, input, &formula);
                    return b.add(ref, input_cols, .{ .select = .{ .input = input, .formula = formula.items } });
                }
                const left = try b.lower(pair.lhs, input);
                const right = try b.lower(pair.rhs, input);
                var common: std.ArrayList(Column) = .empty;
                for (b.ops.items[left].columns) |col| {
                    if (position(b.ops.items[right].columns, col.variable)) |index| {
                        var unified = col;
                        unified.symbolic = unified.symbolic or b.ops.items[right].columns[index].symbolic;
                        try common.append(b.gpa, unified);
                    }
                }
                const l = try b.project(ref, left, common.items);
                const r = try b.project(ref, right, common.items);
                return b.add(ref, common.items, .{ .union_set = .{ .left = l, .right = r } });
            },
            .neg => |n| {
                const operand = n.inner;
                if (!try b.ready(f, input_cols)) return b.fail(error.UnplannablePredicate, ref, "variables under 'not' must be bound by the surrounding formula first", .{});
                b.non_distributive_depth += 1;
                defer b.non_distributive_depth -= 1;
                // As inside an aggregate: under `not` a comparison on data
                // selects the negated witnesses; the negation asserts.
                const requirement = b.requirement;
                b.requirement = false;
                const lowered = b.lower(operand, input);
                b.requirement = requirement;
                const matching = try lowered;
                return b.join(ref, input, try b.projectMentioned(ref, matching, operand, input_cols), true);
            },
            .exists => |q| {
                const body = try b.lower(q.body, input);
                var columns: std.ArrayList(Column) = .empty;
                for (b.ops.items[body].columns) |col| {
                    if (std.mem.indexOfScalar(Air.Ref, q.variables, col.variable) == null) try columns.append(b.gpa, col);
                }
                return b.projectDistinct(ref, body, columns.items);
            },
            .forall => |q| {
                if (!try b.ready(f, input_cols)) return b.fail(error.UnplannablePredicate, ref, "variables in a 'forall' body must be bound by the surrounding formula first", .{});
                b.non_distributive_depth += 1;
                defer b.non_distributive_depth -= 1;
                const domain = try b.scan(ref, q.relation, &.{q.variable});
                const candidates = try b.join(ref, input, domain, false);
                const requirement = b.requirement;
                b.requirement = false;
                const lowered = b.lower(q.body, candidates);
                b.requirement = requirement;
                const matching = try lowered;
                const missing = try b.join(ref, candidates, try b.projectMentioned(ref, matching, q.body, b.ops.items[candidates].columns), true);
                // No counterexample means success, including an empty domain.
                return b.join(ref, input, try b.projectMentioned(ref, missing, f, input_cols), true);
            },
        }
    }

    /// `input` without the variables the relation being lowered no longer
    /// needs: neither its head nor an unfinished clause of its body's
    /// conjunction (`clauses`) mentions them. Dropping them removes the rows
    /// that differ only in them (`projectDistinct`), so what follows runs
    /// once per binding it reads, as when they were quantified in a
    /// relation of their own: the bindings of a call's `_` columns, or of a
    /// body inlined from such a relation (`optimize.zig`), would otherwise
    /// multiply the context of every later aggregate and its join back.
    /// Done before an aggregate only: a distinct projection bounds the joins
    /// evaluation may reorder (`operators.Graph.regionMember`), so between
    /// joins it would cost more than it saves.
    fn prune(b: *Builder, ref: Air.Ref, input: OpId, clauses: []const *const Core.Formula, done: []const bool) Error!OpId {
        const columns = b.ops.items[input].columns;
        var live: std.ArrayList(Column) = .empty;
        for (columns) |col| {
            const needed = std.mem.indexOfScalar(Air.Ref, b.head, col.variable) != null or for (clauses, done) |clause, finished| {
                if (!finished and b.mentions(clause, col.variable)) break true;
            } else false;
            if (needed) try live.append(b.gpa, col);
        }
        if (live.items.len == columns.len) return input;
        return b.projectDistinct(ref, input, live.items);
    }

    /// Whether the aggregate `reduce` reads variable `target` bound around
    /// it: in its input formula or its arguments (its results do not count).
    fn readsVariable(b: *const Builder, reduce: Core.Reduce, target: Air.Ref) bool {
        if (reduce.input) |r| if (b.mentions(r, target)) return true;
        for (reduce.aggregates) |agg| for (agg.arguments) |arg| {
            if (b.mentionsTerm(arg, target)) return true;
        };
        return false;
    }

    /// The stream a correlated aggregate over `input` is computed on: the
    /// distinct bindings of the variables of `input` it reads (its groups),
    /// without guards. The aggregate's value depends on nothing else, so it
    /// is computed once per group and joined back to `input`, which keeps
    /// the guards and the other columns; computed on `input` itself, it
    /// would be computed once per row of `input`, each time over every
    /// contribution of the row's group. A guard of `input` (e.g. a
    /// requirement's data assertion) does not change the contributions.
    /// A decision value it reads cannot group it (`SymbolicGroupingKey`
    /// below): then the whole stream, unguarded.
    fn outline(b: *Builder, ref: Air.Ref, input: OpId, reduce: Core.Reduce) Error!OpId {
        const op = b.ops.items[input];
        var columns: std.ArrayList(Column) = .empty;
        var indices: std.ArrayList(u32) = .empty;
        var symbolic = false;
        for (op.columns, 0..) |col, i| {
            if (!b.readsVariable(reduce, col.variable)) continue;
            symbolic = symbolic or col.symbolic;
            try columns.append(b.gpa, col);
            try indices.append(b.gpa, @intCast(i));
        }
        if (symbolic or columns.items.len == op.columns.len) {
            if (!op.guarded) return input;
            const all = try b.gpa.alloc(u32, op.columns.len);
            for (all, 0..) |*index, i| index.* = @intCast(i);
            return b.add(ref, op.columns, .{ .project = .{ .input = input, .indices = all, .unguard = true } });
        }
        return b.add(ref, columns.items, .{ .project = .{ .input = input, .indices = indices.items, .unguard = op.guarded, .distinct = true } });
    }

    /// The call an aggregate's input consists of, `r(args)` or
    /// `exists W { r(args) }`, where `r` is a relation of data and every
    /// argument a constant, a variable of `columns` (bound around the
    /// aggregate) or a variable of the aggregate's own that occurs once:
    /// the aggregates `lowerReduces` fuses. Null for any other aggregate.
    fn soleCall(b: *const Builder, f: *const Core.Formula, columns: []const Column) ?Core.Atom {
        const reduce = f.reduce;
        if (reduce.post != null or reduce.unbound.len != 0) return null;
        const input = reduce.input orelse return null;
        const atom = switch (input.*) {
            .atom => |atom| atom,
            .exists => |q| if (q.body.* == .atom) q.body.atom else return null,
            else => return null,
        };
        const relation = switch (atom.source) {
            .relation => |relation| relation,
            .external => return null,
        };
        if (b.guarded_relations[relation] or std.mem.indexOfScalar(bool, b.symbolic_columns[relation], true) != null) return null;
        for (atom.args, 0..) |arg, i| {
            if (b.air.instructions[arg].data == .constant or position(columns, arg) != null) continue;
            if (std.mem.indexOfScalar(Air.Ref, atom.args[0..i], arg) != null) return null;
        }
        return atom;
    }

    fn sameValue(x: types.Value, y: types.Value) bool {
        if (std.meta.activeTag(x) != std.meta.activeTag(y)) return false;
        return switch (x) {
            .string => |text| std.mem.eql(u8, text, y.string),
            inline else => |value, tag| value == @field(y, @tagName(tag)),
        };
    }

    /// Whether the aggregates of `first` and `other`, inputs `a` and
    /// `other_atom` (`soleCall`), read the same rows: the same relation with
    /// the same constants and variables of `columns` at the same positions,
    /// and the same variables of `columns` in all.
    fn sameRows(b: *const Builder, first: Core.Reduce, a: Core.Atom, other: Core.Reduce, other_atom: Core.Atom, columns: []const Column) bool {
        if (a.source.relation != other_atom.source.relation or a.args.len != other_atom.args.len) return false;
        for (a.args, other_atom.args) |x, y| {
            const x_constant = b.air.instructions[x].data == .constant;
            if (x_constant != (b.air.instructions[y].data == .constant)) return false;
            if (x_constant) {
                if (!sameValue(b.air.instructions[x].data.constant, b.air.instructions[y].data.constant)) return false;
                continue;
            }
            const outer = position(columns, x) != null;
            if (outer != (position(columns, y) != null)) return false;
            if (outer and x != y) return false;
        }
        for (columns) |col| if (b.readsVariable(first, col.variable) != b.readsVariable(other, col.variable)) return false;
        return true;
    }

    /// Lowers the aggregate `clauses[index]` with every unfinished sibling
    /// of its conjunction that reads the same rows (`sameRows`) and is ready,
    /// as one reduce over one input: its call, joined to the aggregates'
    /// groups (`outline`). Each sibling's own variables read the columns of
    /// the first's at the same positions. The siblings are marked done
    /// (`remaining` counts them); the caller marks `clauses[index]`.
    ///
    /// Each aggregate tells its contributions apart by its own `for`
    /// variables (`Reduce` deduplicates by them), and its rows are the
    /// call's rows projected on them, as before, so its value is unchanged.
    /// The reduce has no result for a group where any of its aggregates has
    /// none, as the conjunction of separate reduces has no row then. Only on
    /// a data stream: a guard or a decision value around it is left to
    /// `lowerInner`.
    fn lowerReduces(b: *Builder, index: usize, clauses: []const *const Core.Formula, done: []bool, remaining: *usize, input: OpId) Error!OpId {
        const clause = clauses[index];
        const columns = b.ops.items[input].columns;
        const plain = !b.ops.items[input].guarded and for (columns) |col| {
            if (col.symbolic) break false;
        } else true;
        const atom = (if (plain) b.soleCall(clause, columns) else null) orelse return b.lower(clause, input);
        var fused: std.ArrayList(usize) = .empty;
        try fused.append(b.scratch, index);
        for (clauses, done, 0..) |other, finished, j| {
            if (finished or j == index or other.* != .reduce) continue;
            const other_atom = b.soleCall(other, columns) orelse continue;
            if (!b.sameRows(clause.reduce, atom, other.reduce, other_atom, columns)) continue;
            if (!try b.ready(other, columns)) continue;
            try fused.append(b.scratch, j);
        }
        if (fused.items.len == 1) return b.lower(clause, input);
        const ref = clause.ref();
        var correlated = columns.len == 0;
        for (columns) |col| correlated = correlated or b.readsVariable(clause.reduce, col.variable);
        const base = if (!correlated)
            try b.add(ref, &.{}, .{ .scan = .{ .source = .unit } })
        else
            try b.outline(ref, input, clause.reduce);
        const width = b.ops.items[base].columns.len;
        var source = try b.join(ref, base, try b.scan(atom.ref, atom.source.relation, atom.args), false);
        // A sibling's own variables read the first's columns, so that every
        // aggregate tells its contributions apart by the same columns (a
        // key of the call shows them distinct to all, `Reduce.hashable`).
        var renames: std.ArrayList(Rename) = .empty;
        for (fused.items[1..]) |j| {
            const other = clauses[j].reduce;
            const other_atom = b.soleCall(clauses[j], columns).?;
            for (other_atom.args, atom.args) |arg, canonical| {
                if (std.mem.indexOfScalar(Air.Ref, other.locals, arg) != null) try renames.append(b.scratch, .{ .from = arg, .to = canonical });
            }
        }
        b.renames = renames.items;
        defer b.renames = &.{};
        var aggregates: std.ArrayList(Air.Aggregate) = .empty;
        for (fused.items) |j| try aggregates.appendSlice(b.scratch, clauses[j].reduce.aggregates);
        for (aggregates.items) |agg| for (agg.arguments) |arg| {
            source = try b.materialize(arg, source);
        };
        var result_columns: std.ArrayList(Column) = .empty;
        try result_columns.appendSlice(b.gpa, b.ops.items[base].columns);
        const lowered = try b.gpa.alloc(Operator.Reduce.Aggregate, aggregates.items.len);
        for (aggregates.items, lowered) |agg, *dest| {
            const args = try b.gpa.alloc(Scalar, agg.arguments.len);
            for (agg.arguments, args) |arg, *value| value.* = try b.scalar(arg, source);
            dest.* = .{
                .kind = agg.kind,
                .arguments = args,
                .type = b.air.instructions[agg.result].result_kind.scalar,
                .parameter = if (agg.parameter) |p| try b.copyValue(p) else null,
                .default = if (agg.default) |d| try b.copyValue(d) else null,
            };
            try result_columns.append(b.gpa, b.variable(agg.result));
        }
        // The base's columns come first in the join.
        const groups = try b.gpa.alloc(u32, width);
        for (groups, 0..) |*group, i| group.* = @intCast(i);
        const reduced = try b.add(ref, result_columns.items, .{ .reduce = .{
            .input = source,
            .groups = groups,
            .aggregates = lowered,
            .domain = if (correlated) base else null,
        } });
        const result = try b.join(ref, input, reduced, false);
        if (!correlated and result != reduced) b.ops.items[result].data.join.provisional = .{ .start = base, .end = reduced + 1 };
        for (fused.items[1..]) |j| done[j] = true;
        remaining.* -= fused.items.len - 1;
        return result;
    }

    /// Whether formula `f` only tests rows of `columns`: `and` and `or` of
    /// comparisons whose sides are data columns of `columns` or constants.
    /// It binds nothing and computes nothing that may lack a result, so
    /// testing each row once (`Operator.Select`) has the rows of lowering it
    /// clause by clause, union for `or`.
    fn testable(b: *const Builder, f: *const Core.Formula, columns: []const Column) bool {
        return switch (f.*) {
            .disj => |pair| b.testable(pair.lhs, columns) and b.testable(pair.rhs, columns),
            .conj => |c| c.items.len != 0 and for (c.items) |item| {
                if (!b.testable(item, columns)) break false;
            } else true,
            .cmp, .bind => switch (b.air.instructions[f.ref()].data) {
                .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |pair| b.testOperand(pair.lhs, columns) and b.testOperand(pair.rhs, columns),
                else => false,
            },
            else => false,
        };
    }

    fn testOperand(b: *const Builder, ref: Air.Ref, columns: []const Column) bool {
        return switch (b.air.instructions[ref].data) {
            .constant => true,
            .arg, .variable => if (position(columns, ref)) |index| !columns[index].symbolic else false,
            else => false,
        };
    }

    /// Appends formula `f` (`testable` over `input`) in postfix to `out`.
    fn lowerTest(b: *Builder, f: *const Core.Formula, input: OpId, out: *std.ArrayList(Operator.Test)) Error!void {
        switch (f.*) {
            .disj => |pair| {
                try b.lowerTest(pair.lhs, input, out);
                try b.lowerTest(pair.rhs, input, out);
                try out.append(b.gpa, .{ .any = 2 });
            },
            .conj => |c| {
                for (c.items) |item| try b.lowerTest(item, input, out);
                if (c.items.len > 1) try out.append(b.gpa, .{ .all = @intCast(c.items.len) });
            },
            .cmp, .bind => switch (b.air.instructions[f.ref()].data) {
                .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |pair, tag| try out.append(b.gpa, .{ .compare = .{
                    .op = switch (tag) {
                        .equal => .equal,
                        .not_equal => .not_equal,
                        .less => .less,
                        .less_equal => .less_equal,
                        .greater => .greater,
                        .greater_equal => .greater_equal,
                        else => unreachable,
                    },
                    .lhs = try b.scalar(pair.lhs, input),
                    .rhs = try b.scalar(pair.rhs, input),
                } }),
                else => unreachable,
            },
            else => unreachable,
        }
    }

    /// Lower the AIR comparison `ref` (a test, a definition, or a decision
    /// bound): a definition extends its variable once the other side is
    /// bound.
    fn lowerComparison(b: *Builder, f: *const Core.Formula, input: OpId) Error!OpId {
        const ref = f.ref();
        const input_cols = b.ops.items[input].columns;
        switch (b.air.instructions[ref].data) {
            .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |pair, tag| {
                var current = input;
                if (b.valueReady(pair.lhs, input_cols)) current = try b.materialize(pair.lhs, current);
                if (b.valueReady(pair.rhs, input_cols)) current = try b.materialize(pair.rhs, current);
                const current_cols = b.ops.items[current].columns;
                if (tag == .equal) {
                    const l_bound = b.valueReady(pair.lhs, input_cols);
                    const r_bound = b.valueReady(pair.rhs, input_cols);
                    if (!l_bound or !r_bound) {
                        if (!l_bound and !r_bound) return b.fail(error.UnplannablePredicate, ref, "neither side of this equality is bound; bind one side with a data call or range", .{});
                        const target = if (l_bound) pair.rhs else pair.lhs;
                        if (b.isExpression(target)) return b.fail(error.UnplannablePredicate, ref, "an equality can bind a variable, not solve for one inside an expression; isolate the unbound variable on one side", .{});
                        const source = if (l_bound) pair.lhs else pair.rhs;
                        // A test never defines (`Core`), except as a candidate
                        // that the test itself then checks (`generate`).
                        assert(f.* != .cmp or b.generating);
                        const columns = try b.gpa.alloc(Column, current_cols.len + 1);
                        @memcpy(columns[0..current_cols.len], current_cols);
                        columns[current_cols.len] = b.variable(target);
                        return b.add(ref, columns, .{ .extend = .{ .input = current, .value = try b.scalar(source, current) } });
                    }
                }
                const op: Comparison = switch (tag) {
                    .equal => .equal,
                    .not_equal => .not_equal,
                    .less => .less,
                    .less_equal => .less_equal,
                    .greater => .greater,
                    .greater_equal => .greater_equal,
                    else => unreachable,
                };
                const comparison: Operator.Filter = .{ .input = current, .op = op, .lhs = try b.scalar(pair.lhs, current), .rhs = try b.scalar(pair.rhs, current) };
                const symbolic = b.symbolicScalar(current, comparison.lhs) or b.symbolicScalar(current, comparison.rhs);
                // A requirement asserts its comparisons on data (a false one is a
                // false instance), except those among keys and constants: they
                // filter, and an instance left without a row is false too.
                const asserts = b.requirement and !b.keysOnly(ref);
                return b.add(ref, current_cols, if (symbolic or asserts) .{ .guard = comparison } else .{ .filter = comparison });
            },
            else => unreachable,
        }
    }

    fn boundValue(b: *const Builder, ref: Air.Ref, bound: RefMask) bool {
        return Air.valueKnown(b.air.instructions, ref, bound);
    }

    /// `generate` implements Formula.candidates exactly for data calls
    /// independent of the new binding, with negations omitted. Don't run
    /// dependent calls or other computed values ahead of their definitions.
    fn candidateCalls(b: *const Builder, f: *const Core.Formula, target: Air.Ref) bool {
        return switch (f.*) {
            .tt, .neg, .forall, .cmp => true,
            .atom => |atom| switch (atom.source) {
                .external => false,
                .relation => |id| !b.mentions(f, target) and b.air.relations[id].kind == .relation and
                    !b.air.relations[id].metadata.properties.reads_decisions and !b.air.relations[id].metadata.properties.requires_binding,
            },
            .conj => |c| for (c.items) |item| {
                if (!b.candidateCalls(item, target)) break false;
            } else true,
            .disj => |pair| b.candidateCalls(pair.lhs, target) and b.candidateCalls(pair.rhs, target),
            .exists => |q| b.candidateCalls(q.body, target),
            else => false,
        };
    }

    /// Finite candidate-domain generation, NOT the truth of the predicate.
    /// Drop negative conditions and comparisons that cannot bind a value. This
    /// is a superset of the satisfying assignments; lower() subsequently checks
    /// the entire predicate against the generated bindings. In particular, OR
    /// may project partial branch bindings here, but never in final evaluation.
    fn generate(b: *Builder, f: *const Core.Formula, input: OpId) Error!OpId {
        return b.generateMode(f, input, false);
    }

    fn generateMode(b: *Builder, f: *const Core.Formula, input: OpId, calls_only: bool) Error!OpId {
        const ref = f.ref();
        if (calls_only and f.* == .cmp) return input;
        switch (f.*) {
            .atom => |atom| return b.join(ref, input, switch (atom.source) {
                .relation => |relation| try b.scan(ref, relation, atom.args),
                .external => try b.external(ref),
            }, false),
            .tt => return input,
            // A reduce has a result for every binding of its groups, so its
            // own rows are not all the candidates.
            .reduce => |reduce| {
                const columns = b.ops.items[input].columns;
                if (!boundAll(columns, reduce.groups)) return input;
                return if (try b.ready(f, columns)) b.lower(f, input) else input;
            },
            .cmp, .bind, .bound => switch (b.air.instructions[ref].data) {
                .equal => |pair| {
                    const cols = b.ops.items[input].columns;
                    const l = b.valueReady(pair.lhs, cols);
                    const r = b.valueReady(pair.rhs, cols);
                    if (l != r and !b.isExpression(if (l) pair.rhs else pair.lhs)) {
                        const generating = b.generating;
                        b.generating = true;
                        defer b.generating = generating;
                        return b.lower(f, input);
                    }
                    return input;
                },
                else => return input,
            },
            // Calls to a fixed point, then computed values (as in `lower`).
            .conj => |c| {
                var current = input;
                if (calls_only) {
                    for (c.items) |item| current = try b.generateMode(item, current, true);
                    return current;
                }
                // A child reaches its own fixed point. Only revisit it when
                // a sibling supplies an input it mentions. Re-emitting every
                // nested existential on every pass grows the plan exponentially.
                const seen = try b.scratch.alloc(?usize, c.items.len);
                defer b.scratch.free(seen);
                @memset(seen, null);
                var comparisons = false;
                while (true) {
                    const width = b.ops.items[current].columns.len;
                    for (c.items, seen) |item, *previous| {
                        if (isComparison(item) != comparisons) continue;
                        if (previous.*) |start| {
                            if (item.* == .atom) continue;
                            for (b.ops.items[current].columns[start..]) |col| {
                                if (b.mentions(item, col.variable)) break;
                            } else continue;
                        }
                        current = try b.generate(item, current);
                        previous.* = b.ops.items[current].columns.len;
                    }
                    if (b.ops.items[current].columns.len != width) {
                        comparisons = false;
                    } else if (comparisons) return current else comparisons = true;
                }
            },
            .disj => |pair| {
                const left = try b.generateMode(pair.lhs, input, calls_only);
                const right = try b.generateMode(pair.rhs, input, calls_only);
                var common: std.ArrayList(Column) = .empty;
                for (b.ops.items[left].columns) |col| {
                    if (position(b.ops.items[right].columns, col.variable)) |index| {
                        var unified = col;
                        unified.symbolic = unified.symbolic or b.ops.items[right].columns[index].symbolic;
                        try common.append(b.gpa, unified);
                    }
                }
                const l = try b.project(ref, left, common.items);
                const r = try b.project(ref, right, common.items);
                return b.add(ref, common.items, .{ .union_set = .{ .left = l, .right = r } });
            },
            .exists => |q| {
                const body = try b.generateMode(q.body, input, calls_only);
                var columns: std.ArrayList(Column) = .empty;
                for (b.ops.items[body].columns) |col| {
                    if (std.mem.indexOfScalar(Air.Ref, q.variables, col.variable) == null) try columns.append(b.gpa, col);
                }
                return b.projectDistinct(ref, body, columns.items);
            },
            .neg, .forall => return input,
            .ff => unreachable,
        }
    }

    fn pushValueGuards(b: *Builder, clause: *const Core.Formula, clauses: []const *const Core.Formula, done: []bool, remaining: *usize, columns: []const Column) Allocator.Error!*const Core.Formula {
        var guards: std.ArrayList(*const Core.Formula) = .empty;
        for (clauses, done) |guard, *finished| {
            if (finished.* or guard == clause or !b.air.instructions[guard.ref()].value_guard) continue;
            if (try b.ready(guard, columns)) continue;
            const bound = try RefMask.init(b.scratch, b.definition_start, b.definition_end);
            defer bound.deinit(b.scratch);
            for (columns) |col| bound.set(col.variable, true);
            if (!try b.bindings(clause, bound) or !try b.freeBound(guard, bound)) continue;
            try guards.append(b.scratch, guard);
            finished.* = true;
        }
        if (guards.items.len == 0) return clause;
        remaining.* -= guards.items.len;
        // Private variables are fresh. G and (exists x. P) is
        // exists x. (G and P), and G distributes over both arms of or.
        const result = try b.scratch.create(Core.Formula);
        result.* = clause.*;
        switch (result.*) {
            .exists => |*q| q.body = try b.withGuards(guards.items, q.body),
            .disj => |*pair| {
                pair.lhs = try b.withGuards(guards.items, pair.lhs);
                pair.rhs = try b.withGuards(guards.items, pair.rhs);
            },
            else => unreachable,
        }
        return result;
    }

    fn withGuards(b: *Builder, guards: []const *const Core.Formula, body: *const Core.Formula) Allocator.Error!*const Core.Formula {
        const parts = if (body.* == .conj) body.conj.items else &[_]*const Core.Formula{body};
        const items = try b.scratch.alloc(*const Core.Formula, guards.len + parts.len);
        @memcpy(items[0..guards.len], guards);
        @memcpy(items[guards.len..], parts);
        const result = try b.scratch.create(Core.Formula);
        result.* = .{ .conj = .{ .ref = body.ref(), .items = items } };
        return result;
    }

    /// Whether the value `ref` mentions variable `target`.
    fn mentionsTerm(b: *const Builder, ref: Air.Ref, target: Air.Ref) bool {
        if (ref == target) return true;
        return switch (b.air.instructions[ref].data) {
            .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .add, .subtract, .multiply, .divide, .remainder => |pair| b.mentionsTerm(pair.lhs, target) or b.mentionsTerm(pair.rhs, target),
            .math => |math| b.mentionsTerm(math.input, target),
            .convert => |convert| b.mentionsTerm(convert.input, target),
            .builtin => |f| for (f.inputs) |input| {
                if (b.mentionsTerm(input, target)) break true;
            } else false,
            .string_match => |m| b.mentionsTerm(m.lhs, target) or b.mentionsTerm(m.rhs, target),
            else => false,
        };
    }

    /// For a pending clause `x = e` of a conjunction (index `index` of
    /// `clauses`): the index of a pending call that takes `x`, when `e` is
    /// computable from `columns` and `x` is not, so the call is looked up by
    /// the value of `e` (`lowerKeyedEquality`) rather than scanned whole
    /// and filtered, a product with what `columns` hold. Only where nothing
    /// else pending reads `x` but definitions from it: a filter on `x` would
    /// otherwise discard rows before `e` is reached. Not for floats, whose
    /// equality (`-0.0 = 0.0`) is not that of keys.
    fn keyedEquality(b: *Builder, index: usize, clauses: []const *const Core.Formula, done: []const bool, columns: []const Column) Allocator.Error!?usize {
        const clause = clauses[index];
        if (clause.* != .cmp) return null;
        const pair = switch (b.air.instructions[clause.ref()].data) {
            .equal => |pair| pair,
            else => return null,
        };
        for ([_][2]Air.Ref{ .{ pair.lhs, pair.rhs }, .{ pair.rhs, pair.lhs } }) |sides| {
            const x = sides[0];
            const value = sides[1];
            switch (b.air.instructions[x].data) {
                .arg, .variable => {},
                else => continue,
            }
            if (position(columns, x) != null or b.mentionsTerm(value, x) or !b.valueReady(value, columns)) continue;
            if (b.variable(x).type.isFloat()) continue;
            var call: ?usize = null;
            const clean = for (clauses, done, 0..) |other, finished, j| {
                if (finished or j == index or !b.mentions(other, x)) continue;
                if (other.* == .atom and other.atom.source == .relation and call == null) {
                    call = j;
                    continue;
                }
                if (other.* == .bind and other.bind.variable != x) continue;
                break false;
            } else true;
            if (clean) if (call) |j| return j;
        }
        return null;
    }

    /// Whether the call `clauses[index]` waits for a pending equality `x =
    /// e` on one of its arguments, whose value its other arguments do not
    /// feed: once `e` is computable, the call is looked up by it
    /// (`keyedEquality`).
    fn awaitsEquality(b: *Builder, index: usize, clauses: []const *const Core.Formula, done: []const bool, columns: []const Column) Allocator.Error!bool {
        const call = clauses[index];
        if (call.* != .atom or call.atom.source != .relation) return false;
        for (clauses, done, 0..) |other, finished, j| {
            if (finished or j == index or other.* != .cmp) continue;
            const pair = switch (b.air.instructions[other.ref()].data) {
                .equal => |pair| pair,
                else => continue,
            };
            for ([_][2]Air.Ref{ .{ pair.lhs, pair.rhs }, .{ pair.rhs, pair.lhs } }) |sides| {
                const x = sides[0];
                switch (b.air.instructions[x].data) {
                    .arg, .variable => {},
                    else => continue,
                }
                if (position(columns, x) != null or b.mentionsTerm(sides[1], x)) continue;
                if (b.variable(x).type.isFloat()) continue;
                if (std.mem.indexOfScalar(Air.Ref, call.atom.args, x) == null) continue;
                const fed = for (call.atom.args) |arg| {
                    if (arg != x and position(columns, arg) == null and b.mentionsTerm(sides[1], arg)) break true;
                } else false;
                if (!fed) return true;
            }
        }
        return false;
    }

    /// `x = e` and a call taking `x` (`keyedEquality`): the input while the
    /// call has a row, then `x` computed from `e`, then the call joined on
    /// `x`. The rows of the call filtered by `x = e`, and `e` is reached for
    /// the same input rows as when the call's rows are scanned first: all
    /// of them, when the call has a row.
    fn lowerKeyedEquality(b: *Builder, equality: *const Core.Formula, call: *const Core.Formula, input: OpId) Error!OpId {
        const ref = equality.ref();
        const pair = b.air.instructions[ref].data.equal;
        const columns = b.ops.items[input].columns;
        const x = if (position(columns, pair.lhs) == null and b.valueReady(pair.rhs, columns)) pair.lhs else pair.rhs;
        const value = if (x == pair.lhs) pair.rhs else pair.lhs;
        // `input` while the call has a row: `none` (one row exactly when
        // the call has none) removed from it, both anti-joins on no
        // columns, so the input is not multiplied by the call's rows.
        const rows = try b.project(call.ref(), try b.scan(call.ref(), call.atom.source.relation, call.atom.args), &.{});
        const unit = try b.add(ref, &.{}, .{ .scan = .{ .source = .unit } });
        const none = try b.join(ref, unit, rows, true);
        var current = try b.join(ref, input, none, true);
        current = try b.materialize(value, current);
        const source = b.ops.items[current].columns;
        const extended = try b.gpa.alloc(Column, source.len + 1);
        @memcpy(extended[0..source.len], source);
        extended[source.len] = b.variable(x);
        current = try b.add(ref, extended, .{ .extend = .{ .input = current, .value = try b.scalar(value, current) } });
        return b.lower(call, current);
    }

    /// Whether formula `f` mentions variable `target`.
    fn mentions(b: *const Builder, f: *const Core.Formula, target: Air.Ref) bool {
        return switch (f.*) {
            .atom => |atom| std.mem.indexOfScalar(Air.Ref, atom.args, target) != null,
            .cmp, .bind, .bound => b.mentionsTerm(f.ref(), target),
            .conj => |c| for (c.items) |item| {
                if (b.mentions(item, target)) break true;
            } else false,
            .disj => |pair| b.mentions(pair.lhs, target) or b.mentions(pair.rhs, target),
            .neg => |n| b.mentions(n.inner, target),
            .exists => |q| b.mentions(q.body, target),
            .forall => |q| b.mentions(q.body, target),
            .reduce => |r| blk: {
                if (r.input) |input| if (b.mentions(input, target)) break :blk true;
                if (r.post) |post| if (b.mentions(post, target)) break :blk true;
                for (r.aggregates) |agg| {
                    if (agg.result == target) break :blk true;
                    for (agg.arguments) |arg| if (b.mentionsTerm(arg, target)) break :blk true;
                }
                break :blk false;
            },
            .tt, .ff => false,
        };
    }

    /// Whether `clause` is an equality binding a variable, unbound in
    /// `columns`, that an unfinished sibling call binds as a decision value
    /// (of a `choose` or of a relation derived from one), or that an unfinished
    /// decision clause mentions (e.g. as an aggregate of decisions).
    /// Candidate generation can bind an equality inside an existential
    /// conjunction, too. Its free variables must wait for the same sibling
    /// decisions as a top-level comparison. Keep the outer clause identity
    /// so its own calls never count as siblings.
    fn awaitsDecision(b: *Builder, clause: *const Core.Formula, f: *const Core.Formula, columns: []const Column, clauses: []const *const Core.Formula, done: []const bool) bool {
        switch (f.*) {
            .exists => |q| return b.awaitsDecision(clause, q.body, columns, clauses, done),
            .conj => |c| return for (c.items) |item| {
                if (b.awaitsDecision(clause, item, columns, clauses, done)) break true;
            } else false,
            .cmp, .bind, .bound => {},
            else => return false,
        }
        const pair = switch (b.air.instructions[f.ref()].data) {
            .equal => |pair| pair,
            else => return false,
        };
        for ([_]Air.Ref{ pair.lhs, pair.rhs }) |side| {
            switch (b.air.instructions[side].data) {
                .arg, .variable => {},
                else => continue,
            }
            if (position(columns, side) != null) continue;
            for (clauses, done) |other, finished| {
                if (finished or other == clause) continue;
                const call = switch (other.*) {
                    .atom => |atom| switch (atom.source) {
                        .relation => |relation| .{ .relation = relation, .arguments = atom.args },
                        .external => null,
                    },
                    else => null,
                } orelse {
                    if (b.decisionClause(other, columns) and b.mentions(other, side)) return true;
                    continue;
                };
                for (call.arguments, b.symbolic_columns[call.relation]) |arg, symbolic| {
                    if (symbolic and arg == side) return true;
                }
            }
        }
        return false;
    }

    const ClausePass = enum { data, assertions, partial, decisions, relaxed };

    /// Mutually correlated clauses can supply candidates before any one
    /// clause is evaluable. Try calls before computed values (`guardOf` in
    /// `semantics/Mica/Syntax.lean`). No predicate is discharged here:
    /// progress means binding at least one new column.
    fn generateCandidates(b: *Builder, ref: Air.Ref, input: OpId, clauses: []const *const Core.Formula, done: []const bool) Error!OpId {
        var current = input;
        const width = b.ops.items[input].columns.len;
        for ([_]bool{ false, true }) |comparisons| {
            for (clauses, done) |clause, finished| {
                if (!finished and isComparison(clause) == comparisons) current = try b.generate(clause, current);
            }
            if (b.ops.items[current].columns.len != width) return current;
        }
        return b.fail(error.UnplannablePredicate, ref, "no evaluation order binds every variable of this conjunction; a variable constrained only by comparisons needs a data call, range, or equality", .{});
    }

    /// Whether `clause` holds a reduce with a group neither bound yet nor
    /// bound by the clause itself. A group is bound outside the reduce
    /// (analysis rejects it otherwise), maybe only after several other
    /// clauses have run, so the reduce waits for it: run first, it would
    /// take its groups from its own rows and lose the empty ones.
    fn unanchors(b: *Builder, clause: *const Core.Formula, columns: []const Column) Allocator.Error!bool {
        var groups: std.ArrayList(Air.Ref) = .empty;
        defer groups.deinit(b.scratch);
        try b.reduceGroups(clause, &groups);
        for (groups.items) |group| {
            if (position(columns, group) != null) continue;
            // A group the clause binds itself, by a call beside its reduce,
            // is anchored inside the clause.
            if (callsWith(clause, group)) continue;
            return true;
        }
        return false;
    }

    /// Whether a positive call of a relation in the conjunctions and `exists`
    /// of `f` (not inside a reduce) passes `target`.
    fn callsWith(f: *const Core.Formula, target: Air.Ref) bool {
        return switch (f.*) {
            .atom => |atom| atom.source == .relation and std.mem.indexOfScalar(Air.Ref, atom.args, target) != null,
            .exists => |q| callsWith(q.body, target),
            .conj => |c| for (c.items) |item| {
                if (callsWith(item, target)) break true;
            } else false,
            else => false,
        };
    }

    fn reduceGroups(b: *Builder, f: *const Core.Formula, out: *std.ArrayList(Air.Ref)) Allocator.Error!void {
        switch (f.*) {
            .reduce => |reduce| try out.appendSlice(b.scratch, reduce.groups),
            .exists => |q| try b.reduceGroups(q.body, out),
            .conj => |c| for (c.items) |item| try b.reduceGroups(item, out),
            else => {},
        }
    }

    fn ready(b: *Builder, f: *const Core.Formula, columns: []const Column) Allocator.Error!bool {
        const bound = try RefMask.init(b.scratch, b.definition_start, b.definition_end);
        defer bound.deinit(b.scratch);
        for (columns) |col| bound.set(col.variable, true);
        return b.bindings(f, bound);
    }

    /// Compute a schedulable predicate's output bindings. Callers use a scratch
    /// copy: a false result must not export partial bindings to other clauses.
    fn bindings(b: *Builder, f: *const Core.Formula, bound: RefMask) Allocator.Error!bool {
        switch (f.*) {
            .tt => return true,
            .atom => |atom| {
                for (atom.args) |arg| if (b.air.instructions[arg].data != .constant) {
                    bound.set(arg, true);
                };
                return true;
            },
            .reduce => |reduce| {
                // As in lowering, the outer scope must supply the groups.
                // Trying the input first can make an enclosing `exists`
                // appear ready by binding a group from its contributions.
                for (reduce.groups) |group| if (!bound.get(group)) return false;
                if (reduce.input) |input| if (!try b.bindings(input, bound)) return false;
                for (reduce.aggregates) |agg| for (agg.arguments) |arg| {
                    if (!b.boundValue(arg, bound)) return false;
                };
                for (reduce.locals) |local| bound.set(local, false);
                for (reduce.aggregates) |agg| bound.set(agg.result, true);
                return if (reduce.post) |post| b.bindings(post, bound) else true;
            },
            // Elaboration makes `x = e` a test (`cmp`) when a call in its scope
            // binds `x`: it runs once both sides are bound. Defining `x` by it
            // would bind a variable an aggregate passes to that call, and so
            // anchor groups (zero counts and sums) the call does not have
            // (`semantics/Mica/Syntax.lean`, binding vs. testing).
            .cmp => |c| return b.boundValue(c.lhs, bound) and b.boundValue(c.rhs, bound),
            .bind, .bound => switch (b.air.instructions[f.ref()].data) {
                .equal => |pair| {
                    if (!b.boundValue(pair.lhs, bound) and !b.boundValue(pair.rhs, bound)) return false;
                    if (b.isExpression(pair.lhs) and !b.boundValue(pair.lhs, bound)) return false;
                    if (b.isExpression(pair.rhs) and !b.boundValue(pair.rhs, bound)) return false;
                    if (b.air.instructions[pair.lhs].data != .constant) bound.set(pair.lhs, true);
                    if (b.air.instructions[pair.rhs].data != .constant) bound.set(pair.rhs, true);
                    return true;
                },
                .not_equal, .less, .less_equal, .greater, .greater_equal => |pair| return b.boundValue(pair.lhs, bound) and b.boundValue(pair.rhs, bound),
                else => unreachable,
            },
            .conj => |conj| {
                const clauses = conj.items;
                const done = try b.scratch.alloc(bool, clauses.len);
                defer b.scratch.free(done);
                @memset(done, false);
                const trial = try bound.copy(b.scratch);
                defer trial.deinit(b.scratch);
                var remaining = done.len;
                while (remaining != 0) {
                    const previous = remaining;
                    for (clauses, done) |clause, *finished| {
                        if (finished.*) continue;
                        trial.assign(bound);
                        if (try b.bindings(clause, trial)) {
                            bound.assign(trial);
                            finished.* = true;
                            remaining -= 1;
                        }
                    }
                    if (remaining == previous) {
                        var changed = false;
                        for (clauses, done) |clause, finished| {
                            if (!finished) changed = (try b.candidateBindings(clause, bound)) or changed;
                        }
                        if (!changed) return false;
                    }
                }
                return true;
            },
            .disj => |pair| {
                const left = try bound.copy(b.scratch);
                defer left.deinit(b.scratch);
                const right = try bound.copy(b.scratch);
                defer right.deinit(b.scratch);
                if (!try b.bindings(pair.lhs, left) or !try b.bindings(pair.rhs, right)) return false;
                left.intersect(right);
                bound.assign(left);
                // Do not discard a partially bound free variable from one OR
                // branch: a later join must still enforce that branch's value.
                return b.freeBound(f, bound);
            },
            .exists => |q| {
                if (!try b.bindings(q.body, bound)) return false;
                for (q.variables) |local| {
                    if (!bound.get(local) and q.body.* != .reduce) return false;
                    bound.set(local, false);
                }
                return true;
            },
            .neg, .forall => return b.freeBound(f, bound),
            .ff => unreachable,
        }
    }

    /// Whether every free variable of `f` is bound in `bound`.
    fn freeBound(b: *Builder, f: *const Core.Formula, bound: RefMask) Allocator.Error!bool {
        return switch (f.*) {
            .tt => true,
            .atom => |atom| blk: {
                for (atom.args) |arg| if (!b.boundValue(arg, bound)) break :blk false;
                break :blk true;
            },
            .reduce => |reduce| blk: {
                for (reduce.groups) |group| if (!bound.get(group)) break :blk false;
                for (reduce.aggregates) |agg| if (!bound.get(agg.result)) break :blk false;
                break :blk true;
            },
            .cmp, .bind, .bound => b.boundValue(f.ref(), bound),
            .conj => |c| blk: {
                for (c.items) |item| if (!try b.freeBound(item, bound)) break :blk false;
                break :blk true;
            },
            .disj => |pair| (try b.freeBound(pair.lhs, bound)) and (try b.freeBound(pair.rhs, bound)),
            .neg => |n| b.freeBound(n.inner, bound),
            .exists => |q| blk: {
                const inner = try bound.copy(b.scratch);
                defer inner.deinit(b.scratch);
                for (q.variables) |local| inner.set(local, true);
                break :blk try b.freeBound(q.body, inner);
            },
            .forall => |q| blk: {
                const inner = try bound.copy(b.scratch);
                defer inner.deinit(b.scratch);
                inner.set(q.variable, true);
                break :blk try b.freeBound(q.body, inner);
            },
            .ff => unreachable,
        };
    }

    /// Binding-only counterpart of generate(), used before emitting operators.
    fn candidateBindings(b: *Builder, f: *const Core.Formula, bound: RefMask) Allocator.Error!bool {
        var changed = false;
        switch (f.*) {
            .atom => |atom| for (atom.args) |arg| {
                if (b.air.instructions[arg].data != .constant and !bound.get(arg)) {
                    bound.set(arg, true);
                    changed = true;
                }
            },
            .cmp, .bind, .bound => switch (b.air.instructions[f.ref()].data) {
                .equal => |pair| {
                    if (!b.boundValue(pair.lhs, bound) and !b.boundValue(pair.rhs, bound)) return false;
                    for ([_]Air.Ref{ pair.lhs, pair.rhs }) |arg| {
                        if (b.air.instructions[arg].data != .constant and !bound.get(arg)) {
                            bound.set(arg, true);
                            changed = true;
                        }
                    }
                },
                else => {},
            },
            .conj => |c| {
                while (true) {
                    var any = false;
                    for (c.items) |item| any = (try b.candidateBindings(item, bound)) or any;
                    if (!any) break;
                    changed = true;
                }
            },
            .disj => |pair| {
                const left = try bound.copy(b.scratch);
                defer left.deinit(b.scratch);
                const right = try bound.copy(b.scratch);
                defer right.deinit(b.scratch);
                _ = try b.candidateBindings(pair.lhs, left);
                _ = try b.candidateBindings(pair.rhs, right);
                left.intersect(right);
                changed = bound.merge(left) or changed;
            },
            .exists => |q| {
                const inner = try bound.copy(b.scratch);
                defer inner.deinit(b.scratch);
                _ = try b.candidateBindings(q.body, inner);
                for (q.variables) |local| inner.set(local, false);
                changed = bound.merge(inner) or changed;
            },
            else => {},
        }
        return changed;
    }

    fn schedule(b: *Builder) Allocator.Error![]Stage {
        const status = progress.start("Scheduling dependencies", 0);
        defer status.end();
        const block = profile.beginBlock("plan.schedule");
        defer profile.endBlock(block);
        // The relations each relation's rules scan: the plan's own
        // dependencies, which are the program's calls the planner kept.
        var edges: std.ArrayList(Calls.Edge) = .empty;
        for (b.rules.items) |rule| for (b.ops.items[rule.start..rule.end]) |op| {
            if (op.kind() == .scan) try edges.append(b.scratch, .{ .from = rule.target, .to = op.data.scan.source.relation });
        };
        const scans: Calls.Graph = try .init(b.scratch, b.air.relations.len, edges.items, false);
        const graph = try Calls.components(b.scratch, scans);
        // Assign each rule once, preserving source order within each SCC.
        const rules_by_scc = try b.scratch.alloc(std.ArrayList(RuleId), graph.members.len);
        for (rules_by_scc) |*rules| rules.* = .empty;
        for (b.rules.items, 0..) |rule, rule_index| {
            try rules_by_scc[graph.of[rule.target]].append(b.scratch, @intCast(rule_index));
        }
        const stages = try b.gpa.alloc(Stage, graph.members.len);
        for (graph.members, stages, 0..) |members, *stage, component| {
            const rules = rules_by_scc[component].items;
            var iterations: std.ArrayList(Iteration) = .empty;
            var recursive = members.len > 1;
            for (members) |id| for (scans.get(id)) |dep| {
                if (id == dep) recursive = true;
            };
            for (rules) |rule_id| {
                if (!recursive) continue;
                const rule = b.rules.items[rule_id];
                var local_scans: std.ArrayList(OpId) = .empty;
                var delta_safe = true;
                for (b.ops.items[rule.start..rule.end], rule.start..) |op, id| {
                    if (op.kind() != .scan or graph.of[op.data.scan.source.relation] != component) continue;
                    try local_scans.append(b.gpa, @intCast(id));
                    delta_safe = delta_safe and op.data.scan.delta_eligible;
                }
                if (local_scans.items.len == 0) continue; // Seed-only rule.
                if (delta_safe) {
                    for (local_scans.items) |scan_id| try iterations.append(b.gpa, .{ .rule = rule_id, .delta_scan = scan_id });
                } else try iterations.append(b.gpa, .{ .rule = rule_id, .delta_scan = null });
            }
            stage.* = .{ .relations = try b.gpa.dupe(RelationId, members), .initial_rules = try b.gpa.dupe(RuleId, rules), .recursive = recursive, .iterations = iterations.items };
        }
        return stages;
    }
};

/// Stable text format: @N is a relation, %N an operator, $N a logical variable,
/// and cN a positional column. Join keys use left-column=right-column pairs.
pub fn render(plan: *const Plan, w: *std.Io.Writer) std.Io.Writer.Error!void {
    for (plan.stages, 0..) |stage, stage_index| {
        try w.print("stage {d} ({s}{s}):", .{ stage_index, if (stage.recursive) "fixpoint" else "once", if (stage.round) ", each round" else "" });
        for (stage.relations) |id| try w.print(" @{d}:{s}", .{ id, plan.relations[id].name });
        try w.writeByte('\n');
        for (stage.initial_rules) |id| {
            const rule = plan.rules[id];
            try w.print("  rule {d}:\n", .{id});
            for (plan.graph.operators[rule.start..rule.end], rule.start..) |op, op_id| {
                try w.print("    %{d} = {s}(", .{ op_id, @tagName(op.kind()) });
                switch (op.data) {
                    .scan => |scan| switch (scan.source) {
                        .external => |source| {
                            try std.json.Stringify.encodeJsonString(source.table, .{}, w);
                            try w.print("/{d}", .{source.width});
                            for (source.columns, scan.arguments) |column, arg| {
                                try w.print("; {d}=", .{column});
                                switch (arg) {
                                    .column => |index| try w.print("c{d}", .{index}),
                                    .constant => |value| try renderValue(w, value),
                                }
                            }
                        },
                        .unit, .empty => {},
                        .range => |data| {
                            try renderValue(w, data.start);
                            try w.writeAll("..");
                            try renderValue(w, data.end);
                        },
                        .literals => |data| {
                            for (0..data.row_count) |row| {
                                if (row != 0) try w.writeAll(", ");
                                try w.writeByte('[');
                                for (data.values[row * op.columns.len ..][0..op.columns.len], 0..) |value, col| {
                                    if (col != 0) try w.writeAll(", ");
                                    try renderValue(w, value);
                                }
                                try w.writeByte(']');
                            }
                        },
                        .relation => |relation| {
                            try w.print("@{d}:{s}; [", .{ relation, plan.relations[relation].name });
                            for (scan.arguments, 0..) |arg, i| {
                                if (i != 0) try w.writeAll(", ");
                                switch (arg) {
                                    .column => |index| try w.print("c{d}", .{index}),
                                    .constant => |value| try renderValue(w, value),
                                }
                            }
                            try w.writeByte(']');
                        },
                    },
                    .join => |data| {
                        try w.print("%{d}, %{d}; keys=", .{ data.left, data.right });
                        try renderKeys(w, data.keys);
                        try w.writeAll("; right=");
                        try renderColumns(w, data.right_columns);
                    },
                    .anti_join => |data| {
                        try w.print("%{d}, %{d}; keys=", .{ data.left, data.right });
                        try renderKeys(w, data.keys);
                    },
                    .filter, .guard => |data| {
                        try w.print("%{d}; {s} ", .{ data.input, @tagName(data.op) });
                        try renderScalar(w, data.lhs);
                        try w.writeAll(", ");
                        try renderScalar(w, data.rhs);
                    },
                    .select => |data| {
                        try w.print("%{d};", .{data.input});
                        for (data.formula) |item| switch (item) {
                            .compare => |c| {
                                try w.print(" {s} ", .{@tagName(c.op)});
                                try renderScalar(w, c.lhs);
                                try w.writeAll(", ");
                                try renderScalar(w, c.rhs);
                                try w.writeAll(";");
                            },
                            .all => |n| try w.print(" all {d};", .{n}),
                            .any => |n| try w.print(" any {d};", .{n}),
                        };
                    },
                    .extend => |data| {
                        try w.print("%{d}; ", .{data.input});
                        switch (data.operation) {
                            .math => |function| try w.print("std::math::{s} ", .{types.stdName(function)}),
                            .convert => |function| try w.print("{s} ", .{function.syntax()}),
                            .string_match => |s| try w.print("std::string::{s} ", .{types.stdName(s.function)}),
                            .builtin => |f| try w.print("std::{t}::{s} ", .{ f.function.module(), types.stdName(f.function) }),
                            .identity, .arithmetic => {},
                        }
                        try renderScalar(w, data.value);
                        switch (data.operation) {
                            .string_match => |s| {
                                try w.writeAll(", ");
                                try renderScalar(w, s.rhs);
                            },
                            .arithmetic => |arithmetic| {
                                try w.print(" {s} ", .{@tagName(arithmetic.op)});
                                try renderScalar(w, arithmetic.rhs);
                            },
                            .builtin => |f| for (f.rest) |input| {
                                try w.writeAll(", ");
                                try renderScalar(w, input);
                            },
                            .identity, .math, .convert => {},
                        }
                    },
                    .decisions => |data| {
                        try w.print("%{d}; @{d}; keys={d}", .{ data.input, data.relation, data.key_count });
                        for (plan.relations[data.relation].kind.variable.decisions) |kind| {
                            const bounds = kind.defaultBounds();
                            try w.print("; {s}[{d},{d}]", .{ @tagName(kind), bounds.lower, bounds.upper });
                        }
                    },
                    .project => |data| {
                        try w.print("%{d}; ", .{data.input});
                        try renderColumns(w, data.indices);
                        if (data.distinct) try w.writeAll("; distinct");
                    },
                    .union_set => |data| try w.print("%{d}, %{d}", .{ data.left, data.right }),
                    .reduce => |data| {
                        try w.print("%{d}; groups=", .{data.input});
                        try renderColumns(w, data.groups);
                        for (data.aggregates) |agg| {
                            try w.print("; @{s}(", .{@tagName(agg.kind)});
                            for (agg.arguments, 0..) |arg, i| {
                                if (i != 0) try w.writeAll(", ");
                                try renderScalar(w, arg);
                            }
                            try w.writeByte(')');
                        }
                    },
                }
                try w.writeAll(") -> [");
                for (op.columns, 0..) |col, i| {
                    if (i != 0) try w.writeAll(", ");
                    try w.print("${d}:{s}", .{ col.variable, @tagName(col.type) });
                    if (col.symbolic) try w.writeAll("/expr");
                }
                try w.writeAll("]");
                if (op.guarded) try w.writeAll(" + guard");
                try w.writeByte('\n');
            }
            try w.print("    write @{d} <- %{d}\n", .{ rule.target, rule.root });
            switch (rule.domain) {
                .rows => {},
                .op => |domain_op| try w.print("    domain <- %{d}\n", .{domain_op}),
            }
            for (rule.changes) |change| try w.print("    reads change @{d} of @{d}\n", .{ change.target, change.base });
            for (rule.recompute) |relation| try w.print("    recompute @{d} unchanged\n", .{relation});
            if (rule.sink) |sink| try w.print("    model {s} @{d} <- %{d}\n", .{ @tagName(sink), rule.target, rule.root });
        }
        for (stage.iterations) |iteration| {
            try w.print("  repeat rule {d}", .{iteration.rule});
            if (iteration.delta_scan) |id| try w.print(" with %{d}=delta", .{id}) else try w.writeAll(" with full snapshot");
            try w.writeByte('\n');
        }
    }
}

fn renderValue(w: *std.Io.Writer, value: types.Value) std.Io.Writer.Error!void {
    switch (value) {
        .bool => |v| try w.writeAll(if (v) "true" else "false"),
        .string => |text| try std.json.Stringify.encodeJsonString(text, .{}, w),
        inline else => |v| try w.print("{d}", .{v}),
    }
}

fn renderScalar(w: *std.Io.Writer, scalar: Scalar) std.Io.Writer.Error!void {
    switch (scalar) {
        .column => |index| try w.print("c{d}", .{index}),
        .constant => |value| try renderValue(w, value),
    }
}

fn renderColumns(w: *std.Io.Writer, columns: []const u32) std.Io.Writer.Error!void {
    try w.writeByte('[');
    for (columns, 0..) |index, i| {
        if (i != 0) try w.writeAll(", ");
        try w.print("c{d}", .{index});
    }
    try w.writeByte(']');
}

fn renderKeys(w: *std.Io.Writer, keys: []const Key) std.Io.Writer.Error!void {
    try w.writeByte('[');
    for (keys, 0..) |key, i| {
        if (i != 0) try w.writeAll(", ");
        try w.print("c{d}=c{d}", .{ key.left, key.right });
    }
    try w.writeByte(']');
}

pub fn renderAlloc(plan: *const Plan, gpa: Allocator) Allocator.Error![]u8 {
    var w: std.Io.Writer.Allocating = .init(gpa);
    defer w.deinit();
    plan.render(&w.writer) catch return error.OutOfMemory;
    return w.toOwnedSlice();
}

fn fromSource(gpa: Allocator, source: [:0]const u8) !Plan {
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var plan = try Plan.init(gpa, &air);
    errdefer plan.deinit();
    try checkInvariants(&plan);
    return plan;
}

test "an aggregate comparison waits for the outer calls that bind its group" {
    var plan = try fromSource(std.testing.allocator,
        \\define item { 1; 2 }
        \\define pair { (1, 1); (2, 2) }
        \\define result(g: i64) {
        \\    exists x, h, k {
        \\        x in item and
        \\        std::max { i for i where (i, i) in pair and g in item } orelse 0 = x and
        \\        h = g and (g, k) in pair and (h, h) in pair
        \\    }
        \\}
    );
    defer plan.deinit();
}

test "aggregates beside outer decision values group by data and explain misuse" {
    const gpa = std.testing.allocator;
    // A decision value bound outside the sum, and a second sum beside the first:
    // both group by data only and plan.
    for ([_][:0]const u8{
        "use std::{sum}; define area(a: i64) { a in 0..3 } define tower(t: i64) { t in 0..3 } define covers(a: i64, t: i64) { a in area and t in tower and t >= a } " ++
            "choose build(t: i64) -> (x: binary) { t in tower } choose cover(a: i64) -> (y: binary) { a in area } " ++
            "require coverage { forall a where a in area { exists y, s { (a, y) in cover and s = sum { x for t, x where (a, t) in covers and (t, x) in build } and y <= s } } }",
        "use std::{sum}; define item(i: i64) { i in 0..3 } choose x(i: i64) -> (v: continuous) { i in item } choose y(i: i64) -> (v: continuous) { i in item } " ++
            "minimize total { sum { v for i, v where (i, v) in x } + sum { v for i, v where (i, v) in y } }",
    }) |source| {
        var plan = try fromSource(gpa, source);
        defer plan.deinit();
        try std.testing.expect(plan.affine.ineligible == null);
    }
    // A contribution that uses the outer decision value cannot be grouped.
    const source: [:0]const u8 = "use std::{sum}; define area(a: i64) { a in 0..3 } define tower(t: i64) { t in 0..3 } " ++
        "choose build(t: i64) -> (x: binary) { t in tower } choose cover(a: i64) -> (y: binary) { a in area } " ++
        "require coverage { forall a where a in area { exists y, s { (a, y) in cover and s = sum { x + y for t, x where t in tower and (t, x) in build } and y <= s } } }";
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    var diagnostic: Diagnostic = .{};
    try std.testing.expectError(error.SymbolicGroupingKey, Plan.initWithDiagnostic(gpa, &air, &diagnostic));
    try std.testing.expect(std.mem.startsWith(u8, diagnostic.message(), "this reducer's contribution uses 'y'"));
    try std.testing.expectEqualStrings("sum { x + y for", source[diagnostic.location.start..][0..15]);
}

fn renderSource(source: [:0]const u8) ![]u8 {
    var plan = try fromSource(std.testing.allocator, source);
    defer plan.deinit();
    return plan.renderAlloc(std.testing.allocator);
}

test "disjoint fact intervals prove keys without treating overlapping IDs as unique" {
    var plan = try fromSource(std.testing.allocator, "define person(k: i64,name: string) { (k=1 and name=\"A\") or (k=2 and name=\"B\") or (k=3 and name=\"C\") } " ++
        "define repeated(k: i64,rate: i64) { (k=1 and rate=2) or (k=1 and rate=3) } " ++
        "define overlap(k: i64,value: i64) { (k=1 and value=1) or (k=2 and value=2) or (k=1 and value=3) }");
    defer plan.deinit();
    for (plan.relations, plan.properties.relations) |rel, facts| {
        if (std.mem.eql(u8, rel.name, "person")) {
            try std.testing.expectEqualSlices(u32, &.{0}, facts.key.?);
        } else {
            try std.testing.expect(!Properties.preserves(facts.key, &.{0}));
        }
    }
}

test "staffing model plans domains decisions guards and objective roots" {
    var plan = try fromSource(std.testing.allocator, @embedFile("staffing_example"));
    defer plan.deinit();
    var variables: usize = 0;
    var requirements: usize = 0;
    var objectives: usize = 0;
    for (plan.graph.operators) |op| {
        if (op.data == .decisions) {
            const d = op.data.decisions;
            const relation = plan.relations[d.relation];
            try std.testing.expect(relation.kind == .variable);
            // Bound expressions may retain data columns after the domain keys.
            try std.testing.expect(d.key_count <= plan.graph.get(d.input).columns.len);
            try std.testing.expect(!plan.graph.get(d.input).guarded);
            for (op.columns[d.key_count..]) |col| try std.testing.expect(col.symbolic);
            variables += relation.kind.variable.decisions.len;
        }
        if (op.data == .filter) {
            const f = op.data.filter;
            for ([_]Scalar{ f.lhs, f.rhs }) |arg| if (arg == .column) {
                try std.testing.expect(!plan.graph.get(f.input).columns[arg.column].symbolic);
            };
        }
    }
    for (plan.rules) |rule| if (rule.sink) |sink| switch (sink) {
        .requirement => {
            if (plan.relations[rule.target].role == .expectation) continue;
            requirements += 1;
            try std.testing.expect(plan.graph.get(rule.root).guarded);
        },
        .minimize, .maximize => {
            objectives += 1;
            try std.testing.expectEqual(@as(usize, 1), plan.graph.get(rule.root).columns.len);
            try std.testing.expect(plan.graph.get(rule.root).columns[0].symbolic);
        },
    };
    try std.testing.expectEqual(@as(usize, 6), variables);
    try std.testing.expectEqual(@as(usize, 4), requirements);
    try std.testing.expectEqual(@as(usize, 3), objectives);
}

test "constant false requirements retain rows and symbolic arithmetic builds nodes" {
    var plan = try fromSource(std.testing.allocator, "choose x -> (value: continuous); require impossible { exists v { v in x and 1=2 } } " ++
        "require positive { exists v { v in x and v>=0.0 } } " ++
        "minimize cost { 3.0*x+2.0 }");
    defer plan.deinit();
    const false_root = plan.graph.get(plan.rules[1].root);
    try std.testing.expect(false_root.guarded);
    try std.testing.expectEqual(Operator.Kind.decisions, plan.graph.get(plan.rules[0].root).kind());
    try std.testing.expect(plan.graph.get(plan.rules[3].root).columns[0].symbolic);
    var arithmetic: usize = 0;
    for (plan.graph.operators) |op| if (op.data == .extend and op.data.extend.operation == .arithmetic) {
        try std.testing.expect(op.columns[op.columns.len - 1].symbolic);
        arithmetic += 1;
    };
    try std.testing.expectEqual(@as(usize, 2), arithmetic);
    try std.testing.expectEqual(@as(f64, 1), Air.DecisionType.binary.defaultBounds().upper);
    try std.testing.expectEqual(-std.math.inf(f64), Air.DecisionType.continuous.defaultBounds().lower);
}

test "symbolic recursion is rejected instead of building an infinite expression graph" {
    var tree = try Ast.parse(std.testing.allocator, "choose x -> (value: integer); define r(v: f64) { v in x } define r(v: f64) { v in r } require limit { exists v { v in r and v <= 1.0 } }");
    defer tree.deinit(std.testing.allocator);
    var air = try Air.analyze(std.testing.allocator, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    try std.testing.expectError(error.SymbolicRecursion, Plan.init(std.testing.allocator, &air));
}

test "a requirement's forall binding decision values of a definition is rejected" {
    const gpa = std.testing.allocator;
    const source: [:0]const u8 = "choose x(i: i64) -> (v: continuous) { i in 0..2 } " ++
        "define u(i: i64) -> (a: f64, b: f64) { i in 0..2 and a = x[i] and b = 2.0 * x[i] } " ++
        "require r { forall i, a, b where (i, a, b) in u { a + b <= 1.0 } }";
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var diagnostic: Diagnostic = .{};
    try std.testing.expectError(error.ConditionalDecisionDomain, Plan.initWithDiagnostic(gpa, &air, &diagnostic));
    try std.testing.expectEqualStrings("requirement 'r' has key 'a' bound to a decision value; write `_` for decision columns where the instances are selected", diagnostic.message());
}

test "relation facts come from the lowered rules: a definition does not guard" {
    // `t = a + b` defines `t`. `both` is symbolic but unguarded, so the
    // objective reads it as data, and so does an aggregate over `doubled`.
    var plan = try fromSource(std.testing.allocator,
        \\use std::{sum};
        \\define item { 1; 2 }
        \\choose x(k: i64) -> (v: continuous) { k in item and v >= 1.0 }
        \\choose y(k: i64) -> (v: continuous) { k in item and v >= 2.0 }
        \\define both -> (t: f64) {
        \\    exists a, b {
        \\        a = sum { v for k, v where (k, v) in x } and
        \\        b = sum { v for k, v where (k, v) in y } and
        \\        t = a + b
        \\    }
        \\}
        \\define doubled(k: i64, t: f64) { exists v { (k, v) in x and t = 2.0 * v } }
        \\minimize total { both + sum { u for k, u where (k, u) in doubled } }
    );
    defer plan.deinit();
    var checked: usize = 0;
    for (plan.relations) |relation| {
        if (!std.mem.eql(u8, relation.name, "both") and !std.mem.eql(u8, relation.name, "doubled")) continue;
        try std.testing.expect(!relation.guarded);
        try std.testing.expect(relation.symbolic[relation.symbolic.len - 1]);
        checked += 1;
    }
    try std.testing.expectEqual(@as(usize, 2), checked);
    try std.testing.expect(plan.affine.ineligible == null);
}

test "model plan owns external names and symbolic metadata after AIR teardown" {
    const Case = struct {
        fn run(gpa: Allocator) !void {
            var plan = try fromSource(gpa, "define source(k: string) { @\"duckdb://planning.workers\"(k, _) } " ++
                "choose pick(k: string) -> (value: binary) { k in source } " ++
                "require selected { forall k where k in source { exists v { (k,v) in pick and v=1 } } }");
            defer plan.deinit();
            const rendered = try plan.renderAlloc(gpa);
            defer gpa.free(rendered);
            try std.testing.expect(std.mem.indexOf(u8, rendered, "planning.workers") != null);
            try std.testing.expect(std.mem.indexOf(u8, rendered, "binary[0,1]") != null);
            try std.testing.expect(std.mem.indexOf(u8, rendered, "model requirement") != null);
        }
    };
    // Resizes fail, so arenas take a new buffer every time they grow: whether
    // the testing allocator could extend one in place depends on what earlier
    // iterations left, which would make allocation counts vary.
    var backing = std.testing.FailingAllocator.init(std.testing.allocator, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), Case.run, .{});
}

/// Check the contract an evaluator relies on, independently of specific shapes.
fn checkInvariants(plan: *const Plan) !void {
    const expect = std.testing.expect;
    for (plan.rules) |rule| {
        try expect(rule.start <= rule.root and rule.root < rule.end);
        const root = plan.graph.operators[rule.root];
        try std.testing.expectEqual(plan.relations[rule.target].columns.len, root.columns.len);
        for (root.columns, plan.relations[rule.target].columns) |col, ty| try std.testing.expectEqual(ty, col.type);
        for (plan.graph.operators[rule.start..rule.end], rule.start..) |op, id| {
            var inputs: [2]OpId = undefined;
            const count: usize = switch (op.data) {
                .join => |data| blk: {
                    inputs = .{ data.left, data.right };
                    break :blk 2;
                },
                .anti_join => |data| blk: {
                    inputs = .{ data.left, data.right };
                    break :blk 2;
                },
                .union_set => |data| blk: {
                    inputs = .{ data.left, data.right };
                    try std.testing.expectEqualSlices(Column, plan.graph.operators[data.left].columns, plan.graph.operators[data.right].columns);
                    break :blk 2;
                },
                .filter, .guard => |data| blk: {
                    inputs[0] = data.input;
                    break :blk 1;
                },
                inline .extend, .decisions => |data| blk: {
                    inputs[0] = data.input;
                    break :blk 1;
                },
                .project => |data| blk: {
                    inputs[0] = data.input;
                    for (data.indices, op.columns) |index, col| try std.testing.expectEqual(col.type, plan.graph.operators[data.input].columns[index].type);
                    break :blk 1;
                },
                .reduce => |data| blk: {
                    inputs[0] = data.input;
                    const source = plan.graph.get(data.input);
                    try std.testing.expectEqual(data.groups.len + data.aggregates.len, op.columns.len);
                    for (data.groups, 0..) |col, i| try std.testing.expectEqual(source.columns[col], op.columns[i]);
                    for (data.aggregates, 0..) |agg, i| {
                        try expect(agg.arguments.len > 0);
                        try std.testing.expectEqual(agg.type, op.columns[data.groups.len + i].type);
                        if (agg.kind == .count) try std.testing.expectEqual(types.Type.u64, agg.type);
                    }
                    break :blk 1;
                },
                else => 0,
            };
            for (inputs[0..count]) |input| try expect(input >= rule.start and input < id);
            for (op.columns, 0..) |col, i| for (op.columns[0..i]) |previous| try expect(col.variable != previous.variable);
        }
    }
    const stage_of = try std.testing.allocator.alloc(usize, plan.relations.len);
    defer std.testing.allocator.free(stage_of);
    for (plan.stages, 0..) |stage, index| for (stage.relations) |relation| {
        stage_of[relation] = index;
    };
    for (plan.stages, 0..) |stage, index| {
        for (stage.initial_rules) |rule_id| {
            const rule = plan.rules[rule_id];
            try std.testing.expectEqual(index, stage_of[rule.target]);
            for (plan.graph.operators[rule.start..rule.end]) |op| if (op.kind() == .scan) {
                try expect(stage_of[op.data.scan.source.relation] <= index);
                if (stage_of[op.data.scan.source.relation] == index) try expect(stage.recursive);
            };
        }
        for (stage.iterations) |iteration| {
            try expect(stage.recursive);
            const rule = plan.rules[iteration.rule];
            if (iteration.delta_scan) |scan| {
                try expect(scan >= rule.start and scan < rule.end);
                try std.testing.expectEqual(index, stage_of[plan.graph.operators[scan].data.scan.source.relation]);
            }
        }
    }
}

test "resolves join keys, projects quantified variables, and orders dependencies" {
    try snaptest.snapOwned(@src(),
        \\stage 0 (once): @1:edge
        \\  rule 0:
        \\    %0 = unit() -> []
        \\    %1 = extend(%0; "a") -> [$10:string]
        \\    %2 = extend(%1; "b") -> [$10:string, $11:string]
        \\    %3 = extend(%0; "b") -> [$10:string]
        \\    %4 = extend(%3; "c") -> [$10:string, $11:string]
        \\    %5 = union_set(%2, %4) -> [$10:string, $11:string]
        \\    write @1 <- %5
        \\stage 1 (once): @0:result
        \\  rule 1:
        \\    %6 = unit() -> []
        \\    %7 = scan(@1:edge; [c0, c1]) -> [$0:string, $2:string]
        \\    %8 = scan(@1:edge; [c0, c1]) -> [$2:string, $1:string]
        \\    %9 = join(%7, %8; keys=[c1=c0]; right=[c1]) -> [$0:string, $2:string, $1:string]
        \\    %10 = filter(%9; not_equal c2, "none") -> [$0:string, $2:string, $1:string]
        \\    %11 = project(%10; [c0, c2]; distinct) -> [$0:string, $1:string]
        \\    write @0 <- %11
        \\
    , renderSource(
        \\define result(x: string,z: string) { exists y {z != "none" and (x,y) in edge and (y,z) in edge} }
        \\define edge(a: string,b: string) { (a = "a" and b = "b") or (a = "b" and b = "c") }
    ));
}

test "delays disjunction until branch-specific free bindings are available" {
    try snaptest.snapOwned(@src(),
        \\stage 0 (once): @1:domain
        \\  rule 0:
        \\    %0 = unit() -> []
        \\    %1 = extend(%0; 1) -> [$11:i64]
        \\    %2 = extend(%0; 2) -> [$11:i64]
        \\    %3 = union_set(%1, %2) -> [$11:i64]
        \\    %4 = extend(%0; 3) -> [$11:i64]
        \\    %5 = union_set(%3, %4) -> [$11:i64]
        \\    write @1 <- %5
        \\stage 1 (once): @0:p
        \\  rule 1:
        \\    %6 = unit() -> []
        \\    %7 = scan(@1:domain; [c0]) -> [$0:i64]
        \\    %8 = scan(@1:domain; [c0]) -> [$1:i64]
        \\    %9 = join(%7, %8; keys=[]; right=[c0]) -> [$0:i64, $1:i64]
        \\    %10 = select(%9; equal c0, 1; equal c1, 2; any 2;) -> [$0:i64, $1:i64]
        \\    write @0 <- %10
        \\
    , renderSource(
        \\define p(x: i64,y: i64) { (x = 1 or y = 2) and x in domain and y in domain }
        \\define domain(x: i64) { x = 1 or x =  2 or x =  3 }
    ));
}

test "nested candidate scopes produce a bounded plan" {
    var plan = try fromSource(std.testing.allocator,
        \\define d { 1; 2 }
        \\define p(x: i64, y: i64) {
        \\    exists a { a in d and exists b { b in d and exists c { c in d and
        \\        exists e { e in d and exists f { f in d and x in d and y > f } }
        \\    } } } and exists g { g in d and y in d and x > g }
        \\}
    );
    defer plan.deinit();
    try std.testing.expect(plan.graph.operators.len < 100);
}

test "handles mutually correlated scopes without dropping residual predicates" {
    for ([_][:0]const u8{
        "define p(x: i64,y: i64) { exists z {x = 1 and z = y} and exists w {y = 2 and w = x} }",
        "define p(x: i64,y: i64) { (x = 1 and not y = 0 or x = 2 and not y = 0) and (y = 1 and not x = 0 or y = 2 and not x = 0) }",
        "define p(x: i64,y: i64) { ((exists z {x = 1 and z = y}) and (exists w {y = 2 and w = x})) or (x = 3 and y = 4) }",
    }) |source| {
        var plan = try fromSource(std.testing.allocator, source);
        defer plan.deinit();
        try std.testing.expectEqual(@as(usize, 2), plan.graph.operators[plan.rules[0].root].columns.len);
        // The binding-only generator is not accepted as the final answer:
        // scalar conditions still appear in the fully evaluated predicate.
        var filters: usize = 0;
        for (plan.graph.operators) |op| if (op.data == .filter) {
            filters += 1;
        };
        try std.testing.expect(filters > 0);
    }
}

test "scan binds output positions and enforces repeated variables" {
    try snaptest.snapOwned(@src(),
        \\stage 0 (once): @1:pair
        \\  rule 0:
        \\    %0 = unit() -> []
        \\    %1 = extend(%0; 1) -> [$3:i64]
        \\    %2 = extend(%1; 1) -> [$3:i64, $4:i64]
        \\    %3 = extend(%2; "s") -> [$3:i64, $4:i64, $5:string]
        \\    write @1 <- %3
        \\stage 1 (once): @0:p
        \\  rule 1:
        \\    %4 = unit() -> []
        \\    %5 = scan(@1:pair; [c0, c0, "s"]) -> [$0:i64]
        \\    write @0 <- %5
        \\
    , renderSource(
        \\define p(x: i64) { (x,x,"s") in pair }
        \\define pair(a: i64,b: i64,c: string) { a = 1 and b = 1 and c = "s" }
    ));
}

test "literals, aliases, repeated scan variables, constants and sibling scopes" {
    for ([_][:0]const u8{
        "",
        "define p(x: i64) {} define q(x: i64) { x = 1 and x in p }",
        "define p(x: i64) { exists y,z {x = y and y = z and z = 1} }",
        "define p(x: i64) { x = 1 or x = 2 }",
        "define p(x: i64) { exists y {y = 1} and exists y {y = \"sibling\"} and x = 1 }",
        "define p(x: i64) { (x,x,\"s\") in pair } define pair(a: i64,b: i64,c: string) { a = 1 and b = 1 and c = \"s\" }",
        "define p(x: i64) { x = 1 and (1,1,\"s\") in pair } define pair(a: i64,b: i64,c: string) { a = 1 and b = 1 and c = \"s\" }",
        "define p(x: i64,y: i64) { x > 0 and y < 2 and y <= x and x >= y and x != 3 and x = 1 and y = 1 }",
        "define p(x: i64,y: string) { (x = 1 and y = \"a\") or (x = 2 and y = \"b\") } define p(x: i64,y: string) { x = 3 and y = \"c\" }",
    }) |source| {
        var plan = try fromSource(std.testing.allocator, source);
        defer plan.deinit();
    }
}

test "negation and universal quantification use correlated anti joins" {
    try snaptest.snapOwned(@src(),
        \\stage 0 (once): @0:domain
        \\  rule 0:
        \\    %0 = unit() -> []
        \\    %1 = extend(%0; 1) -> [$0:i64]
        \\    %2 = extend(%0; 2) -> [$0:i64]
        \\    %3 = union_set(%1, %2) -> [$0:i64]
        \\    write @0 <- %3
        \\stage 1 (once): @1:p
        \\  rule 1:
        \\    %4 = unit() -> []
        \\    %5 = scan(@0:domain; [c0]) -> [$6:i64]
        \\    %6 = scan(@0:domain; [c0]) -> [$12:i64]
        \\    %7 = join(%5, %6; keys=[]; right=[c0]) -> [$6:i64, $12:i64]
        \\    %8 = filter(%7; less_equal c0, c1) -> [$6:i64, $12:i64]
        \\    %9 = anti_join(%7, %8; keys=[c0=c0, c1=c1]) -> [$6:i64, $12:i64]
        \\    %10 = project(%9; [c0]) -> [$6:i64]
        \\    %11 = anti_join(%5, %10; keys=[c0=c0]) -> [$6:i64]
        \\    %12 = filter(%11; equal c0, 2) -> [$6:i64]
        \\    %13 = anti_join(%11, %12; keys=[c0=c0]) -> [$6:i64]
        \\    write @1 <- %13
        \\
    , renderSource(
        \\define domain(x: i64) { x = 1 or x =  2 }
        \\define p(x: i64) { not x = 2 and x in domain and forall y in domain {x <= y} }
    ));
}

test "recursive SCCs and semi-naive variants" {
    var plan = try fromSource(std.testing.allocator,
        \\define out(x: i64,z: i64) { (x,z) in reachable and not x = z }
        \\define reachable(x: i64,y: i64) { (x,y) in edge }
        \\define reachable(x: i64,z: i64) { exists y {(x,y) in reachable and (y,z) in reachable} }
        \\define edge(x: i64,y: i64) { (x = 1 and y = 2) or (x = 2 and y = 3) }
    );
    defer plan.deinit();
    try std.testing.expectEqual(@as(usize, 3), plan.stages.len);
    const recursive = plan.stages[1];
    try std.testing.expect(recursive.recursive);
    try std.testing.expectEqual(@as(usize, 2), recursive.initial_rules.len);
    try std.testing.expectEqual(@as(usize, 2), recursive.iterations.len);
    try std.testing.expect(recursive.iterations[0].delta_scan != recursive.iterations[1].delta_scan);
    try std.testing.expectEqual(recursive.iterations[0].rule, recursive.iterations[1].rule);

    var mutual = try fromSource(
        std.testing.allocator,
        "define a(x: i64) { x in b } define b(x: i64) { x in a } define b(x: i64) { x = 1 } define c(x: i64) { x in b }",
    );
    defer mutual.deinit();
    try std.testing.expectEqualSlices(RelationId, &.{ 0, 1 }, mutual.stages[0].relations);
    try std.testing.expectEqual(@as(usize, 2), mutual.stages[0].iterations.len);
}

test "uses full rounds for recursive universal conditions and nested negation" {
    for ([_][:0]const u8{
        "define domain(x: i64) { x = 1 } define p(x: i64) { x = 1 } define p(x: i64) { x in domain and forall y in domain { y in p } }",
        "define p(x: i64) { x = 1 } define p(x: i64) { x = 1 and not not x in p }",
        "define domain(x: i64) { x = 1 } define p(x: i64) { x = 1 } define p(x: i64) { x in domain and not exists y { y in domain and not y in p } }",
    }) |source| {
        var plan = try fromSource(std.testing.allocator, source);
        defer plan.deinit();
        var found = false;
        for (plan.stages) |stage| if (stage.recursive) {
            found = true;
            try std.testing.expectEqual(@as(usize, 1), stage.iterations.len);
            try std.testing.expect(stage.iterations[0].delta_scan == null);
        };
        try std.testing.expect(found);
    }
}

fn allocationCheck(gpa: Allocator) !void {
    var plan = try fromSource(
        gpa,
        "define p(x: string) { x = \"a\" } define p(x: string) { exists y { y in p and x = y } } define q(x: string) { x in p and not x = \"b\" }",
    );
    defer plan.deinit();
    const text = try plan.renderAlloc(gpa);
    defer gpa.free(text);
}

test "an anchored reduce waits for a group that only candidates bind" {
    // `y = x` needs `x` from the `or`, which reads the sum: candidates for
    // `x` come first, and the sum then has a result for each of them.
    try snaptest.snapOwned(@src(),
        \\stage 0 (once): @0:a
        \\  rule 0:
        \\    %0 = literals([1], [2]) -> [$0:i64]
        \\    write @0 <- %0
        \\stage 1 (once): @1:b
        \\  rule 1:
        \\    %1 = literals([2], [4]) -> [$6:i64]
        \\    write @1 <- %1
        \\stage 2 (once): @2:e
        \\  rule 2:
        \\    %2 = literals([1, 2], [2, 3]) -> [$12:i64, $13:i64]
        \\    write @2 <- %2
        \\stage 3 (once): @3:p
        \\  rule 3:
        \\    %3 = unit() -> []
        \\    %4 = scan(@0:a; [c0]) -> [$21:i64]
        \\    %5 = scan(@1:b; [c0]) -> [$21:i64]
        \\    %6 = union_set(%4, %5) -> [$21:i64]
        \\    %7 = extend(%6; c0) -> [$21:i64, $22:i64]
        \\    %8 = project(%7; [c1]; distinct) -> [$22:i64]
        \\    %9 = scan(@2:e; [c0, c1]) -> [$22:i64, $25:i64]
        \\    %10 = join(%8, %9; keys=[c0=c0]; right=[c1]) -> [$22:i64, $25:i64]
        \\    %11 = reduce(%10; groups=[c0]; @sum(c1, c1)) -> [$22:i64, $23:i64]
        \\    %12 = join(%7, %11; keys=[c1=c0]; right=[c1]) -> [$21:i64, $22:i64, $23:i64]
        \\    %13 = scan(@0:a; [c0]) -> [$21:i64]
        \\    %14 = join(%12, %13; keys=[c0=c0]; right=[]) -> [$21:i64, $22:i64, $23:i64]
        \\    %15 = filter(%14; greater c2, 0) -> [$21:i64, $22:i64, $23:i64]
        \\    %16 = scan(@1:b; [c0]) -> [$21:i64]
        \\    %17 = join(%12, %16; keys=[c0=c0]; right=[]) -> [$21:i64, $22:i64, $23:i64]
        \\    %18 = union_set(%15, %17) -> [$21:i64, $22:i64, $23:i64]
        \\    %19 = project(%18; [c0]; distinct) -> [$21:i64]
        \\    write @3 <- %19
        \\
    , renderSource(
        \\use std::{sum};
        \\define a { 1; 2 }
        \\define b { 2; 4 }
        \\define e { (1, 2); (2, 3) }
        \\define p(x: i64) { exists y, t { t = sum { v for v where (y, v) in e } and ((x in a and t > 0) or x in b) and y = x } }
    ));
}

test "sibling aggregates over the same rows share one Reduce" {
    try snaptest.snapOwned(@src(),
        \\stage 0 (once): @0:p
        \\  rule 0:
        \\    %0 = unit() -> []
        \\    %1 = extend(%0; "a") -> [$0:string]
        \\    %2 = extend(%1; 1) -> [$0:string, $1:i64]
        \\    %3 = extend(%2; 10) -> [$0:string, $1:i64, $2:i64]
        \\    %4 = extend(%0; "a") -> [$0:string]
        \\    %5 = extend(%4; 2) -> [$0:string, $1:i64]
        \\    %6 = extend(%5; 10) -> [$0:string, $1:i64, $2:i64]
        \\    %7 = union_set(%3, %6) -> [$0:string, $1:i64, $2:i64]
        \\    write @0 <- %7
        \\stage 1 (once): @1:group
        \\  rule 1:
        \\    %8 = literals(["a"], ["b"]) -> [$20:string]
        \\    write @1 <- %8
        \\stage 2 (once): @2:out
        \\  rule 2:
        \\    %9 = unit() -> []
        \\    %10 = scan(@1:group; [c0]) -> [$26:string]
        \\    %11 = scan(@0:p; [c0, c1, c2]) -> [$26:string, $40:i64, $41:i64]
        \\    %12 = join(%10, %11; keys=[c0=c0]; right=[c1, c2]) -> [$26:string, $40:i64, $41:i64]
        \\    %13 = reduce(%12; groups=[c0]; @count(c1, c2); @sum(c1, c2, c2)) -> [$26:string, $28:u64, $27:i64]
        \\    %14 = join(%10, %13; keys=[c0=c0]; right=[c1, c2]) -> [$26:string, $28:u64, $27:i64]
        \\    %15 = filter(%14; greater c2, 0) -> [$26:string, $28:u64, $27:i64]
        \\    %16 = project(%15; [c0, c2, c1]) -> [$26:string, $27:i64, $28:u64]
        \\    write @2 <- %16
        \\
    , renderSource(
        \\use std::{sum, count};
        \\define p(g: string,id: i64,v: i64) { (g = "a" and id = 1 and v = 10) or (g = "a" and id = 2 and v = 10) }
        \\define group { "a"; "b" }
        \\define out(g: string,s: i64,n: u64) { (g in group and s = sum { v for id, v where (g,id,v) in p } and n = count { for id, v where (g,id,v) in p } and s > 0) }
    ));
}

test "allocation failure cleanup and failed AIR rejection" {
    var backing = std.testing.FailingAllocator.init(std.testing.allocator, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), allocationCheck, .{});
    var tree = try Ast.parse(std.testing.allocator, "define p(x: i64) { x in missing }");
    defer tree.deinit(std.testing.allocator);
    var air = try Air.analyze(std.testing.allocator, &tree);
    defer air.deinit();
    try std.testing.expectError(error.InvalidAir, Plan.init(std.testing.allocator, &air));
}

test "join, projection and negation" {
    try snaptest.snapOwned(@src(),
        \\stage 0 (once): @0:edge
        \\  rule 0:
        \\    %0 = unit() -> []
        \\    %1 = extend(%0; 1) -> [$0:i64]
        \\    %2 = extend(%1; 2) -> [$0:i64, $1:i64]
        \\    %3 = extend(%0; 2) -> [$0:i64]
        \\    %4 = extend(%3; 3) -> [$0:i64, $1:i64]
        \\    %5 = union_set(%2, %4) -> [$0:i64, $1:i64]
        \\    write @0 <- %5
        \\stage 1 (once): @1:out
        \\  rule 1:
        \\    %6 = unit() -> []
        \\    %7 = scan(@0:edge; [c0, c1]) -> [$13:i64, $15:i64]
        \\    %8 = scan(@0:edge; [c0, c1]) -> [$15:i64, $14:i64]
        \\    %9 = join(%7, %8; keys=[c1=c0]; right=[c1]) -> [$13:i64, $15:i64, $14:i64]
        \\    %10 = filter(%9; equal c0, c2) -> [$13:i64, $15:i64, $14:i64]
        \\    %11 = project(%10; [c0, c2]) -> [$13:i64, $14:i64]
        \\    %12 = anti_join(%9, %11; keys=[c0=c0, c2=c1]) -> [$13:i64, $15:i64, $14:i64]
        \\    %13 = project(%12; [c0, c2]; distinct) -> [$13:i64, $14:i64]
        \\    write @1 <- %13
        \\
    , renderSource(
        \\define edge(x: i64,y: i64) { (x = 1 and y = 2) or (x = 2 and y = 3) }
        \\define out(x: i64,z: i64) { exists y {(x,y) in edge and (y,z) in edge and not x = z} }
    ));
}

test "recursive scheduling" {
    try snaptest.snapOwned(@src(),
        \\stage 0 (fixpoint): @0:p
        \\  rule 0:
        \\    %0 = unit() -> []
        \\    %1 = extend(%0; 1) -> [$0:i64]
        \\    write @0 <- %1
        \\  rule 1:
        \\    %2 = unit() -> []
        \\    %3 = scan(@0:p; [c0]) -> [$3:i64]
        \\    write @0 <- %3
        \\  repeat rule 1 with %3=delta
        \\stage 1 (fixpoint): @1:q
        \\  rule 2:
        \\    %4 = unit() -> []
        \\    %5 = extend(%4; 1) -> [$5:i64]
        \\    write @1 <- %5
        \\  rule 3:
        \\    %6 = unit() -> []
        \\    %7 = extend(%6; 1) -> [$8:i64]
        \\    %8 = scan(@1:q; [c0]) -> [$8:i64]
        \\    %9 = join(%7, %8; keys=[c0=c0]; right=[]) -> [$8:i64]
        \\    %10 = anti_join(%7, %9; keys=[c0=c0]) -> [$8:i64]
        \\    %11 = anti_join(%7, %10; keys=[c0=c0]) -> [$8:i64]
        \\    write @1 <- %11
        \\  repeat rule 3 with full snapshot
        \\
    , renderSource(
        \\define p(x: i64) { x = 1 }
        \\define p(x: i64) { x in p }
        \\define q(x: i64) { x = 1 }
        \\define q(x: i64) { x = 1 and not not x in q }
    ));
}

test "scalar binding, union and empty relation" {
    try snaptest.snapOwned(@src(),
        \\stage 0 (once): @0:empty
        \\  rule 0:
        \\    %0 = empty() -> [$0:string]
        \\    write @0 <- %0
        \\stage 1 (once): @1:p
        \\  rule 1:
        \\    %1 = unit() -> []
        \\    %2 = extend(%1; "a\n") -> [$2:string]
        \\    %3 = extend(%1; "b\"") -> [$2:string]
        \\    %4 = union_set(%2, %3) -> [$2:string]
        \\    write @1 <- %4
        \\stage 2 (once): @2:out
        \\  rule 2:
        \\    %5 = unit() -> []
        \\    %6 = scan(@1:p; [c0]) -> [$8:string]
        \\    %7 = scan(@0:empty; [c0]) -> [$8:string]
        \\    %8 = join(%6, %7; keys=[c0=c0]; right=[]) -> [$8:string]
        \\    %9 = anti_join(%6, %8; keys=[c0=c0]) -> [$8:string]
        \\    write @2 <- %9
        \\
    , renderSource(
        \\define empty(x: string) {}
        \\define p(x: string) { x = "a\n" or x = "b\"" }
        \\define out(x: string) { x in p and not x in empty }
    ));
}

test "a correlated aggregate is computed once per group, not once per row of its context" {
    // The context has a row per item, the sum reads only `flag`: it is
    // reduced over the distinct flags and joined back to the items.
    // Over the items themselves, each item would sum its whole flag again.
    try snaptest.snapOwned(@src(),
        \\stage 0 (once): @0:item
        \\  rule 0:
        \\    %0 = literals([1, "a", 2], [2, "a", 3], [3, "b", 4]) -> [$0:i64, $1:string, $2:i64]
        \\    write @0 <- %0
        \\stage 1 (once): @1:perItem
        \\  rule 1:
        \\    %1 = unit() -> []
        \\    %2 = scan(@0:item; [c0, c1, c2]) -> [$16:i64, $17:string, $18:i64]
        \\    %3 = project(%2; [c1]; distinct) -> [$17:string]
        \\    %4 = scan(@0:item; [c0, c1, c2]) -> [$22:i64, $17:string, $23:i64]
        \\    %5 = join(%3, %4; keys=[c0=c1]; right=[c0, c2]) -> [$17:string, $22:i64, $23:i64]
        \\    %6 = reduce(%5; groups=[c0]; @sum(c1, c2, c2)) -> [$17:string, $19:i64]
        \\    %7 = join(%2, %6; keys=[c1=c0]; right=[c1]) -> [$16:i64, $17:string, $18:i64, $19:i64]
        \\    write @1 <- %7
        \\
    , renderSource(
        \\use std::sum;
        \\define item(o: i64, flag: string, q: i64) { (1, "a", 2); (2, "a", 3); (3, "b", 4) }
        \\define perItem(o: i64, flag: string, q: i64, total: i64) { (o, flag, q) in item and total = sum { q2 for o2, q2 where (o2, flag, q2) in item } }
    ));
}

test "variables nothing reads any more are dropped before an aggregate" {
    // `o` and `q` of the first call are read by nothing after it: the
    // context of the sum is the distinct flags, not the items.
    try snaptest.snapOwned(@src(),
        \\stage 0 (once): @0:item
        \\  rule 0:
        \\    %0 = literals([1, "a", 2], [2, "a", 3], [3, "b", 4]) -> [$0:i64, $1:string, $2:i64]
        \\    write @0 <- %0
        \\stage 1 (once): @1:flag
        \\  rule 1:
        \\    %1 = unit() -> []
        \\    %2 = extend(%1; "a") -> [$16:string]
        \\    %3 = extend(%1; "b") -> [$16:string]
        \\    %4 = union_set(%2, %3) -> [$16:string]
        \\    write @1 <- %4
        \\stage 2 (once): @2:total
        \\  rule 2:
        \\    %5 = unit() -> []
        \\    %6 = scan(@0:item; [c0, c1, c2]) -> [$24:i64, $22:string, $25:i64]
        \\    %7 = scan(@1:flag; [c0]) -> [$22:string]
        \\    %8 = join(%6, %7; keys=[c1=c0]; right=[]) -> [$24:i64, $22:string, $25:i64]
        \\    %9 = project(%8; [c1]; distinct) -> [$22:string]
        \\    %10 = scan(@0:item; [c0, c1, c2]) -> [$30:i64, $22:string, $31:i64]
        \\    %11 = join(%9, %10; keys=[c0=c1]; right=[c0, c2]) -> [$22:string, $30:i64, $31:i64]
        \\    %12 = reduce(%11; groups=[c0]; @sum(c1, c2, c2)) -> [$22:string, $23:i64]
        \\    %13 = join(%9, %12; keys=[c0=c0]; right=[c1]) -> [$22:string, $23:i64]
        \\    write @2 <- %13
        \\
    , renderSource(
        \\use std::sum;
        \\define item(o: i64) -> (flag: string, q: i64) { (1, "a", 2); (2, "a", 3); (3, "b", 4) }
        \\define flag(f: string) { f = "a" or f = "b" }
        \\define total(f: string, t: i64) { exists o, q { (o, f, q) in item and f in flag and t = sum { q2 for o2, q2 where (o2, f, q2) in item } } }
    ));
}

test "a declared key spares an aggregate's projection its deduplication" {
    // The sum drops `b` (`_`), a projection that removes repeated rows.
    // Only a key of `i` alone (declared, checked by evaluation) shows that
    // the rows it keeps cannot repeat, so it need not sort them.
    for ([_]struct { separator: []const u8, distinct: bool }{ .{ .separator = ") -> (", .distinct = true }, .{ .separator = ", ", .distinct = false } }) |case| {
        const source = try std.fmt.allocPrintSentinel(std.testing.allocator,
            \\define item(i: i64{s}g: i64, a: i64, b: i64) {{ (1, 0, 5, 1); (2, 0, 5, 2); (3, 1, 7, 3) }}
            \\define group(g: i64) {{ g in 0..2 }}
            \\define total(g: i64, t: i64) {{ g in group and t = std::sum {{ a for i, a where (i, g, a, _) in item }} }}
        , .{case.separator}, 0);
        defer std.testing.allocator.free(source);
        var plan = try fromSource(std.testing.allocator, source);
        defer plan.deinit();
        var projections: usize = 0;
        for (plan.graph.operators) |op| {
            if (op.data != .project or !op.data.project.distinct) continue;
            const project = op.data.project;
            try std.testing.expectEqual(case.distinct, Properties.distinctOn(plan.properties.operators[project.input], project.indices));
            projections += 1;
        }
        try std.testing.expectEqual(1, projections);
    }
}

test "an aggregate's contributions are distinct when its input repeats no row and they cover a key" {
    // `total` reads every for-variable of `item`'s rows, a set: its
    // contributions are rows of `item`. `values` keeps `a` only, which many
    // items share: the projection dropping `i` removes the repeats (it is
    // the one that must), so the reduce need not.
    var plan = try fromSource(std.testing.allocator,
        \\define item(i: i64, g: i64, a: i64) { i in 0..10 and g = i / 5 and a = i / 3 }
        \\define group(g: i64) { g in 0..2 }
        \\define total(g: i64, t: i64) { g in group and t = std::sum { a for i, a where (i, g, a) in item } }
        \\define values(g: i64, t: i64) { g in group and t = std::sum { a for a where (_, g, a) in item } }
    );
    defer plan.deinit();
    var reduces: usize = 0;
    var deduplicating: usize = 0;
    for (plan.graph.operators) |op| switch (op.data) {
        .reduce => |reduce| {
            var columns: std.ArrayList(u32) = .empty;
            defer columns.deinit(std.testing.allocator);
            try columns.appendSlice(std.testing.allocator, reduce.groups);
            for (reduce.aggregates[0].arguments) |argument| if (argument == .column) try columns.append(std.testing.allocator, argument.column);
            try std.testing.expect(Properties.distinctOn(plan.properties.operators[reduce.input], columns.items));
            reduces += 1;
        },
        .project => |project| if (project.distinct and !Properties.distinctOn(plan.properties.operators[project.input], project.indices)) {
            deduplicating += 1;
        },
        else => {},
    };
    try std.testing.expectEqual(2, reduces);
    try std.testing.expectEqual(1, deduplicating);
}
