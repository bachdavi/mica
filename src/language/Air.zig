//! Resolved relational IR. External column types are inferred from the model;
//! a schema supplied via analyzeWithCatalog validates tables and columns and
//! types DuckDB columns inference leaves open.
//! Ordinary definitions
//! of the same relation contribute a union; bodies are
//! declarative predicates, not an execution order. Planning is a later phase.
//!
//! AIR owns all names, constants, locations, and instruction storage. The input
//! AST can be destroyed immediately after analyze. If diagnostics is nonempty,
//! the partial IR must not be rendered or executed.
//! Analysis-only tables and masks live in a separate scratch arena, destroyed
//! before analyze returns. No returned IR slice may reference that arena.
//!
//! Usage: `choose air = try Air.analyze(gpa, &tree); defer air.deinit();`
//! Check `air.diagnostics` before consuming `air.relations`, `air.definitions`,
//! or calling `air.render(writer)`. Relation IDs and instruction refs are stable
//! indices into those arrays. Types are u8, u32, u64, u128, i32, i64, f32, f64, bool, and variable-length
//! UTF-8 strings. Instruction results distinguish scalars, tuples, relations,
//! and logical formulas; tuple and relation kinds do not encode schemas.
//! Lexical quantifiers may shadow outer names. Each disjunction branch must
//! supply finite ranges for its outputs; negation and universal quantification
//! require their free variables to be bound by the enclosing positive formula.
const std = @import("std");
const assert = std.debug.assert;
const Ast = @import("Ast.zig");
const Air = @This();
const Allocator = std.mem.Allocator;
const profile = @import("../diagnostics/profile.zig");
const Calls = @import("Calls.zig");
const RefMask = @import("RefMask.zig");
const progress = @import("../diagnostics/progress.zig");
const types = @import("../types.zig");
const stdx = @import("../stdx.zig");
const constant_fold = @import("constant_fold.zig");
const decision_analysis = @import("decisions.zig");
const snaptest = @import("../testing/snaptest.zig");
const SourceSet = @import("../diagnostics/SourceSet.zig");
const SourceDiagnostic = @import("../diagnostics/source.zig");
const Catalog = @import("Catalog.zig");
const optimize = @import("optimize.zig");
const conversion = @import("../evaluation/conversion.zig");

arena: std.heap.ArenaAllocator,
relations: []const Relation = &.{},
definitions: []const Definition = &.{},
instructions: []const Inst = &.{},
diagnostics: []const Diagnostic = &.{},
/// Whether this compilation is optimized (`Options.optimize`); `Plan` and
/// evaluation read it here.
optimized: bool = false,
/// The call graph of `definitions` (`Calls`); empty while there are
/// diagnostics. Owned by the arena.
calls: Calls = .{},
/// When optimized: every external source the unoptimized program
/// reads, since passes may drop scans (`optimize.zig`). A run snapshots
/// these too, so a later query, which compiles without optimizations, finds
/// all of them. Empty when nothing was optimized.
unoptimized_sources: []const ExternalSource = &.{},
/// The relations `insert` / `remove` declarations change, one entry per
/// target. Optimization keeps both relations materialized, so grounding can
/// compare requirement domains over the changed and the unchanged rows.
changes: []const Change = &.{},
/// Every `remove` and `update` declaration: its relation holds the rows of
/// the target it removes or replaces, so one without rows changes nothing.
selections: []const Selection = &.{},
/// Query mode only: the `output` declarations, in declaration order. Outputs
/// are sinks: nothing calls them, except that a query may read the saved
/// model's. Outside query mode they are skipped, since they read decisions
/// at their solved values (`query.zig`).
outputs: []const Output = &.{},
/// Output declarations in the source, analyzed (query mode) or skipped.
output_count: usize = 0,
/// Outside query mode: the names of the `expect` declarations that state
/// what must hold after solving, in declaration order. Those that read a
/// `solution::` relation are skipped, like outputs; those that read a
/// decision are analyzed, but keep no definitions, so their relations have
/// no rows before solving. A run evaluates them with its outputs
/// (`Options.after_solve`). Owned by the arena.
after_solve: []const []const u8 = &.{},
/// Literals compared with, or passed as, keys of an entity in formulas
/// (not literal rows, whose columns `Relation.key_of` covers): a run reports
/// those that are not keys of the entity, e.g. a misspelled id.
entity_literals: []const EntityLiteral = &.{},
/// Each report is a relation of counterexamples and must be empty.
integrity_checks: []const IntegrityCheck = &.{},

pub const Output = struct {
    relation: RelationId,
    /// Declared in the query rather than in the saved model.
    in_query: bool,
};

pub const Ref = u32;
pub const RelationId = u32;
pub const DeclarationKind = enum { relation, variable, requirement, minimize, maximize };
/// Solver domain; every decision has scalar type f64 in expressions.
pub const DecisionType = enum {
    binary,
    integer,
    continuous,

    /// Implicit bounds before the `choose` body narrows them.
    pub fn defaultBounds(kind: DecisionType) struct { lower: f64, upper: f64 } {
        return if (kind == .binary)
            .{ .lower = 0, .upper = 1 }
        else
            .{ .lower = -std.math.inf(f64), .upper = std.math.inf(f64) };
    }
};
pub const Type = types.Type;
/// Result categories, not structural types: tuples and relations omit schemas.
pub const ResultKind = union(enum) {
    scalar: Type,
    tuple,
    relation,
    formula,

    pub fn name(kind: ResultKind) []const u8 {
        return switch (kind) {
            .scalar => |scalar| @tagName(scalar),
            .tuple => "tuple",
            .relation => "relation",
            .formula => "formula",
        };
    }
};
pub const Location = struct { line: usize, column: usize, start: usize, end: usize };
pub const EntityLiteral = struct { entity: RelationId, value: Value, location: Location };
pub const IntegrityCheck = struct {
    report: RelationId,
    location: Location,
    kind: union(enum) { cast: RelationId, contribution },
    /// After inlining, one source site can occur in multiple definitions.
    owners: []const RelationId,
};
const Coverage = struct { report: RelationId, keys: usize, positions: []const usize, token: Ast.TokenIndex };
pub const KeyGroup = struct { column: u32, entity: RelationId };
pub const Relation = struct {
    name: []const u8,
    columns: []const Type,
    requires_binding: bool = false,
    kind: DeclarationKind = .relation,
    /// Decision columns follow key_count keys in variable declarations.
    key_count: usize = 0,
    decisions: []const DecisionType = &.{},
    /// The public relation of a candidate family or exactly-one requirement.
    choice_view: ?RelationId = null,
    /// Backing candidate relation of a finite choice, when grounding.
    choice_bits: ?RelationId = null,
    /// An `expect` (kind `requirement`): an expectation, a formula that must
    /// hold. Its columns are the variables its leading `forall`s quantify;
    /// its body calls the relation of its instances (`instances`) and states
    /// what they must satisfy. Its false instances are reported instead of
    /// making the model infeasible.
    expect: bool = false,
    /// Generated expectations on the final keys of an exact head. The
    /// promised domain is the instance relation of the completeness check.
    head_domain: ?struct { target: RelationId, promised: RelationId, complete: bool } = null,
    /// The instances of a quantified expectation or requirement, `{name}$domain`:
    /// the rows its `forall` ranges and `implies` antecedents select. Never
    /// inlined, so the body keeps the call that names its domain.
    instances: bool = false,
    /// One side of the comparison an expectation checks, `{name}$left` or
    /// `{name}$right`: the instance keys, then the side's value, so a run
    /// shows what a failing instance compared. `names` ends with the side's
    /// source text. Evaluated with its expectation, never read.
    side: bool = false,
    /// An expectation declared in an entity: the entity, whose keys its instances
    /// are, so a run reports them as keys of it (`Job "j"`).
    entity: ?RelationId = null,
    /// An expectation's variable per column, to name the instances a run reports.
    /// Empty otherwise.
    names: []const []const u8 = &.{},
    /// The input columns of an arrow or an entity: at most one
    /// row per value of these columns. Empty without a key.
    key_columns: []const u32 = &.{},
    /// Empty key (0) for a declared scalar, or leading key width for a
    /// generated solution table. Ordinary sets have no such constraint.
    read_prefix: ?u32 = null,
    /// Module constants share the declaration namespace but have no rows.
    module_constant: bool = false,
    /// A source definition requires explicit keys for a value read.
    user_definition: bool = false,
    /// Per column of a data relation (one defined by literal rows or
    /// external data): the entity relation whose keys the column holds, so
    /// a run can report values that are not keys of it. Empty otherwise. An
    /// entity's own key column is null: its rows define those keys.
    key_of: []const ?RelationId = &.{},
    /// Of a data relation, as `key_of`: the columns holding keys of an
    /// entity with a composite key, one group per key (as many columns as
    /// the entity has key columns, from `column`).
    key_groups: []const KeyGroup = &.{},
    /// Per column: whether its values depend on a decision, inferred by
    /// `decisions` (empty when analysis failed first). Decision value
    /// columns are symbolic. Relations inlined at their calls
    /// (`requires_binding`) have no column of their own and none is symbolic.
    symbolic: []const bool = &.{},
    /// Whether a row holds depends on decision values (`decisions.zig`).
    guarded: bool = false,
    /// Whether it is a `choose` relation or reads one, through any number of
    /// relations (`Program.data` in Lean is the negation). Optimization
    /// rewrites only relations that do not, so it never changes this.
    reads_decisions: bool = false,
    /// A relation of a run's results that the model itself reads, such as
    /// `solution::plan::make::value` (`results_scheme`): its rows come from
    /// the latest solve, none before the first.
    results: bool = false,
    /// Whether it is such a relation or reads one, through any number of
    /// relations: its rows depend on the latest solve, so a run evaluates
    /// it again after each one. A requirement that does is lazy.
    reads_results: bool = false,
};
/// The scheme of the external sources that hold a run's results
/// (`connector/external.zig`). A model reads `<scheme>value/<decision>`,
/// `round`, `objective` and `status` through the `solution::` relations
/// analysis declares for it.
pub const results_scheme = "run://";

/// Whether the external source `table` holds results of the run.
pub fn isResultsTable(table: []const u8) bool {
    return std.mem.startsWith(u8, table, results_scheme);
}
pub const Definition = struct {
    pub const Bound = struct { decision: usize, side: enum { lower, upper, fixed }, value: Ref };
    bounds: []const Bound = &.{},
    relation: RelationId,
    parameters: []const Ref,
    /// Half-open range of instructions belonging to this definition.
    start: Ref,
    end: Ref,
    body: Ref,
    /// The positions in `parameters` of the head parameters typed by an
    /// entity (`p: Plant`), which range over its keys: a domain for the
    /// groups of the body's aggregates (`Core.Reduce.undomained`).
    /// Positions, not refs, so passes that renumber instructions
    /// (`optimize`) copy them unchanged.
    domain_columns: []const u32 = &.{},
};
pub const Value = types.Value;
/// The columns of an external source one scan reads: of `width` source
/// columns, column `columns[i]` as `types[i]`.
pub const ExternalSource = struct { table: []const u8, width: u32, columns: []const u32, types: []const Type };
/// A relation changed by deltas: `target = (base \ remove) ∪ insert`, where
/// `base` (`{target}$base`) holds the target's own, unchanged rows.
pub const Change = struct { target: RelationId, base: RelationId };
pub const Selection = struct { relation: RelationId, target: RelationId, kind: enum { remove, update }, location: Location };
pub const Aggregate = struct {
    /// The aggregates of `std` (`std::sum`), under the same names.
    pub const Kind = enum {
        sum,
        count,
        min,
        max,
        avg,
        argmin,
        argmax,
        median,
        quantile,
        stddev,
        stringAgg,

        /// Statistics of data (`evaluation/statistics.zig`): no decision
        /// may reach their arguments.
        pub fn dataOnly(kind: Kind) bool {
            return switch (kind) {
                .sum, .count, .min, .max, .avg => false,
                .argmin, .argmax, .median, .quantile, .stddev, .stringAgg => true,
            };
        }

        /// Whether a group with contributions may have no value (a total
        /// out of range, a deviation of one contribution).
        pub fn partial(kind: Kind) bool {
            return switch (kind) {
                .sum, .avg, .median, .quantile, .stddev => true,
                .count, .min, .max, .argmin, .argmax, .stringAgg => false,
            };
        }
    };
    kind: Kind,
    /// The value is last, after the identity (`count` has none); `argmin`
    /// and `argmax` have the result's term, then the criterion.
    arguments: []const Ref,
    result: Ref,
    location: Location,
    /// The constant second argument of `quantile` (an f64 in [0, 1]) and
    /// `stringAgg` (the separator).
    parameter: ?Value = null,
    /// A constant `orelse`: the value of a group without contributions,
    /// typed as the result (`resolveTypes`). A default that is no constant
    /// is a disjunction around the reduce instead (`lowerReducer`).
    default: ?Value = null,
};
/// Whether the value `ref` reads only variables `known` has (`known.get`):
/// the one definition of a bound value, for the safety check and the planner.
pub fn valueKnown(instructions: []const Inst, ref: Ref, known: anytype) bool {
    return switch (instructions[ref].data) {
        .math => |math| valueKnown(instructions, math.input, known),
        .convert => |conv| valueKnown(instructions, conv.input, known),
        .builtin => |b| for (b.inputs) |input| {
            if (!valueKnown(instructions, input, known)) break false;
        } else true,
        .string_match => |s| valueKnown(instructions, s.lhs, known) and valueKnown(instructions, s.rhs, known),
        .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |pair| valueKnown(instructions, pair.lhs, known) and valueKnown(instructions, pair.rhs, known),
        .constant => true,
        else => known.get(ref),
    };
}

pub const Inst = struct {
    result_kind: ResultKind,
    /// The negated guard generated for an `if` must select rows from data.
    conditional_guard: bool = false,
    /// Domain filter of a value branch (`if` or `orelse`).
    value_guard: bool = false,
    /// Existential witnesses of an explicit local relation projection.
    domain_projection: bool = false,
    /// A test of the selected row, as opposed to a scan of all candidates.
    choice_test: bool = false,
    location: Location,
    data: Data,

    pub const Binary = struct { lhs: Ref, rhs: Ref };
    pub const Data = union(enum) {
        /// A head variable, not a supplied runtime input. Like `variable`, it
        /// acquires a finite range from the body rather than from declaration.
        arg: []const u8,
        variable: []const u8,
        constant: Value,
        call: struct { relation: RelationId, arguments: []const Ref },
        /// Owned source name; of its `width` columns, argument i reads
        /// column `columns[i]` (ascending), typed as the argument. Unread
        /// columns (`_`) are absent.
        external: struct { table: []const u8, width: u32, columns: []const u32, arguments: []const Ref },
        /// `groups`: the variables bound around the reducer that it reads,
        /// one result per binding (`decisions` checks that they are bound).
        reduce: struct {
            input: ?Ref,
            post: ?Ref,
            groups: []const Ref,
            locals: []const Ref,
            aggregates: []const Aggregate,
            /// Until report generation, the input of an exact contribution
            /// is `domain and projection`. Its keys precede the private locals.
            coverage: ?*const Coverage = null,
        },
        equal: Binary,
        not_equal: Binary,
        less: Binary,
        less_equal: Binary,
        greater: Binary,
        greater_equal: Binary,
        add: Binary,
        subtract: Binary,
        multiply: Binary,
        divide: Binary,
        /// Truncated integer remainder: `lhs - (lhs / rhs) * rhs`.
        remainder: Binary,
        math: struct { function: types.MathFunction, input: Ref },
        convert: struct { function: types.Conversion, input: Ref },
        string_match: struct { function: types.StringFunction, lhs: Ref, rhs: Ref },
        /// A data-only `std::` function of `inputs` (`types.Builtin`); the
        /// value is the call's output argument.
        builtin: struct { function: types.Builtin, inputs: []const Ref },
        logical_and: Binary,
        logical_or: Binary,
        logical_not: Ref,
        exists: struct { variables: []const Ref, body: Ref },
        forall: struct { variable: Ref, relation: RelationId, body: Ref },
        /// Literal rows contain scalar refs; facts contains row refs.
        row: []const Ref,
        /// Unary integer facts in the half-open interval [lhs, rhs).
        range: Binary,
        facts: []const Ref,
        empty: void,
        /// One zero-column tuple: the domain of a standalone decision family.
        unit: void,
    };
};

pub const Diagnostic = struct {
    tag: Tag,
    location: Location,
    message: []const u8,
    /// Messages and notes are owned by AIR (or static), never analysis scratch.
    notes: []const Note = &.{},
    help: ?[]const u8 = null,
    pub const Note = struct { location: Location, message: []const u8 };
    /// Tags name what a diagnostic is about, not where it was found.
    pub const Tag = enum {
        syntax_error,
        unknown_relation,
        unbound_variable,
        duplicate_variable,
        arity_mismatch,
        type_mismatch,
        uninferred_type,
        invalid_literal,
        unsafe_variable,
        /// Recursion with no well-defined result (through a negation or an
        /// aggregate), or a change that reads what it changes.
        recursion,
        invalid_declaration,
        invalid_aggregate,
        unknown_builtin,
        unknown_table,
        unknown_column,
        unsupported_column_type,
        catalog_error,
        /// Something that must be data (known before solving) is
        /// decision-dependent, or a declaration reads the wrong stage: a
        /// check reads a decision, a requirement none, a definition an output.
        stage,
        /// A decision-dependent operation the LP/MIP backends cannot state:
        /// it is not linear in the decisions.
        nonlinear,
        /// Entity declarations, keys, fields and casts.
        entity,
        /// Names: shadowing, `use` declarations, files, modules, reserved names.
        name,
        /// insert, remove and update.
        change,
    };
};

/// Semantic failures are returned in diagnostics; allocation failures are errors.
/// Integers infer i64 by default, or u64 when required by a column's literals.
/// No implicit integer/float or string/numeric conversions are performed.
pub fn analyze(gpa: Allocator, tree: *const Ast) Allocator.Error!Air {
    return analyzeWithCatalog(gpa, tree, null);
}

/// The catalog is borrowed for this call only. All schema-derived
/// names and diagnostics retained by AIR are owned by its arena.
pub fn analyzeWithCatalog(gpa: Allocator, tree: *const Ast, catalog: ?Catalog) Allocator.Error!Air {
    return analyzeWithOptions(gpa, tree, .{ .catalog = catalog });
}

pub const Options = struct {
    /// Borrowed for the analysis call only.
    catalog: ?Catalog = null,
    /// Query mode: decision values are ordinary data defined elsewhere in the
    /// source, so `choose` and `require` declarations are skipped and objectives
    /// become plain relations. Declarations starting at or after this byte
    /// offset (the query) may not declare into any top-level module (or
    /// name) used before it, so a query cannot extend or shadow the model.
    query_start: ?usize = null,
    /// Query mode: where the generated prelude (decision values read from
    /// the run, `query.zig`) starts. Its heads state the run's scalar types,
    /// which take the entity types the model gives them.
    prelude_start: ?usize = null,
    /// Query mode: the saved model's expectations that hold after solving
    /// (`Air.after_solve`). They are analyzed with the outputs, over the
    /// run's decision values; the model's other expectations are skipped.
    after_solve: []const []const u8 = &.{},
    /// Require every `define` head parameter to state its type, except in an
    /// entity's definitions; off while `mica fmt --add-types` adds them.
    require_types: bool = true,
    /// Run every optimization pass: AIR rewrites (`optimize.zig`), plan
    /// rewrites, and evaluator strategies (join ordering, leapfrog joins,
    /// fused filters). `mica build run` optimizes; queries do not.
    ///
    /// Optimized compilation only preserves what is observable: requirement
    /// instances, the solver model (decisions with kinds and bounds, rows per
    /// instance, objectives), the solution, and which declarations of the
    /// observable closure (`observable`) reach an undefined operation.
    /// Intermediate relations are internal: the rows of a `define` (even one a
    /// requirement depends on) need not be exact or even materialized, so
    /// passes may inline, restrict or drop them. A rewrite must never change
    /// whether a partial operation is reached, so a pass never restricts the
    /// rows reaching one. Definitions outside the closure may be dropped with
    /// their reports. Unoptimized compilation evaluates every relation.
    optimize: bool = false,
    /// The model's files within the analyzed source (`SourceSet`), borrowed
    /// for the call. Each file is a module (`module data;` adds
    /// `data.mica`), and every file may name every declaration. With them,
    /// `use` declarations serve their own file, and each module and each declaration
    /// outside one belongs to one file: below its file's module, a
    /// top-level module of the file, or the file's own module. Null
    /// analyzes the source as one file: a single model file, or a query over a
    /// saved model whose files were checked when it ran.
    files: ?Files = null,
};

pub const Files = struct {
    paths: []const []const u8,
    /// Offset where each file's part of the source starts, its module
    /// wrapper included (`SourceSet.regions`), ascending.
    starts: []const usize,
    /// The module of each file, `data::inputs`; empty for a root file.
    modules: []const []const u8,
};

pub fn analyzeWithOptions(gpa: Allocator, tree: *const Ast, options: Options) Allocator.Error!Air {
    const catalog = options.catalog;
    const status = progress.start("Analyzing", 0);
    defer status.end();
    const block = profile.beginBlock("air.analyze");
    defer profile.endBlock(block);
    var result: Air = .{ .arena = std.heap.ArenaAllocator.init(gpa), .optimized = options.optimize };
    errdefer result.deinit();
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer {
        const span = profile.beginBlock("air.free_scratch");
        defer profile.endBlock(span);
        scratch.deinit();
    }
    if (options.files) |files| {
        assert(files.paths.len == files.starts.len and files.paths.len == files.modules.len);
        assert(files.starts.len != 0 and files.starts[0] <= tree.source.len);
    }
    var a: Analyzer = .{ .gpa = result.arena.allocator(), .scratch = scratch.allocator(), .tree = tree, .catalog = catalog, .query_start = options.query_start, .prelude_start = options.prelude_start, .require_types = options.require_types, .after_solve_names = options.after_solve, .files = options.files };
    {
        const span = profile.beginBlock("air.run");
        defer profile.endBlock(span);
        a.run() catch |err| switch (err) {
            error.AnalysisFailed => {},
            error.OutOfMemory => return error.OutOfMemory,
        };
    }
    result.relations = a.relations.items;
    result.definitions = a.definitions.items;
    result.instructions = a.instructions.items;
    result.diagnostics = a.diagnostics.items;
    const changes = try result.arena.allocator().alloc(Change, a.deltas.items.len);
    for (changes, a.deltas.items) |*change, delta| change.* = .{ .target = delta.target, .base = delta.base };
    result.changes = changes;
    var selections: std.ArrayList(Selection) = .empty;
    for (a.delta_declarations.items) |declaration| {
        if (declaration.kind == .insert) continue;
        const delta = a.changing(declaration.relation) orelse continue;
        try selections.append(result.arena.allocator(), .{
            .relation = declaration.relation,
            .target = delta.target,
            .kind = if (declaration.kind == .remove) .remove else .update,
            .location = a.locations[declaration.token],
        });
    }
    result.selections = selections.items;
    result.outputs = a.outputs.items;
    result.entity_literals = a.entity_literals.items;
    result.integrity_checks = a.integrity_checks.items;
    result.output_count = a.outputs.items.len + a.skipped_outputs.count();
    result.after_solve = a.after_solve.items;
    if (result.diagnostics.len == 0) {
        {
            const span = profile.beginBlock("air.calls");
            defer profile.endBlock(span);
            result.calls = try Calls.init(result.arena.allocator(), result.relations.len, result.definitions, result.instructions);
        }
        var decisions: std.ArrayList(RelationId) = .empty;
        for (a.relations.items, 0..) |relation, id| if (relation.kind == .variable) try decisions.append(scratch.allocator(), @intCast(id));
        {
            const span = profile.beginBlock("air.reads_decisions");
            defer profile.endBlock(span);
            for (a.relations.items, try result.calls.callers.reach(scratch.allocator(), decisions.items)) |*relation, reads| relation.reads_decisions = reads;
        }
        if (a.results.items.len != 0) {
            const sources = try scratch.allocator().alloc(RelationId, a.results.items.len);
            for (sources, a.results.items) |*source, declared| source.* = declared.relation;
            for (a.relations.items, try result.calls.callers.reach(scratch.allocator(), sources)) |*relation, reads| relation.reads_results = reads;
        }
        // The passes below rewrite instructions in place.
        var instructions: []Inst = a.instructions.items;
        if (options.query_start == null) {
            if (try groundingSlice(scratch.allocator(), a.gpa, &result, &a.after_solve)) |keep| {
                // A later query can use a definition no solver root reads.
                result.unoptimized_sources = try optimize.externalSources(a.gpa, &result);
                instructions = try optimize.retain(&result, keep);
            }
        }
        result.after_solve = a.after_solve.items;
        {
            const span = profile.beginBlock("air.constant_fold");
            defer profile.endBlock(span);
            constant_fold.run(instructions);
        }
        const decisions_span = profile.beginBlock("air.decision_analysis");
        const checked = try decision_analysis.run(scratch.allocator(), result.arena.allocator(), &result);
        profile.endBlock(decisions_span);
        for (a.relations.items, checked.symbolic, checked.guarded) |*relation, symbolic, guarded| {
            relation.symbolic = symbolic;
            relation.guarded = guarded;
        }
        // Lowering relied on `symbolic_heads` covering the inferred columns.
        // A requirement's keys and instances are not marked: planning
        // rejects a decision value bound there.
        for (a.symbolic_heads, checked.symbolic[0..a.symbolic_heads.len], a.relations.items[0..a.symbolic_heads.len]) |marks, symbolic, relation| {
            if (marks.len != symbolic.len) continue;
            if (relation.kind == .requirement or relation.instances or checked.diagnostic != null) continue;
            for (marks, symbolic) |mark, inferred| assert(mark or !inferred);
        }
        {
            const span = profile.beginBlock("air.drop_decision_identities");
            defer profile.endBlock(span);
            try dropDecisionIdentities(result.arena.allocator(), instructions, checked.variables);
        }
        if (checked.diagnostic) |diagnostic| {
            try a.diagnostics.append(a.gpa, diagnostic);
            result.diagnostics = a.diagnostics.items;
        } else if (options.query_start == null) {
            const span = profile.beginBlock("air.decision_use");
            defer profile.endBlock(span);
            if (try decisionUse(&result, checked.symbolic)) |diagnostic| {
                try a.diagnostics.append(a.gpa, diagnostic);
                result.diagnostics = a.diagnostics.items;
            }
        }
    }
    // After every check, so diagnostics never depend on the passes.
    if (result.diagnostics.len == 0) {
        const span = profile.beginBlock("air.optimize");
        defer profile.endBlock(span);
        try optimize.run(gpa, &result);
    }
    return result;
}

/// Only uses in the optimization problem demand a symbolic interpretation.
/// Outputs and deferred expectations elaborate the same source again with
/// solved decision values. Run this after ordinary type and scope checking
/// but before checking linearity and symbolic membership.
fn groundingSlice(scratch: Allocator, owned: Allocator, air: *const Air, after_solve: *std.ArrayList([]const u8)) Allocator.Error!?[]bool {
    // An expectation of several conjuncts is several relations
    // (`{name}${i}`), each with its instances (`{name}$domain`): if one reads
    // a decision, all of them hold after solving.
    var names: std.StringArrayHashMapUnmanaged(void) = .empty;
    for (air.relations) |relation| {
        if (relation.head_domain) |check| if (air.relations[check.target].kind == .variable) continue;
        if (relation.expect and relation.kind == .requirement and (relation.reads_decisions or relation.reads_results)) try names.put(scratch, displayName(relation.name), {});
    }
    for (names.keys()) |name| try after_solve.append(owned, name);
    var roots: std.ArrayList(RelationId) = try .initCapacity(scratch, air.relations.len);
    for (air.relations, 0..) |relation, id| {
        if ((relation.expect or relation.instances or relation.side) and names.contains(displayName(relation.name))) continue;
        // Keep data definitions (including their independent checks) and
        // all solver declarations, including lazy requirements. A report
        // belongs to its use site, even when its own body is data-only.
        if (relation.kind == .relation and !relation.instances and !relation.side and
            (relation.reads_decisions or relation.reads_results or isIntegrityReport(air, @intCast(id)))) continue;
        roots.appendAssumeCapacity(@intCast(id));
    }
    if (roots.items.len == air.relations.len) return null;
    for (air.changes) |change| try roots.append(scratch, change.target);
    try air.includeIntegrityRoots(scratch, &roots);
    const keep = try air.calls.callees.reach(scratch, roots.items);
    return if (std.mem.indexOfScalar(bool, keep, false) != null) keep else null;
}

/// A requirement constrains decisions: the first requirement that reads no
/// decision. Owned by the result arena.
fn decisionUse(air: *Air, symbolic: []const []const bool) Allocator.Error!?Diagnostic {
    const scratch = air.arena.child_allocator;
    // Per relation, from one pass over the definitions: where its first
    // definition's body is, and whether a definition calls a
    // decision-dependent relation.
    const firsts = try scratch.alloc(?Location, air.relations.len);
    defer scratch.free(firsts);
    @memset(firsts, null);
    const reads = try scratch.alloc(bool, air.relations.len);
    defer scratch.free(reads);
    @memset(reads, false);
    for (air.definitions) |definition| {
        const id = definition.relation;
        if (firsts[id] == null) firsts[id] = air.instructions[definition.body].location;
        if (reads[id]) continue;
        for (air.instructions[definition.start..definition.end]) |inst| {
            if (inst.data != .call) continue;
            const callee = inst.data.call.relation;
            // A relation whose rows hold under decision values reads them too.
            if (std.mem.indexOfScalar(bool, symbolic[callee], true) != null or air.relations[callee].guarded) {
                reads[id] = true;
                break;
            }
        }
    }
    for (air.relations, 0..) |relation, id| {
        if (relation.kind != .requirement or relation.expect or reads[id]) continue;
        const location = firsts[id] orelse continue;
        return .{
            .tag = .stage,
            .location = location,
            .message = try std.fmt.allocPrint(air.arena.allocator(), "requirement '{s}' reads no decision, so the solver has nothing to choose: it is data, and holds or not before solving", .{relation.name}),
            .help = "To validate data, declare it with `expect` instead of `require`: every instance of an expectation must hold, or the run reports it.",
        };
    }
    return null;
}

/// A relation's name as the user wrote it: generated relations
/// (`r$domain`, `r$1`) are named after the declaration they belong to, and
/// those of no declaration (`$range0`) have an empty name.
pub fn displayName(name: []const u8) []const u8 {
    return name[0 .. std.mem.indexOfScalar(u8, name, '$') orelse name.len];
}

/// Why `start` is decision-dependent, as notes along a shortest chain of
/// reads from it to a decision: "'used' reads 'assign', a decision". Reads
/// within one declaration (its generated relations) are skipped. Empty when
/// `start` is a decision or reads none. Notes are allocated in `a`; `scratch`
/// holds the search.
pub fn decisionChain(air: *const Air, a: Allocator, scratch: Allocator, start: RelationId) Allocator.Error![]const Diagnostic.Note {
    const Step = struct { from: RelationId, location: Location };
    const parents = try scratch.alloc(?Step, air.relations.len);
    @memset(parents, null);
    var queue: std.ArrayList(RelationId) = .empty;
    try queue.append(scratch, start);
    var head: usize = 0;
    const found: ?RelationId = search: while (head < queue.items.len) : (head += 1) {
        const id = queue.items[head];
        if (air.relations[id].kind == .variable) break :search id;
        for (air.definitions) |definition| {
            if (definition.relation != id) continue;
            for (air.instructions[definition.start..definition.end]) |inst| {
                const callee = switch (inst.data) {
                    .call => |c| c.relation,
                    .forall => |q| q.relation,
                    else => continue,
                };
                if (callee == start or parents[callee] != null) continue;
                parents[callee] = .{ .from = id, .location = inst.location };
                try queue.append(scratch, callee);
            }
        }
    } else null;
    const decision = found orelse return &.{};
    var notes: std.ArrayList(Diagnostic.Note) = .empty;
    var to = decision;
    while (parents[to]) |step| : (to = step.from) {
        const from_name = displayName(air.relations[step.from].name);
        const to_name = displayName(air.relations[to].name);
        if (from_name.len == 0 or std.mem.eql(u8, from_name, to_name)) continue;
        try notes.append(a, .{ .location = step.location, .message = if (to == decision)
            try std.fmt.allocPrint(a, "'{s}' reads '{s}', a decision", .{ from_name, to_name })
        else
            try std.fmt.allocPrint(a, "'{s}' reads '{s}'", .{ from_name, to_name }) });
    }
    std.mem.reverse(Diagnostic.Note, notes.items);
    return notes.items;
}

/// A reducer's contributions are the distinct assignments of its data
/// variables: a decision-valued `for` variable is determined by the data ones
/// that select it, so it is dropped from each aggregate's identity
/// arguments (the value, last for all but `count`, stays).
fn dropDecisionIdentities(a: Allocator, instructions: []Inst, decision: []const bool) Allocator.Error!void {
    for (instructions) |*inst| switch (inst.data) {
        .reduce => |r| {
            const aggregates = try a.dupe(Aggregate, r.aggregates);
            for (aggregates) |*agg| {
                // A decision in a statistic is an error (`decisions`).
                if (agg.kind.dataOnly()) continue;
                const identity = if (agg.kind == .count) agg.arguments.len else agg.arguments.len - 1;
                var kept: std.ArrayList(Ref) = .empty;
                for (agg.arguments, 0..) |arg, i| {
                    const local = std.mem.indexOfScalar(Ref, r.locals, arg) != null;
                    if (i < identity and local and decision[arg]) continue;
                    try kept.append(a, arg);
                }
                agg.arguments = kept.items;
            }
            inst.data.reduce.aggregates = aggregates;
        },
        else => {},
    };
}

pub fn deinit(air: *Air) void {
    air.arena.deinit();
    air.* = undefined;
}

/// The observable closure of an optimized compilation, indexed by relation
/// ID: decisions, requirements, objectives, and their transitive dependencies.
/// Even an unreferenced decision can have infeasible bounds.
/// Optimization preserves the requirement instances, solver
/// model and solution these determine, and which of them reach an undefined
/// operation; the rows of ordinary relations among them are internal
/// (`Options.optimize`). The caller owns the returned slice.
pub fn observable(air: *const Air, gpa: Allocator) Allocator.Error![]bool {
    assert(air.diagnostics.len == 0);
    var roots: std.ArrayList(RelationId) = try .initCapacity(gpa, air.relations.len);
    defer roots.deinit(gpa);
    for (air.relations, 0..) |relation, id| switch (relation.kind) {
        .variable, .requirement, .minimize, .maximize => roots.appendAssumeCapacity(@intCast(id)),
        // A keyed relation, one read by value, and a data relation with
        // entity-typed columns are evaluated even when nothing observable
        // reads them, so a duplicate key, a second row, or a value that is
        // no key of its entity never goes unnoticed (the entity is keyed, so
        // it is a root too).
        .relation => if (relation.side or relation.key_columns.len != 0 or relation.read_prefix != null or relation.key_of.len != 0 or relation.key_groups.len != 0 or isIntegrityReport(air, @intCast(id))) roots.appendAssumeCapacity(@intCast(id)),
    };
    return air.reachable(gpa, roots.items);
}

fn isIntegrityReport(air: *const Air, id: RelationId) bool {
    for (air.integrity_checks) |check| if (check.report == id) return true;
    return false;
}

/// `roots` and every relation their definitions call (`call` or `forall`),
/// transitively, indexed by relation ID. The caller owns the returned slice.
pub fn reachable(air: *const Air, gpa: Allocator, roots: []const RelationId) Allocator.Error![]bool {
    assert(air.diagnostics.len == 0);
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    return gpa.dupe(bool, try air.calls.callees.reach(scratch.allocator(), roots));
}

/// Close query roots under the checks of the relations they use. An
/// obligation can itself read data that requires checking. Keep those edges
/// separate from calls: they don't participate in recursion or scheduling.
pub fn includeIntegrityRoots(air: *const Air, arena: Allocator, roots: *std.ArrayList(RelationId)) Allocator.Error!void {
    var edges: std.ArrayList(Calls.Edge) = .empty;
    for (air.integrity_checks) |check| for (check.owners) |owner|
        try edges.append(arena, .{ .from = owner, .to = check.report });
    for (air.relations, 0..) |relation, id| {
        for (relation.key_of) |key| if (key) |entity| {
            try edges.append(arena, .{ .from = @intCast(id), .to = entity });
        };
        for (relation.key_groups) |group| try edges.append(arena, .{ .from = @intCast(id), .to = group.entity });
    }
    if (edges.items.len == 0) return;
    const checks = try Calls.Graph.init(arena, air.relations.len, edges.items, false);
    const seen = try arena.alloc(bool, air.relations.len);
    @memset(seen, false);
    var stack: std.ArrayList(RelationId) = try .initCapacity(arena, air.relations.len);
    for (roots.items) |id| {
        if (seen[id]) continue;
        seen[id] = true;
        stack.appendAssumeCapacity(id);
    }
    while (stack.pop()) |id| {
        for (air.calls.callees.get(id)) |next| {
            if (seen[next]) continue;
            seen[next] = true;
            stack.appendAssumeCapacity(next);
        }
        for (checks.get(id)) |next| {
            if (seen[next]) continue;
            seen[next] = true;
            stack.appendAssumeCapacity(next);
            try roots.append(arena, next);
        }
    }
}

/// Drops every definition `roots` do not reach (`reachable`), so planning
/// and evaluation do only the work the roots need. The kept definitions are
/// copied unchanged (renumbered into a compact instruction array), so their
/// relations have exactly the rows they had; relations keep their IDs. For
/// an unoptimized compilation such as a query, whose roots are its outputs.
/// Replaced instructions stay in the arena until `deinit`.
pub fn retainReachable(air: *Air, gpa: Allocator, roots: []const RelationId) Allocator.Error!void {
    assert(!air.optimized);
    const keep = try air.reachable(gpa, roots);
    defer gpa.free(keep);
    _ = try optimize.retain(air, keep);
    for (roots) |id| assert(keep[id]);
}

/// Column names of relation `id` for table headings: the parameter names of
/// its first definition, or `k0`, `k1`, ... when it has none (an external
/// or generated relation). Names point into `air` or are allocated in `a`.
pub fn columnNames(air: *const Air, a: Allocator, id: RelationId) Allocator.Error![]const []const u8 {
    const width = air.relations[id].columns.len;
    const names = try a.alloc([]const u8, width);
    const parameters: []const Ref = for (air.definitions) |definition| {
        if (definition.relation == id) break definition.parameters;
    } else &.{};
    for (names, 0..) |*name, i| name.* = if (parameters.len == width) switch (air.instructions[parameters[i]].data) {
        .arg => |text| text,
        else => try std.fmt.allocPrint(a, "k{d}", .{i}),
    } else try std.fmt.allocPrint(a, "k{d}", .{i});
    return names;
}

test "observable relations include the dependencies of disconnected decisions" {
    const gpa = std.testing.allocator;
    const source =
        \\use std::{sum};
        \\define node { 0..4 }
        \\define edge { (0, 1); (1, 2) }
        \\define reach(x: i64, y: i64) { edge(x, y) or exists z { reach(x, z) and edge(z, y) } }
        \\define dead(x: i64) { node(x) and x > 1 }
        \\define deader(x: i64) { dead(x) }
        \\define safe(x: i64) { forall y in node { y >= 0 } and node(x) }
        \\choose pick(x: i64) -> (v: binary) { node(x) }
        \\choose unused(x: i64) -> (v: binary) { dead(x) }
        \\require covered { forall x where reach(0, x) { exists v { pick(x, v) and v >= 1 } } }
        \\minimize cost { sum { v for x, v where safe(x) and pick(x, v) } }
    ;
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    var air = try analyze(gpa, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    const visible = try air.observable(gpa);
    defer gpa.free(visible);
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    for (air.relations, visible) |relation, seen| try out.writer.print("{s} {s}\n", .{ if (seen) "+" else "-", relation.name });
    try snaptest.snap(@src(),
        \\+ node
        \\+ edge
        \\+ reach
        \\+ dead
        \\- deader
        \\+ safe
        \\+ pick
        \\+ unused
        \\+ covered
        \\+ covered$domain
        \\+ cost
        \\
    ).diff(out.written());
}

test "headless literal rows infer arity and extend relations" {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa, "define prices { (1, 5.0); (2, 7.5) } define price(i: i64, c: f64) { prices(i, c) } define price { (3, 8.0) } define week { 0..7 }");
    defer tree.deinit(gpa);
    var air = try analyze(gpa, &tree);
    defer air.deinit();
    for (air.diagnostics) |d| std.debug.print("{s}\n", .{d.message});
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    for (air.relations) |relation| {
        if (std.mem.eql(u8, relation.name, "prices") or std.mem.eql(u8, relation.name, "price")) try std.testing.expectEqualSlices(Type, &.{ .i64, .f64 }, relation.columns);
        if (std.mem.eql(u8, relation.name, "week")) try std.testing.expectEqualSlices(Type, &.{.i64}, relation.columns);
    }
    for ([_]struct { source: [:0]const u8, message: []const u8 }{
        .{ .source = "define p { (1, 2); (3) }", .message = "expected 2 columns, found 1" },
        .{ .source = "define p { (1, \"a\"); (2, 3) }", .message = "incompatible scalar types: string and numeric" },
        .{ .source = "define p(x: i64) { x = 1 } define p { (1, 2) }", .message = "expected 1 columns, found 2" },
    }) |case| {
        var bad_tree = try Ast.parse(gpa, case.source);
        defer bad_tree.deinit(gpa);
        var bad = try analyze(gpa, &bad_tree);
        defer bad.deinit();
        try std.testing.expectEqualStrings(case.message, bad.diagnostics[0].message);
    }
}

test "a single literal row after a head holds its values" {
    try snaptest.snapOwned(@src(),
        \\relation @0 one(i64)
        \\relation @1 pair(i64, string)
        \\# Begin Relation AIR: one:
        \\  %0: i64 = arg("x") // 1:12
        \\  %1: i64 = constant(1) // 1:22
        \\  %2: tuple = row(%1) // 1:22
        \\  %3: relation = facts(%2) // 1:22
        \\  yield %3
        \\# End Relation AIR: one
        \\# Begin Relation AIR: pair:
        \\  %4: i64 = arg("a") // 1:38
        \\  %5: string = arg("b") // 1:46
        \\  %6: i64 = constant(2) // 1:60
        \\  %7: string = constant("b") // 1:63
        \\  %8: tuple = row(%6, %7) // 1:59
        \\  %9: relation = facts(%8) // 1:59
        \\  yield %9
        \\# End Relation AIR: pair
        \\
    , renderSource("define one(x: i64) { 1 } define pair(a: i64, b: string) { (2, \"b\",) }"));
}

test "decision domains reject conditional membership and symbolic bounds through helpers" {
    for ([_][:0]const u8{
        "define item {1;2} choose x(i in item) -> continuous; define active(i:i64) {i in item and x[i]>=1.0} choose y(i in active) -> binary;",
        "define item {1;2} choose x(i in item) -> continuous; define cap(i in item) -> f64 {2.0*x[i]} choose y(i in item) -> (v:continuous) {v<=cap[i]}",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(1, air.diagnostics.len);
        try std.testing.expectEqual(Diagnostic.Tag.stage, air.diagnostics[0].tag);
    }
}

test "entity choices lower to candidate bits, a selected view and exactly one per key" {
    const source =
        \\entity Machine(id: string);
        \\define Machine { "A"; "B" }
        \\define jobs { 1; 2 }
        \\choose assigned(j in jobs) -> (m: Machine) { m != "B" }
        \\require first { assigned(1, "A") }
    ;
    try snaptest.snapOwned(@src(),
        \\relation @0 Machine(string)
        \\relation @1 jobs(i64)
        \\relation @2 assigned(i64, string)
        \\variable @3 assigned$bits(i64, string, f64) keys=2 decisions=binary
        \\requirement @4 assigned$one(i64)
        \\relation @5 assigned$one$domain(i64)
        \\requirement @6 first()
        \\# Begin Relation AIR: Machine:
        \\  %0: string = arg("id") // 1:16
        \\  %1: relation = empty() // 1:1
        \\  yield %1
        \\# End Relation AIR: Machine
        \\# Begin Relation AIR: Machine:
        \\  %2: string = arg("k0") // 2:1
        \\  %3: string = constant("A") // 2:18
        \\  %4: tuple = row(%3) // 2:18
        \\  %5: string = constant("B") // 2:23
        \\  %6: tuple = row(%5) // 2:23
        \\  %7: relation = facts(%4, %6) // 2:18
        \\  yield %7
        \\# End Relation AIR: Machine
        \\# Begin Relation AIR: jobs:
        \\  %8: i64 = arg("k0") // 3:1
        \\  %9: i64 = constant(1) // 3:15
        \\  %10: tuple = row(%9) // 3:15
        \\  %11: i64 = constant(2) // 3:18
        \\  %12: tuple = row(%11) // 3:18
        \\  %13: relation = facts(%10, %12) // 3:15
        \\  yield %13
        \\# End Relation AIR: jobs
        \\# Begin Relation AIR: assigned$bits:
        \\  %14: i64 = arg("j") // 4:17
        \\  %15: string = arg("m") // 4:32
        \\  %16: f64 = arg("value") // 4:1
        \\  %17: formula = call(@1, %14) // 4:22
        \\  %18: string = constant("B") // 4:51
        \\  %19: formula = not_equal(%15, %18) // 4:48
        \\  %20: formula = logical_and(%17, %19) // 4:1
        \\  %21: formula = call(@0, %15) // 4:32
        \\  %22: formula = logical_and(%21, %20) // 4:32
        \\  yield %22
        \\# End Relation AIR: assigned$bits
        \\# Begin Relation AIR: assigned$one$domain:
        \\  %23: i64 = arg("j") // 4:17
        \\  %24: formula = call(@1, %23) // 4:22
        \\  yield %24
        \\# End Relation AIR: assigned$one$domain
        \\# Begin Relation AIR: assigned$one:
        \\  %25: i64 = arg("j") // 4:1
        \\  %26: formula = call(@5, %25) // 4:1
        \\  %27: string = variable("$candidate") // 4:1
        \\  %28: f64 = variable("$candidate") // 4:1
        \\  %29: formula = call(@3, %25, %27, %28) // 4:1
        \\  %30: f64 = variable("$sum") // 4:1
        \\  %31: formula = reduce(groups=%25; input=%29; @sum -> %30) // 4:1
        \\  %32: f64 = constant(1) // 4:1
        \\  %33: formula = equal(%30, %32) // 4:1
        \\  %34: formula = logical_and(%31, %33) // 4:1
        \\  %35: formula = exists(%30; %34) // 4:1
        \\  %36: formula = logical_and(%26, %35) // 4:1
        \\  yield %36
        \\# End Relation AIR: assigned$one
        \\# Begin Relation AIR: first:
        \\  %37: i64 = constant(1) // 5:26
        \\  %38: string = constant("A") // 5:29
        \\  %39: f64 = constant(1) // 5:17
        \\  %40: formula = call(@3, %37, %38, %39) // 5:17
        \\  yield %40
        \\# End Relation AIR: first
        \\
    , renderSource(source));
}

test "entity choices diagnose the original name, type and candidate predicate" {
    const source = "entity M(id: string); define M { \"a\" }\n";
    const text = try diagnosticsFor(&.{
        source ++ "choose pick -> Missing;",
        source ++ "choose pick -> (m: M, n: integer);",
        source ++ "choose pick -> M;\nchoose pick -> M;",
        source ++ "choose pick -> M;\nchoose other -> (m: M) {\n    pick = m\n}",
        source ++ "choose pick -> M;\ninsert pick { \"a\" }",
    });
    defer std.testing.allocator.free(text);
    try snaptest.snap(@src(),
        \\1: invalid_declaration: 2:16: unknown choice result type 'Missing'; expected an entity, binary, integer, or continuous
        \\2: invalid_declaration: 2:20: a choice cannot mix entity and numeric results; use separate declarations
        \\3: name: 3:1: duplicate declaration 'pick'
        \\4: stage: 4:5: the keys of 'other' must be data (known before solving), but this reads 'pick', a decision
        \\5: change: 3:1: insert, remove and update change relations declared with 'define'; 'pick' is a decision
        \\
    ).diff(text);
}

test "HiGHS eligibility rejects nonlinear AIR before planning" {
    const sources = [_][:0]const u8{
        "choose x -> (v: continuous); minimize cost { x[]*x[] }",
        "choose x -> (v: continuous); define square -> (t: f64) { exists v { x(v) and t=v*v } } minimize cost { square[] }",
        "choose x -> (v: continuous); require bound { exists v { x(v) and 1.0/v>=2.0 } }",
        "choose x -> (v: continuous); require bound { exists v { x(v) and v>2.0 } }",
        "choose x -> (v: continuous); require bound { exists v { x(v) and not (v<=1.0) } }",
        "choose x -> (v: continuous); choose b -> (u: binary); require bound { b[] >= 1 implies x[] != 2.0 }",
    };
    for (sources) |source| {
        var tree = try Ast.parse(std.testing.allocator, source);
        defer tree.deinit(std.testing.allocator);
        var air = try analyze(std.testing.allocator, &tree);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
        try std.testing.expectEqual(Diagnostic.Tag.nonlinear, air.diagnostics[0].tag);
        try std.testing.expect(air.diagnostics[0].location.end > air.diagnostics[0].location.start);
    }
}

test "disjunctions, negations and strict comparisons of integer decisions are eligible" {
    const sources = [_][:0]const u8{
        "choose x -> (v: continuous); require bound { exists v { x(v) and (v<=1.0 or v>=2.0) } }",
        "choose n -> (v: integer); require bound { not (n[] <= 1 and n[] >= -1) }",
        "choose n -> (v: integer); require bound { n[] != 3 and not (n[] > 7) }",
        "choose x -> (v: continuous); choose b -> (u: binary); require link { b[] >= 1 implies x[] <= 5.0 }",
    };
    for (sources) |source| {
        var tree = try Ast.parse(std.testing.allocator, source);
        defer tree.deinit(std.testing.allocator);
        var air = try analyze(std.testing.allocator, &tree);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
}

test "remainder takes integers only" {
    const sources = [_][:0]const u8{
        "define p(x: i64, z: i64) { x in 0..3 and z = x % 2 }",
        "define p(x: f64, z: f64) { x = 1.5 and z = x % 2.0 }",
        "choose x -> (v: integer); require even { exists v { x(v) and v % 2.0 = 0.0 } }",
    };
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    for (sources) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        if (air.diagnostics.len == 0) try out.writer.writeAll("ok\n");
        for (air.diagnostics) |d| try SourceDiagnostic.renderDiagnostic(&out.writer, "model.mica", source, d, false);
    }
    try snaptest.snap(@src(),
        \\ok
        \\model.mica:1:46: error: '%' takes integer operands, found f64
        \\  |
        \\1 | define p(x: f64, z: f64) { x = 1.5 and z = x % 2.0 }
        \\  |                                              ^
        \\model.mica:1:64: error: '%' takes integer operands, found f64
        \\  |
        \\1 | choose x -> (v: integer); require even { exists v { x(v) and v % 2.0 = 0.0 } }
        \\  |                                                                ^
        \\
    ).diff(out.written());
}

test "HiGHS eligibility preserves concrete products and affine MILP" {
    const source = "define data(k: i64,c: i64) { k in 0..3 and c=k*k } choose x(k: i64) -> (v: integer) { exists c { data(k,c) } } " ++
        "require bound { forall k where data(k,_) { exists c,r,v { data(k,c) and r = c as f64 and x(k,v) and r*v+2>=0 } } }";
    var tree = try Ast.parse(std.testing.allocator, source);
    defer tree.deinit(std.testing.allocator);
    var air = try analyze(std.testing.allocator, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
}

test "reducer membership diagnostic explains filter and supported rewrite" {
    const source =
        \\use std::{sum};
        \\choose chosen(k: i64) -> (selected: binary) { k in 0..3 }
        \\minimize count { sum { 1 for k, selected where chosen(k, selected) and selected = 1 } }
    ;
    var air = try analyzeSource(std.testing.allocator, source);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try SourceDiagnostic.renderDiagnostic(&out.writer, "model.mica", source, air.diagnostics[0], false);
    try snaptest.snap(@src(),
        \\model.mica:3:18: error: the filter of this sum decides which contributions it has, so it must be data (known before solving), but it is decision-dependent
        \\  |
        \\3 | minimize count { sum { 1 for k, selected where chosen(k, selected) and selected = 1 } }
        \\  |                  ^~~
        \\model.mica:3:81: note: this condition is decision-dependent
        \\  |
        \\3 | minimize count { sum { 1 for k, selected where chosen(k, selected) and selected = 1 } }
        \\  |                                                                                 ^
        \\help: Keep an aggregate's range and filter data. To count selected items, sum a binary decision over a fixed range instead of filtering on selected = 1; for a weighted total, sum data_weight * selected. State conditions on decision values in a `require`.
        \\
    ).diff(out.written());

    var fixed = try analyzeSource(std.testing.allocator, "use std::{sum}; choose chosen(k: i64) -> (selected: binary) { k in 0..3 } " ++
        "minimize count { sum { selected for k, selected where chosen(k, selected) } }");
    defer fixed.deinit();
    try std.testing.expectEqual(@as(usize, 0), fixed.diagnostics.len);
}

test "reducer membership diagnostic identifies a filtered helper relation" {
    var air = try analyzeSource(std.testing.allocator, "use std::{sum}; choose chosen(k: i64) -> (selected: binary) { k in 0..3 } " ++
        "define picked(k: i64) { exists selected { chosen(k, selected) and selected = 1 } } " ++
        "minimize count { sum { 1 for k where picked(k) } }");
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
    try std.testing.expectEqual(@as(usize, 2), air.diagnostics[0].notes.len);
    try std.testing.expectEqualStrings("'picked' is decision-dependent", air.diagnostics[0].notes[0].message);
    try std.testing.expectEqualStrings("'picked' reads 'chosen', a decision", air.diagnostics[0].notes[1].message);
}

/// Deterministic textual IR. References are program-wide instruction indices.
pub fn render(air: *const Air, w: *std.Io.Writer) std.Io.Writer.Error!void {
    const block = profile.beginBlock("air.render");
    defer profile.endBlock(block);
    assert(air.diagnostics.len == 0);
    for (air.relations, 0..) |relation, id| {
        try w.print("{s} @{d} {s}(", .{ @tagName(relation.kind), id, relation.name });
        for (relation.columns, 0..) |ty, i| {
            if (i != 0) try w.writeAll(", ");
            try w.writeAll(@tagName(ty));
        }
        try w.writeAll(")");
        if (relation.kind == .variable) {
            try w.print(" keys={d} decisions=", .{relation.key_count});
            for (relation.decisions, 0..) |decision, i| {
                if (i != 0) try w.writeAll(",");
                try w.writeAll(@tagName(decision));
            }
        }
        try w.writeByte('\n');
    }
    for (air.definitions) |definition| {
        const name = air.relations[definition.relation].name;
        try w.print("# Begin Relation AIR: {s}:\n", .{name});
        for (definition.start..definition.end) |i| {
            const inst = air.instructions[i];
            try w.print("  %{d}: {s} = {s}(", .{ i, inst.result_kind.name(), @tagName(inst.data) });
            switch (inst.data) {
                .arg, .variable => |text| try writeString(w, text),
                .constant => |value| switch (value) {
                    .string => |v| try writeString(w, v),
                    .bool => |v| try w.writeAll(if (v) "true" else "false"),
                    inline else => |v| try w.print("{d}", .{v}),
                },
                .call => |call| {
                    try w.print("@{d}", .{call.relation});
                    for (call.arguments) |arg| try w.print(", %{d}", .{arg});
                },
                .external => |external| {
                    try writeString(w, external.table);
                    try w.print("/{d}", .{external.width});
                    for (external.columns, external.arguments) |column, arg| try w.print(", {d}: %{d}", .{ column, arg });
                },
                .reduce => |reduce| {
                    try w.writeAll("groups=");
                    try writeRefs(w, reduce.groups);
                    if (reduce.input) |input| try w.print("; input=%{d}", .{input});
                    for (reduce.aggregates) |agg| try w.print("; @{s} -> %{d}", .{ @tagName(agg.kind), agg.result });
                    if (reduce.post) |post| try w.print("; post=%{d}", .{post});
                },
                .add, .subtract, .multiply, .divide, .remainder, .range, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .logical_and, .logical_or => |binary| try w.print("%{d}, %{d}", .{ binary.lhs, binary.rhs }),
                .math => |math| try w.print("std::math::{s}, %{d}", .{ types.stdName(math.function), math.input }),
                .convert => |conv| try w.print("%{d} {s}", .{ conv.input, conv.function.syntax() }),
                .string_match => |s| try w.print("std::string::{s}, %{d}, %{d}", .{ types.stdName(s.function), s.lhs, s.rhs }),
                .builtin => |b| {
                    try w.print("std::{t}::{s}", .{ b.function.module(), types.stdName(b.function) });
                    for (b.inputs) |input| try w.print(", %{d}", .{input});
                },
                .logical_not => |operand| try w.print("%{d}", .{operand}),
                .exists => |q| {
                    try writeRefs(w, q.variables);
                    try w.print("; %{d}", .{q.body});
                },
                .forall => |q| try w.print("%{d} in @{d}; %{d}", .{ q.variable, q.relation, q.body }),
                .row, .facts => |refs| try writeRefs(w, refs),
                .empty, .unit => {},
            }
            try w.print(") // {d}:{d}\n", .{ inst.location.line + 1, inst.location.column + 1 });
        }
        try w.print("  yield %{d}\n# End Relation AIR: {s}\n", .{ definition.body, name });
    }
}

pub fn renderAlloc(air: *const Air, gpa: Allocator) Allocator.Error![]u8 {
    var w: std.Io.Writer.Allocating = .init(gpa);
    defer w.deinit();
    air.render(&w.writer) catch return error.OutOfMemory;
    return w.toOwnedSlice();
}

pub fn renderDiagnostic(diagnostic: Diagnostic, w: *std.Io.Writer) std.Io.Writer.Error!void {
    try w.print("{d}:{d}: {s}", .{ diagnostic.location.line + 1, diagnostic.location.column + 1, diagnostic.message });
}

fn writeRefs(w: *std.Io.Writer, refs: []const Ref) std.Io.Writer.Error!void {
    for (refs, 0..) |ref, i| {
        if (i != 0) try w.writeAll(", ");
        try w.print("%{d}", .{ref});
    }
}

fn writeString(w: *std.Io.Writer, text: []const u8) std.Io.Writer.Error!void {
    try w.writeByte('"');
    for (text) |c| switch (c) {
        '"', '\\' => {
            try w.writeByte('\\');
            try w.writeByte(c);
        },
        '\n' => try w.writeAll("\\n"),
        '\r' => try w.writeAll("\\r"),
        '\t' => try w.writeAll("\\t"),
        0...8, 11, 12, 14...31 => try w.print("\\u00{x:0>2}", .{c}),
        else => try w.writeByte(c),
    };
    try w.writeByte('"');
}

const Analyzer = struct {
    const Error = Allocator.Error || error{AnalysisFailed};
    const TypeVar = u32;
    /// Candidate scalar types of a type variable, one bit per `Type` tag.
    const Mask = u16;
    const all_types: Mask = (1 << @backingInt(Type.unknown)) - 1;
    const integer_types: Mask = maskOf(&Type.integers);
    const float_types: Mask = maskOf(&Type.floats);
    const numeric_types: Mask = integer_types | float_types;
    /// `entity` is the nominal type of an entity's key (an index into
    /// `entities`, `no_entity` otherwise); `plain` marks a type a head states
    /// as a scalar type, which never becomes an entity's.
    const Cell = struct { parent: TypeVar, rank: u8 = 0, mask: Mask = all_types, integer_literal: bool = false, entity: u32 = no_entity, plain: bool = false, counted: bool = false, rows: bool = false };
    const no_entity = std.math.maxInt(u32);
    /// An `entity` declaration: its relation, its key columns (`width` of
    /// them from `key`, contiguous), and scope. With one key column, the
    /// entity is that column's type; with several (a composite key), a key
    /// is the tuple of their values, and a variable of the entity stands for
    /// one variable per key column (`Binding.parts`).
    const Entity = struct {
        name: []const u8,
        relation: RelationId,
        key: u32,
        width: u32 = 1,
        node: Ast.Node.Index,
        scope: *Scope,

        fn composite(e: Entity) bool {
            return e.width > 1;
        }
    };
    /// A column an external reference reads. Its term carries no type; the
    /// column takes the type inference gives the term. Strings borrow the
    /// AIR-owned table name and the scratch-owned catalog columns.
    const ExternalColumn = struct {
        type_var: TypeVar,
        /// The source column's own type; null for CSV text or without a catalog.
        source: ?Type,
        source_name: []const u8,
        source_type_name: []const u8,
        table: []const u8,
        column: u32,
        token: Ast.TokenIndex,
    };
    /// Scratch-owned adjacency lists, preserving definition order within each
    /// relation. Built once before expansion; indices refer to its templates.
    const DefinitionIndex = struct {
        offsets: []usize = &.{},
        entries: []usize = &.{},

        fn init(scratch: Allocator, relation_count: usize, definitions: []const Definition) Allocator.Error!DefinitionIndex {
            const offsets = try scratch.alloc(usize, relation_count + 1);
            @memset(offsets, 0);
            for (definitions) |definition| offsets[definition.relation + 1] += 1;
            for (1..offsets.len) |i| offsets[i] += offsets[i - 1];
            assert(offsets[relation_count] == definitions.len);
            const cursors = try scratch.dupe(usize, offsets[0..relation_count]);
            defer scratch.free(cursors);
            const entries = try scratch.alloc(usize, definitions.len);
            for (definitions, 0..) |definition, i| {
                entries[cursors[definition.relation]] = i;
                cursors[definition.relation] += 1;
            }
            return .{ .offsets = offsets, .entries = entries };
        }

        fn get(index: DefinitionIndex, id: RelationId) []const usize {
            assert(id + 1 < index.offsets.len);
            return index.entries[index.offsets[id]..index.offsets[id + 1]];
        }
    };
    /// A variable in scope. A variable of an entity with a composite key
    /// (`entity`) is one variable per key column, `parts`, in key order;
    /// `ref` is the first.
    const CastCheck = struct { site: u32, formula: Ref };
    const Binding = struct {
        name: []const u8,
        /// For a deferred local, `ref` and `parts` address its template.
        ref: Ref,
        local: ?*const Local = null,
        domain: ?Domain = null,
        domain_source: ?Ast.Node.Index = null,
        formula: bool = false,
        projection: ?usize = null,
        parts: []const Ref = &.{},
        entity: u32 = no_entity,
        record: ?RelationId = null,
        synthetic: bool = false,
    };
    /// A key of an entity with a composite key as a term: its key values.
    const Composite = struct { entity: u32, parts: []const Ref };
    /// A head parameter: `width` columns from `column`; `entity` is the
    /// entity with a composite key whose keys it holds, `no_entity` for a
    /// parameter of one column.
    const Param = struct { column: u32, width: u32 = 1, entity: u32 = no_entity };
    /// A cast `x as E` to an entity: `check` holds the keys of `E`
    /// (`{E}$as{n}`), and the cast lowers to `r = x and check(r)`.
    /// `report` (`{E}$as{n}$missing`) holds the values that reach the cast
    /// and are not keys of `E` (`buildCastReports`). A redundant cast, of a
    /// value already of type `E`, keeps neither.
    const CastSite = struct { node: Ast.Node.Index, entity: u32, check: RelationId, report: RelationId, token: Ast.TokenIndex, redundant: bool = false };
    const Edge = struct { from: RelationId, to: RelationId, negative: bool, token: Ast.TokenIndex };
    /// Scratch-owned CSR adjacency. Exact-sized offsets and targets permit
    /// sequential edge traversal without per-vertex allocations or hash maps.
    /// Owns returned instructions, operands, names, schemas, and diagnostics.
    gpa: Allocator,
    /// Analysis-only storage. Never used for a slice retained by an instruction.
    scratch: Allocator,
    tree: *const Ast,
    catalog: ?Catalog = null,
    query_start: ?usize = null,
    prelude_start: ?usize = null,
    require_types: bool = true,
    /// Query mode: `Options.after_solve`, borrowed.
    after_solve_names: []const []const u8 = &.{},
    /// Outside query mode: `Air.after_solve` (in the result arena), and the
    /// skipped ones among them, which read `solution::` relations.
    after_solve: std.ArrayList([]const u8) = .empty,
    skipped_expects: std.StringHashMapUnmanaged(void) = .empty,
    /// Query mode: first `::` segments of names declared before the query.
    reserved: std.StringHashMapUnmanaged(void) = .empty,
    /// Query mode: names the query declares, which the model and the
    /// prelude before it do not see (`visibleName`).
    query_names: std.StringHashMapUnmanaged(void) = .empty,
    /// Query mode: `Air.outputs`, owned by the result arena.
    outputs: std.ArrayList(Output) = .empty,
    /// Outside query mode: names of the skipped `output` declarations, so a
    /// call to one is explained rather than reported as unknown.
    skipped_outputs: std.StringHashMapUnmanaged(void) = .empty,
    /// Query mode: the model's `choose` declarations, whose saved values the
    /// prelude defines under the same names with scalar key columns.
    skipped_decisions: std.ArrayList(Declaration) = .empty,
    /// Query mode: the relations holding decisions' saved values, and how
    /// many leading columns are the decision's keys (`readKeys`).
    saved_decisions: std.ArrayList(struct { relation: RelationId, keys: usize }) = .empty,
    /// Outside query mode: whether a `use` brings in a name from `solution`.
    uses_results: bool = false,
    /// Outside query mode: whether a declaration other than an output or an
    /// expectation names the run's results, so they are declared
    /// (`declareResults`).
    needs_results: bool = false,
    /// Outside query mode: the `solution::` relations declared for the
    /// model to read, each defined by one scan of `table`.
    results: std.ArrayList(Results) = .empty,
    relations: std.ArrayList(Relation) = .empty,
    definitions: std.ArrayList(Definition) = .empty,
    instructions: std.ArrayList(Inst) = .empty,
    diagnostics: std.ArrayList(Diagnostic) = .empty,
    names: std.StringHashMapUnmanaged(RelationId) = .empty,
    families: std.StringHashMapUnmanaged(void) = .empty,
    definition_index: DefinitionIndex = .{},
    /// Per-AST-name cache; entries reference owned AIR strings. Each name node
    /// belongs to one lexical scope, so resolutions remain valid through lowering.
    resolved_names: []?[]const u8 = &.{},
    /// Per AST node (`resolveTermNames`): the aggregate a `reducer` node
    /// names, null for other nodes.
    aggregate_kinds: []?Aggregate.Kind = &.{},
    /// Per AST node (`resolveTermNames`): whether an identifier in a term
    /// names a relation, not a variable: `peak` reads `peak[]`. A variable
    /// in scope shadows a relation of its name, as in Rel.
    bare_reads: []bool = &.{},
    columns: std.ArrayList([]const TypeVar) = .empty,
    cells: std.ArrayList(Cell) = .empty,
    inst_types: std.ArrayList(?TypeVar) = .empty,
    /// Every read external column, in lowering order; typed by
    /// `typeExternalColumns` once all definitions are lowered.
    external_columns: std.ArrayList(ExternalColumn) = .empty,
    bindings: std.ArrayList(Binding) = .empty,
    edges: std.ArrayList(Edge) = .empty,
    locations: []Location = &.{},
    current_relation: RelationId = 0,
    /// Delay the missing annotation diagnostic until the body has constrained it.
    missing_head_type: ?struct { token: Ast.TokenIndex, ty: TypeVar } = null,
    definition_start: Ref = 0,
    bounds_forbidden: bool = false,
    pending: std.ArrayList(Pending) = .empty,
    pending_base: usize = 0,
    /// Per relation: the parameters of its first head, for `columnName`.
    /// Scratch-owned; shorter than `relations` when the last have no head.
    head_parameters: std.ArrayList([]const Ast.Node.Index) = .empty,
    constants: std.AutoHashMapUnmanaged(RelationId, Constant) = .empty,
    evaluating_constant: bool = false,
    decision_params: []const Ref = &.{},
    /// Parameters of helpers expanded at their calls (`BoundExpansion`),
    /// to explain one a call leaves unbound.
    expanded_formals: std.AutoHashMapUnmanaged(Ref, void) = .empty,
    /// Per relation, the columns that hold decision values, as
    /// `markSymbolicHeads` reads them off the syntax. Covers the relations
    /// declared before it. Scratch-owned.
    symbolic_heads: []const []const bool = &.{},
    /// Every node, ordered by main token: the nodes of a body are those of
    /// its tokens (`nodesBetween`), found without a scan of the program.
    /// Scratch.
    nodes_by_token: []const Ast.Node.Index = &.{},
    /// Find bindings outside aggregates and guarded value branches.
    ranging_heads: bool = false,
    /// First and last token of the predicate body being lowered.
    body_tokens: [2]Ast.TokenIndex = .{ 0, 0 },
    decision_bounds: std.ArrayList(Definition.Bound) = .empty,
    declarations: std.ArrayList(Declaration) = .empty,
    uses: std.ArrayList(Declaration) = .empty,
    /// Every module path, with the token that first declared it.
    modules: std.StringHashMapUnmanaged(Ast.TokenIndex) = .empty,
    /// With `files`: the file each top-level module, and each declaration
    /// outside any module, belongs to.
    files: ?Files = null,
    /// Per owned module (`ownedModule`): its file, and where it is
    /// first declared.
    module_files: std.StringHashMapUnmanaged(struct { file: u32, token: Ast.TokenIndex }) = .empty,
    root_files: std.StringHashMapUnmanaged(u32) = .empty,
    scope: *Scope = undefined,
    range_domains: std.AutoHashMapUnmanaged(Ast.Node.Index, RelationId) = .empty,
    bound_relations: []bool = &.{},
    binding_active: []bool = &.{},
    /// Few per model, so lookups scan these lists.
    delta_declarations: std.ArrayList(DeltaDeclaration) = .empty,
    deltas: std.ArrayList(Delta) = .empty,
    entity_declarations: std.ArrayList(Declaration) = .empty,
    entities: std.ArrayList(Entity) = .empty,
    /// The unary relation of an entity's keys, `{entity}$keys`, for each
    /// entity a `forall` ranges over.
    entity_keys: std.ArrayList(struct { entity: RelationId, relation: RelationId, token: Ast.TokenIndex }) = .empty,
    entity_literals: std.ArrayList(EntityLiteral) = .empty,
    /// Validate types even for unused local expressions. Only instantiated
    /// casts have instructions whose redundant key checks need rewriting.
    casts: std.ArrayList(struct { lhs: TypeVar, rhs: TypeVar, token: Ast.TokenIndex, site: ?u32 = null }) = .empty,
    cast_checks: std.ArrayList(CastCheck) = .empty,
    /// Every `x as E` to an entity `E`, by its AST node (`declareEntityKeys`).
    cast_sites: std.ArrayList(CastSite) = .empty,
    integrity_checks: std.ArrayList(IntegrityCheck) = .empty,
    has_coverage: bool = false,
    /// The parameters of each relation with a parameter of an entity with
    /// a composite key (`expandComposites`); absent when every parameter is
    /// one column.
    layouts: std.AutoHashMapUnmanaged(RelationId, []const Param) = .empty,
    choices: std.ArrayList(Choice) = .empty,
    /// Grounding only: direct choices and definitions that forward their
    /// entire tuple in order share the same selection, even across modules.
    selections: []?RelationId = &.{},

    fn run(a: *Analyzer) Error!void {
        try a.buildLocations();
        if (a.tree.errors.items.len != 0) {
            const diagnostic = a.tree.errors.items[0];
            var w: std.Io.Writer.Allocating = .init(a.scratch);
            a.tree.renderError(diagnostic, &w.writer) catch return error.OutOfMemory;
            return a.fail(.syntax_error, diagnostic.token, "{s}", .{w.written()});
        }
        {
            const block = profile.beginBlock("air.sort_nodes");
            defer profile.endBlock(block);
            // A counting sort: main tokens are below the token count.
            const main_tokens = a.tree.nodes.items(.main_token);
            const starts = try a.scratch.alloc(u32, a.tree.tokens.items.len + 1);
            @memset(starts, 0);
            for (main_tokens) |token| starts[token + 1] += 1;
            for (1..starts.len) |i| starts[i] += starts[i - 1];
            const by_token = try a.scratch.alloc(Ast.Node.Index, main_tokens.len);
            for (main_tokens, 0..) |token, index| {
                by_token[starts[token]] = @intCast(index);
                starts[token] += 1;
            }
            a.nodes_by_token = by_token;
        }
        // Collect signatures first: forward references and positive recursion
        // see the same column type variables as already-defined relations.
        a.resolved_names = try a.scratch.alloc(?[]const u8, a.tree.nodes.len);
        @memset(a.resolved_names, null);
        // One root scope per file, as names are scoped per file: a file
        // brings into scope what it names.
        const file_count = if (a.files) |files| files.paths.len else 1;
        const root_scopes = try a.scratch.alloc(*Scope, file_count);
        for (root_scopes) |*scope| {
            scope.* = try a.scratch.create(Scope);
            scope.*.* = .{ .path = "", .parent = null, .root = "" };
        }
        {
            const block = profile.beginBlock("air.collect");
            defer profile.endBlock(block);
            for (a.tree.rootDecls()) |index| {
                const file = a.fileOf(a.tree.nodeMainToken(index)) orelse 0;
                try a.collect(&.{index}, root_scopes[file]);
            }
        }
        // Every declaration with its scope, before query mode skips some:
        // their terms resolve names too (`resolveTermNames`).
        const all_declarations = try a.scratch.dupe(Declaration, a.declarations.items);
        // `use` declarations from `std` first: whether a requirement's aggregate is
        // `max` or `min` shapes its instances (`epigraph`), which the
        // signatures below need.
        try a.resolveUses(.standard);
        {
            const block = profile.beginBlock("air.register_entities");
            defer profile.endBlock(block);
            try a.registerEntities();
        }
        // Query mode compacts skipped declarations out of the list in place.
        var kept: usize = 0;
        {
            const block = profile.beginBlock("air.declare");
            defer profile.endBlock(block);
            for (a.declarations.items) |entry| {
                const decl = entry.node;
                a.scope = entry.scope;
                const def = a.tree.fullDefinition(decl).?;
                if (def.kind == .insert_decl or def.kind == .remove_decl or def.kind == .update_decl) {
                    // Declared so that the change is told it cannot read them
                    // (`checkResultsReaders`).
                    if (a.query_start == null and a.uses_results and !a.needs_results and a.readsSolution(decl)) a.needs_results = true;
                    try a.collectChange(entry, def);
                    a.declarations.items[kept] = entry;
                    kept += 1;
                    continue;
                }
                const name = try a.headName(def.name);
                const token = a.tree.nodeMainToken(decl);
                const offset = a.tree.tokens.items[token].loc.start;
                const in_query = if (a.query_start) |start| offset >= start else false;
                const top = name[0 .. std.mem.indexOf(u8, name, "::") orelse name.len];
                if (in_query and a.reserved.contains(top))
                    return a.fail(.name, token, "'{s}' belongs to the saved run; expressions may not declare into '{s}'", .{ name, top });
                if (a.query_start != null and !in_query) try a.reserved.put(a.scratch, top, {});
                if (in_query) try a.query_names.put(a.scratch, name, {});
                if (def.kind == .output_decl and a.query_start == null) {
                    try a.claimDeclaration(name, token);
                    if (a.names.contains(name) or (try a.skipped_outputs.fetchPut(a.scratch, name, {})) != null)
                        return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                    continue;
                }
                // An expectation that reads the solution holds after solving:
                // it is analyzed with the outputs (`query.zig`).
                if (def.kind == .expect_decl and a.query_start == null and a.readsSolution(decl)) {
                    if (entry.entity == null) try a.claimDeclaration(name, token);
                    if (a.names.contains(name) or a.skipped_outputs.contains(name) or (try a.skipped_expects.fetchPut(a.scratch, name, {})) != null)
                        return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                    try a.after_solve.append(a.gpa, name);
                    continue;
                }
                if (a.skipped_outputs.contains(name) or a.skipped_expects.contains(name)) return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                // Any other declaration that names the run's results reads
                // them between solves (`declareResults`).
                if (a.query_start == null and a.uses_results and !a.needs_results and a.readsSolution(decl)) a.needs_results = true;
                const after_solve = def.kind == .expect_decl and !in_query and a.isAfterSolve(name);
                if (a.query_start != null and !after_solve and (def.kind == .choose_decl or def.kind == .require_decl or def.kind == .expect_decl)) {
                    if (in_query) return a.fail(.invalid_declaration, token, "expressions may not declare decisions or requirements", .{});
                    if (def.kind == .choose_decl) try a.skipped_decisions.append(a.scratch, entry);
                    continue;
                }
                a.declarations.items[kept] = entry;
                kept += 1;
                try a.families.put(a.scratch, name, {});
                const kind: DeclarationKind = switch (def.kind) {
                    .definition, .output_decl => .relation,
                    .choose_decl => .variable,
                    .require_decl => .requirement,
                    .expect_decl => a.expectKind(),
                    // Objective values are ordinary relations in a query.
                    .minimize_decl => if (a.query_start != null) .relation else .minimize,
                    .maximize_decl => if (a.query_start != null) .relation else .maximize,
                    else => unreachable,
                };
                if (hasStandardSegment(name)) return a.fail(.name, a.tree.nodeMainToken(decl), "'std' is reserved for the standard library; rename '{s}'", .{name});
                if (a.declaresResults(name, a.tree.nodeMainToken(decl))) return a.fail(.name, a.tree.nodeMainToken(decl), solution_reserved, .{name});
                if (hasSegment(name, "super")) return a.fail(.name, a.tree.nodeMainToken(decl), "'super' names the module around this one; rename '{s}'", .{name});
                if (primitiveSegment(name)) |segment| return a.fail(.name, a.tree.nodeMainToken(def.name), "'{s}' is a type and cannot be a name; rename '{s}'", .{ segment, name });
                // An expectation in an entity belongs to the entity's file, and its
                // entity's scope is no module.
                if (entry.entity == null) {
                    try a.claimDeclaration(name, token);
                    try a.registerModulePrefixes(name, token);
                }
                if (a.entityChoice(def)) {
                    if (a.names.contains(name)) return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                    a.declarations.items[kept - 1].choice = try a.declareChoice(entry, def, name);
                    continue;
                }
                if (a.names.get(name)) |id| {
                    if (a.tree.tokenTag(token) == .keyword_let or a.constants.contains(id)) return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                    if (kind != .relation or a.relations.items[id].kind != .relation or def.kind == .output_decl or a.isOutput(id) or a.relations.items[id].choice_bits != null)
                        return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                    try a.checkArity(a.columns.items[id].len, a.arity(def), a.tree.nodeMainToken(decl));
                } else {
                    const id: RelationId = @intCast(a.relations.items.len);
                    // An expectation of several conjuncts is one expectation per conjunct:
                    // this relation is the first, `{name}${i}` the others.
                    const parts = try a.checkParts(def);
                    const cols = try a.scratch.alloc(TypeVar, if (parts) |list| a.chainWidth(list[0].chain, false) else a.arity(def));
                    for (cols) |*col| col.* = try a.newType();
                    try a.names.put(a.scratch, name, id);
                    try a.columns.append(a.scratch, cols);
                    const decisions = try a.gpa.alloc(DecisionType, def.decisions.len);
                    const keys = cols.len - decisions.len;
                    // `choose x(k: T) -> (v: continuous) {}` has no domain either.
                    if (def.kind == .choose_decl and def.body == null and keys != 0 and def.domain_checks[0] == 0)
                        return a.fail(.invalid_declaration, token, "a keyed decision declaration requires a domain body", .{});
                    for (def.decisions, decisions, cols[keys..]) |binding_node, *decision, col| {
                        const binding = a.tree.nodeData(binding_node).binding;
                        const type_node = binding.value;
                        const type_name = a.tree.tokenSlice(a.tree.nodeMainToken(type_node));
                        decision.* = std.meta.stringToEnum(DecisionType, type_name) orelse {
                            if (def.decisions.len > 1 and std.meta.stringToEnum(Type, type_name) == null)
                                return a.fail(.invalid_declaration, a.tree.nodeMainToken(type_node), "a choice cannot mix entity and numeric results; use separate declarations", .{});
                            return a.fail(.invalid_declaration, a.tree.nodeMainToken(type_node), "unknown decision type '{s}'; expected binary, integer, or continuous", .{type_name});
                        };
                        try a.constrain(col, bit(.f64), token);
                    }
                    if (kind == .minimize or kind == .maximize) {
                        try a.checkArity(1, cols.len, token);
                        try a.constrain(cols[0], numeric_types, token);
                    }
                    // An expectation in an entity is one `forall` over the entity's keys
                    // (`Parse.expectEntityExpectation`), so its parts are of the entity
                    // too; its scope is named like the entity.
                    const entity: ?RelationId = if (entry.entity != null) a.names.get(entry.scope.path).? else null;
                    try a.relations.append(a.gpa, .{ .name = name, .columns = &.{}, .kind = kind, .key_count = keys, .decisions = decisions, .expect = def.kind == .expect_decl, .entity = entity });
                    if ((def.kind == .expect_decl or def.kind == .require_decl) and def.body != null) {
                        if (a.chained(if (parts) |list| list[0].chain else def.body.?, def.kind == .require_decl)) try a.declareInstances(name, cols);
                        if (parts) |list| for (list[1..], 2..) |part, number| try a.declarePart(try std.fmt.allocPrint(a.gpa, "{s}${d}", .{ name, number }), part.chain, entity);
                    }
                    if (def.kind == .output_decl) try a.outputs.append(a.gpa, .{ .relation = id, .in_query = in_query });
                }
                const id = a.names.get(name).?;
                try a.declareKeys(id, def);
                if (def.kind == .definition and a.tree.tokenTag(token) == .keyword_define)
                    a.relations.items[id].user_definition = !a.inPrelude(token);
                if (a.tree.nodeData(decl).definition.scalar_arrow)
                    a.relations.items[id].read_prefix = 0;
                if (a.relations.items[id].read_prefix != null and a.relations.items[id].key_columns.len != 0)
                    return a.fail(.invalid_declaration, token, "conflicting keys for '{s}'", .{name});
                if (a.tree.tokenTag(token) == .keyword_let) {
                    a.relations.items[id].module_constant = true;
                    try a.constants.put(a.scratch, id, .{ .entry = entry });
                }
                if (!def.headless) try a.noteHead(id, def.parameters);
            }
        }
        a.declarations.shrinkRetainingCapacity(kept);
        for (a.skipped_decisions.items) |entry| {
            const def = a.tree.fullDefinition(entry.node).?;
            if (!a.entityChoice(def)) continue;
            a.scope = entry.scope;
            const view = a.names.get(try a.headName(def.name)) orelse continue;
            // The saved scan has flattened scalar columns. Field reads use
            // the original logical head, including composite result names.
            a.head_parameters.items[view] = try a.choiceParameters(def);
            if (std.mem.cutPrefix(u8, a.relations.items[view].name, "model::")) |name| {
                const alias = try std.fmt.allocPrint(a.gpa, "solution::{s}::value", .{name});
                try a.names.put(a.scratch, alias, view);
            }
        }
        {
            const block = profile.beginBlock("air.check_module_shadowing");
            defer profile.endBlock(block);
            try a.checkModuleShadowing();
        }
        if (a.needs_results) try a.declareResults();
        try a.resolveUses(.declared);
        for (a.choices.items) |choice| {
            a.scope = choice.entry.scope;
            for (a.tree.fullDefinition(choice.entry.node).?.decisions) |param| {
                const ty = a.tree.nodeData(param).binding.value;
                if (a.findEntity(a.typeText(ty)) == null)
                    return a.fail(.invalid_declaration, a.tree.nodeMainToken(ty), "unknown choice result type '{s}'; expected an entity, binary, integer, or continuous", .{a.typeText(ty)});
            }
        }
        {
            const block = profile.beginBlock("air.expand_composites");
            defer profile.endBlock(block);
            try a.expandComposites();
        }
        for (a.choices.items) |choice| try a.shapeChoice(choice);
        try a.shapeResults();
        {
            const block = profile.beginBlock("air.resolve_term_names");
            defer profile.endBlock(block);
            try a.resolveTermNames(all_declarations);
        }
        {
            const block = profile.beginBlock("air.resolve_deltas");
            defer profile.endBlock(block);
            try a.resolveDeltas();
        }
        {
            const block = profile.beginBlock("air.lower_range_domains");
            defer profile.endBlock(block);
            try a.lowerRangeDomains();
        }
        // First, so an entity's field names name its columns.
        {
            const block = profile.beginBlock("air.lower_entities");
            defer profile.endBlock(block);
            try a.lowerEntities();
        }
        {
            const block = profile.beginBlock("air.declare_entity_keys");
            defer profile.endBlock(block);
            try a.declareEntityKeys();
        }
        {
            const block = profile.beginBlock("air.mark_symbolic_heads");
            defer profile.endBlock(block);
            try a.findSelections();
            try a.markSymbolicHeads();
        }
        {
            const block = profile.beginBlock("air.pin_row_types");
            defer profile.endBlock(block);
            try a.pinRowTypes();
        }
        {
            const block = profile.beginBlock("air.annotate_entity_heads");
            defer profile.endBlock(block);
            try a.annotateEntityHeads();
        }
        {
            const block = profile.beginBlock("air.note_saved_decisions");
            defer profile.endBlock(block);
            try a.noteSavedDecisions();
        }
        // Membership unifies the head columns with their domains before
        // lowering any field access, even across forward references.
        for (a.declarations.items) |entry| try a.lowerHeadChecks(entry);
        for (a.skipped_decisions.items) |entry| try a.lowerHeadChecks(entry);
        // Changes last, so a type conflict points at the change, not at the
        // data it changes.
        {
            const block = profile.beginBlock("air.lower_definitions");
            defer profile.endBlock(block);
            var constants = a.constants.keyIterator();
            while (constants.next()) |id| _ = try a.constantValue(id.*);
            for ([_]bool{ false, true }) |changes| for (a.declarations.items) |entry| {
                a.scope = entry.scope;
                if (a.tree.tokenTag(a.tree.nodeMainToken(entry.node)) == .keyword_let) continue;
                if (a.delta_declarations.items.len != 0 and a.isDeltaRelation(try a.relation(a.tree.fullDefinition(entry.node).?.name)) != changes) continue;
                if (a.delta_declarations.items.len == 0 and changes) break;
                if (entry.choice) |i| try a.lowerChoice(a.choices.items[i]) else try a.lowerDefinition(entry.node);
            };
        }
        try a.lowerResults();
        {
            const block = profile.beginBlock("air.lower_entity_keys");
            defer profile.endBlock(block);
            try a.lowerEntityKeys();
        }
        {
            const block = profile.beginBlock("air.lower_deltas");
            defer profile.endBlock(block);
            try a.lowerDeltas();
        }
        {
            const block = profile.beginBlock("air.check_deltas");
            defer profile.endBlock(block);
            try a.checkDeltas();
        }
        try a.checkResultsReaders();
        {
            const block = profile.beginBlock("air.type_external_columns");
            defer profile.endBlock(block);
            try a.typeExternalColumns();
        }
        if (a.missing_head_type) |missing| {
            const name = a.tree.tokenSlice(missing.token);
            const cell = a.cells.items[a.root(missing.ty)];
            if (!inferred(cell)) return a.fail(.syntax_error, missing.token, "head parameter '{s}' needs an explicit type; its type cannot be inferred", .{name});
            const ty = if (cell.entity != no_entity) a.entities.items[cell.entity].name else @tagName(try a.resolvedType(missing.ty, a.locations[missing.token]));
            return a.fail(.syntax_error, missing.token, "head parameter '{s}' needs a type; write `{s}: {s}` or run `mica fmt --add-types`", .{ name, name, ty });
        }
        try a.resolveTypes();
        {
            const block = profile.beginBlock("air.check_casts");
            defer profile.endBlock(block);
            try a.checkCasts();
        }
        try a.inlineBoundRelations();
        for (a.deltas.items) |delta| if (a.bound_relations.len != 0 and a.bound_relations[delta.base])
            return a.fail(.change, delta.token, "'{s}' is not a finite relation, so insert, remove and update cannot change it", .{a.relations.items[delta.target].name});
        {
            const block = profile.beginBlock("air.build_cast_reports");
            defer profile.endBlock(block);
            try a.buildCastReports();
        }
        try a.checkSafety();
        try a.checkRecursion();
        {
            const block = profile.beginBlock("air.record_entity_columns");
            defer profile.endBlock(block);
            try a.recordEntityColumns();
        }
        {
            const block = profile.beginBlock("air.record_entity_literals");
            defer profile.endBlock(block);
            try a.recordEntityLiterals();
        }
    }

    /// Fills `entity_literals`: entity-typed constants in equalities and
    /// call arguments (where a misspelled key matches nothing; `!=` and
    /// orderings may compare with a sentinel on purpose), once per entity
    /// and value.
    fn recordEntityLiterals(a: *Analyzer) Error!void {
        if (a.entities.items.len == 0) return;
        // A `remove` names keys of the rows it removes, which the entity
        // then no longer has: its definitions' instructions are skipped.
        const in_remove = try a.scratch.alloc(bool, a.instructions.items.len);
        @memset(in_remove, false);
        for (a.definitions.items) |definition| {
            const removes = for (a.deltas.items) |delta| {
                if (std.mem.indexOfScalar(RelationId, delta.removes.items, definition.relation) != null) break true;
            } else false;
            if (removes) @memset(in_remove[definition.start..definition.end], true);
        }
        var seen: std.HashMapUnmanaged(EntityLiteral, void, LiteralContext, std.hash_map.default_max_load_percentage) = .empty;
        for (a.instructions.items, in_remove) |inst, skip| {
            if (skip) continue;
            var operands: [2]Ref = undefined;
            var count: usize = 0;
            var arguments: []const Ref = &.{};
            switch (inst.data) {
                .equal => |pair| {
                    operands = .{ pair.lhs, pair.rhs };
                    count = 2;
                },
                .call => |call| arguments = call.arguments,
                else => {},
            }
            for (operands[0..count]) |ref| try a.recordEntityLiteral(&seen, ref);
            for (arguments) |ref| try a.recordEntityLiteral(&seen, ref);
        }
    }

    /// `EntityLiteral`s by entity and value, the location ignored.
    const LiteralContext = struct {
        pub fn hash(_: LiteralContext, literal: EntityLiteral) u64 {
            var hasher = std.hash.Wyhash.init(literal.entity);
            hasher.update(@tagName(literal.value));
            switch (literal.value) {
                .string => |text| hasher.update(text),
                inline else => |value| hasher.update(std.mem.asBytes(&value)),
            }
            return hasher.final();
        }
        pub fn eql(_: LiteralContext, x: EntityLiteral, y: EntityLiteral) bool {
            if (x.entity != y.entity or std.meta.activeTag(x.value) != std.meta.activeTag(y.value)) return false;
            return switch (x.value) {
                .string => |text| std.mem.eql(u8, text, y.value.string),
                else => std.meta.eql(x.value, y.value),
            };
        }
    };

    fn recordEntityLiteral(a: *Analyzer, seen: anytype, ref: Ref) Error!void {
        const inst = a.instructions.items[ref];
        if (inst.data != .constant) return;
        const ty = a.inst_types.items[ref] orelse return;
        const tag = a.cells.items[a.root(ty)].entity;
        if (tag == no_entity) return;
        const literal: EntityLiteral = .{ .entity = a.entities.items[tag].relation, .value = inst.data.constant, .location = inst.location };
        if ((try seen.getOrPut(a.scratch, literal)).found_existing) return;
        try a.entity_literals.append(a.gpa, literal);
    }

    /// Fills `key_of` for the data relations with entity-typed columns,
    /// entities included: an entity's field typed by another entity holds
    /// keys of that one. Columns of an entity's own type (its key) are not
    /// compared with itself.
    fn recordEntityColumns(a: *Analyzer) Error!void {
        if (a.entities.items.len == 0) return;
        // Per relation, in one pass each: whether a definition of it is data
        // (rows or external), and the entity it holds itself (an entity, or
        // the base of a changed one), whose keys its rows define rather
        // than reference.
        const data = try a.scratch.alloc(bool, a.relations.items.len);
        @memset(data, false);
        for (a.definitions.items) |definition| if (!data[definition.relation]) {
            for (a.instructions.items[definition.start..definition.end]) |inst| {
                if (inst.data == .facts or inst.data == .external) data[definition.relation] = true;
            }
        };
        const owns = try a.scratch.alloc(?RelationId, a.relations.items.len);
        @memset(owns, null);
        for (a.entities.items) |entity| owns[entity.relation] = entity.relation;
        for (a.deltas.items) |delta| if (owns[delta.target] == delta.target and owns[delta.base] == null) {
            owns[delta.base] = delta.target;
        };
        for (a.relations.items, a.columns.items, data, owns, 0..) |*signature, columns, is_data, own, id| {
            if (signature.kind != .relation) continue;
            if (!is_data) continue;
            var any = false;
            const key_of = try a.gpa.alloc(?RelationId, columns.len);
            for (key_of, columns) |*entity, ty| {
                const tag = a.cells.items[a.root(ty)].entity;
                entity.* = if (tag == no_entity) null else a.entities.items[tag].relation;
                if (own != null and entity.* == own) entity.* = null;
                any = any or entity.* != null;
            }
            if (any) signature.key_of = key_of;
            if (own == null) {
                var groups: std.ArrayList(KeyGroup) = .empty;
                for (a.groupsOf(@intCast(id))) |group| try groups.append(a.gpa, .{ .column = group.column, .entity = a.entities.items[group.entity].relation });
                signature.key_groups = groups.items;
            }
        }
    }

    fn buildLocations(a: *Analyzer) Allocator.Error!void {
        const block = profile.beginBlock("air.build_locations");
        defer profile.endBlock(block);
        a.locations = try a.scratch.alloc(Location, a.tree.tokens.items.len);
        var pos: usize = 0;
        var line: usize = 0;
        var line_start: usize = 0;
        for (a.tree.tokens.items, a.locations) |token, *loc| {
            while (pos < token.loc.start) : (pos += 1) {
                if (a.tree.source[pos] == '\r') {
                    if (pos + 1 < token.loc.start and a.tree.source[pos + 1] == '\n') pos += 1;
                    line += 1;
                    line_start = pos + 1;
                } else if (a.tree.source[pos] == '\n') {
                    line += 1;
                    line_start = pos + 1;
                }
            }
            loc.* = .{ .line = line, .column = pos - line_start, .start = token.loc.start, .end = token.loc.end };
        }
    }

    fn fail(a: *Analyzer, tag: Diagnostic.Tag, token: Ast.TokenIndex, comptime fmt: []const u8, args: anytype) Error {
        return a.failAt(tag, a.locations[token], fmt, args);
    }

    fn failAt(a: *Analyzer, tag: Diagnostic.Tag, loc: Location, comptime fmt: []const u8, args: anytype) Error {
        try a.diagnostics.append(a.gpa, .{ .tag = tag, .location = loc, .message = try std.fmt.allocPrint(a.gpa, fmt, args) });
        return error.AnalysisFailed;
    }

    /// The name a `relation_name` node or an identifier spells, its
    /// segments joined by `::` without spaces: `a::b::c`.
    fn qualifiedName(a: *Analyzer, index: Ast.Node.Index) Error![]const u8 {
        if (a.tree.nodeTag(index) == .identifier) return a.gpa.dupe(u8, a.tree.tokenSlice(a.tree.nodeMainToken(index)));
        const parts = a.tree.listItems(index).?;
        var name: std.ArrayList(u8) = .empty;
        for (parts, 0..) |part, i| {
            if (i != 0) try name.appendSlice(a.gpa, "::");
            try name.appendSlice(a.gpa, a.tree.tokenSlice(a.tree.nodeMainToken(part)));
        }
        return name.items;
    }

    /// A module, or the scope of an entity's expectations. A plain name resolves
    /// in its module alone; a path may also start at `root` (`resolveText`).
    const Scope = struct {
        path: []const u8,
        parent: ?*Scope,
        /// Where a path that names nothing in scope starts: the module of
        /// the model's root files, `""`, or `model` for the saved model of
        /// a query (`query.zig` analyzes it inside `module model { ... }`),
        /// whose paths outside it read the query's `solution::` relations.
        root: []const u8,
        /// The scope of an entity's expectations (`source::Job`), no module:
        /// its names resolve in it, then in the module around it.
        entity: bool = false,
        aliases: std.StringHashMapUnmanaged([]const u8) = .empty,
        /// The names among `aliases` that `use` brings in from `solution`,
        /// the run's results (`use solution;`, `use solution::status;`).
        /// Known from the `use` declarations alone, before the others are
        /// resolved (`resolveUses`), as `readsSolution` needs them.
        results: std.StringHashMapUnmanaged(void) = .empty,
    };
    /// `entity`: of an expectation in an entity, the entity's declaration. Such a
    /// check is named in a scope of the entity (`source::Job::fits`), which
    /// is no module: `use` cannot name it, nor does it own a file.
    const Declaration = struct { node: Ast.Node.Index, scope: *Scope, entity: ?Ast.Node.Index = null, choice: ?usize = null };
    /// A relation of the run's results (`Relation.results`). `decision` is
    /// the `choose` whose solved values it holds, with the head `parameters`
    /// of that declaration: it has the decision's columns, keys first.
    const Results = struct { relation: RelationId, table: []const u8, token: Ast.TokenIndex, decision: ?RelationId = null, parameters: []const Ast.Node.Index = &.{} };
    /// One `insert`, `remove` or `update` declaration: a relation of its
    /// own (`{scope}::insert${n}`), which nothing can name, changing the
    /// relation `target` names.
    const DeltaDeclaration = struct {
        relation: RelationId,
        kind: enum { insert, remove, update },
        target: Ast.Node.Index,
        token: Ast.TokenIndex,
        scope: *Scope,
    };
    /// A relation changed by deltas (see `lowerDeltas`).
    /// Its own definitions are lowered into `base` (`{target}$base`), which
    /// shares its column types and annotations; `lowerDeltas` then defines
    /// `target` from `base`, `insert` and `remove`. The same name in several
    /// files is one relation, so their changes form a union.
    const Delta = struct {
        target: RelationId,
        base: RelationId,
        /// Usually one each; a query's changes are separate relations from
        /// those of the saved model it reads.
        inserts: std.ArrayList(RelationId) = .empty,
        removes: std.ArrayList(RelationId) = .empty,
        updates: std.ArrayList(RelationId) = .empty,
        /// The first delta declaration, where diagnostics point.
        token: Ast.TokenIndex,
    };

    fn qualify(a: *Analyzer, prefix: []const u8, name: []const u8) Allocator.Error![]const u8 {
        return if (prefix.len == 0) name else try std.fmt.allocPrint(a.gpa, "{s}::{s}", .{ prefix, name });
    }

    fn registerModulePrefixes(a: *Analyzer, name: []const u8, token: Ast.TokenIndex) Allocator.Error!void {
        var start: usize = 0;
        while (std.mem.indexOfPos(u8, name, start, "::")) |end| {
            const entry = try a.modules.getOrPut(a.scratch, name[0..end]);
            if (!entry.found_existing) entry.value_ptr.* = token;
            start = end + 2;
        }
    }

    /// A nested module named like a top-level one would hide it: inside
    /// `plan`, `data::item` would name `plan::data::item`. As for variables,
    /// a name means one thing, so this is an error; the first such module
    /// in the source is reported. A query nests the model under a module
    /// of its own, and the model was checked when it ran.
    fn checkModuleShadowing(a: *Analyzer) Error!void {
        if (a.query_start != null) return;
        var first: ?struct { path: []const u8, token: Ast.TokenIndex } = null;
        var entries = a.modules.iterator();
        while (entries.next()) |entry| {
            const path = entry.key_ptr.*;
            const split = std.mem.lastIndexOf(u8, path, "::") orelse continue;
            if (!a.modules.contains(path[split + 2 ..])) continue;
            if (first == null or entry.value_ptr.* < first.?.token) first = .{ .path = path, .token = entry.value_ptr.* };
        }
        const found = first orelse return;
        const split = std.mem.lastIndexOf(u8, found.path, "::").?;
        const outer = found.path[0..split];
        const inner = found.path[split + 2 ..];
        const failure = a.fail(.name, found.token, "this declares the module '{s}', which would hide the module '{s}' inside '{s}'; a name cannot shadow another", .{ found.path, inner, outer });
        if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "To add to '{s}', declare it inside `module {s}` in the file that owns it; otherwise rename one of the two.", .{ inner, inner });
        return failure;
    }

    /// The file holding `token`; null without `files`.
    fn fileOf(a: *Analyzer, token: Ast.TokenIndex) ?u32 {
        const files = a.files orelse return null;
        const offset = a.tree.tokens.items[token].loc.start;
        // The last file starting at or before `offset`; starts ascend.
        var low: usize = 1;
        var high: usize = files.starts.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (files.starts[mid] <= offset) low = mid + 1 else high = mid;
        }
        return @intCast(low - 1);
    }

    /// The top-level module of a qualified name, or null for a name
    /// outside any module.
    fn topModule(name: []const u8) ?[]const u8 {
        const end = std.mem.indexOf(u8, name, "::") orelse return null;
        if (std.mem.indexOfScalar(u8, name[0..end], '[') != null) return null;
        return name[0..end];
    }

    /// What a file owns of the module `path`: below the file's own
    /// module, the module one segment deeper (`data::sub` of
    /// `data::sub::deep` in `data.mica`), the file's module itself, or,
    /// for a root file, the top-level module.
    fn ownedModule(path: []const u8, file_module: []const u8) []const u8 {
        var base: usize = 0;
        if (file_module.len != 0 and std.mem.startsWith(u8, path, file_module)) {
            if (path.len == file_module.len) return path;
            if (std.mem.startsWith(u8, path[file_module.len..], "::")) base = file_module.len + 2;
        }
        const end = std.mem.indexOfPos(u8, path, base, "::") orelse path.len;
        return path[0..end];
    }

    /// Fails unless the module `path`, declared at `token`, belongs to
    /// the file of `token`: a module belongs to one file. The modules
    /// around a file's own (`data` around `data::inputs`) are its wrapper.
    fn claimModule(a: *Analyzer, path: []const u8, token: Ast.TokenIndex) Error!void {
        const file = a.fileOf(token) orelse return;
        const files = a.files.?;
        const own = files.modules[file];
        if (own.len > path.len and std.mem.startsWith(u8, own, path) and std.mem.startsWith(u8, own[path.len..], "::")) return;
        const owned = ownedModule(path, own);
        const entry = try a.module_files.getOrPut(a.scratch, owned);
        if (!entry.found_existing) {
            entry.value_ptr.* = .{ .file = file, .token = token };
            return;
        }
        const first = entry.value_ptr.*;
        if (first.file == file) return;
        // A file's module is declared in that file: report the other
        // declaration.
        const file_of = if (std.mem.eql(u8, files.modules[first.file], owned)) first.file else if (std.mem.eql(u8, own, owned)) file else null;
        if (file_of) |module_file| {
            const other = if (module_file == file) first.token else token;
            const failure = a.fail(.name, other, "'{s}' is the module of the file '{s}', so it is declared there", .{ owned, files.paths[module_file] });
            if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "Move these declarations into '{s}', or rename this module.", .{files.paths[module_file]});
            return failure;
        }
        const failure = a.fail(.name, token, "module '{s}' is declared in '{s}'; a module belongs to one file", .{ owned, files.paths[first.file] });
        if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = "Declare these names in a module of this file, or in that file.";
        return failure;
    }

    fn claimDeclaration(a: *Analyzer, name: []const u8, token: Ast.TokenIndex) Error!void {
        const file = a.fileOf(token) orelse return;
        if (std.mem.lastIndexOf(u8, name, "::")) |end| return a.claimModule(name[0..end], token);
        const entry = try a.root_files.getOrPut(a.scratch, name);
        if (!entry.found_existing) {
            entry.value_ptr.* = file;
        } else if (entry.value_ptr.* != file) {
            return a.fail(.name, token, "'{s}' is declared in '{s}'; a declaration belongs to one file", .{ name, a.files.?.paths[entry.value_ptr.*] });
        }
    }

    /// Registers a change declaration as a relation of its
    /// own. Its target is resolved once `use` declarations are (`resolveDeltas`).
    fn collectChange(a: *Analyzer, entry: Declaration, def: Ast.full.Definition) Error!void {
        const kind: @FieldType(DeltaDeclaration, "kind") = switch (def.kind) {
            .insert_decl => .insert,
            .remove_decl => .remove,
            else => .update,
        };
        for (def.parameters) |param| if (a.tree.nodeTag(param) == .key_binding)
            return a.fail(.change, a.tree.nodeMainToken(param), "a change takes its key from the relation it changes; drop `key`", .{});
        const id: RelationId = @intCast(a.relations.items.len);
        const local = try std.fmt.allocPrint(a.gpa, "{t}${d}", .{ kind, a.delta_declarations.items.len });
        const name = try a.qualify(entry.scope.path, local);
        const cols = try a.scratch.alloc(TypeVar, a.arity(def));
        for (cols) |*col| col.* = try a.newType();
        try a.names.put(a.scratch, name, id);
        try a.columns.append(a.scratch, cols);
        try a.relations.append(a.gpa, .{ .name = name, .columns = &.{}, .kind = .relation, .key_count = cols.len });
        try a.delta_declarations.append(a.scratch, .{ .relation = id, .kind = kind, .target = def.name, .token = a.tree.nodeMainToken(entry.node), .scope = entry.scope });
    }

    fn findDelta(a: *const Analyzer, target: RelationId) ?*Delta {
        for (a.deltas.items) |*delta| if (delta.target == target) return delta;
        return null;
    }

    /// The delta whose `remove` relation is `id`.
    fn removing(a: *const Analyzer, id: RelationId) ?*const Delta {
        for (a.deltas.items) |*delta| if (std.mem.indexOfScalar(RelationId, delta.removes.items, id) != null) return delta;
        return null;
    }

    /// The delta whose `update` relation is `id`.
    fn updating(a: *const Analyzer, id: RelationId) ?*const Delta {
        for (a.deltas.items) |*delta| if (std.mem.indexOfScalar(RelationId, delta.updates.items, id) != null) return delta;
        return null;
    }

    /// The delta one of whose changes is the relation `id`.
    fn changing(a: *const Analyzer, id: RelationId) ?*const Delta {
        for (a.deltas.items) |*delta| for ([_][]const RelationId{ delta.inserts.items, delta.removes.items, delta.updates.items }) |list| {
            if (std.mem.indexOfScalar(RelationId, list, id) != null) return delta;
        };
        return null;
    }

    fn isDeltaRelation(a: *const Analyzer, id: RelationId) bool {
        for (a.delta_declarations.items) |declaration| if (declaration.relation == id) return true;
        return false;
    }

    /// Resolve each delta's target like any reference. Deltas take the
    /// target's column types, and the target's own definitions move to a new
    /// base relation.
    fn resolveDeltas(a: *Analyzer) Error!void {
        for (a.delta_declarations.items) |declaration| {
            a.scope = declaration.scope;
            const target = try a.relation(declaration.target);
            // From here on the declaration's head names the change itself,
            // as every other head names its relation.
            a.resolved_names[declaration.target] = a.relations.items[declaration.relation].name;
            const name = a.relations.items[target].name;
            const signature = a.relations.items[target];
            if (signature.kind != .relation or a.isOutput(target) or signature.choice_bits != null)
                return a.fail(.change, declaration.token, "insert, remove and update change relations declared with 'define'; '{s}' is {s}", .{ name, switch (signature.kind) {
                    .relation => if (signature.choice_bits != null) "a decision" else "an output",
                    .variable => "a decision",
                    .requirement => "a requirement",
                    .minimize, .maximize => "an objective",
                } });
            if (declaration.kind == .update and signature.key_columns.len == 0) {
                const failure = a.fail(.change, declaration.token, "'{s}' has no key; update replaces rows by key", .{name});
                if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = "Declare its key columns before `->` in a head, e.g. `define route(from: string, to: string) -> (cost: f64)`, or change rows with remove and insert.";
                return failure;
            }
            const width = a.columns.items[target].len;
            const listed = a.columns.items[declaration.relation].len;
            try a.checkArity(width, listed, declaration.token);
            a.columns.items[declaration.relation] = a.columns.items[target];
            const delta = a.findDelta(target) orelse created: {
                const base: RelationId = @intCast(a.relations.items.len);
                try a.columns.append(a.scratch, a.columns.items[target]);
                try a.relations.append(a.gpa, .{ .name = try std.fmt.allocPrint(a.gpa, "{s}$base", .{name}), .columns = &.{} });
                try a.deltas.append(a.scratch, .{ .target = target, .base = base, .token = declaration.token });
                break :created &a.deltas.items[a.deltas.items.len - 1];
            };
            const list = switch (declaration.kind) {
                .insert => &delta.inserts,
                .remove => &delta.removes,
                .update => &delta.updates,
            };
            if (std.mem.indexOfScalar(RelationId, list.items, declaration.relation) == null) try list.append(a.scratch, declaration.relation);
        }
    }

    /// Define each changed relation from its base and its changes:
    /// `target(x) :- (base(x) and not remove(x) and not updated(key(x)))
    /// or (update(x) and based(key(x))) or insert(x)`, where `updated(k)`
    /// is a row of an update with key `k` and `based(k)` one of the base.
    fn lowerDeltas(a: *Analyzer) Error!void {
        for (a.deltas.items) |delta| {
            a.current_relation = delta.target;
            a.bindings.clearRetainingCapacity();
            const token = delta.token;
            const start: Ref = @intCast(a.instructions.items.len);
            a.definition_start = start;
            const columns = a.columns.items[delta.target];
            // Name columns as the base's first definition does.
            const names: []const Ref = for (a.definitions.items) |definition| {
                if (definition.relation == delta.base) break definition.parameters;
            } else &.{};
            const params = try a.gpa.alloc(Ref, columns.len);
            for (params, columns, 0..) |*param, column, i| {
                const name = if (names.len == columns.len) a.instructions.items[names[i]].data.arg else try std.fmt.allocPrint(a.gpa, "k{d}", .{i});
                param.* = try a.emit(token, .{ .arg = name }, column);
            }
            var body = try a.deltaCall(delta.base, params, false, token);
            for (delta.removes.items) |remove| {
                const removed = try a.emit(token, .{ .logical_not = try a.deltaCall(remove, params, true, token) }, null);
                body = try a.emit(token, .{ .logical_and = .{ .lhs = body, .rhs = removed } }, null);
            }
            const keys = a.relations.items[delta.target].key_columns;
            for (delta.updates.items) |update| {
                const replaced = try a.emit(token, .{ .logical_not = try a.keyCall(update, params, keys, true, token) }, null);
                body = try a.emit(token, .{ .logical_and = .{ .lhs = body, .rhs = replaced } }, null);
            }
            for (delta.updates.items) |update| {
                // Only rows the base has: an update never inserts.
                const based = try a.keyCall(delta.base, params, keys, false, token);
                const updated = try a.emit(token, .{ .logical_and = .{ .lhs = try a.deltaCall(update, params, false, token), .rhs = based } }, null);
                body = try a.emit(token, .{ .logical_or = .{ .lhs = body, .rhs = updated } }, null);
            }
            for (delta.inserts.items) |insert| body = try a.emit(token, .{ .logical_or = .{ .lhs = body, .rhs = try a.deltaCall(insert, params, false, token) } }, null);
            try a.definitions.append(a.gpa, .{ .relation = delta.target, .parameters = params, .start = start, .end = @intCast(a.instructions.items.len), .body = body });
        }
    }

    /// `exists v { id(...) }` with `params` at the key columns `keys` and
    /// fresh variables `v` elsewhere: whether `id` has a row with that key.
    fn keyCall(a: *Analyzer, id: RelationId, params: []const Ref, keys: []const u32, negative: bool, token: Ast.TokenIndex) Error!Ref {
        const arguments = try a.gpa.alloc(Ref, params.len);
        var fresh: std.ArrayList(Ref) = .empty;
        for (arguments, params, a.columns.items[id], 0..) |*argument, param, ty, column| {
            if (std.mem.indexOfScalar(u32, keys, @intCast(column)) != null) {
                argument.* = param;
                continue;
            }
            argument.* = try a.emit(token, .{ .variable = "$other" }, ty);
            try fresh.append(a.gpa, argument.*);
        }
        try a.dependency(id, negative, token);
        const call = try a.emit(token, .{ .call = .{ .relation = id, .arguments = arguments } }, null);
        if (fresh.items.len == 0) return call;
        return a.emit(token, .{ .exists = .{ .variables = try fresh.toOwnedSlice(a.gpa), .body = call } }, null);
    }

    fn deltaCall(a: *Analyzer, id: RelationId, arguments: []const Ref, negative: bool, token: Ast.TokenIndex) Error!Ref {
        try a.dependency(id, negative, token);
        return a.emit(token, .{ .call = .{ .relation = id, .arguments = try a.gpa.dupe(Ref, arguments) } }, null);
    }

    /// A change must not read the relation it changes, even through other
    /// relations: the changed relation is defined from it.
    fn checkDeltas(a: *Analyzer) Error!void {
        if (a.deltas.items.len == 0) return;
        const graph = try a.dependencies(false);
        var reached = try std.DynamicBitSetUnmanaged.initEmpty(a.scratch, a.relations.items.len);
        var stack: std.ArrayList(RelationId) = .empty;
        for (a.deltas.items) |delta| {
            reached.unsetAll();
            stack.clearRetainingCapacity();
            try stack.appendSlice(a.scratch, delta.inserts.items);
            try stack.appendSlice(a.scratch, delta.removes.items);
            while (stack.pop()) |id| {
                if (id == delta.target) {
                    const failure = a.fail(.change, delta.token, "a change to '{s}' cannot read what is computed from '{s}'", .{ a.relations.items[delta.target].name, a.relations.items[delta.target].name });
                    if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = "A change may read the relation it changes itself, which it sees unchanged.";
                    return failure;
                }
                if (reached.isSet(id)) continue;
                reached.set(id);
                for (graph.get(id)) |next| if (!reached.isSet(next)) try stack.append(a.scratch, next);
            }
        }
    }

    fn collect(a: *Analyzer, nodes: []const Ast.Node.Index, scope: *Scope) Error!void {
        for (nodes) |index| switch (a.tree.nodeTag(index)) {
            .module_decl => {
                const ns = a.tree.node(index).data.module_decl;
                var parts = std.mem.splitSequence(u8, try a.qualifiedName(ns.name), "::");
                var parent = scope;
                while (parts.next()) |part| {
                    const path = try a.qualify(parent.path, part);
                    if (hasStandardSegment(path)) return a.fail(.name, a.tree.nodeMainToken(index), "'std' is reserved for the standard library; rename '{s}'", .{path});
                    if (a.declaresResults(path, a.tree.nodeMainToken(index))) return a.fail(.name, a.tree.nodeMainToken(index), solution_reserved, .{path});
                    if (std.mem.eql(u8, part, "super")) return a.fail(.name, a.tree.nodeMainToken(index), "'super' names the module around this one; rename '{s}'", .{path});
                    const entry = try a.modules.getOrPut(a.scratch, path);
                    if (!entry.found_existing) entry.value_ptr.* = a.tree.nodeMainToken(index);
                    const child = try a.scratch.create(Scope);
                    child.* = .{ .path = path, .parent = parent, .root = if (a.isSavedModel(parent, index)) path else parent.root };
                    parent = child;
                }
                try a.claimModule(parent.path, a.tree.nodeMainToken(index));
                try a.collect(a.tree.span(ns.declarations), parent);
            },
            .use_decl => try a.uses.append(a.scratch, .{ .node = index, .scope = scope }),
            .entity_decl => {
                try a.entity_declarations.append(a.scratch, .{ .node = index, .scope = scope });
                // Its expectations (`Parse.expectEntityExpectation`) precede it, as a
                // parent follows its children. Their names are in a scope
                // of the entity, so entities may name their checks alike.
                const checks = a.tree.span(a.tree.nodeData(index).definition.decisions);
                if (checks.len != 0) {
                    const inner = try a.scratch.create(Scope);
                    inner.* = .{ .path = try a.qualify(scope.path, try a.qualifiedName(a.tree.nodeData(index).definition.name)), .parent = scope, .root = scope.root, .entity = true };
                    for (checks) |check| try a.declarations.append(a.scratch, .{ .node = check, .scope = inner, .entity = index });
                }
            },
            // The file is already part of this source, wrapped in its
            // module (`file_modules.zig`).
            .file_module => {},
            .definition, .choose_decl, .require_decl, .minimize_decl, .maximize_decl, .output_decl, .insert_decl, .remove_decl, .update_decl, .expect_decl => try a.declarations.append(a.scratch, .{ .node = index, .scope = scope }),
            else => unreachable,
        };
    }

    /// Whether the module `node` declares inside `parent` is the `module
    /// model { ... }` a query wraps the saved model in: the root its paths
    /// start from.
    fn isSavedModel(a: *const Analyzer, parent: *const Scope, node: Ast.Node.Index) bool {
        const start = a.prelude_start orelse a.query_start orelse return false;
        if (parent.parent != null or parent.path.len != 0) return false;
        const token = a.tree.nodeMainToken(node);
        return a.tree.tokens.items[token].loc.start < start;
    }

    fn isStandard(name: []const u8) bool {
        return std.mem.eql(u8, name, "std") or std.mem.startsWith(u8, name, "std::");
    }

    /// Whether the path `name` starts at `solution`, the module of a run's
    /// results (`query.zig`): no part of a model, whose files bring it in
    /// with `use solution;`.
    fn isSolution(name: []const u8) bool {
        return std.mem.eql(u8, name, "solution") or std.mem.startsWith(u8, name, "solution::");
    }

    const solution_reserved = "'solution' is reserved for the run's results; rename '{s}'";

    /// Whether the declaration or module `name` (fully qualified), declared
    /// at `token`, is the top-level `solution` or inside it, which only the
    /// generated prelude of a query declares (`query.zig`).
    fn declaresResults(a: *const Analyzer, name: []const u8, token: Ast.TokenIndex) bool {
        return isSolution(name) and !a.inPrelude(token);
    }

    /// Whether any `::` segment of a declared name is `std`. Names written
    /// `std` or `std::...` always resolve to the standard library, so a
    /// declaration `std` inside a module could never be called from there.
    fn hasStandardSegment(name: []const u8) bool {
        return hasSegment(name, "std");
    }

    fn hasSegment(name: []const u8, segment: []const u8) bool {
        var parts = std.mem.splitSequence(u8, name, "::");
        while (parts.next()) |part| if (std.mem.eql(u8, part, segment)) return true;
        return false;
    }

    /// Whether `name` is a primitive type (`f64`, `string`, `continuous`, ...),
    /// which no declaration or variable may take as its name.
    fn isPrimitive(name: []const u8) bool {
        if (std.meta.stringToEnum(types.Type, name)) |ty| return ty != .unknown;
        return std.meta.stringToEnum(DecisionType, name) != null;
    }

    /// The first `::` segment of `name` that is a primitive type.
    fn primitiveSegment(name: []const u8) ?[]const u8 {
        var parts = std.mem.splitSequence(u8, name, "::");
        while (parts.next()) |part| if (isPrimitive(part)) return part;
        return null;
    }

    /// The aggregate `std::<kind>` names.
    fn aggregateNamed(name: []const u8) ?Aggregate.Kind {
        const prefix = "std::";
        if (!std.mem.startsWith(u8, name, prefix)) return null;
        return std.meta.stringToEnum(Aggregate.Kind, name[prefix.len..]);
    }

    fn stringFunction(name: []const u8) ?types.StringFunction {
        const prefix = "std::string::";
        if (!std.mem.startsWith(u8, name, prefix)) return null;
        return types.stdFunction(types.StringFunction, name[prefix.len..]);
    }

    /// `std` and its modules, which `use` declarations may name.
    fn standardModule(name: []const u8) bool {
        if (std.mem.eql(u8, name, "std")) return true;
        const prefix = "std::";
        if (!std.mem.startsWith(u8, name, prefix)) return false;
        return std.meta.stringToEnum(types.Builtin.Module, name[prefix.len..]) != null;
    }

    fn builtinFunction(name: []const u8) ?types.Builtin {
        const prefix = "std::";
        if (!std.mem.startsWith(u8, name, prefix)) return null;
        const module_name, const function_name = stdx.cut(name[prefix.len..], "::") orelse return null;
        const module = std.meta.stringToEnum(types.Builtin.Module, module_name) orelse return null;
        const function = types.stdFunction(types.Builtin, function_name) orelse return null;
        return if (function.module() == module) function else null;
    }

    fn mathFunction(name: []const u8) ?types.MathFunction {
        const prefix = "std::math::";
        if (!std.mem.startsWith(u8, name, prefix)) return null;
        return types.stdFunction(types.MathFunction, name[prefix.len..]);
    }

    /// `std::<module>::<function>(inputs..., output)`: the output, a
    /// variable, equals the function of the inputs (`types.Builtin`).
    fn lowerBuiltin(a: *Analyzer, token: Ast.TokenIndex, function: types.Builtin, arguments: []const Ast.Node.Index) Error!Ref {
        if (function.arity()) |count| {
            try a.checkArity(count + 1, arguments.len, token);
        } else if (arguments.len < 3) {
            return a.fail(.arity_mismatch, token, "std::{t}::{s} takes two or more inputs and an output", .{ function.module(), types.stdName(function) });
        }
        const inputs = try a.gpa.alloc(Ref, arguments.len - 1);
        for (inputs, arguments[0..inputs.len]) |*input, argument| input.* = try a.lowerTerm(argument);
        const result = try a.lowerTerm(arguments[arguments.len - 1]);
        if (!a.isVariable(result)) return a.fail(.invalid_declaration, token, "the output of std::{t}::{t} (its last argument) must be a variable", .{ function.module(), function });
        const expression = try a.builtinExpression(token, function, inputs, a.inst_types.items[result].?);
        return a.emit(token, .{ .equal = .{ .lhs = result, .rhs = expression } }, null);
    }

    /// The value of `function` at the lowered `inputs`, of type
    /// `result_type`; the inputs' count is checked by the caller.
    fn builtinExpression(a: *Analyzer, token: Ast.TokenIndex, function: types.Builtin, inputs: []const Ref, result_type: TypeVar) Error!Ref {
        const ordered = all_types & ~bit(.bool);
        // Each input's accepted types, then the result's.
        const signature: struct { inputs: []const Mask, result: Mask } = switch (function) {
            .abs, .min, .max => blk: {
                // The result has the inputs' type.
                for (inputs[1..]) |input| try a.unify(a.inst_types.items[inputs[0]].?, a.inst_types.items[input].?, token);
                try a.unify(a.inst_types.items[inputs[0]].?, result_type, token);
                break :blk .{ .inputs = &.{ if (function == .abs) numeric_types else ordered, ordered }, .result = ordered };
            },
            .pow, .atan2 => .{ .inputs = &.{ numeric_types, numeric_types }, .result = bit(.f64) },
            .length => .{ .inputs = &.{bit(.string)}, .result = bit(.i64) },
            .lower, .upper, .trim, .replace => .{ .inputs = &.{ bit(.string), bit(.string), bit(.string) }, .result = bit(.string) },
            .concat => .{ .inputs = &.{}, .result = bit(.string) },
            .substring => .{ .inputs = &.{ bit(.string), integer_types, integer_types }, .result = bit(.string) },
            .split_part => .{ .inputs = &.{ bit(.string), bit(.string), integer_types }, .result = bit(.string) },
            .parse_date => .{ .inputs = &.{bit(.string)}, .result = bit(.i64) },
            .format_date => .{ .inputs = &.{integer_types}, .result = bit(.string) },
            .make_date, .year, .month, .day, .weekday, .day_of_year, .iso_week, .iso_year => .{ .inputs = &.{ integer_types, integer_types, integer_types }, .result = bit(.i64) },
        };
        for (inputs, 0..) |input, i| {
            const accepted = if (function == .concat) bit(.string) else signature.inputs[i];
            try a.constrain(a.inst_types.items[input].?, accepted, token);
        }
        try a.constrain(result_type, signature.result, token);
        return a.emit(token, .{ .builtin = .{ .function = function, .inputs = inputs } }, result_type);
    }

    fn checkInputs(a: *Analyzer, name: []const u8, expected: usize, actual: usize, token: Ast.TokenIndex) Error!void {
        if (expected != actual) return a.fail(.arity_mismatch, token, "'{s}' takes {d} input{s} in its brackets, found {d}", .{ name, expected, if (expected == 1) "" else "s", actual });
    }

    /// `std::math::sqrt[x]`: a `std` function as a term, its inputs in the
    /// brackets. The same functions as the call form, whose last argument
    /// is this value.
    fn lowerStandardRead(a: *Analyzer, token: Ast.TokenIndex, name: []const u8, arguments: []const Ast.Node.Index) Error!Ref {
        if (stringFunction(name) != null) return a.fail(.invalid_declaration, token, "'{s}' is a test, not a value: write it as a formula, {s}(text, fragment)", .{ name, name });
        if (std.mem.eql(u8, name, "std::math::pi")) {
            try a.checkInputs(name, 0, arguments.len, token);
            const ty = try a.newType();
            try a.constrain(ty, bit(.f64), token);
            return a.emit(token, .{ .constant = .{ .f64 = std.math.pi } }, ty);
        }
        const inputs = try a.gpa.alloc(Ref, arguments.len);
        for (inputs, arguments) |*input, argument| input.* = try a.lowerTerm(argument);
        const result_type = try a.newType();
        if (mathFunction(name)) |function| {
            try a.checkInputs(name, 1, arguments.len, token);
            try a.constrain(a.inst_types.items[inputs[0]].?, numeric_types, token);
            try a.constrain(result_type, bit(.f64), token);
            return a.emit(token, .{ .math = .{ .function = function, .input = inputs[0] } }, result_type);
        }
        if (builtinFunction(name)) |function| {
            if (function.arity()) |count| {
                try a.checkInputs(name, count, arguments.len, token);
            } else if (arguments.len < 2) {
                return a.fail(.arity_mismatch, token, "std::{t}::{s} takes two or more inputs", .{ function.module(), types.stdName(function) });
            }
            return a.builtinExpression(token, function, inputs, result_type);
        }
        return a.fail(.unknown_builtin, token, "unknown builtin '{s}'", .{name});
    }

    fn headName(a: *Analyzer, index: Ast.Node.Index) Error![]const u8 {
        const name = try a.qualify(a.scope.path, try a.qualifiedName(index));
        a.resolved_names[index] = name;
        return name;
    }

    fn resolveName(a: *Analyzer, index: Ast.Node.Index) Error![]const u8 {
        if (a.resolved_names[index]) |name| return name;
        const name = try a.resolveText(try a.qualifiedName(index));
        a.resolved_names[index] = name;
        return name;
    }

    /// The full name `text` has in the current scope. A plain name is
    /// declared in the current module or brought in by a `use` of its file;
    /// the declarations of the modules around it are not searched. A path starts with `super::` (the module
    /// around the current one), a name of the current module or of `use`,
    /// or else at the root (`Scope.root`). A name in the current module
    /// that does not exist when a plain `text` names nothing; one at the
    /// root when a path does.
    fn resolveText(a: *Analyzer, text: []const u8) Error![]const u8 {
        if (isStandard(text)) return text;
        const module = moduleOf(a.scope);
        if (try a.fromSuper(module, text)) |full| return full;
        // `a::b` through a `use` of `a`.
        const first = text[0 .. std.mem.indexOf(u8, text, "::") orelse text.len];
        var current: ?*Scope = a.scope;
        while (current) |scope| : (current = fileParent(module, scope)) {
            if (scope == a.scope or scope == module) {
                const candidate = try a.qualify(scope.path, text);
                if (a.names.contains(candidate)) return candidate;
            }
            if (scope.aliases.get(text)) |target| return target;
            if (first.len != text.len) if (scope.aliases.get(first)) |target|
                return try std.fmt.allocPrint(a.gpa, "{s}{s}", .{ target, text[first.len..] });
        }
        // The run's results are outside the saved model: its files name
        // them through `use solution;` (the aliases above), not from here.
        if (first.len != text.len) return try a.qualify(module.root, text);
        return try a.qualify(module.path, text);
    }

    /// The module of `scope`: itself, or the module around an entity's
    /// checks.
    fn moduleOf(scope: *Scope) *Scope {
        const module = if (scope.entity) scope.parent.? else scope;
        assert(!module.entity);
        return module;
    }

    /// The scope around `scope` in its file, up to the root of `module`;
    /// null past it. A `use` serves its whole file, so the names it brings
    /// in resolve in the modules inside it too; each file has a scope tree
    /// of its own (`analyze`).
    fn fileParent(module: *const Scope, scope: *Scope) ?*Scope {
        return if (scope.path.len == module.root.len) null else scope.parent;
    }

    /// `text` from the module its leading `super::` segments lead to, each
    /// the module around the one before. Null when `text` has no such
    /// segment, and `text` itself, which names nothing, when they lead past
    /// the root.
    fn fromSuper(a: *Analyzer, module: *const Scope, text: []const u8) Allocator.Error!?[]const u8 {
        const prefix = "super::";
        if (!std.mem.startsWith(u8, text, prefix)) return null;
        var base = module.path;
        var rest = text;
        while (std.mem.startsWith(u8, rest, prefix)) : (rest = rest[prefix.len..]) {
            if (base.len == module.root.len) return text;
            base = base[0 .. std.mem.lastIndexOf(u8, base, "::") orelse 0];
        }
        return try a.qualify(base, rest);
    }

    /// What the plain name `name` (no `::`) names in the current scope,
    /// besides a variable: a relation or entity the token's file sees, or a
    /// function or aggregate brought in from `std`. Null for none.
    fn visibleName(a: *Analyzer, name: []const u8, token: Ast.TokenIndex) Error!?[]const u8 {
        // The generated prelude names what it means, with brackets.
        if (a.inPrelude(token)) return null;
        const resolved = try a.resolveText(name);
        if (a.query_start) |start| if (a.tree.tokens.items[token].loc.start < start and a.query_names.contains(resolved)) return null;
        if (isStandard(resolved)) return resolved;
        if (!a.names.contains(resolved)) return null;
        return resolved;
    }

    /// Resolves, ahead of lowering, the names terms use without brackets or
    /// parentheses: the aggregate of every `reducer` node
    /// (`aggregate_kinds`), and every identifier in a term that names a
    /// relation no variable in scope shadows (`bare_reads`). `declarations` holds every declaration,
    /// those query mode skips included, in source order; the nodes of one
    /// lie between the node of the one before and its own.
    fn resolveTermNames(a: *Analyzer, declarations: []const Declaration) Error!void {
        const tags = a.tree.nodes.items(.tag);
        const data = a.tree.nodes.items(.data);
        a.aggregate_kinds = try a.scratch.alloc(?Aggregate.Kind, tags.len);
        @memset(a.aggregate_kinds, null);
        a.bare_reads = try a.scratch.alloc(bool, tags.len);
        @memset(a.bare_reads, false);
        // Nodes that stand where a term does. Names elsewhere (heads,
        // binders, fields, types) declare or select rather than read.
        const term = try a.scratch.alloc(bool, tags.len);
        @memset(term, false);
        for (tags, data) |tag, d| switch (tag) {
            .block => term[d.block.body] = true,
            .local_binding => term[d.binding.value] = true,
            .conditional => {
                term[d.conditional.yes] = true;
                term[d.conditional.no] = true;
            },
            .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .defaulted, .reducer_arguments, .field_default => {
                term[d.node_and_node[0]] = true;
                term[d.node_and_node[1]] = true;
            },
            .field, .cast, .range_binding => term[d.node_and_node[0]] = true,
            .negate, .grouped, .is_true => term[d.node] = true,
            .read, .call => for (a.tree.span(d.call.arguments)) |argument| {
                term[argument] = true;
            },
            .external => for (a.tree.span(d.external.arguments)) |argument| {
                term[argument] = true;
            },
            .tuple => for (a.tree.span(d.extra_range)) |item| {
                term[item] = true;
            },
            .reducer, .comprehension, .objective_value => {
                if (d.reducer.value != 0) term[d.reducer.value] = true;
                if (d.reducer.default != 0) term[d.reducer.default] = true;
            },
            else => {},
        };
        // The variables of the declaration at hand, each with the tokens
        // of its scope: a variable shadows a relation of its name there.
        var binders: std.ArrayList(Binder) = .empty;
        var start: Ast.Node.Index = 0;
        for (declarations) |entry| {
            assert(entry.node >= start);
            a.scope = entry.scope;
            binders.clearRetainingCapacity();
            try a.collectBinders(&binders, entry.node, start);
            for (start..entry.node) |i| {
                const index: Ast.Node.Index = @intCast(i);
                switch (tags[index]) {
                    .reducer => a.aggregate_kinds[index] = try a.aggregateKind(index),
                    .identifier => if (term[index] and data[index] == .none) {
                        const token = a.tree.nodeMainToken(index);
                        const text = a.tree.tokenSlice(token);
                        if (std.mem.eql(u8, text, "_")) continue;
                        if (shadowed(binders.items, text, token)) continue;
                        const resolved = try a.visibleName(text, token) orelse continue;
                        if (aggregateNamed(resolved) != null) return a.fail(.invalid_aggregate, token, "'{s}' names the aggregate '{s}' here, so it is no variable; an aggregate takes braces, {s} {{ value for x where ... }}", .{ text, resolved, text });
                        a.bare_reads[index] = true;
                        a.resolved_names[index] = resolved;
                    },
                    else => {},
                }
            }
            start = entry.node + 1;
        }
    }

    const Binder = struct { name: []const u8, first: Ast.TokenIndex, last: Ast.TokenIndex };

    /// Whether a variable of `binders` named `name` is in scope at `token`.
    fn shadowed(binders: []const Binder, name: []const u8, token: Ast.TokenIndex) bool {
        for (binders) |binder| {
            if (token >= binder.first and token <= binder.last and std.mem.eql(u8, binder.name, name)) return true;
        }
        return false;
    }

    /// Appends the variables the declaration `decl` declares, whose other
    /// nodes are `start..decl`: its head's parameters and decision columns
    /// (in scope in the whole declaration), and the variables of its
    /// quantifiers and aggregates (in scope in those).
    fn collectBinders(a: *Analyzer, binders: *std.ArrayList(Binder), decl: Ast.Node.Index, start: Ast.Node.Index) Error!void {
        const tree = a.tree;
        const first = tree.firstToken(decl);
        const last = tree.lastToken(decl);
        if (tree.fullDefinition(decl)) |def| {
            for (def.parameters) |parameter| try a.addBinder(binders, parameter, first, last);
            for (def.decisions) |decision| try a.addBinder(binders, decision, first, last);
        }
        for (start..decl) |i| {
            const index: Ast.Node.Index = @intCast(i);
            const variables = switch (tree.nodeTag(index)) {
                .block => {
                    const to = tree.lastToken(index);
                    for (tree.span(tree.nodeData(index).block.items)) |item| {
                        const b = tree.nodeData(item).binding;
                        const from = tree.lastToken(b.value) + 1;
                        try a.addBinder(binders, b.name, from, to);
                    }
                    continue;
                },
                .forall, .exists => tree.nodeData(index).forall.variables,
                .reducer, .comprehension => blk: {
                    const r = tree.nodeData(index).reducer;
                    // The aggregate's locals also scope over its filter,
                    // but not over an `orelse` outside the braces.
                    if (r.body != 0 and r.value != 0 and tree.nodeTag(r.value) == .block) {
                        for (tree.span(tree.nodeData(r.value).block.items)) |item|
                            try a.addBinder(binders, tree.nodeData(item).binding.name, tree.firstToken(r.body), r.end);
                    }
                    break :blk r.variables;
                },
                else => continue,
            };
            if (variables == 0) continue;
            // From the quantifier or the first variable, whichever comes
            // first: the quantifiers of an expectation in an entity declare its
            // fields (`Parse.expectEntityExpectation`).
            const items = tree.listItems(variables).?;
            var from = tree.firstToken(index);
            for (items) |variable| from = @min(from, tree.firstToken(variable));
            const to = tree.lastToken(index);
            for (items) |variable| try a.addBinder(binders, variable, from, to);
        }
    }

    /// The variable a head parameter, decision column or binder names
    /// (`x`, `x: T`, `key x: T`), in scope from `first` to `last`.
    fn addBinder(a: *Analyzer, binders: *std.ArrayList(Binder), node: Ast.Node.Index, first: Ast.TokenIndex, last: Ast.TokenIndex) Error!void {
        if (a.tree.nodeTag(node) == .identifier and a.tree.nodeData(node) == .node) return;
        const name_node = switch (a.tree.nodeTag(node)) {
            .variables => {
                for (a.tree.listItems(node).?) |v| try a.addBinder(binders, v, first, last);
                return;
            },
            .identifier => node,
            .typed_binding => a.tree.nodeData(node).binding.name,
            .key_binding => return a.addBinder(binders, a.tree.nodeData(node).node, first, last),
            else => return,
        };
        try binders.append(a.scratch, .{ .name = a.tree.tokenSlice(a.tree.nodeMainToken(name_node)), .first = first, .last = last });
    }

    /// The aggregate the `reducer` node `index` names, which must be one of
    /// `std` (`std::sum`), in scope by `use` or qualified.
    fn aggregateKind(a: *Analyzer, index: Ast.Node.Index) Error!Aggregate.Kind {
        const token = a.tree.nodeMainToken(index);
        const text = try a.tree.aggregateName(a.gpa, index);
        const resolved = try a.resolveText(text);
        if (aggregateNamed(resolved)) |kind| return kind;
        if (std.meta.stringToEnum(Aggregate.Kind, text) != null and !isStandard(resolved) and !a.names.contains(resolved)) {
            const failure = a.fail(.invalid_aggregate, token, "the aggregate '{s}' is not in scope", .{text});
            if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "Add `use std::{s};` to this file, or write std::{s}.", .{ text, text });
            return failure;
        }
        const names = comptime std.meta.fieldNames(Aggregate.Kind);
        var list: std.ArrayList(u8) = .empty;
        inline for (names, 0..) |name, i| try list.appendSlice(a.scratch, (if (i == 0) "" else ", ") ++ name);
        return a.fail(.invalid_aggregate, token, "'{s}' is not an aggregate; the aggregates in std are {s}", .{ text, list.items });
    }

    /// The aggregate the `reducer` node `index` names, from the `use` declarations of
    /// `std` alone: what `aggregateKind` resolves, available before the
    /// declarations are (`epigraph`). Null for no aggregate.
    fn standardAggregate(a: *const Analyzer, index: Ast.Node.Index) ?Aggregate.Kind {
        if (index < a.aggregate_kinds.len) if (a.aggregate_kinds[index]) |kind| return kind;
        const main = a.tree.nodeMainToken(index);
        const first = a.tree.tokenSlice(main);
        if (a.tree.tokenTag(main + 1) == .brace_open) {
            const module = moduleOf(a.scope);
            var current: ?*Scope = a.scope;
            while (current) |scope| : (current = fileParent(module, scope)) {
                if (scope.aliases.get(first)) |target| return aggregateNamed(target);
            }
            return null;
        }
        // `std::max`.
        if (!std.mem.eql(u8, first, "std") or a.tree.tokenTag(main + 1) != .double_colon or a.tree.tokenTag(main + 3) != .brace_open) return null;
        return std.meta.stringToEnum(Aggregate.Kind, a.tree.tokenSlice(main + 2));
    }

    /// The relation and key terms of a read: a `read` node, or a bare
    /// name (`bare_reads`), a read without keys.
    fn readOf(a: *const Analyzer, index: Ast.Node.Index) ?Ast.full.Call {
        if (a.isBareRead(index)) return .{ .name = index, .arguments = &.{} };
        return a.tree.fullRead(index);
    }

    fn isBareRead(a: *const Analyzer, index: Ast.Node.Index) bool {
        return index < a.bare_reads.len and a.bare_reads[index];
    }

    fn isRead(a: *const Analyzer, index: Ast.Node.Index) bool {
        return a.tree.nodeTag(index) == .read or a.isBareRead(index);
    }

    /// Resolves the `use` declarations from `std` (`.standard`), which need no
    /// declarations, or the others (`.declared`).
    fn resolveUses(a: *Analyzer, which: enum { standard, declared }) Error!void {
        const block = profile.beginBlock("air.resolve_uses");
        defer profile.endBlock(block);
        var leaves: std.ArrayList(UseLeaf) = .empty;
        for (a.uses.items) |entry| {
            leaves.clearRetainingCapacity();
            try a.useLeaves(a.tree.node(entry.node).data.use_decl.tree, "", &leaves);
            for (leaves.items) |leaf| {
                const standard = isStandard(leaf.path);
                if (which == .standard and isSolution(leaf.path)) {
                    try entry.scope.results.put(a.scratch, leaf.local, {});
                    a.uses_results = true;
                }
                if (standard != (which == .standard)) {
                    // Resolved before; a local definition of the name is known now.
                    if (standard and a.families.contains(try a.qualify(entry.scope.path, leaf.local)))
                        return a.fail(.name, leaf.token, "`use` of '{s}' conflicts with a local definition", .{leaf.local});
                    continue;
                }
                // `use std;` names what every file reads as `std::`.
                if (std.mem.eql(u8, leaf.path, "std")) continue;
                if (std.mem.eql(u8, leaf.local, "std")) return a.fail(.name, leaf.token, "'std' is reserved for the standard library; `use` cannot bring it in as a name", .{});
                if (std.mem.eql(u8, leaf.local, "super")) return a.fail(.name, leaf.token, "'super' names the module around this one; `use` cannot bring it in as a name", .{});
                if (std.mem.eql(u8, leaf.local, "solution") and !std.mem.eql(u8, leaf.path, "solution"))
                    return a.fail(.name, leaf.token, "'solution' is reserved for the run's results; `use` cannot bring in '{s}' as it", .{leaf.path});
                const full = try a.usePath(entry.scope, leaf.path) orelse full: {
                    // The run's results are declared for the outputs alone
                    // (`query.zig`), whose analysis checks the path.
                    if (a.query_start == null and isSolution(leaf.path)) break :full try a.gpa.dupe(u8, leaf.path);
                    return a.fail(.unknown_relation, leaf.token, "`use` names '{s}', which does not exist", .{leaf.path});
                };
                const local = try a.qualify(entry.scope.path, leaf.local);
                // `use top;` beside `define top` brings it into the inline
                // modules of the file.
                if (!std.mem.eql(u8, full, local) and a.families.contains(local)) return a.fail(.name, leaf.token, "`use` of '{s}' conflicts with a local definition", .{leaf.local});
                // `use solution;` beside a module `solution` nested here.
                if (!std.mem.eql(u8, full, local) and isSolution(full) and a.modules.contains(local)) return a.fail(.name, leaf.token, "`use` of '{s}' conflicts with the module '{s}'; rename the module", .{ leaf.local, local });
                // The same `use` twice is one: a query's model joins the
                // files of the model, which may hold the same `use`.
                if (entry.scope.aliases.get(leaf.local)) |existing| {
                    if (std.mem.eql(u8, existing, full)) continue;
                    return a.fail(.name, leaf.token, "`use` brings '{s}' into scope twice", .{leaf.local});
                }
                try entry.scope.aliases.put(a.scratch, leaf.local, full);
            }
        }
    }

    /// The full name the `use` path `path` in `scope` brings in, resolved
    /// as `resolveText` resolves a path: from `super::`, the current module,
    /// or the root. Null when it names nothing.
    fn usePath(a: *Analyzer, scope: *Scope, path: []const u8) Error!?[]const u8 {
        // `solution` is always the run's results, never a module of the
        // model named alike.
        if (isStandard(path) or isSolution(path)) return if (a.isUsable(path)) path else null;
        const module = moduleOf(scope);
        if (try a.fromSuper(module, path)) |full| return if (a.isUsable(full)) full else null;
        const local = try a.qualify(module.path, path);
        if (a.isUsable(local)) return local;
        const rooted = try a.qualify(module.root, path);
        return if (a.isUsable(rooted)) rooted else null;
    }

    /// Whether `full` names something `use` can bring in: a declaration, a
    /// module, or a part of `std`.
    fn isUsable(a: *const Analyzer, full: []const u8) bool {
        return mathFunction(full) != null or stringFunction(full) != null or builtinFunction(full) != null or std.mem.eql(u8, full, "std::math::pi") or aggregateNamed(full) != null or a.families.contains(full) or standardModule(full) or a.modules.contains(full);
    }

    /// One name a `use` tree `use` declarations: `path` as written, below the group
    /// prefixes around it (`std::sum` for `std::{sum}`), and the `local`
    /// name it takes, its last segment or the `as` name. Owned by scratch.
    const UseLeaf = struct { path: []const u8, local: []const u8, token: Ast.TokenIndex };

    fn useLeaves(a: *Analyzer, index: Ast.Node.Index, prefix: []const u8, out: *std.ArrayList(UseLeaf)) Error!void {
        const tree = a.tree.node(index).data.use_tree;
        const written = try a.qualifiedName(tree.path);
        const path = if (prefix.len == 0) written else try std.fmt.allocPrint(a.scratch, "{s}::{s}", .{ prefix, written });
        const items = a.tree.span(tree.items);
        if (items.len != 0) {
            for (items) |item| try a.useLeaves(item, path, out);
            return;
        }
        const last = path[if (std.mem.lastIndexOf(u8, path, "::")) |at| at + 2 else 0..];
        const local = if (tree.alias != 0) a.tree.tokenSlice(a.tree.nodeMainToken(tree.alias)) else last;
        try out.append(a.scratch, .{ .path = path, .local = local, .token = a.tree.nodeMainToken(if (tree.alias != 0) tree.alias else index) });
    }

    fn relation(a: *Analyzer, index: Ast.Node.Index) Error!RelationId {
        const name = try a.resolveName(index);
        if (a.names.get(name)) |id| {
            if (a.relations.items[id].results) try a.checkResultsInScope(index);
            return id;
        }
        if (a.skipped_outputs.contains(name)) return a.outputCalled(index, name);
        const written = try a.qualifiedName(index);
        const failure = a.fail(.unknown_relation, a.tree.nodeMainToken(index), "unknown relation '{s}'", .{written});
        if (failure == error.AnalysisFailed) {
            try a.helpUse(written);
            a.helpResults(written, name);
            try a.helpStandard(written);
        }
        // Queries see the run's model under a module such as `model::`, and
        // the run's results under `solution::`, beside it.
        if (a.query_start != null) {
            const query = a.inQuery(a.tree.nodeMainToken(index));
            var reserved = a.reserved.keyIterator();
            while (reserved.next()) |top| {
                const candidate = try std.fmt.allocPrint(a.scratch, "{s}::{s}", .{ top.*, name });
                // `model::solution::status` written in the query itself.
                const outside = if (query and std.mem.startsWith(u8, name, top.*) and std.mem.startsWith(u8, name[top.len..], "::")) name[top.len + 2 ..] else "";
                const found = if (a.names.contains(candidate)) candidate else if (a.names.contains(outside)) outside else continue;
                a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "did you mean '{s}'?", .{found});
                break;
            }
        }
        return failure;
    }

    /// Help for the plain name `text`, which names nothing in scope, when a
    /// module around the current one declares it: the `use` that brings it
    /// in, as the modules around are not searched (`resolveText`).
    fn helpUse(a: *Analyzer, text: []const u8) Error!void {
        if (std.mem.indexOf(u8, text, "::") != null) return;
        const module = moduleOf(a.scope);
        var current = module.parent;
        while (current) |scope| : (current = scope.parent) {
            // Past the saved model's root, a query's own names.
            if (scope.path.len < module.root.len) return;
            const full = try a.qualify(scope.path, text);
            if (!a.names.contains(full)) continue;
            const shown = if (module.root.len == 0) full else full[module.root.len + 2 ..];
            a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "'{s}' is declared in a module around this one; add `use {s};` to this file.", .{ text, shown });
            return;
        }
    }

    /// Help for the plain name `text`, which names nothing in scope, when
    /// it is a function of `std` (`std::math::sqrt`): the `use` that brings
    /// it in, as for an aggregate (`aggregateKind`).
    fn helpStandard(a: *Analyzer, text: []const u8) Error!void {
        if (std.mem.indexOf(u8, text, "::") != null) return;
        const last = &a.diagnostics.items[a.diagnostics.items.len - 1];
        if (last.help != null) return;
        for (std.meta.tags(types.Builtin.Module)) |module| {
            const full = try std.fmt.allocPrint(a.scratch, "std::{t}::{s}", .{ module, text });
            if (a.isUsable(full)) {
                last.help = try std.fmt.allocPrint(a.gpa, "Add `use {s};` to this file, or write {s}.", .{ full, full });
                return;
            }
        }
    }

    /// Help for `written`, which names nothing as `name`, when it reads the
    /// run's results where they are not in scope: in a file without the
    /// `use`, or, before solving, in a declaration that is neither an
    /// output nor an expectation.
    fn helpResults(a: *Analyzer, written: []const u8, name: []const u8) void {
        const first = written[0 .. std.mem.indexOf(u8, written, "::") orelse written.len];
        const help: []const u8 = if (a.bringsResults(first)) help: {
            if (a.query_start != null or !isSolution(name)) return;
            break :help results_help;
        } else help: {
            if (first.len == written.len or !std.mem.eql(u8, first, "solution")) return;
            break :help "The run's results are no part of the model; add `use solution;` to this file.";
        };
        a.diagnostics.items[a.diagnostics.items.len - 1].help = help;
    }

    fn referencedRelation(a: *Analyzer, index: Ast.Node.Index) Error!RelationId {
        if (a.range_domains.get(index)) |id| return id;
        const id = try a.relation(index);
        const name = a.relations.items[id].name;
        const kind = a.relations.items[id].kind;
        if (a.relations.items[id].module_constant)
            return a.fail(.invalid_declaration, a.tree.nodeMainToken(index), "'{s}' is a constant, not a relation", .{name});
        if (kind == .requirement or kind == .minimize or kind == .maximize)
            return a.fail(.invalid_declaration, a.tree.nodeMainToken(index), "'{s}' is a requirement or objective, not a callable relation", .{name});
        // A query may read the saved model's outputs, which are final.
        if (a.isOutput(id) and !(a.inQuery(a.tree.nodeMainToken(index)) and !a.isQueryOutput(id))) return a.outputCalled(index, name);
        // A changed relation's own definitions read it unchanged: the change
        // applies after its fixed point.
        if (a.findDelta(id)) |delta| if (a.current_relation == delta.base) return delta.base;
        // So do the changes to it.
        if (a.changing(a.current_relation)) |delta| if (delta.target == id) return delta.base;
        return id;
    }

    fn isOutput(a: *const Analyzer, id: RelationId) bool {
        for (a.outputs.items) |output| if (output.relation == id) return true;
        return false;
    }

    fn isQueryOutput(a: *const Analyzer, id: RelationId) bool {
        for (a.outputs.items) |output| if (output.relation == id) return output.in_query;
        return false;
    }

    fn inQuery(a: *const Analyzer, token: Ast.TokenIndex) bool {
        const start = a.query_start orelse return false;
        return a.tree.tokens.items[token].loc.start >= start;
    }

    fn outputCalled(a: *Analyzer, index: Ast.Node.Index, name: []const u8) Error {
        return a.fail(.stage, a.tree.nodeMainToken(index), "'{s}' is an output: it is solved (evaluated after solving), so no declaration can read it; move the shared part into a definition", .{name});
    }

    fn checkArity(a: *Analyzer, expected: usize, actual: usize, token: Ast.TokenIndex) Error!void {
        if (expected != actual) return a.fail(.arity_mismatch, token, "expected {d} columns, found {d}", .{ expected, actual });
    }

    fn newType(a: *Analyzer) Allocator.Error!TypeVar {
        const id: TypeVar = @intCast(a.cells.items.len);
        try a.cells.append(a.scratch, .{ .parent = id });
        return id;
    }

    fn root(a: *Analyzer, id: TypeVar) TypeVar {
        assert(id < a.cells.items.len);
        var current = id;
        while (a.cells.items[current].parent != current) {
            const parent = a.cells.items[current].parent;
            // Union by rank makes every parent strictly higher-ranked.
            assert(a.cells.items[parent].rank > a.cells.items[current].rank);
            a.cells.items[current].parent = a.cells.items[a.cells.items[current].parent].parent;
            current = a.cells.items[current].parent;
        }
        return current;
    }

    fn bit(ty: Type) Mask {
        return if (ty == .unknown) all_types else @as(Mask, 1) << @intCast(@backingInt(ty));
    }

    fn maskOf(comptime list: []const Type) Mask {
        var mask: Mask = 0;
        for (list) |ty| mask |= bit(ty);
        return mask;
    }

    /// The type mask a parameter annotation such as `x: u64` requires.
    fn annotationMask(a: *Analyzer, type_node: Ast.Node.Index) Error!Mask {
        return a.typeMask(type_node, type_names);
    }

    fn typeMask(a: *Analyzer, type_node: Ast.Node.Index, comptime expected: []const u8) Error!Mask {
        const token = a.tree.nodeMainToken(type_node);
        const name = a.typeText(type_node);
        if (a.tree.nodeTag(type_node) == .relation_name) return a.fail(.invalid_declaration, token, "'{s}' names no entity; a path in a type names an entity of another module, e.g. `data::Customer`", .{name});
        const ty = std.meta.stringToEnum(Type, name) orelse .unknown;
        if (ty == .unknown) return a.fail(.invalid_declaration, token, "unknown type '{s}'; expected {s}", .{ name, expected });
        return bit(ty);
    }

    const type_names = "u8, u32, u64, u128, i32, i64, f32, f64, string, or bool";

    /// Types an integer literal may take: every integer type that holds the
    /// value, and every float type that represents it exactly.
    /// `value` is an i64 (negative literals) or a u128.
    fn integerLiteralMask(value: anytype) Mask {
        var mask: Mask = 0;
        inline for (Type.numerics) |ty| {
            const T = Type.Native(ty);
            const fits = if (comptime ty.isFloat())
                !std.meta.isError(conversion.convert(T, value))
            else
                std.math.cast(T, value) != null;
            if (fits) mask |= bit(ty);
        }
        return mask;
    }

    /// Float literals round to the nearest value of the chosen type, so f32
    /// is admitted whenever the value is in its finite range.
    fn floatLiteralMask(value: f64) Mask {
        return bit(.f64) | if (@abs(value) <= std.math.floatMax(f32)) bit(.f32) else 0;
    }

    fn constrain(a: *Analyzer, id: TypeVar, mask: Mask, token: Ast.TokenIndex) Error!void {
        const r = a.root(id);
        const intersection = a.cells.items[r].mask & mask;
        if (intersection == 0) {
            const current = a.cells.items[r].mask;
            const integer_and_float = (current & ~integer_types == 0 and mask & ~float_types == 0) or
                (mask & ~integer_types == 0 and current & ~float_types == 0);
            // Integer data meeting real values is the common case; name the
            // fix. In a definition computed from decisions the integer may
            // be its head's type instead.
            const marks: []const bool = if (a.current_relation < a.symbolic_heads.len) a.symbolic_heads[a.current_relation] else &.{};
            const computed = a.relations.items[a.current_relation].kind == .relation and std.mem.indexOfScalar(bool, marks, true) != null;
            const hint = if (!integer_and_float)
                ""
            else if (computed)
                "; a decision value is an f64, and so is a column computed from one: declare that column f64, and convert integer data with `as f64` (`n as f64`)"
            else
                "; convert integer data with `as f64` (`n as f64`)";
            var left: [maskNameCapacity]u8 = undefined;
            var right: [maskNameCapacity]u8 = undefined;
            return a.fail(.type_mismatch, token, "incompatible scalar types: {s} and {s}{s}", .{ maskName(&left, current), maskName(&right, mask), hint });
        }
        a.cells.items[r].mask = intersection;
    }

    const maskNameCapacity = blk: {
        var len: usize = 0;
        for (std.meta.fieldNames(Type)) |name| len += name.len + 1;
        break :blk len;
    };

    /// The candidate types of a mask, e.g. "i64/f64", written into `buffer`.
    /// Complete groups are named: "integer", "float", or both as "numeric".
    fn maskName(buffer: *[maskNameCapacity]u8, mask: Mask) []const u8 {
        assert(mask != 0);
        const groups = [_]struct { mask: Mask, name: []const u8 }{
            .{ .mask = numeric_types, .name = "numeric" },
            .{ .mask = integer_types, .name = "integer" },
            .{ .mask = float_types, .name = "float" },
        };
        var singles = mask;
        for (groups) |group| {
            if (singles & group.mask == group.mask) singles &= ~group.mask;
        }
        var len: usize = 0;
        for (std.enums.values(Type)) |ty| {
            if (ty != .unknown and singles & bit(ty) != 0) append(buffer, &len, @tagName(ty));
        }
        var named: Mask = 0;
        for (groups) |group| if (mask & group.mask == group.mask and named & group.mask == 0) {
            append(buffer, &len, group.name);
            named |= group.mask;
        };
        return buffer[0..len];
    }

    fn append(buffer: *[maskNameCapacity]u8, len: *usize, name: []const u8) void {
        if (len.* != 0) {
            buffer[len.*] = '/';
            len.* += 1;
        }
        @memcpy(buffer[len.*..][0..name.len], name);
        len.* += name.len;
    }

    fn unify(a: *Analyzer, left: TypeVar, right: TypeVar, token: Ast.TokenIndex) Error!void {
        var l = a.root(left);
        var r = a.root(right);
        if (l == r) return;
        try a.checkNominal(l, r, token);
        const entity = if (a.cells.items[l].entity != no_entity) a.cells.items[l].entity else a.cells.items[r].entity;
        const plain = a.cells.items[l].plain or a.cells.items[r].plain;
        // The result of `count` (`counted`) is a u64 whatever reads it.
        const counted = a.cells.items[l].counted or a.cells.items[r].counted;
        if (counted and a.cells.items[l].mask & a.cells.items[r].mask == 0 and (a.cells.items[l].mask | a.cells.items[r].mask) & ~numeric_types == 0) {
            const other = if (a.cells.items[l].counted) a.cells.items[r] else a.cells.items[l];
            var name: [maskNameCapacity]u8 = undefined;
            const failure = a.fail(.type_mismatch, token, "incompatible scalar types: count is a u64, and this is {s}", .{maskName(&name, other.mask)});
            if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = "Declare the column `u64`, or convert the count: `c = count { ... } as i64` (`as f64` for a real).";
            return failure;
        }
        // A column of a table of literal rows has the type its rows state.
        const rows = a.cells.items[l].rows or a.cells.items[r].rows;
        if (rows and a.cells.items[l].mask & a.cells.items[r].mask == 0 and (a.cells.items[l].mask | a.cells.items[r].mask) & ~numeric_types == 0) {
            var left_name: [maskNameCapacity]u8 = undefined;
            var right_name: [maskNameCapacity]u8 = undefined;
            const failure = a.fail(.type_mismatch, token, "incompatible scalar types: {s} and {s}", .{ maskName(&left_name, a.cells.items[l].mask), maskName(&right_name, a.cells.items[r].mask) });
            if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = "A table of literal rows without a head takes its columns' kinds from the rows: `2` is an integer and `2.0` a real, whatever reads them. Write the literals in the kind you need, give the table a head (`define cap(k: i64, c: f64) { ... }`), or convert with `as f64`.";
            return failure;
        }
        try a.constrain(l, a.cells.items[r].mask, token);
        const mask = a.cells.items[l].mask;
        const integer_literal = a.cells.items[l].integer_literal or a.cells.items[r].integer_literal;
        if (a.cells.items[l].rank < a.cells.items[r].rank) std.mem.swap(TypeVar, &l, &r);
        a.cells.items[r].parent = l;
        a.cells.items[l].mask = mask;
        a.cells.items[l].integer_literal = integer_literal;
        a.cells.items[l].entity = entity;
        a.cells.items[l].plain = plain;
        a.cells.items[l].counted = counted;
        a.cells.items[l].rows = rows;
        if (a.cells.items[l].rank == a.cells.items[r].rank) a.cells.items[l].rank += 1;
    }

    /// Fails when the roots `l` and `r` have different entity types, or one
    /// an entity type and the other a stated scalar type.
    fn checkNominal(a: *Analyzer, l: TypeVar, r: TypeVar, token: Ast.TokenIndex) Error!void {
        const left = a.cells.items[l];
        const right = a.cells.items[r];
        const clash = (left.entity != no_entity and right.entity != no_entity and left.entity != right.entity) or
            (left.entity != no_entity and right.plain) or (right.entity != no_entity and left.plain);
        if (!clash) return;
        var left_name: [maskNameCapacity]u8 = undefined;
        var right_name: [maskNameCapacity]u8 = undefined;
        const failure = a.fail(.type_mismatch, token, "incompatible types: {s} and {s}", .{ a.typeName(&left_name, left), a.typeName(&right_name, right) });
        if (failure != error.AnalysisFailed) return failure;
        if (left.entity != no_entity and right.entity == no_entity) try a.helpKeyType(left.entity, right.mask);
        if (right.entity != no_entity and left.entity == no_entity) try a.helpKeyType(right.entity, left.mask);
        return failure;
    }

    /// Helps the last diagnostic, a clash of a key of `entity` with a value
    /// of a stated scalar type (`mask`): how the two meet.
    fn helpKeyType(a: *Analyzer, entity: u32, mask: Mask) Allocator.Error!void {
        const name = a.entities.items[entity].name;
        var buffer: [maskNameCapacity]u8 = undefined;
        const scalar = maskName(&buffer, mask);
        a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "A {s} column never holds keys of '{s}', even with the same text. State '{s}' as the column's type where it is declared, e.g. `n: {s}` in a head, also for data read from a file (a run reports values that are no key); or convert where the two meet: `s as {s}`, or `n as {s}`.", .{ scalar, name, name, name, name, scalar });
    }

    fn typeName(a: *const Analyzer, buffer: *[maskNameCapacity]u8, cell: Cell) []const u8 {
        if (cell.entity != no_entity) return a.entities.items[cell.entity].name;
        return maskName(buffer, cell.mask);
    }

    /// Applies a head's `: type` to the column type `ty`: a scalar type is
    /// stated, so it never becomes an entity's; an entity
    /// name gives its key's type. `own_key` is the entity whose key column
    /// this is, whose definitions may state the key's scalar type.
    fn annotate(a: *Analyzer, ty: TypeVar, type_node: Ast.Node.Index, own_key: ?u32) Error!void {
        const token = a.tree.nodeMainToken(type_node);
        const text = a.typeText(type_node);
        if (a.findEntity(text)) |entity| {
            const key = a.entities.items[entity];
            return a.unify(ty, a.columns.items[key.relation][key.key], token);
        }
        const mask = a.typeMask(type_node, type_names) catch |err| {
            if (err == error.AnalysisFailed) try a.helpUse(text);
            return err;
        };
        try a.constrain(ty, mask, token);
        if (own_key != null or a.inPrelude(token)) return;
        const r = a.root(ty);
        if (a.cells.items[r].entity != no_entity) {
            var name: [maskNameCapacity]u8 = undefined;
            const failure = a.fail(.type_mismatch, token, "incompatible types: {s} and {s}", .{ a.entities.items[a.cells.items[r].entity].name, maskName(&name, a.cells.items[r].mask) });
            if (failure == error.AnalysisFailed) try a.helpKeyType(a.cells.items[r].entity, a.cells.items[r].mask);
            return failure;
        }
        a.cells.items[r].plain = true;
    }

    fn inPrelude(a: *const Analyzer, token: Ast.TokenIndex) bool {
        const start = a.prelude_start orelse return false;
        const offset = a.tree.tokens.items[token].loc.start;
        return offset >= start and offset < a.query_start.?;
    }

    /// The entity named `text` from the current scope: declared in its
    /// module or brought in by a `use` of its file. A path (`data::Customer`)
    /// resolves as a relation's does (`resolveText`): from `super::`, the
    /// current module, a `use` of its first segment, or the root.
    fn findEntity(a: *const Analyzer, text: []const u8) ?u32 {
        const module = moduleOf(a.scope);
        const first = text[0 .. std.mem.indexOf(u8, text, "::") orelse text.len];
        if (first.len != text.len and std.mem.eql(u8, first, "super")) {
            var base = module.path;
            var rest = text;
            while (std.mem.startsWith(u8, rest, "super::")) : (rest = rest["super::".len..]) {
                if (base.len == module.root.len) return null;
                base = base[0 .. std.mem.lastIndexOf(u8, base, "::") orelse 0];
            }
            return a.entityNamed(base, rest);
        }
        var current: ?*Scope = a.scope;
        while (current) |scope| : (current = fileParent(module, scope)) {
            if (scope == a.scope or scope == module) if (a.entityNamed(scope.path, text)) |entity| return entity;
            if (scope.aliases.get(text)) |target| if (a.entityNamed("", target)) |entity| return entity;
            if (first.len != text.len) if (scope.aliases.get(first)) |target| if (a.entityNamed(target, text[first.len + 2 ..])) |entity| return entity;
        }
        if (first.len != text.len) return a.entityNamed(module.root, text);
        return null;
    }

    /// The text of a type name: `T`, or a path `a::b::T` (`Parse.expectTypeName`).
    fn typeText(a: *const Analyzer, type_node: Ast.Node.Index) []const u8 {
        return a.tree.getNodeSource(type_node);
    }

    /// The entity whose qualified name is `prefix::text` (`text` without a
    /// prefix).
    fn entityNamed(a: *const Analyzer, prefix: []const u8, text: []const u8) ?u32 {
        for (a.entities.items, 0..) |entity, i| {
            const name = entity.name;
            if (prefix.len == 0) {
                if (std.mem.eql(u8, name, text)) return @intCast(i);
                continue;
            }
            if (name.len == prefix.len + 2 + text.len and std.mem.startsWith(u8, name, prefix) and
                std.mem.startsWith(u8, name[prefix.len..], "::") and std.mem.endsWith(u8, name, text)) return @intCast(i);
        }
        return null;
    }

    /// The entity with a composite key that `type_node` names, if any.
    fn compositeType(a: *const Analyzer, type_node: Ast.Node.Index) ?u32 {
        const entity = a.findEntity(a.typeText(type_node)) orelse return null;
        return if (a.entities.items[entity].composite()) entity else null;
    }

    fn entityOf(a: *const Analyzer, id: RelationId) ?u32 {
        for (a.entities.items, 0..) |entity, i| if (entity.relation == id) return @intCast(i);
        return null;
    }

    fn isEntity(a: *const Analyzer, id: RelationId) bool {
        for (a.entities.items) |entity| if (entity.relation == id) return true;
        return false;
    }

    /// The entity whose key column is column `column` of `id`, if any.
    fn entityKey(a: *const Analyzer, id: RelationId, column: usize) ?u32 {
        for (a.entities.items, 0..) |entity, i| if (entity.relation == id and entity.key == column and !entity.composite()) return @intCast(i);
        return null;
    }

    /// Analyzer-only links between a source declaration and its AIR relations.
    const Choice = struct {
        entry: Declaration,
        view: RelationId,
        bits: RelationId,
        one: RelationId,
        domain: ?RelationId,
    };

    fn entityChoice(a: *const Analyzer, def: Ast.full.Definition) bool {
        if (def.kind != .choose_decl) return false;
        for (def.decisions) |binding| {
            const ty = a.tree.nodeData(binding).binding.value;
            const name = a.tree.tokenSlice(a.tree.nodeMainToken(ty));
            if (std.meta.stringToEnum(DecisionType, name) != null or std.meta.stringToEnum(Type, name) != null) return false;
        }
        return true;
    }

    // The parser stores decision names in the head and their typed bindings
    // separately. Candidate rows need the bindings for entity layout and ranges.
    fn choiceParameters(a: *Analyzer, def: Ast.full.Definition) ![]const Ast.Node.Index {
        const params = try a.scratch.dupe(Ast.Node.Index, def.parameters);
        @memcpy(params[params.len - def.decisions.len ..], def.decisions);
        return params;
    }

    fn declareChoice(a: *Analyzer, entry: Declaration, def: Ast.full.Definition, name: []const u8) Error!usize {
        const count = def.parameters.len - def.decisions.len;
        const keys = try a.gpa.alloc(u32, count);
        for (keys, 0..) |*key, i| key.* = @intCast(i);
        const cols = try a.scratch.alloc(TypeVar, def.parameters.len);
        for (cols) |*col| col.* = try a.newType();
        const view: RelationId = @intCast(a.relations.items.len);
        try a.names.put(a.scratch, name, view);
        try a.columns.append(a.scratch, cols);
        try a.relations.append(a.gpa, .{ .name = name, .columns = &.{}, .key_columns = keys, .read_prefix = if (count == 0) 0 else null });
        try a.noteHead(view, try a.choiceParameters(def));

        // Only the public view participates in source name resolution.
        const bits: RelationId = @intCast(a.relations.items.len);
        try a.columns.append(a.scratch, &.{});
        try a.relations.append(a.gpa, .{ .name = try std.fmt.allocPrint(a.gpa, "{s}$bits", .{name}), .columns = &.{}, .kind = .variable, .decisions = &.{.binary}, .choice_view = view });
        a.relations.items[view].choice_bits = bits;
        const one: RelationId = @intCast(a.relations.items.len);
        const requirement = try std.fmt.allocPrint(a.gpa, "{s}$one", .{name});
        try a.columns.append(a.scratch, cols[0..count]);
        try a.relations.append(a.gpa, .{ .name = requirement, .columns = &.{}, .kind = .requirement, .choice_view = view });
        const domain: ?RelationId = if (count == 0) null else @intCast(a.relations.items.len);
        if (domain != null) try a.declareInstances(requirement, cols[0..count]);
        try a.choices.append(a.scratch, .{ .entry = entry, .view = view, .bits = bits, .one = one, .domain = domain });
        return a.choices.items.len - 1;
    }

    // Share type variables with the view after composite keys have expanded.
    fn shapeChoice(a: *Analyzer, choice: Choice) Error!void {
        const row = a.columns.items[choice.view];
        const keys = a.relations.items[choice.view].key_columns.len;
        const cols = try a.scratch.alloc(TypeVar, row.len + 1);
        @memcpy(cols[0..row.len], row);
        cols[row.len] = try a.newType();
        try a.constrain(cols[row.len], bit(.f64), a.tree.nodeMainToken(choice.entry.node));
        a.columns.items[choice.bits] = cols;
        a.relations.items[choice.bits].key_count = row.len;
        a.columns.items[choice.one] = row[0..keys];
        if (choice.domain) |domain| a.columns.items[domain] = row[0..keys];
    }

    /// Records the columns before the arrow in a `define` head. Every head that
    /// marks keys marks the same columns.
    fn declareKeys(a: *Analyzer, id: RelationId, def: Ast.full.Definition) Error!void {
        var keys: std.ArrayList(u32) = .empty;
        var first: ?Ast.TokenIndex = null;
        for (def.parameters, 0..) |param, column| if (a.tree.nodeTag(param) == .key_binding) {
            if (first == null) first = a.tree.nodeMainToken(param);
            try keys.append(a.scratch, @intCast(column));
        };
        const token = first orelse return;
        if (def.kind != .definition) return a.fail(.invalid_declaration, token, "only 'define' heads and entities mark key columns", .{});
        const existing = a.relations.items[id].key_columns;
        if (existing.len == 0) {
            a.relations.items[id].key_columns = try a.gpa.dupe(u32, keys.items);
        } else if (!std.mem.eql(u32, existing, keys.items)) {
            return a.fail(.invalid_declaration, token, "'{s}' has other key columns in another definition", .{a.relations.items[id].name});
        }
    }

    /// Gives each parameter of an entity with a composite key its key's
    /// columns: `define next(j: Op) -> (n: Op)` has the columns of `j`, then
    /// those of `n` (`layouts`). Heads are sized by their parameters while
    /// declared; this runs once `use` declarations name the entities. A requirement or
    /// check gets a variable of its `forall` chain the same way, from the
    /// relation it ranges over (`binderParams`).
    fn expandComposites(a: *Analyzer) Error!void {
        const any = for (a.entities.items) |entity| {
            if (entity.composite()) break true;
        } else false;
        if (!any) return;
        // A domain can itself be a keyed definition declared later. Expand
        // its layout before copying the widths of its keys into the head.
        var heads: std.ArrayList(Declaration) = .empty;
        const ordinary = a.declarations.items;
        for (ordinary) |entry| {
            if (a.tree.fullDefinition(entry.node).?.domain_checks[0] != 0)
                try heads.append(a.scratch, entry)
            else if (a.tree.nodeTag(entry.node) != .output_decl)
                try a.expandDeclaration(entry, false, false);
        }
        const saved_start = heads.items.len;
        for (a.skipped_decisions.items) |entry| {
            if (a.tree.fullDefinition(entry.node).?.domain_checks[0] != 0)
                try heads.append(a.scratch, entry)
            else
                try a.expandDeclaration(entry, false, true);
        }
        if (heads.items.len != 0) {
            var by_name: std.StringHashMapUnmanaged(u32) = .empty;
            for (heads.items, 0..) |entry, i| {
                a.scope = entry.scope;
                try by_name.put(a.scratch, try a.headName(a.tree.fullDefinition(entry.node).?.name), @intCast(i));
            }
            var edges: std.ArrayList(Calls.Edge) = .empty;
            for (heads.items, 0..) |entry, i| {
                a.scope = entry.scope;
                const chain = a.tree.fullDefinition(entry.node).?.domain_checks[0];
                for (a.tree.fullQuantifier(chain).?.variables) |v| {
                    const group = a.tree.nodeData(v).binding;
                    if (a.tree.listItems(group.name).?[0] != v or a.tree.nodeTag(group.value) != .relation_name) continue;
                    if (by_name.get(try a.resolveName(group.value))) |to|
                        try edges.append(a.scratch, .{ .from = @intCast(i), .to = to });
                }
            }
            const graph = try Calls.Graph.init(a.scratch, heads.items.len, edges.items, false);
            for ((try Calls.components(a.scratch, graph)).members) |component| {
                for (component) |i| try a.expandDeclaration(heads.items[i], false, i >= saved_start);
            }
        }
        for (ordinary) |entry| try a.expandDeclaration(entry, a.tree.nodeTag(entry.node) != .output_decl, false);
    }

    fn expandDeclaration(a: *Analyzer, entry: Declaration, chains: bool, saved: bool) Error!void {
        a.scope = entry.scope;
        const def = a.tree.fullDefinition(entry.node).?;
        switch (def.kind) {
            .definition, .choose_decl, .output_decl => {
                if (chains or def.headless) return;
                const id = a.names.get(try a.headName(def.name)) orelse return;
                if (a.layouts.contains(id)) return;
                var params: std.ArrayList(Param) = .empty;
                var composite = false;
                var width: u32 = 0;
                const parameters = if (entry.choice != null or (saved and a.entityChoice(def))) a.head_parameters.items[id] else def.parameters;
                for (parameters) |marked| {
                    const param = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
                    const entity: u32 = if (a.tree.nodeTag(param) == .typed_binding)
                        a.compositeType(a.tree.nodeData(param).binding.value) orelse no_entity
                    else if (def.kind == .output_decl)
                        try a.projectedEntity(def, param)
                    else
                        (try a.multipleDomainParam(param)).entity;
                    const w: u32 = if (entity == no_entity) 1 else a.entities.items[entity].width;
                    composite = composite or entity != no_entity;
                    try params.append(a.scratch, .{ .column = width, .width = w, .entity = entity });
                    width += w;
                }
                if (!composite) return;
                const old = a.columns.items[id];
                // The saved values of a decision (query mode) have its
                // columns already.
                if (old.len != (if (saved) width else def.parameters.len)) return;
                const cols = try a.scratch.alloc(TypeVar, width);
                for (params.items, 0..) |param, i| {
                    if (param.entity == no_entity) {
                        cols[param.column] = if (saved) old[param.column] else old[i];
                        continue;
                    }
                    const e = a.entities.items[param.entity];
                    for (cols[param.column..][0..param.width], 0..) |*col, part| {
                        col.* = if (saved) old[param.column + part] else try a.newType();
                        try a.unify(col.*, a.columns.items[e.relation][e.key + part], a.tree.nodeMainToken(def.name));
                    }
                }
                a.columns.items[id] = cols;
                const signature = &a.relations.items[id];
                if (signature.key_columns.len != 0 and !saved) {
                    var keys: std.ArrayList(u32) = .empty;
                    for (signature.key_columns) |key| for (0..params.items[key].width) |part| try keys.append(a.gpa, params.items[key].column + @as(u32, @intCast(part)));
                    signature.key_columns = keys.items;
                }
                if (def.kind == .choose_decl and !saved) {
                    const logical = def.parameters.len - def.decisions.len;
                    signature.key_count = if (logical == 0) 0 else params.items[logical - 1].column + params.items[logical - 1].width;
                }
                try a.layouts.put(a.scratch, id, params.items);
            },
            .require_decl, .expect_decl => {
                if (!chains) return;
                const body = def.body orelse return;
                const named = a.names.get(try a.headName(def.name)) orelse return;
                const name = a.relations.items[named].name;
                if (try a.checkParts(def)) |parts| {
                    for (parts, 1..) |part, number| {
                        const id = if (number == 1) named else a.names.get(try std.fmt.allocPrint(a.scratch, "{s}${d}", .{ name, number })) orelse continue;
                        try a.expandChain(id, part.chain, false);
                    }
                    return;
                }
                if (a.chained(body, def.kind == .require_decl)) try a.expandChain(named, body, def.kind == .require_decl);
            },
            else => {},
        }
    }

    /// The columns of requirement or expectation `id` for the variables of the
    /// `forall` chain `body`, with those of its instances (`$domain`).
    fn expandChain(a: *Analyzer, id: RelationId, body: Ast.Node.Index, requirement: bool) Error!void {
        var params: std.ArrayList(Param) = .empty;
        var composite = false;
        var width: u32 = 0;
        var current = body;
        while (true) {
            current = a.ungrouped(current);
            switch (a.tree.nodeTag(current)) {
                .forall => {
                    const q = a.tree.fullQuantifier(current).?;
                    const binders = if (q.relation) |relation_node| try a.binderParams(relation_node, q.variables.len) else null;
                    for (q.variables, 0..) |v, i| {
                        const param: Param = if (binders) |list| list[i] else try a.multipleDomainParam(v);
                        composite = composite or param.entity != no_entity;
                        try params.append(a.scratch, .{ .column = width, .width = param.width, .entity = param.entity });
                        width += param.width;
                    }
                    current = q.body;
                },
                .implies => {
                    if (!a.selects(current)) break;
                    current = a.tree.nodeData(current).node_and_node[1];
                },
                else => {
                    if (requirement) if (a.epigraph(current)) |bound| {
                        for (a.tree.listItems(a.tree.nodeData(bound.reducer).reducer.variables).?) |_| {
                            try params.append(a.scratch, .{ .column = width });
                            width += 1;
                        }
                    };
                    break;
                },
            }
        }
        if (!composite) return;
        const old = a.columns.items[id];
        assert(old.len == params.items.len);
        const cols = try a.scratch.alloc(TypeVar, width);
        for (params.items, old) |param, ty| {
            if (param.entity == no_entity) {
                cols[param.column] = ty;
                continue;
            }
            const e = a.entities.items[param.entity];
            for (cols[param.column..][0..param.width], 0..) |*col, part| {
                col.* = try a.newType();
                try a.unify(col.*, a.columns.items[e.relation][e.key + part], a.tree.nodeMainToken(body));
            }
        }
        a.columns.items[id] = cols;
        try a.layouts.put(a.scratch, id, params.items);
        const domain = a.names.get(try std.fmt.allocPrint(a.scratch, "{s}$domain", .{a.relations.items[id].name})) orelse return;
        a.columns.items[domain] = cols;
        try a.layouts.put(a.scratch, domain, params.items);
    }

    /// The parameters of `relation` as `count` variables bound with `in`
    /// see them (`membership`): an entity's key (one variable for the
    /// whole key), every parameter, or the key parameters. Null when they
    /// are one column each.
    fn binderParams(a: *Analyzer, domain: Ast.Node.Index, count: usize) Error!?[]const Param {
        const relation_node = a.domainSource(domain);
        if (a.tree.nodeTag(relation_node) == .comprehension) {
            // Before lowering the body (also when sizing `forall` instances)
            // only the composite widths of the projected columns matter.
            const r = a.tree.nodeData(relation_node).reducer;
            const terms = a.projectionTerms(r);
            try a.checkArity(terms.len, count, a.tree.nodeMainToken(relation_node));
            const names = a.tree.listItems(r.variables).?;
            const source = a.projectionDomain(r);
            const layout = try a.scratch.alloc(Param, terms.len);
            var column: u32 = 0;
            for (terms, layout) |term, *param| {
                const value = a.projectionSource(r, term);
                var entity = a.compositeOf(value) orelse no_entity;
                if (a.tree.nodeTag(value) == .identifier) {
                    const name = a.tree.tokenSlice(a.tree.nodeMainToken(value));
                    for (names, 0..) |v, i| {
                        if (!std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(v)), name)) continue;
                        entity = (try a.multipleDomainParam(v)).entity;
                        if (source) |s| if (try a.binderParams(s, names.len)) |params| {
                            entity = params[i].entity;
                        };
                        break;
                    }
                }
                param.* = .{ .column = column, .entity = entity, .width = if (entity == no_entity) 1 else a.entities.items[entity].width };
                column += param.width;
            }
            return layout;
        }
        // A range (`1..4`) is one column; `expandComposites` runs before
        // `lowerRangeDomains` names it.
        if (a.tree.nodeTag(relation_node) == .range_domain) return null;
        if (a.localDomain(relation_node)) |binding| {
            const layout = binding.domain.?.layout;
            try a.checkArity(layout.len, count, a.tree.nodeMainToken(relation_node));
            return layout;
        }
        const named = a.names.get(try a.resolveName(relation_node)) orelse return null;
        const id = a.describedBy(named);
        if (a.entityOf(id)) |entity| {
            const e = a.entities.items[entity];
            if (!e.composite() or count != 1) return null;
            return try a.scratch.dupe(Param, &.{.{ .column = e.key, .width = e.width, .entity = entity }});
        }
        const layout = a.layouts.get(id) orelse return null;
        if (count == layout.len) return layout;
        const keys = (try a.readKeys(id)) orelse return null;
        var params: std.ArrayList(Param) = .empty;
        for (layout) |param| if (std.mem.indexOfScalar(u32, keys, param.column) != null) try params.append(a.scratch, param);
        return if (params.items.len == count) params.items else null;
    }

    /// Declares each entity's relation, with its key column typed by the
    /// entity. Field types are applied by `lowerEntities`, after `use` declarations.
    fn registerEntities(a: *Analyzer) Error!void {
        for (a.entity_declarations.items) |entry| {
            const data = a.tree.nodeData(entry.node).definition;
            const token = a.tree.nodeMainToken(entry.node);
            a.scope = entry.scope;
            const name = try a.qualify(entry.scope.path, try a.qualifiedName(data.name));
            if (hasStandardSegment(name)) return a.fail(.name, token, "'std' is reserved for the standard library; rename '{s}'", .{name});
            if (a.declaresResults(name, token)) return a.fail(.name, token, solution_reserved, .{name});
            if (hasSegment(name, "super")) return a.fail(.name, token, "'super' names the module around this one; rename '{s}'", .{name});
            try a.claimDeclaration(name, token);
            try a.registerModulePrefixes(name, token);
            try a.families.put(a.scratch, name, {});
            if (a.names.contains(name)) return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
            const fields = a.tree.listItems(data.variables).?;
            var key: ?u32 = null;
            var width: u32 = 0;
            for (fields, 0..) |field, column| {
                const field_token = a.tree.nodeMainToken(field);
                const field_name = a.tree.tokenSlice(field_token);
                for (fields[0..column]) |prior| {
                    if (std.mem.eql(u8, field_name, a.tree.tokenSlice(a.tree.nodeMainToken(prior))))
                        return a.fail(.entity, field_token, "duplicate field '{s}' in entity '{s}'", .{ field_name, name });
                }
                const inner = if (a.tree.nodeTag(field) == .key_binding) a.tree.nodeData(field).node else field;
                if (a.tree.nodeTag(inner) != .typed_binding)
                    return a.fail(.entity, a.tree.nodeMainToken(field), "entity fields state their type, e.g. `capacity: f64`", .{});
                if (a.tree.nodeTag(field) != .key_binding) continue;
                if (key) |first| if (first + width != column)
                    return a.fail(.entity, a.tree.nodeMainToken(field), "the key fields of entity '{s}' are not adjacent; list them one after another", .{name});
                if (key == null) key = @intCast(column);
                width += 1;
            }
            const key_column = key orelse return a.fail(.entity, token, "entity '{s}' marks no key field, e.g. `key id: string`", .{name});
            const id: RelationId = @intCast(a.relations.items.len);
            const cols = try a.scratch.alloc(TypeVar, fields.len);
            for (cols) |*col| col.* = try a.newType();
            try a.names.put(a.scratch, name, id);
            try a.columns.append(a.scratch, cols);
            const key_columns = try a.gpa.alloc(u32, width);
            for (key_columns, key_column..) |*column, c| column.* = @intCast(c);
            try a.relations.append(a.gpa, .{ .name = name, .columns = &.{}, .kind = .relation, .key_columns = key_columns });
            const entity: u32 = @intCast(a.entities.items.len);
            try a.entities.append(a.scratch, .{ .name = name, .relation = id, .key = key_column, .width = width, .node = entry.node, .scope = entry.scope });
            // A composite key's columns take their fields' types
            // (`lowerEntities`), which may be entities.
            if (width > 1) continue;
            // The key's type is the entity's: a scalar type, never another entity.
            const binding = a.tree.nodeData(a.tree.nodeData(fields[key_column]).node).binding;
            try a.constrain(cols[key_column], try a.annotationMask(binding.value), a.tree.nodeMainToken(binding.value));
            a.cells.items[a.root(cols[key_column])].entity = entity;
        }
    }

    /// An entity is defined empty, with its fields as columns; `define`s of the
    /// entity add its rows.
    fn lowerEntities(a: *Analyzer) Error!void {
        for (a.entities.items) |entity| {
            const data = a.tree.nodeData(entity.node).definition;
            const token = a.tree.nodeMainToken(entity.node);
            a.scope = entity.scope;
            a.current_relation = entity.relation;
            a.bindings.clearRetainingCapacity();
            const start: Ref = @intCast(a.instructions.items.len);
            a.definition_start = start;
            const fields = a.tree.listItems(data.variables).?;
            const params = try a.gpa.alloc(Ref, fields.len);
            for (fields, params, a.columns.items[entity.relation], 0..) |field, *param, ty, column| {
                const inner = if (a.tree.nodeTag(field) == .key_binding) a.tree.nodeData(field).node else field;
                const binding = a.tree.nodeData(inner).binding;
                if (a.compositeType(binding.value)) |other| return a.fail(.entity, a.tree.nodeMainToken(binding.value), "field '{s}' would hold a key of '{s}', which has {d} key columns; an entity's field holds a key of an entity with one", .{ a.tree.tokenSlice(a.tree.nodeMainToken(binding.name)), a.entities.items[other].name, a.entities.items[other].width });
                if (column != entity.key or entity.composite()) try a.annotate(ty, binding.value, null);
                param.* = try a.emit(a.tree.nodeMainToken(binding.name), .{ .arg = a.tree.tokenSlice(a.tree.nodeMainToken(binding.name)) }, ty);
            }
            const body = try a.emit(token, .empty, null);
            try a.definitions.append(a.gpa, .{ .relation = entity.relation, .parameters = params, .start = start, .end = @intCast(a.instructions.items.len), .body = body });
        }
    }

    fn emit(a: *Analyzer, token: Ast.TokenIndex, data: Inst.Data, ty: ?TypeVar) Allocator.Error!Ref {
        assert(a.instructions.items.len == a.inst_types.items.len);
        const ref: Ref = @intCast(a.instructions.items.len);
        // Scalar kinds are filled in by resolveTypes after inference.
        const result_kind: ResultKind = switch (data) {
            .row => .tuple,
            .facts, .range, .empty, .unit => .relation,
            else => .formula,
        };
        // Reserve both exact additions before mutating either parallel array.
        try a.instructions.ensureUnusedCapacity(a.gpa, 1);
        try a.inst_types.ensureUnusedCapacity(a.scratch, 1);
        a.instructions.appendAssumeCapacity(.{ .result_kind = result_kind, .location = a.locations[token], .data = data });
        a.inst_types.appendAssumeCapacity(ty);
        assert(a.instructions.items.len == a.inst_types.items.len);
        return ref;
    }

    fn declare(a: *Analyzer, index: Ast.Node.Index, scope_start: usize, ty: TypeVar, head: bool) Error!Ref {
        const token = a.tree.nodeMainToken(index);
        const name = a.tree.tokenSlice(token);
        const synthetic = a.tree.nodeData(index) == .node;
        if (!synthetic) try a.checkConstantShadow(token, name);
        if (std.mem.eql(u8, name, "_")) return a.fail(.invalid_declaration, token, "'_' stands for any value and cannot be declared", .{});
        if (isPrimitive(name)) return a.fail(.name, token, "'{s}' is a type and cannot be a name; rename this variable", .{name});
        // Mica has no shadowing: a name means one variable from its
        // declaration to the end of that scope, nested scopes included.
        for (a.bindings.items, 0..) |binding, i| {
            if (binding.synthetic != synthetic) continue;
            if (!std.mem.eql(u8, binding.name, name)) continue;
            if (i >= scope_start) return a.fail(.duplicate_variable, token, "duplicate variable '{s}'", .{name});
            return a.fail(.duplicate_variable, token, "variable '{s}' is already declared in an enclosing scope, and a variable cannot shadow another; rename this one", .{name});
        }
        for (a.decision_params) |param| {
            if (std.mem.eql(u8, a.instructions.items[param].data.arg, name))
                return a.fail(.duplicate_variable, token, "variable '{s}' is already declared as a decision column, and a variable cannot shadow another; rename this one", .{name});
        }
        const owned = try a.gpa.dupe(u8, name);
        const label = if (synthetic and a.tree.tokenTag(token) != .identifier) label: {
            if (!head or a.relations.items[a.current_relation].choice_view == null) break :label "value";
            // An unnamed entity result still needs a column label for saved
            // rows. It is not a source binding.
            var candidate: []const u8 = "candidate";
            while (a.lookupBinding(candidate) != null) candidate = try std.fmt.allocPrint(a.gpa, "_{s}", .{candidate});
            break :label candidate;
        } else owned;
        const ref = try a.emit(token, if (head) .{ .arg = label } else .{ .variable = owned }, ty);
        try a.bindings.append(a.scratch, .{ .name = owned, .ref = ref, .synthetic = synthetic });
        return ref;
    }

    /// Declares a variable of entity `entity`, which has a composite key:
    /// one variable per key column, typed `types`, named after the key
    /// fields (`j.order`). Returns them.
    fn declareComposite(a: *Analyzer, index: Ast.Node.Index, scope_start: usize, entity: u32, column_types: []const TypeVar, head: bool) Error![]const Ref {
        const e = a.entities.items[entity];
        assert(column_types.len == e.width);
        const token = a.tree.nodeMainToken(index);
        const first = try a.declare(index, scope_start, column_types[0], head);
        const binding = &a.bindings.items[a.bindings.items.len - 1];
        const parts = try a.gpa.alloc(Ref, e.width);
        const fields = a.entityFields(a.entityOf(e.relation).?);
        const base = if (head) a.instructions.items[first].data.arg else binding.name;
        for (parts, column_types, 0..) |*part, ty, i| {
            const name = try std.fmt.allocPrint(a.gpa, "{s}.{s}", .{ base, fields[e.key + i] });
            const data: Inst.Data = if (head) .{ .arg = name } else .{ .variable = name };
            if (i == 0) a.instructions.items[first].data = data;
            part.* = if (i == 0) first else try a.emit(token, data, ty);
        }
        binding.parts = parts;
        binding.entity = entity;
        return parts;
    }

    /// Declares the variables a quantifier or reducer binds, ranging over
    /// `domain` (`in`) if any: a variable of a key of an entity with a
    /// composite key is one per key column (`binderParams`). Returns the
    /// variables, those of such a key expanded, in `gpa`.
    fn declareBinders(a: *Analyzer, nodes: []const Ast.Node.Index, domain: ?Ast.Node.Index, scope_start: usize) Error![]Ref {
        const binders = if (domain) |node| try a.binderParams(node, nodes.len) else null;
        var variables: std.ArrayList(Ref) = .empty;
        for (nodes, 0..) |node, i| {
            const entity: u32 = if (binders) |list| list[i].entity else (try a.multipleDomainParam(node)).entity;
            if (entity == no_entity) {
                try variables.append(a.gpa, try a.declare(node, scope_start, try a.newType(), false));
                continue;
            }
            const e = a.entities.items[entity];
            const column_types = try a.scratch.alloc(TypeVar, e.width);
            for (column_types, 0..) |*ty, part| {
                ty.* = try a.newType();
                try a.unify(ty.*, a.columns.items[e.relation][e.key + part], a.tree.nodeMainToken(node));
            }
            try variables.appendSlice(a.gpa, try a.declareComposite(node, scope_start, entity, column_types, false));
        }
        return variables.items;
    }

    fn multipleDomainParam(a: *Analyzer, node: Ast.Node.Index) Error!Param {
        const data = a.tree.nodeData(node);
        if (data == .binding) {
            const variables = a.tree.listItems(data.binding.name).?;
            if (try a.binderParams(data.binding.value, variables.len)) |params|
                return params[std.mem.indexOfScalar(Ast.Node.Index, variables, node).?];
        }
        return .{ .column = 0 };
    }

    fn projectedEntity(a: *Analyzer, def: Ast.full.Definition, slot: Ast.Node.Index) Error!u32 {
        const data = a.tree.nodeData(slot);
        if (data != .node or data.node == 0) return no_entity;
        const value = a.ungrouped(data.node);
        if (a.tree.nodeTag(value) == .cast) return a.compositeType(a.tree.nodeData(value).node_and_node[1]) orelse no_entity;
        if (a.tree.nodeTag(value) != .identifier) return no_entity;
        const q = a.tree.fullQuantifier(def.body orelse return no_entity) orelse return no_entity;
        const name = a.tree.tokenSlice(a.tree.nodeMainToken(value));
        for (q.variables, 0..) |v, i| {
            if (!std.mem.eql(u8, name, a.tree.tokenSlice(a.tree.nodeMainToken(v)))) continue;
            if (q.relation) |r| if (try a.binderParams(r, q.variables.len)) |params| return params[i].entity;
            return (try a.multipleDomainParam(v)).entity;
        }
        return no_entity;
    }

    fn identifierBinding(a: *const Analyzer, n: Ast.Node) ?Binding {
        const name = a.tree.tokenSlice(n.main_token);
        if (n.data != .node) return a.lookupBinding(name);
        for (a.bindings.items) |binding| if (binding.synthetic and std.mem.eql(u8, binding.name, name)) return binding;
        return null;
    }

    /// The binding of the variable `name`, if any.
    fn lookupBinding(a: *const Analyzer, name: []const u8) ?Binding {
        var i = a.bindings.items.len;
        while (i != 0) {
            i -= 1;
            if (!a.bindings.items[i].synthetic and std.mem.eql(u8, a.bindings.items[i].name, name)) return a.bindings.items[i];
        }
        return null;
    }

    /// `_` as an argument is a fresh variable
    /// of type `ty`, existentially quantified around its atom by the caller;
    /// null for any other term.
    fn anonymous(a: *Analyzer, index: Ast.Node.Index, ty: TypeVar) Error!?Ref {
        if (!a.isAnything(index)) return null;
        return try a.emit(a.tree.nodeMainToken(index), .{ .variable = "_" }, ty);
    }

    fn isAnything(a: *const Analyzer, index: Ast.Node.Index) bool {
        return a.tree.nodeTag(index) == .identifier and std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(index)), "_");
    }

    /// The number of variables the `forall`s leading an expectation's body declare.
    /// For a requirement, also the `for` variables of a `max` or `min`
    /// that bounds its constraint (`epigraph`).
    fn chainWidth(a: *const Analyzer, body: Ast.Node.Index, requirement: bool) usize {
        var width: usize = 0;
        var current = body;
        while (true) {
            current = a.ungrouped(current);
            switch (a.tree.nodeTag(current)) {
                .forall => {
                    const q = a.tree.fullQuantifier(current).?;
                    width += q.variables.len;
                    current = q.body;
                },
                .implies => {
                    if (!a.selects(current)) return width;
                    current = a.tree.nodeData(current).node_and_node[1];
                },
                else => {
                    if (requirement) if (a.epigraph(current)) |bound| {
                        width += a.tree.listItems(a.tree.nodeData(bound.reducer).reducer.variables).?.len;
                    };
                    return width;
                },
            }
        }
    }

    /// `bound >= max { value for xs where body }` or `bound <= min { ... }`
    /// (either way round) as a requirement's constraint: every element is
    /// at most (at least) the bound, which is linear, so the requirement
    /// has one instance per element with the constraint `bound >= value`.
    /// The `for` variables join its keys and the reducer's body its
    /// selecting part. No element, no instance. A reducer with `orelse` is
    /// an ordinary term.
    const Epigraph = struct { bound: Ast.Node.Index, reducer: Ast.Node.Index, upper: bool, token: Ast.TokenIndex };

    fn epigraph(a: *const Analyzer, index: Ast.Node.Index) ?Epigraph {
        const n = a.tree.node(a.ungrouped(index));
        if (n.tag != .greater_equal and n.tag != .less_equal) return null;
        const larger = n.data.node_and_node[@intFromBool(n.tag == .less_equal)];
        const smaller = n.data.node_and_node[@intFromBool(n.tag == .greater_equal)];
        for ([_]bool{ true, false }) |upper| {
            const reducer = a.ungrouped(if (upper) smaller else larger);
            if (a.tree.nodeTag(reducer) != .reducer) continue;
            const kind = a.standardAggregate(reducer) orelse continue;
            if (kind != (if (upper) Aggregate.Kind.max else Aggregate.Kind.min)) continue;
            const r = a.tree.nodeData(reducer).reducer;
            if (r.value == 0 or a.tree.nodeTag(r.value) == .reducer_arguments or r.default != 0) continue;
            return .{ .bound = if (upper) larger else smaller, .reducer = reducer, .upper = upper, .token = n.main_token };
        }
        return null;
    }

    /// Whether a requirement's or expectation's body states instances: it starts
    /// with `forall` or `implies`, or is a requirement's `epigraph`.
    fn chained(a: *const Analyzer, body: Ast.Node.Index, requirement: bool) bool {
        return a.quantified(body) or (requirement and a.epigraph(body) != null);
    }

    /// One check of an expectation (`checkParts`): the instances of `chain`'s
    /// `forall`s and `implies` (none for a formula that quantifies nothing),
    /// and `conjunct`, one conjunct of the formula that ends the chain.
    const Part = struct { chain: Ast.Node.Index, conjunct: Ast.Node.Index };

    /// The checks of an expectation, when its body is a conjunction or ends its
    /// `forall` chain in one: each conjunct is then an expectation of its own,
    /// with its own instances and reported at its own location, so
    /// `forall x in p { ... } and forall y in q { ... }` names the failing `x`
    /// or `y`, and `forall x in p { x > 0 and x < 9 }` the failing comparison.
    /// The conjuncts of a chain share its variables and nothing else (a formula
    /// declares no variable it does not quantify), so this is the same
    /// formula. Null with one conjunct. Allocated in `scratch`.
    fn checkParts(a: *Analyzer, def: Ast.full.Definition) Allocator.Error!?[]const Part {
        if (def.kind != .expect_decl) return null;
        var formulas: std.ArrayList(Ast.Node.Index) = .empty;
        try a.splitConjuncts(def.body orelse return null, &formulas);
        var parts: std.ArrayList(Part) = .empty;
        var conjuncts: std.ArrayList(Ast.Node.Index) = .empty;
        for (formulas.items) |formula| {
            conjuncts.clearRetainingCapacity();
            try a.splitConjuncts(a.chainEnd(formula), &conjuncts);
            for (conjuncts.items) |conjunct| try parts.append(a.scratch, .{ .chain = formula, .conjunct = conjunct });
        }
        if (parts.items.len < 2) return null;
        return parts.items;
    }

    /// The formula that ends the expectation chain `body`: `body` itself
    /// (ungrouped) when it quantifies nothing.
    fn chainEnd(a: *const Analyzer, body: Ast.Node.Index) Ast.Node.Index {
        var current = body;
        while (true) {
            current = a.ungrouped(current);
            switch (a.tree.nodeTag(current)) {
                .forall => current = a.tree.fullQuantifier(current).?.body,
                .implies => {
                    if (!a.selects(current)) return current;
                    current = a.tree.nodeData(current).node_and_node[1];
                },
                else => return current,
            }
        }
    }

    /// Whether declaration `decl` names the run's results, which only exist
    /// after solving: a name or path that starts with a name its file brings
    /// in from `solution` (`Scope.results`). A variable named like one
    /// counts too: its expectation then holds after solving as it would
    /// before.
    fn readsSolution(a: *const Analyzer, decl: Ast.Node.Index) bool {
        const first = a.tree.firstToken(decl);
        const last = a.tree.lastToken(decl);
        var token = first;
        while (token <= last) : (token += 1) {
            if (a.tree.tokenTag(token) != .identifier) continue;
            if (token > first and a.tree.tokenTag(token - 1) == .double_colon) continue;
            if (a.bringsResults(a.tree.tokenSlice(token))) return true;
        }
        return false;
    }

    /// Whether a `use` the current scope sees brings `name` in from
    /// `solution`.
    fn bringsResults(a: *const Analyzer, name: []const u8) bool {
        const module = moduleOf(a.scope);
        var current: ?*Scope = a.scope;
        while (current) |scope| : (current = fileParent(module, scope)) {
            if (scope.results.contains(name)) return true;
        }
        return false;
    }

    /// Query mode: whether `name` is one of the saved model's expectations
    /// that hold after solving (`Options.after_solve`), which a query sees
    /// under `model::`.
    fn isAfterSolve(a: *const Analyzer, name: []const u8) bool {
        const own = std.mem.cutPrefix(u8, name, "model::") orelse return false;
        for (a.after_solve_names) |candidate| if (std.mem.eql(u8, candidate, own)) return true;
        return false;
    }

    /// An expectation constrains nothing: before solving it is a
    /// requirement whose false instances are reported; in a query it is
    /// evaluated over the run like any relation.
    fn expectKind(a: *const Analyzer) DeclarationKind {
        return if (a.query_start != null) .relation else .requirement;
    }

    fn splitConjuncts(a: *Analyzer, index: Ast.Node.Index, list: *std.ArrayList(Ast.Node.Index)) Allocator.Error!void {
        const node = a.ungrouped(index);
        if (a.tree.nodeTag(node) != .logical_and) return list.append(a.scratch, node);
        const pair = a.tree.nodeData(node).node_and_node;
        try a.splitConjuncts(pair[0], list);
        try a.splitConjuncts(pair[1], list);
    }

    /// `{name}$domain`: an expectation's instances, with the expectation's columns and
    /// so their types.
    /// What a model reads of a run before its last solve, and who reads
    /// the rest.
    const results_help = "Between solves a `define` or a `require` reads `solution::<decision>::value`, `solution::round`, `solution::objective` and `solution::status`; the run's other results exist after the last solve, where an `output` or an `expect` reads them.";

    /// Declares the relations of a run's results that a model reads
    /// between solves: `solution::{decision}::value` for every decision
    /// (its keys, then its solved values), and `solution::round(n: i64)`,
    /// `solution::objective(value: f64)` and `solution::status(status:
    /// string)`. Each is defined by one scan of a results source
    /// (`lowerResults`), which has no rows before the first solve.
    fn declareResults(a: *Analyzer) Error!void {
        assert(a.query_start == null and a.results.items.len == 0);
        for (a.declarations.items) |entry| {
            const def = a.tree.fullDefinition(entry.node).?;
            if (def.kind != .choose_decl) continue;
            a.scope = entry.scope;
            const token = a.tree.nodeMainToken(entry.node);
            const decision_name = try a.headName(def.name);
            const public = a.names.get(decision_name).?;
            const decision = a.relations.items[public].choice_bits orelse public;
            const name = try std.fmt.allocPrint(a.gpa, "solution::{s}::value", .{a.relations.items[public].name});
            if (a.names.contains(name)) continue;
            // The decision's columns for now; `shapeResults` gives it
            // their final layout.
            const id = try a.declareResult(name, a.columns.items[public]);
            try a.results.append(a.scratch, .{
                .relation = id,
                .table = try std.fmt.allocPrint(a.gpa, results_scheme ++ "value/{s}", .{a.relations.items[decision].name}),
                .token = token,
                .decision = public,
                .parameters = a.head_parameters.items[public],
            });
        }
        if (a.declarations.items.len == 0) return;
        const token = a.tree.nodeMainToken(a.declarations.items[0].node);
        inline for (.{ .{ "round", Type.i64 }, .{ "objective", Type.f64 }, .{ "status", Type.string } }) |fixed| {
            const name = "solution::" ++ fixed[0];
            if (!a.names.contains(name)) {
                const cols = try a.scratch.alloc(TypeVar, 1);
                cols[0] = try a.newType();
                try a.constrain(cols[0], bit(fixed[1]), token);
                const id = try a.declareResult(name, cols);
                try a.results.append(a.scratch, .{ .relation = id, .table = results_scheme ++ fixed[0], .token = token });
            }
        }
    }

    fn declareResult(a: *Analyzer, name: []const u8, cols: []const TypeVar) Error!RelationId {
        const id: RelationId = @intCast(a.relations.items.len);
        try a.names.put(a.scratch, name, id);
        try a.columns.append(a.scratch, cols);
        try a.relations.append(a.gpa, .{ .name = name, .columns = &.{}, .results = true });
        return id;
    }

    /// Gives the solved values of each decision the decision's own columns
    /// (after `expandComposites`), so its keys have the decision's types,
    /// entities included, and brackets read it by them (`declaredKeys`).
    fn shapeResults(a: *Analyzer) Error!void {
        for (a.results.items) |result| {
            const decision = result.decision orelse continue;
            a.columns.items[result.relation] = a.columns.items[decision];
            if (a.layouts.get(decision)) |layout| try a.layouts.put(a.scratch, result.relation, layout);
            const signature = a.relations.items[decision];
            try a.saved_decisions.append(a.scratch, .{ .relation = result.relation, .keys = if (signature.choice_bits != null) signature.key_columns.len else signature.key_count });
            try a.noteHead(result.relation, result.parameters);
        }
    }

    /// Defines each relation of `results` by a scan of its source, every
    /// column read in order.
    fn lowerResults(a: *Analyzer) Error!void {
        for (a.results.items) |result| {
            const id = result.relation;
            a.current_relation = id;
            a.bindings.clearRetainingCapacity();
            a.decision_bounds.clearRetainingCapacity();
            const start: Ref = @intCast(a.instructions.items.len);
            const edges_start = a.edges.items.len;
            a.definition_start = start;
            const cols = a.columns.items[id];
            const params = try a.gpa.alloc(Ref, cols.len);
            const read = try a.gpa.alloc(u32, cols.len);
            for (params, read, cols, 0..) |*param, *column, ty, i| {
                param.* = try a.emit(result.token, .{ .arg = try std.fmt.allocPrint(a.gpa, "k{d}", .{i}) }, ty);
                column.* = @intCast(i);
            }
            const body = try a.emit(result.token, .{ .external = .{ .table = result.table, .width = @intCast(cols.len), .columns = read, .arguments = params } }, null);
            try a.appendDefinition(id, params, &.{}, start, edges_start, body);
        }
    }

    /// A read of the run's results needs them in scope, as in an output:
    /// through a name the file brings in from `solution`.
    fn checkResultsInScope(a: *Analyzer, index: Ast.Node.Index) Error!void {
        const written = try a.qualifiedName(index);
        const first = written[0 .. std.mem.indexOf(u8, written, "::") orelse written.len];
        if (a.bringsResults(first)) return;
        const failure = a.fail(.unknown_relation, a.tree.nodeMainToken(index), "unknown relation '{s}'", .{written});
        if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = "The run's results are no part of the model; add `use solution;` to this file.";
        return failure;
    }

    /// The keys of decisions, objectives and changes are known before the
    /// first solve, so none of them reads the run's results, through any
    /// number of relations.
    fn checkResultsReaders(a: *Analyzer) Error!void {
        if (a.results.items.len == 0) return;
        const sources = try a.scratch.alloc(RelationId, a.results.items.len);
        for (sources, a.results.items) |*source, result| source.* = result.relation;
        const readers = try (try a.dependencies(true)).reach(a.scratch, sources);
        // A change first: what reads the changed relation reads the results
        // only through it.
        for ([_]bool{ true, false }) |changes| for (a.edges.items) |edge| {
            if (!readers[edge.to]) continue;
            const from = a.relations.items[edge.from];
            const of_change = for (a.delta_declarations.items) |declaration| {
                if (declaration.relation == edge.from) break true;
            } else false;
            if (of_change != changes) continue;
            const what: []const u8 = if (changes) "a change applies" else switch (from.kind) {
                .variable => "the keys of a decision are known",
                .minimize, .maximize => "an objective is stated",
                .relation, .requirement => continue,
            };
            const to = a.relations.items[edge.to];
            try a.diagnostics.append(a.gpa, .{
                .tag = .stage,
                .location = a.locations[edge.token],
                .message = try std.fmt.allocPrint(a.gpa, "{s} before the first solve, but this reads '{s}', {s}", .{ what, displayName(to.name), if (to.results) "a result of the run" else "which is computed from the run's results" }),
                .notes = if (to.results) &.{} else try a.edgeChain(edge.to),
                .help = "A `define` may read the run's results, and a `require` that reads such a definition adds its instances after each solve.",
            });
            return error.AnalysisFailed;
        };
    }

    fn declareInstances(a: *Analyzer, name: []const u8, cols: []TypeVar) Error!void {
        const domain = try std.fmt.allocPrint(a.gpa, "{s}$domain", .{name});
        try a.names.put(a.scratch, domain, @intCast(a.relations.items.len));
        try a.columns.append(a.scratch, cols);
        try a.relations.append(a.gpa, .{ .name = domain, .columns = &.{}, .instances = true });
    }

    /// A further conjunct of an expectation (`checkParts`), as the expectation `name`
    /// with the instances of `chain`; of `entity` for one in an entity.
    fn declarePart(a: *Analyzer, name: []const u8, chain: Ast.Node.Index, entity: ?RelationId) Error!void {
        const cols = try a.scratch.alloc(TypeVar, a.chainWidth(chain, false));
        for (cols) |*col| col.* = try a.newType();
        try a.names.put(a.scratch, name, @intCast(a.relations.items.len));
        try a.columns.append(a.scratch, cols);
        try a.relations.append(a.gpa, .{ .name = name, .columns = &.{}, .kind = a.expectKind(), .expect = true, .entity = entity });
        if (a.quantified(chain)) try a.declareInstances(name, cols);
    }

    /// Columns a definition declares: its parameters, or for a headless
    /// definition the width of its first row (ranges are one column).
    fn arity(a: *const Analyzer, def: Ast.full.Definition) usize {
        // An expectation's or requirement's columns: its head, then the variables
        // of the `forall`s leading its body.
        if (def.kind == .expect_decl or def.kind == .require_decl) return if (def.body) |body| a.chainWidth(body, def.kind == .require_decl) else 0;
        // An objective is its one value.
        if (def.kind == .minimize_decl or def.kind == .maximize_decl) return 1;
        if (!def.headless) return def.parameters.len;
        const first = a.tree.listItems(def.body.?).?[0];
        return if (a.tree.nodeTag(first) == .range) 1 else a.tree.listItems(first).?.len;
    }

    /// Whether an expectation's body starts with `forall` or `implies`: it then
    /// names its instances, and has a relation of them (`Relation.instances`).
    fn quantified(a: *const Analyzer, body: Ast.Node.Index) bool {
        const node = a.ungrouped(body);
        return switch (a.tree.nodeTag(node)) {
            .forall => true,
            .implies => a.selects(node),
            else => false,
        };
    }

    /// Whether the `implies` node `index` continues an instance chain: its
    /// antecedent selects instances. One that reads decision values cannot
    /// (instances are known before the solve); it is part of the constraint
    /// then, `not a or b`.
    fn selects(a: *const Analyzer, index: Ast.Node.Index) bool {
        return !a.readsDecisionValues(a.tree.nodeData(index).node_and_node[0]);
    }

    /// Whether the formula `index` reads a column `symbolic_heads` marks: a
    /// read of one (`open[w]`) or a call that passes it something other
    /// than `_` (`make(p, m, u)`). Names come from the cache
    /// `markSymbolicHeads` filled.
    fn readsDecisionValues(a: *const Analyzer, index: Ast.Node.Index) bool {
        const first = a.tree.firstToken(index);
        const last = a.tree.lastToken(index);
        const tags = a.tree.nodes.items(.tag);
        for (a.nodesBetween(first, last)) |node| {
            switch (tags[node]) {
                .read, .identifier, .field => {
                    const read = a.readOf(@intCast(node)) orelse continue;
                    const id = a.cachedRelation(read.name) orelse continue;
                    if (std.mem.indexOfScalar(bool, a.symbolic_heads[id], true) != null) return true;
                },
                .call => {
                    const call = a.tree.fullCall(@intCast(node)).?;
                    const id = a.cachedRelation(call.name) orelse continue;
                    const marks = a.symbolic_heads[id];
                    if (call.arguments.len != marks.len) continue;
                    for (call.arguments, marks) |argument, mark| {
                        if (mark and !a.isWildcard(argument)) return true;
                    }
                },
                else => {},
            }
        }
        return false;
    }

    fn cachedRelation(a: *const Analyzer, name: Ast.Node.Index) ?RelationId {
        const resolved = a.resolved_names[name] orelse return null;
        const id = a.names.get(resolved) orelse return null;
        return if (id < a.symbolic_heads.len) id else null;
    }

    fn isWildcard(a: *const Analyzer, index: Ast.Node.Index) bool {
        return a.tree.nodeTag(index) == .identifier and std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(index)), "_");
    }

    fn keysOf(a: *const Analyzer, entity: RelationId) ?RelationId {
        for (a.entity_keys.items) |keys| if (keys.entity == entity) return keys.relation;
        return null;
    }

    /// Declares `{entity}$keys` for each entity an `in` ranges over (of a
    /// `forall`, an `exists` or a membership), ahead of the passes that size
    /// their state by the relations.
    fn declareEntityKeys(a: *Analyzer) Error!void {
        if (a.declarations.items.len > 1) for (a.declarations.items[1..], a.declarations.items[0 .. a.declarations.items.len - 1]) |entry, before| assert(before.node < entry.node);
        for (a.tree.nodes.items(.tag), 0..) |tag, index| {
            const node = switch (tag) {
                .local_binding => blk: {
                    const rhs = a.ungrouped(a.tree.nodeData(@intCast(index)).binding.value);
                    const read = a.readOf(rhs) orelse continue;
                    if (read.arguments.len != 0) continue;
                    break :blk read.name;
                },
                .forall, .exists => a.tree.nodeData(@intCast(index)).forall.relation,
                .range_binding, .cast => a.tree.nodeData(@intCast(index)).node_and_node[1],
                else => continue,
            };
            if (node == 0 or a.range_domains.contains(node) or a.tree.nodeTag(node) == .comprehension) continue;
            // A node belongs to the first declaration after it: a parent
            // follows its children, and declarations are in node order.
            const holder: ?Declaration = a.declarationOf(@intCast(index));
            a.scope = (holder orelse continue).scope;
            if (tag == .cast) {
                try a.declareCastSite(@intCast(index), node, holder.?);
                continue;
            }
            const entity = a.names.get(try a.resolveName(node)) orelse continue;
            if (!a.isEntity(entity) or a.keysOf(entity) != null) continue;
            // `in` over a composite key calls the entity itself (`membership`).
            if (a.entities.items[a.entityOf(entity).?].composite()) continue;
            const key = for (a.entities.items) |candidate| {
                if (candidate.relation == entity) break candidate.key;
            } else unreachable;
            const id: RelationId = @intCast(a.relations.items.len);
            try a.columns.append(a.scratch, try a.scratch.dupe(TypeVar, &.{a.columns.items[entity][key]}));
            try a.relations.append(a.gpa, .{ .name = try std.fmt.allocPrint(a.gpa, "{s}$keys", .{a.relations.items[entity].name}), .columns = &.{} });
            try a.entity_keys.append(a.scratch, .{ .entity = entity, .relation = id, .token = a.tree.nodeMainToken(node) });
        }
    }

    /// Declares the key relation and the report of a cast to an entity
    /// (`CastSite`) in declaration `holder`. A cast to a scalar type has
    /// neither, nor has one in a definition of the entity's own rows,
    /// which makes its keys.
    fn declareCastSite(a: *Analyzer, node: Ast.Node.Index, type_node: Ast.Node.Index, holder: Declaration) Error!void {
        const entity = a.findEntity(a.typeText(type_node)) orelse return;
        const e = a.entities.items[entity];
        const definition = a.tree.fullDefinition(holder.node).?;
        if (a.names.get(try a.headName(definition.name))) |defined| if (defined == e.relation) return;
        const number = a.cast_sites.items.len;
        const ids = [2]RelationId{ @intCast(a.relations.items.len), @intCast(a.relations.items.len + 1) };
        for (ids, [_][]const u8{ "", "$missing" }) |id, suffix| {
            assert(id == a.relations.items.len);
            try a.columns.append(a.scratch, try a.scratch.dupe(TypeVar, a.columns.items[e.relation][e.key..][0..e.width]));
            try a.relations.append(a.gpa, .{ .name = try std.fmt.allocPrint(a.gpa, "{s}$as{d}{s}", .{ e.name, number, suffix }), .columns = &.{} });
        }
        try a.cast_sites.append(a.scratch, .{ .node = node, .entity = entity, .check = ids[0], .report = ids[1], .token = a.tree.nodeMainToken(node) });
    }

    fn castSite(a: *const Analyzer, node: Ast.Node.Index) ?u32 {
        for (a.cast_sites.items, 0..) |site, i| if (site.node == node) return @intCast(i);
        return null;
    }

    /// `{entity}$keys(k) { exists fields { entity(k, fields) } }`, the
    /// same for the key relation of each cast to an entity.
    fn lowerEntityKeys(a: *Analyzer) Error!void {
        for (a.cast_sites.items) |site| {
            const e = a.entities.items[site.entity];
            a.current_relation = site.check;
            a.bindings.clearRetainingCapacity();
            const start: Ref = @intCast(a.instructions.items.len);
            a.definition_start = start;
            const params = try a.gpa.alloc(Ref, e.width);
            for (params, a.columns.items[site.check]) |*param, ty| param.* = try a.emit(site.token, .{ .arg = "$key" }, ty);
            const row = try a.scratch.alloc(Ref, a.columns.items[e.relation].len);
            @memset(row, params[0]);
            @memcpy(row[e.key..][0..e.width], params);
            const body = try a.keyCall(e.relation, row, a.relations.items[e.relation].key_columns, false, site.token);
            try a.definitions.append(a.gpa, .{ .relation = site.check, .parameters = params, .start = start, .end = @intCast(a.instructions.items.len), .body = body });
        }
        for (a.entity_keys.items) |keys| {
            const key = for (a.entities.items) |candidate| {
                if (candidate.relation == keys.entity) break candidate.key;
            } else unreachable;
            a.current_relation = keys.relation;
            a.bindings.clearRetainingCapacity();
            const start: Ref = @intCast(a.instructions.items.len);
            a.definition_start = start;
            const param = try a.emit(keys.token, .{ .arg = "$key" }, a.columns.items[keys.relation][0]);
            const row = try a.scratch.alloc(Ref, a.columns.items[keys.entity].len);
            @memset(row, param);
            const body = try a.keyCall(keys.entity, row, &.{key}, false, keys.token);
            try a.definitions.append(a.gpa, .{ .relation = keys.relation, .parameters = try a.gpa.dupe(Ref, &.{param}), .start = start, .end = @intCast(a.instructions.items.len), .body = body });
        }
    }

    /// The formula for `variables in relation`: a call binding every column
    /// (a unary relation, a range, `(a, b) in pairs`), or the keys of an
    /// entity, a decision, or a keyed relation, whatever the
    /// other columns hold.
    fn membership(a: *Analyzer, target: Ast.Node.Index, variables: []const Ref, negative: bool) Error!Ref {
        const node = a.domainSource(target);
        const token = a.tree.nodeMainToken(node);
        if (a.tree.nodeTag(node) == .comprehension or a.localDomain(node) != null) {
            const base = a.enterPending();
            defer a.pending_base = base;
            const binding = a.localDomain(node) orelse try a.lowerDomain("", node, negative);
            const domain = binding.domain.?;
            try a.checkArity(binding.parts.len, variables.len, token);
            const shift: Local.Shift = if (binding.local) |local| try local.predicate(a, negative, token) else .{ .start = 0, .offset = 0 };
            var body = try shift.map(binding.ref);
            for (variables, binding.parts) |variable, part| {
                const value = try shift.map(part);
                try a.unify(a.inst_types.items[variable].?, a.inst_types.items[value].?, token);
                const eq = try a.emit(token, .{ .equal = .{ .lhs = variable, .rhs = value } }, null);
                body = try a.emit(token, .{ .logical_and = .{ .lhs = body, .rhs = eq } }, null);
            }
            body = try a.wrapPending(a.pending_base, body);
            const projected = try a.emit(token, .{ .exists = .{ .variables = try optimize.mapRefs(a.gpa, domain.witnesses, shift), .body = body } }, null);
            a.instructions.items[projected].domain_projection = true;
            return projected;
        }
        const named = try a.referencedRelation(node);
        if (a.entityOf(named)) |entity| {
            const e = a.entities.items[entity];
            if (e.composite()) {
                // The key's columns, given by a variable of the entity or
                // one variable per key field.
                if (variables.len != e.width) return a.fail(.arity_mismatch, token, "'{s}' has a key of {d} columns; `in` binds a variable of it, or one variable per key field", .{ a.relations.items[named].name, e.width });
                const row = try a.scratch.alloc(Ref, a.columns.items[named].len);
                @memset(row, variables[0]);
                const keys = a.relations.items[named].key_columns;
                for (keys, variables) |key, variable| {
                    try a.unify(a.inst_types.items[variable].?, a.columns.items[named][key], token);
                    row[key] = variable;
                }
                return a.keyCall(named, row, keys, negative, token);
            }
            const id = a.keysOf(named).?;
            if (variables.len != 1) return a.fail(.arity_mismatch, token, "'{s}' is an entity with one key; `in` binds one variable to it", .{a.relations.items[named].name});
            try a.unify(a.inst_types.items[variables[0]].?, a.columns.items[id][0], token);
            return a.deltaCall(id, variables, negative, token);
        }
        const columns = a.columns.items[named];
        if (variables.len == columns.len) {
            for (variables, columns) |variable, column| try a.unify(a.inst_types.items[variable].?, column, token);
            return a.deltaCall(named, variables, negative, token);
        }
        const keys = (try a.readKeys(named)) orelse &[_]u32{};
        if (keys.len != variables.len or keys.len == 0) {
            const name = a.relations.items[named].name;
            const given = if (variables.len == 1) "variable is" else "variables are";
            if (keys.len == 0) return a.fail(.arity_mismatch, token, "'{s}' has {d} columns and declares no keys, but {d} {s} bound with `in`; bind every column, declare keys with `->`, or use `where {s}(...)`", .{ name, columns.len, variables.len, given, name });
            return a.fail(.arity_mismatch, token, "'{s}' has {d} columns, {d} of them keys, but {d} {s} bound with `in`; bind its keys or every column", .{ name, columns.len, keys.len, variables.len, given });
        }
        const source = a.selection(named) orelse named;
        const row = try a.scratch.alloc(Ref, a.columns.items[source].len);
        @memset(row, variables[0]);
        for (keys, variables) |key, variable| {
            try a.unify(a.inst_types.items[variable].?, columns[key], token);
            row[key] = variable;
        }
        const result = try a.keyCall(source, row, keys, negative, token);
        if (source != named) a.instructions.items[result].domain_projection = true;
        return result;
    }

    /// An expectation that quantifies. Its body is a chain of `forall`s and
    /// `implies`, then a condition: the variables of the head and of the
    /// `forall`s are its columns, the ranges, filters and antecedents select
    /// its instances, and the condition is what each instance must satisfy.
    /// So `forall m, h where machine(m, h) { h > 0.0 }` lowers to
    ///
    ///     c$domain(m, h) { machine(m, h) }
    ///     c(m, h)        { c$domain(m, h) and h > 0.0 }
    ///
    /// and the instances of `c$domain` without a row of `c` fail. The
    /// condition is `conjunct`, one conjunct of the formula that ends the
    /// chain (`checkParts`), or that whole formula when null.
    ///
    /// When the condition of an expectation is a comparison, its sides that
    /// show a value (`shownSides`) get a relation each, keyed like the
    /// instances (`Relation.side`):
    ///
    ///     c$right(m, h, value) { c$domain(m, h) and value = cap[m] }
    fn lowerCheck(a: *Analyzer, index: Ast.Node.Index, id: RelationId, chain: Ast.Node.Index, conjunct: ?Ast.Node.Index) Error!void {
        const token = a.tree.nodeMainToken(index);
        const domain = a.names.get(try std.fmt.allocPrint(a.scratch, "{s}$domain", .{a.relations.items[id].name})).?;
        const columns = a.columns.items[id];
        var parts: std.ArrayList(Ref) = .empty;
        defer parts.deinit(a.scratch);
        // Found in the domain pass, where the instance variables are bound.
        var sides: [2]?Ast.Node.Index = .{ null, null };
        for ([_]CheckPass{ .domain, .check, .left, .right }) |pass| {
            const selecting = pass == .domain;
            const side: ?u1 = switch (pass) {
                .domain, .check => null,
                .left => 0,
                .right => 1,
            };
            if (side) |which| if (sides[which] == null) continue;
            a.current_relation = switch (pass) {
                .domain => domain,
                .check => id,
                .left, .right => try a.declareSide(id, side.?, sides[side.?].?),
            };
            a.bindings.clearRetainingCapacity();
            a.decision_bounds.clearRetainingCapacity();
            const start: Ref = @intCast(a.instructions.items.len);
            const edges_start = a.edges.items.len;
            a.definition_start = start;
            a.body_tokens = .{ a.tree.firstToken(chain), a.tree.lastToken(chain) };
            const params = try a.gpa.alloc(Ref, columns.len + @intFromBool(side != null));
            const layout = a.layouts.get(id);
            var column: usize = 0;
            var variable_index: usize = 0;
            var current = chain;
            while (true) {
                current = a.ungrouped(current);
                const n = a.tree.node(current);
                switch (n.tag) {
                    .forall => {
                        const q = a.tree.fullQuantifier(current).?;
                        const first = column;
                        for (q.variables) |variable| {
                            const param: Param = if (layout) |list| list[variable_index] else .{ .column = @intCast(column) };
                            variable_index += 1;
                            if (param.entity == no_entity) {
                                params[column] = try a.declare(variable, 0, columns[column], true);
                            } else {
                                const declared = try a.declareComposite(variable, 0, param.entity, columns[column..][0..param.width], true);
                                @memcpy(params[column..][0..param.width], declared);
                            }
                            column += param.width;
                        }
                        if (selecting) {
                            if (q.relation) |relation_node| try parts.append(a.scratch, try a.membership(relation_node, params[first..column], false));
                            if (q.filter) |filter| try parts.append(a.scratch, try a.lowerPredicate(filter, false));
                        }
                        current = q.body;
                    },
                    .implies => {
                        if (!a.selects(current)) break;
                        if (selecting) try parts.append(a.scratch, try a.lowerPredicate(n.data.node_and_node[0], false));
                        current = n.data.node_and_node[1];
                    },
                    else => break,
                }
            }
            const bound: ?Epigraph = if (a.relations.items[id].expect) null else a.epigraph(current);
            if (bound) |e| {
                const r = a.tree.nodeData(e.reducer).reducer;
                for (a.tree.listItems(r.variables).?) |variable| {
                    params[column] = try a.declare(variable, 0, columns[column], true);
                    column += 1;
                    variable_index += 1;
                }
                if (selecting) {
                    if (r.body != 0) {
                        try a.checkElementKeys(e);
                        try parts.append(a.scratch, try a.lowerPredicate(r.body, false));
                    } else {
                        // `x >= max { load[m] for m }`: an element per key
                        // the value reads.
                        try parts.append(a.scratch, try a.valueRows(r));
                    }
                }
            }
            assert(column == columns.len);
            if (conjunct) |c| assert(bound == null and a.tree.firstToken(current) <= a.tree.firstToken(c) and a.tree.lastToken(c) <= a.tree.lastToken(current));
            if (selecting) {
                const names = try a.gpa.alloc([]const u8, params.len);
                for (names, params) |*name, param| name.* = a.instructions.items[param].data.arg;
                a.relations.items[id].names = names;
                if (a.relations.items[id].expect) sides = a.shownSides(conjunct orelse current);
            }
            var body: Ref = undefined;
            if (selecting) {
                body = parts.items[0];
                for (parts.items[1..]) |part| body = try a.emit(token, .{ .logical_and = .{ .lhs = body, .rhs = part } }, null);
            } else if (side) |which| {
                const instance = try a.deltaCall(domain, params[0..columns.len], false, token);
                const value = try a.lowerSideValue(sides[which].?);
                params[columns.len] = value.param;
                body = try a.emit(token, .{ .logical_and = .{ .lhs = instance, .rhs = value.formula } }, null);
            } else {
                const instance = try a.deltaCall(domain, params, false, token);
                const constraint = if (bound) |e| element: {
                    const mark = a.pending.items.len;
                    const value = a.tree.nodeData(e.reducer).reducer.value;
                    const comparison = try a.lowerComparison(if (e.upper) .greater_equal else .less_equal, e.token, e.bound, value);
                    break :element try a.wrapPending(mark, comparison);
                } else try a.lowerPredicate(conjunct orelse current, false);
                body = try a.emit(token, .{ .logical_and = .{ .lhs = instance, .rhs = constraint } }, null);
            }
            try a.appendDefinition(a.current_relation, params, &.{}, start, edges_start, body);
        }
    }

    const CheckPass = enum { domain, check, left, right };

    /// The sides of an expectation's condition that a failing instance
    /// shows (`Relation.side`), left then right: those of a comparison that
    /// are neither literals nor the instance's own variables, which its keys
    /// show. None for any other condition, or for keys of an entity with a
    /// composite key, which are several values. Reads the bindings of the
    /// instance variables.
    fn shownSides(a: *const Analyzer, condition: Ast.Node.Index) [2]?Ast.Node.Index {
        const node = a.ungrouped(condition);
        switch (a.tree.nodeTag(node)) {
            .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => {},
            else => return .{ null, null },
        }
        const pair = a.tree.nodeData(node).node_and_node;
        if (a.compositeOf(pair[0]) != null or a.compositeOf(pair[1]) != null) return .{ null, null };
        var result: [2]?Ast.Node.Index = undefined;
        for (pair, &result) |operand, *shown| shown.* = if (a.showsValue(operand)) operand else null;
        return result;
    }

    fn showsValue(a: *const Analyzer, operand: Ast.Node.Index) bool {
        const node = a.ungrouped(operand);
        return switch (a.tree.nodeTag(node)) {
            .integer, .float, .string, .boolean => false,
            .negate => switch (a.tree.nodeTag(a.ungrouped(a.tree.nodeData(node).node))) {
                .integer, .float => false,
                else => true,
            },
            // Unbound, a name reads the relation it names.
            .identifier => a.lookupBinding(a.tree.tokenSlice(a.tree.nodeMainToken(node))) == null,
            else => true,
        };
    }

    /// `{name}$left` or `{name}$right` of the expectation `id` (`Relation.side`):
    /// its columns, then the value of `operand`.
    fn declareSide(a: *Analyzer, id: RelationId, which: u1, operand: Ast.Node.Index) Error!RelationId {
        const side: RelationId = @intCast(a.relations.items.len);
        const keys = a.columns.items[id];
        const columns = try a.scratch.alloc(TypeVar, keys.len + 1);
        @memcpy(columns[0..keys.len], keys);
        columns[keys.len] = try a.newType();
        try a.columns.append(a.scratch, columns);
        const names = try a.gpa.alloc([]const u8, keys.len + 1);
        @memcpy(names[0..keys.len], a.relations.items[id].names);
        const first = a.tree.firstToken(operand);
        const last = a.tree.lastToken(operand);
        names[keys.len] = try a.gpa.dupe(u8, a.tree.source[a.tree.tokenStart(first) .. a.tree.tokenStart(last) + a.tree.tokenSlice(last).len]);
        const name = try std.fmt.allocPrint(a.gpa, "{s}${s}", .{ a.relations.items[id].name, if (which == 0) "left" else "right" });
        try a.relations.append(a.gpa, .{ .name = name, .columns = &.{}, .side = true, .names = names });
        return side;
    }

    /// The head column `value` of a side relation (`declareSide`, the
    /// current relation) and the formula `value = operand`, as an objective
    /// lowers its term.
    fn lowerSideValue(a: *Analyzer, operand: Ast.Node.Index) Error!struct { param: Ref, formula: Ref } {
        const token = a.tree.firstToken(operand);
        const columns = a.columns.items[a.current_relation];
        const param = try a.emit(token, .{ .arg = "value" }, columns[columns.len - 1]);
        const mark = a.pending.items.len;
        const term = a.ungrouped(operand);
        const formula = if (a.tree.nodeTag(term) == .reducer) try a.lowerReducer(term, param, false) else equation: {
            const value = try a.lowerTerm(operand);
            try a.unify(columns[columns.len - 1], a.inst_types.items[value].?, token);
            break :equation try a.emit(token, .{ .equal = .{ .lhs = param, .rhs = value } }, null);
        };
        return .{ .param = param, .formula = try a.wrapPending(mark, formula) };
    }

    /// The `for` variables of an `epigraph` are keys of the requirement's
    /// instances, so none may hold a decision value: its body binds them
    /// from data and the keys of decisions, and the value reads decisions
    /// (`max { load[m] for m in machine }`).
    fn checkElementKeys(a: *Analyzer, e: Epigraph) Error!void {
        const r = a.tree.nodeData(e.reducer).reducer;
        const first = a.tree.firstToken(r.body);
        const last = a.tree.lastToken(r.body);
        const kind = @tagName(a.aggregate_kinds[e.reducer].?);
        const tags = a.tree.nodes.items(.tag);
        for (a.nodesBetween(first, last)) |index| {
            if (tags[index] != .call) continue;
            const call = a.tree.fullCall(index).?;
            const id = a.names.get(try a.resolveName(call.name)) orelse continue;
            if (id >= a.symbolic_heads.len) continue;
            const marks = a.symbolic_heads[id];
            const arguments = call.arguments;
            if (marks.len != arguments.len) continue;
            for (arguments, marks) |argument, symbolic| {
                if (!symbolic or a.isAnything(argument)) continue;
                const name = a.variableName(argument) orelse continue;
                for (a.tree.listItems(r.variables).?) |variable| {
                    if (!std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(variable)), name)) continue;
                    const relation_name = a.relations.items[id].name;
                    const failure = a.fail(.stage, a.tree.nodeMainToken(argument), "'{s}' holds a value of decision '{s}', but the `for` variables of a {s} that bounds a requirement name its constraints, one per element, so they must be data", .{ name, relation_name, kind });
                    if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "List only keys after `for` and read the value in the term, e.g. `{s} {{ {s}[k] for k where ... }}`.", .{ kind, relation_name });
                    return failure;
                }
            }
        }
    }

    /// An expectation, or a conjunct of one, that quantifies nothing: one
    /// instance. A comparison's sides that show a value get a relation of
    /// one column each (`lowerCheck`).
    fn lowerClosedCheck(a: *Analyzer, id: RelationId, body: Ast.Node.Index) Error!void {
        a.bindings.clearRetainingCapacity();
        const sides = a.shownSides(body);
        for ([_]?Ast.Node.Index{ null, sides[0], sides[1] }, [_]?u1{ null, 0, 1 }) |operand, side| {
            if (side != null and operand == null) continue;
            a.current_relation = if (side) |which| try a.declareSide(id, which, operand.?) else id;
            a.bindings.clearRetainingCapacity();
            a.decision_bounds.clearRetainingCapacity();
            const start: Ref = @intCast(a.instructions.items.len);
            const edges_start = a.edges.items.len;
            a.definition_start = start;
            a.body_tokens = .{ a.tree.firstToken(body), a.tree.lastToken(body) };
            if (operand) |node| {
                const value = try a.lowerSideValue(node);
                try a.appendDefinition(a.current_relation, try a.gpa.dupe(Ref, &.{value.param}), &.{}, start, edges_start, value.formula);
            } else try a.appendDefinition(id, try a.gpa.alloc(Ref, 0), &.{}, start, edges_start, try a.lowerPredicate(body, false));
        }
    }

    fn appendDefinition(a: *Analyzer, id: RelationId, params: []const Ref, domain_columns: []const u32, start: Ref, edges_start: usize, body: Ref) Error!void {
        if (a.pending.items.len != 0) return a.fail(.invalid_aggregate, a.pending.items[0].token, "an aggregate is a value: read it in a formula, e.g. `total = sum {{ ... }}`; it cannot stand in a row or range", .{});
        for (a.instructions.items[start..]) |inst| if (inst.data == .reduce) {
            for (a.edges.items[edges_start..]) |*edge| edge.negative = true;
            break;
        };
        try a.definitions.append(a.gpa, .{ .relation = id, .parameters = params, .bounds = try a.gpa.dupe(Definition.Bound, a.decision_bounds.items), .start = start, .end = @intCast(a.instructions.items.len), .body = body, .domain_columns = domain_columns });
    }

    /// `minimize name { term }`: the relation `name(value)` with body
    /// `value = term`. The column is an `f64` named `value`; the name is in
    /// no scope.
    fn lowerObjective(a: *Analyzer, index: Ast.Node.Index, def: Ast.full.Definition, id: RelationId) Error!void {
        const token = a.tree.nodeMainToken(index);
        const status = progress.start(a.relations.items[id].name, 0);
        defer status.end();
        a.current_relation = id;
        a.bindings.clearRetainingCapacity();
        a.decision_bounds.clearRetainingCapacity();
        const start: Ref = @intCast(a.instructions.items.len);
        const edges_start = a.edges.items.len;
        a.definition_start = start;
        const body = def.body.?;
        assert(a.tree.nodeTag(body) == .objective_value);
        a.body_tokens = .{ a.tree.firstToken(body), a.tree.lastToken(body) };
        const ty = a.columns.items[id][0];
        try a.constrain(ty, bit(.f64), token);
        const params = try a.gpa.alloc(Ref, 1);
        params[0] = try a.emit(token, .{ .arg = "value" }, ty);
        const parts = a.tree.nodeData(body).reducer;
        assert(parts.variables == 0 and parts.body == 0);
        const mark = a.pending.items.len;
        const term = a.ungrouped(parts.value);
        const term_token = a.tree.firstToken(parts.value);
        var formula = if (a.tree.nodeTag(term) == .reducer) try a.lowerReducer(term, params[0], false) else equation: {
            const value = try a.lowerTerm(parts.value);
            try a.unify(ty, a.inst_types.items[value].?, term_token);
            break :equation try a.emit(term_token, .{ .equal = .{ .lhs = params[0], .rhs = value } }, null);
        };
        formula = try a.wrapPending(mark, formula);
        a.bindings.clearRetainingCapacity();
        try a.appendDefinition(id, params, &.{}, start, edges_start, formula);
    }

    /// `f(k in D)` is an ordinary keyed declaration plus
    /// `forall k in D { k in f }` and `forall k in f { k in D }`.
    /// Both inspect the final relation, including inserts and removals.
    fn lowerHeadChecks(a: *Analyzer, entry: Declaration) Error!void {
        const def = a.tree.fullDefinition(entry.node).?;
        if (def.domain_checks[0] == 0) return;
        if (entry.choice != null) return;
        a.scope = entry.scope;
        const target = try a.relation(def.name);
        const name = a.relations.items[target].name;
        const token = a.tree.nodeMainToken(def.name);
        var promised: ?RelationId = null;
        for (def.domain_checks, [_][]const u8{ "complete", "withinDomain" }) |chain, suffix| {
            const label = try std.fmt.allocPrint(a.gpa, "{s}::{s}", .{ name, suffix });
            const check = if (a.names.contains(label))
                try std.fmt.allocPrint(a.gpa, "{s}${d}", .{ label, entry.node })
            else
                label;
            const id: RelationId = @intCast(a.relations.items.len);
            try a.declarePart(check, chain, null);
            const complete = chain == def.domain_checks[0];
            if (a.query_start == null) {
                if (complete) promised = a.names.get(try std.fmt.allocPrint(a.scratch, "{s}$domain", .{check})).?;
                a.relations.items[id].head_domain = .{ .target = target, .promised = promised.?, .complete = complete };
            }
            try a.expandChain(id, chain, false);
            const first_edge = a.edges.items.len;
            try a.lowerCheck(entry.node, id, chain, null);
            // Even if the body supplies all keys, the promised domain must
            // be known before solving. Include every read in a comprehension.
            if (complete and def.kind == .choose_decl and a.query_start == null) {
                for (first_edge..a.edges.items.len) |i| {
                    var edge = a.edges.items[i];
                    if (edge.from != promised.?) continue;
                    edge.from = target;
                    try a.edges.append(a.scratch, edge);
                }
            }
            // Saved declarations have already passed their pre-solve checks.
            // Their memberships still provide types to the query.
            if (a.query_start != null and !a.inQuery(token) and !a.isAfterSolve(label))
                a.relations.items[id].expect = false;
        }
    }

    fn beginChoiceDefinition(a: *Analyzer, id: RelationId) void {
        a.current_relation = id;
        a.definition_start = @intCast(a.instructions.items.len);
        a.bindings.clearRetainingCapacity();
        a.decision_bounds.clearRetainingCapacity();
    }

    fn lowerChoice(a: *Analyzer, choice: Choice) Error!void {
        const token = a.tree.nodeMainToken(choice.entry.node);
        var def = a.tree.fullDefinition(choice.entry.node).?;
        def.parameters = a.head_parameters.items[choice.view];
        const columns = a.columns.items[choice.bits];
        const width = columns.len - 1;
        const ty = columns[width];
        const keys = a.relations.items[choice.view].key_columns;
        const exact = def.domain_checks[0] != 0;

        // One binary per surviving tuple, with all candidate entities in
        // scope in the predicate. Only the final binary is a decision value.
        a.beginChoiceDefinition(choice.bits);
        const first_edge = a.edges.items.len;
        const row = try a.gpa.alloc(Ref, columns.len);
        var ranged: std.ArrayList(RangedParam) = .empty;
        try a.lowerHead(def, token, choice.view, choice.view, row[0..width], &ranged);
        row[width] = try a.emit(token, .{ .arg = "value" }, ty);
        var predicate = if (exact) try a.lowerPredicate(a.tree.nodeData(def.domain_checks[0]).forall.filter, false) else try a.emit(token, .unit, null);
        if (def.body) |body| {
            a.body_tokens = .{ a.tree.firstToken(body), a.tree.lastToken(body) };
            const filter = try a.lowerPredicate(body, false);
            predicate = if (exact) try a.emit(token, .{ .logical_and = .{ .lhs = predicate, .rhs = filter } }, null) else filter;
        }
        predicate = try a.rangeHeads(def, choice.view, row[0..width], ranged.items, a.definition_start, predicate);
        try a.appendDefinition(choice.bits, row, &.{}, a.definition_start, first_edge, predicate);

        a.beginChoiceDefinition(choice.view);
        const view_edge = a.edges.items.len;
        const params = try a.gpa.alloc(Ref, width);
        for (params, row[0..width], columns[0..width]) |*param, arg, col| param.* = try a.emit(token, a.instructions.items[arg].data, col);
        const selected = try a.rowCall(choice.view, params, false, token);
        try a.appendDefinition(choice.view, params, &.{}, a.definition_start, view_edge, selected);

        // Explicit domains require an instance even when no tuple survives.
        // Inferred domains project just the keys of surviving candidates.
        if (choice.domain) |domain| {
            a.beginChoiceDefinition(domain);
            const edge = a.edges.items.len;
            const group = try a.gpa.alloc(Ref, keys.len);
            var head = def;
            head.parameters = def.parameters[0 .. def.parameters.len - def.decisions.len];
            ranged.clearRetainingCapacity();
            try a.lowerHead(head, token, choice.view, choice.view, group, &ranged);
            const instances = if (exact)
                try a.lowerPredicate(a.tree.nodeData(def.domain_checks[0]).forall.filter, false)
            else
                try a.membership(def.name, group, false);
            try a.appendDefinition(domain, group, &.{}, a.definition_start, edge, instances);
        }

        a.beginChoiceDefinition(choice.one);
        const edge = a.edges.items.len;
        const args = try a.gpa.alloc(Ref, columns.len);
        const group = args[0..keys.len];
        const names = try a.gpa.alloc([]const u8, group.len);
        for (group, names, row[0..group.len], columns[0..group.len]) |*arg, *name, original, col| {
            name.* = a.instructions.items[original].data.arg;
            arg.* = try a.emit(token, .{ .arg = name.* }, col);
        }
        a.relations.items[choice.one].names = names;
        const instance = if (choice.domain) |domain| try a.deltaCall(domain, group, false, token) else null;
        const locals = args[group.len..];
        for (locals, columns[group.len..]) |*arg, col| arg.* = try a.emit(token, .{ .variable = "$candidate" }, col);
        const input = try a.deltaCall(choice.bits, args, true, token);
        const total = try a.emit(token, .{ .variable = "$sum" }, ty);
        const aggregates = try a.gpa.dupe(Aggregate, &.{.{ .kind = .sum, .arguments = locals, .result = total, .location = a.locations[token] }});
        const sum = try a.emit(token, .{ .reduce = .{ .input = input, .post = null, .groups = group, .locals = locals, .aggregates = aggregates } }, null);
        const one = try a.emit(token, .{ .constant = .{ .f64 = 1 } }, ty);
        const equal = try a.emit(token, .{ .equal = .{ .lhs = total, .rhs = one } }, null);
        const both = try a.emit(token, .{ .logical_and = .{ .lhs = sum, .rhs = equal } }, null);
        const constraint = try a.emit(token, .{ .exists = .{ .variables = try a.gpa.dupe(Ref, &.{total}), .body = both } }, null);
        const body = if (instance) |member| try a.emit(token, .{ .logical_and = .{ .lhs = member, .rhs = constraint } }, null) else constraint;
        try a.appendDefinition(choice.one, group, &.{}, a.definition_start, edge, body);
    }

    fn lowerDefinition(a: *Analyzer, index: Ast.Node.Index) Error!void {
        const block = profile.beginBlock("air.lower_definition");
        defer profile.endBlock(block);
        const def = a.tree.fullDefinition(index).?;
        const token = a.tree.nodeMainToken(index);
        const named = try a.relation(def.name);
        if (def.kind == .expect_decl and def.body == null) return a.fail(.invalid_declaration, token, "expectation '{s}' is empty; an expectation is a formula that must hold", .{a.relations.items[named].name});
        if (def.kind == .expect_decl and def.body != null) {
            if (try a.checkParts(def)) |parts| {
                for (parts, 1..) |part, number| {
                    const id = if (number == 1) named else a.names.get(try std.fmt.allocPrint(a.scratch, "{s}${d}", .{ a.relations.items[named].name, number })).?;
                    if (a.quantified(part.chain)) try a.lowerCheck(index, id, part.chain, part.conjunct) else try a.lowerClosedCheck(id, part.conjunct);
                }
                return;
            }
            if (a.quantified(def.body.?)) return a.lowerCheck(index, named, def.body.?, null);
            return a.lowerClosedCheck(named, def.body.?);
        }
        // A requirement states its instances like an expectation: one chain of
        // `forall`s and `implies`, then the constraint. Without a chain it
        // has no keys and one instance.
        if (def.kind == .require_decl) if (def.body) |body| {
            if (a.chained(body, true)) return a.lowerCheck(index, named, body, null);
            // One chain: the keys of its instances are the columns of the
            // requirement's `solution::` relations.
            var conjuncts: std.ArrayList(Ast.Node.Index) = .empty;
            try a.splitConjuncts(body, &conjuncts);
            if (conjuncts.items.len > 1) for (conjuncts.items) |part| if (a.quantified(part)) {
                return a.fail(.invalid_declaration, a.tree.nodeMainToken(part), "requirement '{s}' states instances more than once; a requirement has one `forall` chain, so declare one requirement for each", .{a.relations.items[named].name});
            };
        };
        if (def.kind == .minimize_decl or def.kind == .maximize_decl) return a.lowerObjective(index, def, named);
        // A changed relation's own definitions define its base.
        const id = if (a.findDelta(named)) |delta| delta.base else named;
        try a.lowerBody(def, token, named, id);
    }

    fn lowerHead(a: *Analyzer, def: Ast.full.Definition, token: Ast.TokenIndex, named: RelationId, id: RelationId, params: []Ref, ranged: *std.ArrayList(RangedParam)) Error!void {
        const allow_anything = a.removing(id) != null or a.updating(id) != null;
        if (def.headless) {
            // Rows bind no variables; positional names label the columns.
            for (params, a.columns.items[id], 0..) |*ref, ty, i| ref.* = try a.emit(token, .{ .arg = try std.fmt.allocPrint(a.gpa, "k{d}", .{i}) }, ty);
        } else if (a.layouts.get(id) != null and def.parameters.len <= a.layouts.get(id).?.len) {
            // A head of one parameter per key of an entity with a composite
            // key; a head may also list every column.
            for (def.parameters, a.layouts.get(id).?[0..def.parameters.len]) |marked, param| {
                const inner = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
                const typed = a.tree.nodeTag(inner) == .typed_binding;
                const variable = if (typed) a.tree.nodeData(inner).binding.name else inner;
                const columns = a.columns.items[id][param.column..][0..param.width];
                if (param.entity == no_entity) {
                    if (typed) {
                        const ty = a.tree.nodeData(inner).binding.value;
                        try a.annotate(columns[0], ty, a.entityKey(named, param.column));
                        if (a.findEntity(a.typeText(ty))) |entity|
                            try ranged.append(a.scratch, .{ .entity = entity, .column = param.column, .token = a.tree.nodeMainToken(variable) });
                    }
                    params[param.column] = try a.declare(variable, 0, columns[0], true);
                    continue;
                }
                if (typed and a.compositeType(a.tree.nodeData(inner).binding.value) != param.entity)
                    return a.fail(.type_mismatch, a.tree.nodeMainToken(a.tree.nodeData(inner).binding.value), "parameter '{s}' of '{s}' holds keys of {s} in its first head", .{ a.tree.tokenSlice(a.tree.nodeMainToken(variable)), a.relations.items[id].name, a.entities.items[param.entity].name });
                const parts = try a.declareComposite(variable, 0, param.entity, columns, true);
                @memcpy(params[param.column..][0..param.width], parts);
                if (typed) try ranged.append(a.scratch, .{ .entity = param.entity, .column = param.column, .token = a.tree.nodeMainToken(variable) });
            }
        } else for (def.parameters, a.columns.items[id][0..params.len], params, 0..) |marked, ty, *ref, column| {
            const param = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
            const variable = if (a.tree.nodeTag(param) == .typed_binding) blk: {
                const binding = a.tree.nodeData(param).binding;
                try a.annotate(ty, binding.value, a.entityKey(named, column));
                if (a.findEntity(a.typeText(binding.value))) |entity| if (!a.entities.items[entity].composite())
                    try ranged.append(a.scratch, .{ .entity = entity, .column = @intCast(column), .token = a.tree.nodeMainToken(binding.name) });
                break :blk binding.name;
            } else untyped: {
                if (def.kind == .definition and a.require_types and a.tree.nodeData(param) != .binding and !a.isEntity(named) and a.tree.tokenTag(token) != .keyword_let and a.missing_head_type == null)
                    a.missing_head_type = .{ .token = a.tree.nodeMainToken(param), .ty = ty };
                break :untyped param;
            };
            const anything = allow_anything and a.isAnything(variable);
            ref.* = if (anything) try a.emit(a.tree.nodeMainToken(variable), .{ .arg = "_" }, ty) else try a.declare(variable, 0, ty, true);
        }
    }

    fn lowerBody(a: *Analyzer, def: Ast.full.Definition, token: Ast.TokenIndex, named: RelationId, id: RelationId) Error!void {
        // `remove` matches rows of the base: its head columns range over
        // them, so `_` and columns its body leaves free are fine. So does
        // `update`, where `_` keeps the base row's value.
        const removes = a.removing(id);
        const updates = a.updating(id);
        const status = progress.start(a.relations.items[id].name, 0);
        defer status.end();
        a.current_relation = id;
        a.bindings.clearRetainingCapacity();
        const start: Ref = @intCast(a.instructions.items.len);
        const edges_start = a.edges.items.len;
        a.definition_start = start;
        const params = try a.gpa.alloc(Ref, a.columns.items[id].len);
        var ranged: std.ArrayList(RangedParam) = .empty;
        try a.lowerHead(def, token, named, id, params, &ranged);
        if (def.kind == .choose_decl) {
            const keys = a.relations.items[id].key_count;
            a.decision_params = params[keys..];
            a.bindings.shrinkRetainingCapacity(def.parameters.len - def.decisions.len);
        }
        defer a.decision_params = &.{};
        a.decision_bounds.clearRetainingCapacity();
        const body = if (def.body) |body| blk: {
            if (a.tree.nodeTag(body) != .rows) {
                a.body_tokens = .{ a.tree.firstToken(body), a.tree.lastToken(body) };
                var formula = try a.lowerPredicate(body, false);
                if (removes == null and updates == null) formula = try a.rangeHeads(def, named, params, ranged.items, start, formula);
                if (removes) |delta| formula = try a.emit(token, .{ .logical_and = .{ .lhs = try a.deltaCall(delta.base, params, false, token), .rhs = formula } }, null);
                if (updates) |delta| {
                    // The base row with the same key: `_` columns take its
                    // values, and keys it lacks are not updated.
                    var keep: std.ArrayList(u32) = .empty;
                    for (params, 0..) |param, column| {
                        const key = std.mem.indexOfScalar(u32, a.relations.items[delta.target].key_columns, @intCast(column)) != null;
                        if (key or std.mem.eql(u8, a.instructions.items[param].data.arg, "_")) try keep.append(a.scratch, @intCast(column));
                    }
                    formula = try a.emit(token, .{ .logical_and = .{ .lhs = try a.keyCall(delta.base, params, keep.items, false, token), .rhs = formula } }, null);
                }
                break :blk formula;
            }
            if (def.kind != .definition and def.kind != .insert_decl and def.kind != .remove_decl and def.kind != .update_decl)
                return a.fail(.invalid_declaration, token, "model declarations require a formula body", .{});
            const rows = a.tree.listItems(body).?;
            const refs = try a.gpa.alloc(Ref, rows.len);
            for (rows, refs) |row, *ref| {
                if (a.tree.nodeTag(row) == .range) {
                    const range_token = a.tree.nodeMainToken(row);
                    try a.checkArity(1, params.len, range_token);
                    const endpoints = a.tree.nodeData(row).node_and_node;
                    const lhs = try a.lowerTerm(endpoints[0]);
                    const rhs = try a.lowerTerm(endpoints[1]);
                    const ty = a.columns.items[id][0];
                    try a.constrain(ty, integer_types, range_token);
                    try a.unify(ty, a.inst_types.items[lhs].?, range_token);
                    try a.unify(ty, a.inst_types.items[rhs].?, range_token);
                    ref.* = try a.emit(range_token, .{ .range = .{ .lhs = lhs, .rhs = rhs } }, null);
                    continue;
                }
                const items = a.tree.listItems(row).?;
                try a.checkArity(params.len, items.len, a.tree.nodeMainToken(row));
                const values = try a.gpa.alloc(Ref, items.len);
                for (items, a.columns.items[id], values) |item, ty, *value| {
                    value.* = try a.lowerTerm(item);
                    try a.unify(ty, a.inst_types.items[value.*].?, a.tree.nodeMainToken(item));
                }
                ref.* = try a.emit(a.tree.nodeMainToken(row), .{ .row = values }, null);
            }
            break :blk try a.emit(a.tree.nodeMainToken(body), .{ .facts = refs }, null);
        } else if (def.kind == .choose_decl and def.domain_checks[0] != 0)
            try a.lowerPredicate(a.tree.nodeData(def.domain_checks[0]).forall.filter, false)
        else
            try a.emit(token, if (def.kind == .choose_decl) .unit else .empty, null);
        var domain_columns: std.ArrayList(u32) = .empty;
        for (ranged.items) |param| for (0..a.entities.items[param.entity].width) |offset| try domain_columns.append(a.gpa, param.column + @as(u32, @intCast(offset)));
        try a.appendDefinition(id, params, domain_columns.items, start, edges_start, body);
    }

    const RangedParam = struct { entity: u32, column: u32, token: Ast.TokenIndex };

    /// A head parameter typed by an entity ranges over its keys: the body
    /// of `define next(j: Op) -> (n: Op) { ... }` is `j in Op and n in Op and
    /// ...`. Keys reach a body only from data whose keys a run checks, or
    /// from checked casts, so the conjunct removes only what a run reports
    /// (a misspelled literal). It is
    /// added where nothing else in the body binds the parameter (outside an
    /// aggregate), where it gives it a range; elsewhere it would be one more join for the planner
    /// to place, which can make it enumerate the entity. Only for `define`,
    /// `choose` and `output`, and not for data: the entity's own rows (which
    /// make its keys), nor a body reading external data, whose keys a run
    /// checks and reports instead (`recordEntityColumns`).
    fn rangeHeads(a: *Analyzer, def: Ast.full.Definition, named: RelationId, params: []const Ref, ranged: []const RangedParam, start: Ref, formula: Ref) Error!Ref {
        const explicit = def.domain_checks[0] != 0;
        if (ranged.len == 0 and !explicit) return formula;
        switch (def.kind) {
            .definition, .choose_decl, .output_decl => {},
            else => return formula,
        }
        if (a.isEntity(named)) return formula;
        for (a.instructions.items[start..]) |inst| if (inst.data == .external) return formula;
        const bound = try RefMask.init(a.scratch, start, @intCast(a.instructions.items.len));
        defer bound.deinit(a.scratch);
        // Bound outside aggregates: a parameter only an aggregate's rows
        // bind is a group the aggregate reads, which the conjunct anchors.
        a.ranging_heads = true;
        defer a.ranging_heads = false;
        try a.saturate(formula, bound);
        var result = formula;
        if (explicit) {
            // A body that produces its own keys must keep unexpected rows:
            // the reverse expectation diagnoses them. Supply a domain only
            // for binders the body cannot range by itself.
            const layout = (try a.paramColumns(named, def.parameters.len)).?;
            for (def.parameters, layout) |marked, param| {
                const variable = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
                if (a.tree.nodeTag(variable) != .identifier or a.tree.nodeData(variable) != .binding) continue;
                const group = a.tree.nodeData(variable).binding;
                const names = a.tree.listItems(group.name).?;
                if (names[0] != variable) continue;
                var width: usize = 0;
                for (names) |v| width += (try a.multipleDomainParam(v)).width;
                const parts = params[param.column..][0..width];
                for (parts) |part| if (!bound.get(part)) {
                    const member = try a.membership(group.value, parts, false);
                    result = try a.emit(a.tree.nodeMainToken(variable), .{ .logical_and = .{ .lhs = member, .rhs = result } }, null);
                    break;
                };
            }
        }
        for (ranged) |param| {
            const e = a.entities.items[param.entity];
            const parts = params[param.column..][0..e.width];
            const unbound = for (parts) |part| {
                if (!bound.get(part)) break true;
            } else false;
            if (!unbound and a.relations.items[named].choice_bits == null) continue;
            const columns = a.columns.items[e.relation];
            const row = try a.scratch.alloc(Ref, columns.len);
            @memset(row, params[param.column]);
            for (row[e.key..][0..e.width], parts, columns[e.key..][0..e.width]) |*slot, variable, ty| {
                try a.unify(a.inst_types.items[variable].?, ty, param.token);
                slot.* = variable;
            }
            const member = try a.keyCall(e.relation, row, a.relations.items[e.relation].key_columns, false, param.token);
            result = try a.emit(param.token, .{ .logical_and = .{ .lhs = member, .rhs = result } }, null);
        }
        return result;
    }

    /// Inline domains reuse the existing typed range producer and scan planner.
    /// Single-use producers can be inlined into the consumer's streaming graph.
    fn lowerRangeDomains(a: *Analyzer) Error!void {
        for (a.tree.nodes.items(.tag), 0..) |tag, index| {
            if (tag != .range_domain) continue;
            const node = a.tree.node(@intCast(index));
            const token = node.main_token;
            const id: RelationId = @intCast(a.relations.items.len);
            const ty = try a.newType();
            const cols = try a.scratch.dupe(TypeVar, &.{ty});
            try a.columns.append(a.scratch, cols);
            const name = try std.fmt.allocPrint(a.gpa, "$range{d}", .{index});
            try a.relations.append(a.gpa, .{ .name = name, .columns = &.{} });
            try a.range_domains.put(a.scratch, @intCast(index), id);
            const start: Ref = @intCast(a.instructions.items.len);
            const param = try a.emit(token, .{ .arg = "$value" }, ty);
            const lhs = try a.lowerTerm(node.data.node_and_node[0]);
            const rhs = try a.lowerTerm(node.data.node_and_node[1]);
            try a.constrain(ty, integer_types, token);
            try a.unify(ty, a.inst_types.items[lhs].?, token);
            try a.unify(ty, a.inst_types.items[rhs].?, token);
            const range = try a.emit(token, .{ .range = .{ .lhs = lhs, .rhs = rhs } }, null);
            const body = try a.emit(token, .{ .facts = try a.gpa.dupe(Ref, &.{range}) }, null);
            try a.definitions.append(a.gpa, .{ .relation = id, .parameters = try a.gpa.dupe(Ref, &.{param}), .start = start, .end = @intCast(a.instructions.items.len), .body = body });
        }
    }

    /// Evaluate a module constant with the ordinary scalar type checker. The
    /// temporary instructions are not part of any relation's instruction span.
    fn constantValue(a: *Analyzer, id: RelationId) Error!Value {
        const constant = a.constants.getPtr(id).?;
        if (constant.value) |v| return v;
        const token = a.tree.nodeMainToken(constant.entry.node);
        if (constant.evaluating) return a.fail(.invalid_declaration, token, "cyclic constant definition", .{});
        constant.evaluating = true;
        defer constant.evaluating = false;
        const previous = a.scope;
        const evaluating = a.evaluating_constant;
        a.scope = constant.entry.scope;
        a.evaluating_constant = true;
        defer {
            a.scope = previous;
            a.evaluating_constant = evaluating;
        }
        const start = a.instructions.items.len;
        defer {
            a.instructions.shrinkRetainingCapacity(start);
            a.inst_types.shrinkRetainingCapacity(start);
        }
        const def = a.tree.fullDefinition(constant.entry.node).?;
        const ref = try a.lowerTerm(a.tree.nodeData(def.body.?).node_and_node[1]);
        const ty = a.columns.items[id][0];
        if (a.tree.nodeTag(def.parameters[0]) == .typed_binding) try a.annotate(ty, a.tree.nodeData(def.parameters[0]).binding.value, null);
        try a.unify(ty, a.inst_types.items[ref].?, token);
        for (start..a.instructions.items.len) |i| {
            const inst = &a.instructions.items[i];
            const cell = a.inst_types.items[i].?;
            const target = try a.resolvedType(cell, inst.location);
            try a.constrain(cell, bit(target), token);
            const value: ?Value = switch (inst.data) {
                .constant => |v| coerceConstant(v, target),
                .convert => |c| conversion.constant(c.function, a.instructions.items[c.input].data.constant),
                .add, .subtract, .multiply, .divide, .remainder => |pair| constant_fold.arithmetic(inst.data, a.instructions.items[pair.lhs].data.constant, a.instructions.items[pair.rhs].data.constant),
                else => null,
            };
            inst.data = .{ .constant = value orelse return a.failAt(.invalid_literal, inst.location, "constant expression is undefined or not representable", .{}) };
        }
        constant.value = a.instructions.items[ref].data.constant;
        return constant.value.?;
    }

    const Constant = struct { entry: Declaration, evaluating: bool = false, value: ?Value = null };
    fn recordRead(a: *Analyzer, index: Ast.Node.Index) Error!?RelationId {
        const read = a.readOf(index) orelse return null;
        const name = try a.resolveName(read.name);
        if (isStandard(name)) return null;
        if (a.names.get(name)) |id| if (a.constants.contains(id)) return null;
        const id = try a.referencedRelation(read.name);
        const keys = (try a.declaredKeys(id)) orelse return null;
        if (a.columns.items[id].len <= keys.keys.len + 1 or a.valueGroup(id) != null) return null;
        return id;
    }

    fn checkConstantShadow(a: *Analyzer, token: Ast.TokenIndex, name: []const u8) Error!void {
        if (a.constants.count() == 0) return;
        const resolved = try a.visibleName(name, token) orelse return;
        const id = a.names.get(resolved) orelse return;
        if (a.constants.contains(id)) return a.fail(.duplicate_variable, token, "'{s}' cannot shadow a module constant", .{name});
    }

    fn localName(a: *Analyzer, node: Ast.Node.Index) Error![]const u8 {
        const token = a.tree.nodeMainToken(node);
        const name = a.tree.tokenSlice(token);
        if (isPrimitive(name) or std.mem.eql(u8, name, "_")) return a.fail(.name, token, "invalid local name '{s}'", .{name});
        try a.checkConstantShadow(token, name);
        if (a.lookupBinding(name) != null or a.decisionOperand(node) != null) return a.fail(.duplicate_variable, token, "local '{s}' cannot shadow another binding", .{name});
        return name;
    }

    /// A checked expression, in scratch until the enclosing block ends.
    /// Its private refs start at `start`; earlier refs are lexical captures.
    /// Keep type cells shared, but give independent uses fresh witnesses.
    const Local = struct {
        source: Ast.Node.Index,
        start: Ref,
        instructions: []const Inst,
        types: []const ?TypeVar,
        reads: []const Pending,
        edges: []const Edge,
        checks: []const CastCheck,
        bounds: []const Definition.Bound,

        const Shift = struct {
            start: Ref,
            offset: Ref,

            pub fn map(s: Shift, ref: Ref) Allocator.Error!Ref {
                return if (ref < s.start) ref else ref + s.offset;
            }
        };

        fn use(local: *const Local, a: *Analyzer) Error!Shift {
            // Multiple fields or references in one expression share the read.
            for (a.pending.items[a.pending_base..]) |p| if (p.local == local)
                return .{ .start = local.start, .offset = p.result - local.reads[0].result };
            const shift = Shift{ .start = local.start, .offset = @as(Ref, @intCast(a.instructions.items.len)) - local.start };
            try a.instructions.ensureUnusedCapacity(a.gpa, local.instructions.len);
            try a.inst_types.appendSlice(a.scratch, local.types);
            for (local.instructions) |original| {
                var inst = original;
                if (shift.offset != 0) inst.data = try optimize.mapData(a.gpa, original.data, shift);
                a.instructions.appendAssumeCapacity(inst);
            }
            try a.edges.appendSlice(a.scratch, local.edges);
            try a.cast_checks.ensureUnusedCapacity(a.scratch, local.checks.len);
            for (local.checks) |check| a.cast_checks.appendAssumeCapacity(.{ .site = check.site, .formula = try shift.map(check.formula) });
            try a.pending.ensureUnusedCapacity(a.scratch, local.reads.len);
            for (local.reads, 0..) |read, i| {
                var p = read;
                p.local = if (i == 0) local else null;
                p.formula = try shift.map(read.formula);
                p.result = try shift.map(read.result);
                if (shift.offset != 0) p.extra = try optimize.mapRefs(a.gpa, read.extra, shift);
                a.pending.appendAssumeCapacity(p);
            }
            return shift;
        }

        /// Formula and domain uses have independent witnesses and inherit
        /// the polarity of the use, not the position of the `let`.
        fn predicate(local: *const Local, a: *Analyzer, negative: bool, token: Ast.TokenIndex) Error!Shift {
            const edges = a.edges.items.len;
            const shift = try local.use(a);
            if (negative) for (a.edges.items[edges..]) |*edge| {
                edge.negative = !edge.negative;
            };
            if (local.bounds.len != 0 and a.bounds_forbidden)
                return a.fail(.invalid_declaration, token, "a decision bound must be a conjunct of the `choose` body", .{});
            for (local.bounds) |bound| {
                var mapped = bound;
                mapped.value = try shift.map(bound.value);
                try a.decision_bounds.append(a.scratch, mapped);
            }
            return shift;
        }
    };

    fn lowerLocals(a: *Analyzer, items: Ast.Node.SubRange) Error!void {
        for (a.tree.span(items)) |item| {
            const top = a.bindings.items.len;
            const start = a.instructions.items.len;
            const edges = a.edges.items.len;
            const checks = a.cast_checks.items.len;
            const bounds = a.decision_bounds.items.len;
            const base = a.enterPending();
            defer a.pending_base = base;
            const mark = a.pending_base;
            try a.lowerLocal(item);
            // Pure scalar expressions already have use-site semantics.
            const tag = a.tree.nodeTag(a.ungrouped(a.tree.nodeData(item).binding.value));
            if (a.pending.items.len == mark and tag != .comprehension and !Ast.isPredicateTag(tag)) continue;
            const local = try a.scratch.create(Local);
            local.* = .{
                .source = a.ungrouped(a.tree.nodeData(item).binding.value),
                .start = @intCast(start),
                .instructions = try a.scratch.dupe(Inst, a.instructions.items[start..]),
                .types = try a.scratch.dupe(?TypeVar, a.inst_types.items[start..]),
                .reads = try a.scratch.dupe(Pending, a.pending.items[mark..]),
                .edges = try a.scratch.dupe(Edge, a.edges.items[edges..]),
                .checks = try a.scratch.dupe(CastCheck, a.cast_checks.items[checks..]),
                .bounds = try a.scratch.dupe(Definition.Bound, a.decision_bounds.items[bounds..]),
            };
            for (a.bindings.items[top..]) |*binding| binding.local = local;
            a.instructions.shrinkRetainingCapacity(start);
            a.inst_types.shrinkRetainingCapacity(start);
            a.pending.shrinkRetainingCapacity(mark);
            a.edges.shrinkRetainingCapacity(edges);
            a.cast_checks.shrinkRetainingCapacity(checks);
            a.decision_bounds.shrinkRetainingCapacity(bounds);
        }
    }

    /// The projection is the entire row identity. The `for` bindings are
    /// existential witnesses, private to each use of the domain.
    const Domain = struct { layout: []const Param, witnesses: []const Ref };

    fn localNameBinding(a: *const Analyzer, node: Ast.Node.Index) ?Binding {
        if (a.tree.nodeTag(node) != .relation_name or a.tree.span(a.tree.nodeData(node).extra_range).len != 1) return null;
        return a.lookupBinding(a.tree.tokenSlice(a.tree.nodeMainToken(node)));
    }

    fn localDomain(a: *const Analyzer, node: Ast.Node.Index) ?Binding {
        const binding = a.localNameBinding(node) orelse return null;
        return if (binding.domain != null) binding else null;
    }

    fn domainSource(a: *const Analyzer, node: Ast.Node.Index) Ast.Node.Index {
        const binding = a.localNameBinding(node) orelse return node;
        return binding.domain_source orelse node;
    }

    /// A bare scalar still reads its value. A bare entity, keyed relation
    /// or set names its domain, preserving the source's key layout.
    fn namedDomain(a: *Analyzer, node: Ast.Node.Index) Error!?Ast.Node.Index {
        if (a.tree.nodeTag(node) == .range_domain) return node;
        const read = a.readOf(node) orelse return null;
        if (read.arguments.len != 0 or a.tree.tokenTag(a.tree.lastToken(node)) == .bracket_close) return null;
        const id = a.names.get(try a.resolveName(read.name)) orelse return null;
        const signature = a.relations.items[id];
        if (signature.module_constant) return null;
        if (try a.declaredKeys(id)) |declared| {
            if (declared.keys.len == 0) return null;
        } else if (!signature.user_definition and !a.isEntity(id)) return null;
        _ = try a.referencedRelation(read.name);
        return read.name;
    }

    fn lowerDomain(a: *Analyzer, name: []const u8, index: Ast.Node.Index, negative: bool) Error!Binding {
        const r = a.tree.nodeData(index).reducer;
        const top = a.bindings.items.len;
        defer a.bindings.shrinkRetainingCapacity(top);
        const base = a.enterPending();
        defer a.pending_base = base;
        const mark = a.pending_base;
        defer a.pending.shrinkRetainingCapacity(mark);
        const keys = try a.projectionBinders(r);
        const binder = try a.projectionFilter(r.body, r, negative);
        const terms = a.projectionTerms(r);
        const layout = try a.scratch.alloc(Param, terms.len);
        var parts: std.ArrayList(Ref) = try .initCapacity(a.scratch, terms.len);
        for (terms, layout) |term, *param| {
            param.* = .{ .column = @intCast(parts.items.len) };
            if (a.compositeOf(term)) |entity| {
                const key = try a.lowerComposite(term);
                param.entity = entity;
                param.width = @intCast(key.parts.len);
                try parts.appendSlice(a.scratch, key.parts);
            } else try parts.append(a.scratch, try a.lowerTerm(term));
        }
        const rows = try a.projectionRows(r, keys, binder, mark);
        // Check before adding the consumer's membership equalities. A test
        // like `1 in xs` must not supply a range for `{ x for x }`.
        const bound = try a.projectionBounds(rows.input, rows.locals.items);
        defer bound.deinit(a.scratch);
        for (keys) |key| try a.requireBound(key, bound);
        return .{ .name = name, .ref = rows.input, .parts = parts.items, .domain = .{ .layout = layout, .witnesses = rows.locals.items } };
    }

    fn lowerLocal(a: *Analyzer, item: Ast.Node.Index) Error!void {
        const b = a.tree.nodeData(item).binding;
        const token = a.tree.nodeMainToken(b.name);
        const typed = a.tree.nodeTag(b.name) == .typed_binding;
        const node = if (typed) a.tree.nodeData(b.name).binding.name else b.name;
        if (a.tree.nodeTag(b.value) == .comprehension) {
            if (typed or a.tree.nodeTag(node) != .identifier) return a.fail(.type_mismatch, token, "a relation needs a single untyped name", .{});
            const binding = try a.lowerDomain(try a.localName(node), b.value, false);
            return a.bindings.append(a.scratch, binding);
        }
        const rhs = a.ungrouped(b.value);
        const source = a.tree.node(rhs);
        if (Ast.isPredicateTag(source.tag)) {
            if (typed or a.tree.nodeTag(node) != .identifier) return a.fail(.type_mismatch, token, "a formula needs a single untyped name", .{});
            const name = try a.localName(node);
            const formula = try a.lowerFormula(rhs, false);
            return a.bindings.append(a.scratch, .{ .name = name, .ref = formula, .formula = true });
        }
        if (source.tag == .identifier) if (a.identifierBinding(source)) |binding| {
            if (binding.domain != null or binding.domain_source != null or binding.formula) {
                if (typed or a.tree.nodeTag(node) != .identifier) return a.fail(.type_mismatch, token, "a domain or formula needs a single untyped name", .{});
                var alias = binding;
                alias.name = try a.localName(node);
                return a.bindings.append(a.scratch, alias);
            }
        };
        if (try a.namedDomain(rhs)) |domain| {
            if (typed or a.tree.nodeTag(node) != .identifier) return a.fail(.type_mismatch, token, "a domain needs a single untyped name", .{});
            return a.bindings.append(a.scratch, .{ .name = try a.localName(node), .ref = 0, .domain_source = domain });
        }
        if (try a.recordRead(b.value)) |id| {
            if (typed) return a.fail(.type_mismatch, token, "a record needs field access or destructuring", .{});
            const values = try a.readProjection(b.value, null, null, .all);
            if (a.tree.nodeTag(node) == .variables) {
                const names = a.tree.listItems(node).?;
                try a.checkArity(values.len, names.len, token);
                for (names, values, 0..) |v, value, i| {
                    if (a.isAnything(v)) continue;
                    const name = try a.localName(v);
                    try a.bindings.append(a.scratch, .{ .name = name, .ref = value, .projection = i });
                }
            } else {
                const name = try a.localName(node);
                try a.bindings.append(a.scratch, .{ .name = name, .ref = values[0], .parts = values, .record = id });
            }
            return;
        }
        if (a.tree.nodeTag(node) == .variables) return a.fail(.type_mismatch, token, "destructuring needs a read with multiple values", .{});
        const name = try a.localName(node);
        if (a.compositeOf(b.value)) |entity| {
            const composite = try a.lowerComposite(b.value);
            if (typed and a.compositeType(a.tree.nodeData(b.name).binding.value) != entity) return a.fail(.type_mismatch, token, "incompatible composite key", .{});
            try a.bindings.append(a.scratch, .{ .name = name, .ref = composite.parts[0], .parts = composite.parts, .entity = entity });
            return;
        }
        const value = try a.lowerTerm(b.value);
        const ty = a.inst_types.items[value].?;
        if (typed) try a.annotate(ty, a.tree.nodeData(b.name).binding.value, null) else if (inferred(a.cells.items[a.root(ty)])) try a.constrain(ty, bit(try a.resolvedType(ty, a.locations[token])), token);
        try a.bindings.append(a.scratch, .{ .name = name, .ref = value });
    }

    /// Conjunctions are flattened before planning. Keep the filter on
    /// each conjunct so it can follow an inferred key into a nested branch.
    fn markValueGuard(a: *Analyzer, guard: Ref) void {
        const inst = &a.instructions.items[guard];
        if (inst.value_guard) return;
        inst.value_guard = true;
        if (inst.data == .logical_and) {
            a.markValueGuard(inst.data.logical_and.lhs);
            a.markValueGuard(inst.data.logical_and.rhs);
        }
    }

    /// Bind a branch's result on its own domain. Reads and checks introduced
    /// since `mark` belong under the guard, never in the surrounding join.
    fn guardedValue(a: *Analyzer, token: Ast.TokenIndex, guard: Ref, result: Ref, value: Ref, mark: usize) Error!Ref {
        const eq = try a.compare(.equal, token, result, value);
        const body = try a.wrapPending(mark, eq);
        a.markValueGuard(guard);
        return a.emit(token, .{ .logical_and = .{ .lhs = guard, .rhs = body } }, null);
    }

    /// Partition the input by the condition and its relational negation.
    fn lowerConditional(a: *Analyzer, n: Ast.Node) Error!Ref {
        const c = n.data.conditional;
        const token = n.main_token;
        const result = try a.emit(token, .{ .variable = "$if" }, try a.newType());
        const condition = try a.lowerGuard(c.condition);
        const negated = try a.emit(token, .{ .logical_not = condition }, null);
        a.instructions.items[negated].conditional_guard = a.query_start == null;
        var branches: [2]Ref = undefined;
        for (&branches, [_]Ref{ condition, negated }, [_]Ast.Node.Index{ c.yes, c.no }) |*branch, guard, expr| {
            const base = a.enterPending();
            defer a.pending_base = base;
            const mark = a.pending_base;
            const value = try a.lowerTerm(expr);
            branch.* = try a.guardedValue(token, guard, result, value, mark);
        }
        const formula = try a.emit(token, .{ .logical_or = .{ .lhs = branches[0], .rhs = branches[1] } }, null);
        try a.pending.append(a.scratch, .{ .formula = formula, .result = result, .token = token, .floats = true, .may_drop = true });
        return result;
    }

    fn lowerTerm(a: *Analyzer, index: Ast.Node.Index) Error!Ref {
        const n = a.tree.node(index);
        if (a.evaluating_constant) switch (n.tag) {
            .integer, .float, .string, .boolean, .identifier, .read, .grouped, .negate, .add, .subtract, .multiply, .divide, .remainder => {},
            .cast => if (a.scalarTarget(n.data.node_and_node[1]) == null) return a.fail(.type_mismatch, n.main_token, "a constant needs a scalar type", .{}),
            else => return a.fail(.invalid_declaration, n.main_token, "a module let requires a constant expression", .{}),
        };
        if (n.tag == .grouped) return a.lowerTerm(n.data.node);
        switch (n.tag) {
            .block => {
                const top = a.bindings.items.len;
                defer a.bindings.shrinkRetainingCapacity(top);
                try a.lowerLocals(n.data.block.items);
                return a.lowerTerm(n.data.block.body);
            },
            .conditional => return a.lowerConditional(n),
            .read => return a.lowerRead(index, null),
            .field => return a.lowerField(n, null),
            .field_default => {
                var target = n.data.node_and_node[0];
                const default = n.data.node_and_node[1];
                // `orelse` attaches to the lookup itself, before its joins.
                // Follow aliases of a lookup, including a destructured field.
                while (a.tree.nodeTag(target) == .identifier and !a.isRead(target)) {
                    const binding = a.identifierBinding(a.tree.node(target)) orelse break;
                    const local = binding.local orelse break;
                    if (binding.record != null) break;
                    if (binding.projection) |i| return (try a.readProjection(local.source, default, null, .{ .position = i }))[0];
                    target = local.source;
                }
                if (a.isRead(target)) return a.lowerRead(target, default);
                if (a.tree.nodeTag(target) != .field)
                    return a.fail(.invalid_declaration, n.main_token, "`orelse` needs a read; use `{s}[]` to name a scalar relation explicitly", .{a.tree.tokenSlice(a.tree.nodeMainToken(n.data.node_and_node[0]))});
                return a.lowerField(a.tree.node(target), default);
            },
            .cast => return a.lowerCast(index),
            .add, .subtract, .multiply, .divide, .remainder => |tag| {
                const lhs = try a.lowerTerm(n.data.node_and_node[0]);
                const rhs = try a.lowerTerm(n.data.node_and_node[1]);
                const ty = a.inst_types.items[lhs].?;
                if (tag == .remainder) for ([_]Ref{ lhs, rhs }) |operand| {
                    const mask = a.cells.items[a.root(a.inst_types.items[operand].?)].mask;
                    var name: [maskNameCapacity]u8 = undefined;
                    if (mask & integer_types == 0) return a.fail(.type_mismatch, n.main_token, "'%' takes integer operands, found {s}", .{maskName(&name, mask)});
                };
                try a.constrain(ty, if (tag == .remainder) integer_types else numeric_types, n.main_token);
                try a.unify(ty, a.inst_types.items[rhs].?, n.main_token);
                const pair: Inst.Binary = .{ .lhs = lhs, .rhs = rhs };
                return a.emit(n.main_token, switch (tag) {
                    .add => .{ .add = pair },
                    .subtract => .{ .subtract = pair },
                    .multiply => .{ .multiply = pair },
                    .divide => .{ .divide = pair },
                    .remainder => .{ .remainder = pair },
                    else => unreachable,
                }, ty);
            },
            .negate => {
                const operand = a.tree.node(n.data.node);
                const literal = a.tree.tokenSlice(operand.main_token);
                if (operand.tag == .integer and literal[0] != '-') {
                    const magnitude = std.fmt.parseInt(u64, literal, 10) catch return a.fail(.invalid_literal, n.main_token, "integer is outside the i64 range", .{});
                    if (magnitude > @as(u64, 1) << 63) return a.fail(.invalid_literal, n.main_token, "integer is outside the i64 range", .{});
                    const ty = try a.newType();
                    const value: i64 = @intCast(-@as(i128, magnitude));
                    a.cells.items[ty].integer_literal = true;
                    try a.constrain(ty, integerLiteralMask(value), n.main_token);
                    return a.emit(n.main_token, .{ .constant = .{ .i64 = value } }, ty);
                }
                if (operand.tag == .float and literal[0] != '-') {
                    // A negative float literal is a constant, so `r(k, -0.5)`
                    // filters like `r(k, 0.5)`. `0 - x` is `-x` except at
                    // zero, where it is +0.
                    const magnitude = std.fmt.parseFloat(f64, literal) catch return a.fail(.invalid_literal, n.main_token, "invalid f64 literal", .{});
                    if (!std.math.isFinite(magnitude)) return a.fail(.invalid_literal, n.main_token, "f64 literal must be finite", .{});
                    const ty = try a.newType();
                    try a.constrain(ty, floatLiteralMask(magnitude), n.main_token);
                    return a.emit(n.main_token, .{ .constant = .{ .f64 = if (magnitude == 0) 0 else -magnitude } }, ty);
                }
                const rhs = try a.lowerTerm(n.data.node);
                const ty = a.inst_types.items[rhs].?;
                try a.constrain(ty, numeric_types, n.main_token);
                const zero = try a.emit(n.main_token, .{ .constant = .{ .u64 = 0 } }, ty);
                return a.emit(n.main_token, .{ .subtract = .{ .lhs = zero, .rhs = rhs } }, ty);
            },
            .reducer => return a.lowerReducer(index, null, false),
            .defaulted => return a.fail(.invalid_literal, n.main_token, "`orelse` gives a default only to an argument of a relation call, e.g. `cost(l, c orelse 0.0)`, or to a field, e.g. `p.capacity orelse 0.0`", .{}),
            else => {},
        }
        const text = a.tree.tokenSlice(n.main_token);
        if (n.tag == .identifier and n.data == .node) {
            for (a.bindings.items) |b| if (b.synthetic and std.mem.eql(u8, b.name, text)) return b.ref;
            return a.fail(.unbound_variable, n.main_token, "missing result binding", .{});
        }
        if (n.tag == .identifier and a.isBareRead(index)) {
            // `resolveTermNames` saw no variable of this name in scope.
            assert(a.lookup(text) == null);
            return a.lowerRead(index, null);
        }
        if (n.tag == .identifier) {
            if (std.mem.eql(u8, text, "_")) return a.fail(.unbound_variable, n.main_token, "'_' (any value) is only allowed as a relation or table argument", .{});
            if (a.decisionOperand(index) != null) return a.fail(.invalid_declaration, n.main_token, "a `choose` body only bounds its decisions: '{s}' may stand only as one side of an `=`, `<=` or `>=` against data; state other conditions on it in a `require`", .{text});
            if (a.lookupBinding(text)) |binding| {
                if (binding.domain != null or binding.domain_source != null) return a.fail(.type_mismatch, n.main_token, "'{s}' is a domain; use it after `in`", .{text});
                if (binding.formula) return a.fail(.type_mismatch, n.main_token, "'{s}' is a formula, not a value; use it as a condition", .{text});
                if (binding.record != null) return a.fail(.type_mismatch, n.main_token, "select a field of '{s}'", .{text});
                if (binding.entity == no_entity) {
                    if (binding.local) |local| return (try local.use(a)).map(binding.ref);
                    return binding.ref;
                }
                const e = a.entities.items[binding.entity];
                return a.fail(.type_mismatch, n.main_token, "'{s}' is a key of {s}, which has {d} key columns, so it is not one value here; pass it whole to a relation, compare it, or read a field, e.g. `{s}.{s}`", .{ text, e.name, e.width, text, a.entityFields(a.entityOf(e.relation).?)[e.key] });
            }
            const failure = a.fail(.unbound_variable, n.main_token, "variable '{s}' is not declared; use a head parameter or quantifier", .{text});
            if (failure == error.AnalysisFailed) {
                try a.helpUse(text);
                try a.helpStandard(text);
            }
            return failure;
        }
        const ty = try a.newType();
        const value: Value = switch (n.tag) {
            .integer => blk: {
                a.cells.items[ty].integer_literal = true;
                if (text[0] == '-') {
                    const v = std.fmt.parseInt(i64, text, 10) catch return a.fail(.invalid_literal, n.main_token, "integer is outside the i64 range", .{});
                    try a.constrain(ty, integerLiteralMask(v), n.main_token);
                    break :blk .{ .i64 = v };
                }
                const v = std.fmt.parseInt(u128, text, 10) catch return a.fail(.invalid_literal, n.main_token, "integer is outside the u128 range", .{});
                try a.constrain(ty, integerLiteralMask(v), n.main_token);
                break :blk if (v > std.math.maxInt(u64)) .{ .u128 = v } else .{ .u64 = @intCast(v) };
            },
            .float => blk: {
                const v = std.fmt.parseFloat(f64, text) catch return a.fail(.invalid_literal, n.main_token, "invalid f64 literal", .{});
                if (!std.math.isFinite(v)) return a.fail(.invalid_literal, n.main_token, "f64 literal must be finite", .{});
                try a.constrain(ty, floatLiteralMask(v), n.main_token);
                break :blk .{ .f64 = v };
            },
            .string => blk: {
                const parsed = std.json.parseFromSlice([]const u8, a.scratch, text, .{ .allocate = .alloc_always }) catch |err| switch (err) {
                    error.OutOfMemory => return error.OutOfMemory,
                    else => return a.fail(.invalid_literal, n.main_token, "invalid string encoding or escape", .{}),
                };
                defer parsed.deinit();
                if (!std.unicode.utf8ValidateSlice(parsed.value)) return a.fail(.invalid_literal, n.main_token, "string is not valid UTF-8", .{});
                try a.constrain(ty, bit(.string), n.main_token);
                break :blk .{ .string = try a.gpa.dupe(u8, parsed.value) };
            },
            .boolean => blk: {
                try a.constrain(ty, bit(.bool), n.main_token);
                break :blk .{ .bool = a.tree.tokenTag(n.main_token) == .keyword_true };
            },
            else => return a.fail(.invalid_literal, n.main_token, "expected a scalar expression", .{}),
        };
        return a.emit(n.main_token, .{ .constant = value }, ty);
    }

    /// Aggregate parameters can be literals or module constants.
    fn literalValue(a: *Analyzer, index: Ast.Node.Index) Error!?Value {
        if (a.readOf(index)) |read| {
            const id = a.names.get(try a.resolveName(read.name)) orelse return null;
            if (read.arguments.len == 0 and a.constants.contains(id)) return try a.constantValue(id);
            return null;
        }
        switch (a.tree.nodeTag(index)) {
            .integer, .float, .string => {},
            else => return null,
        }
        const ref = try a.lowerTerm(index);
        return a.instructions.items[ref].data.constant;
    }

    fn dependency(a: *Analyzer, id: RelationId, negative: bool, token: Ast.TokenIndex) Allocator.Error!void {
        try a.edges.append(a.scratch, .{ .from = a.current_relation, .to = id, .negative = negative, .token = token });
    }

    fn decisionOperand(a: *Analyzer, index: Ast.Node.Index) ?usize {
        if (a.decision_params.len == 0) return null;
        const n = a.tree.node(index);
        if (n.tag == .grouped) return a.decisionOperand(n.data.node);
        if (n.tag != .identifier) return null;
        const name = a.tree.tokenSlice(n.main_token);
        for (a.decision_params, 0..) |ref, i| {
            if (!std.mem.eql(u8, a.instructions.items[ref].data.arg, name)) continue;
            for (a.bindings.items) |binding| if (std.mem.eql(u8, binding.name, name)) return null;
            return i;
        }
        return null;
    }

    /// Column names compare without case and separators: `store_id`,
    /// `StoreId` and `store id` are one name.
    fn sameColumnName(x: []const u8, y: []const u8) bool {
        var i: usize = 0;
        var j: usize = 0;
        while (true) {
            while (i < x.len and !std.ascii.isAlphanumeric(x[i])) i += 1;
            while (j < y.len and !std.ascii.isAlphanumeric(y[j])) j += 1;
            if (i == x.len or j == y.len) return i == x.len and j == y.len;
            if (std.ascii.toLower(x[i]) != std.ascii.toLower(y[j])) return false;
            i += 1;
            j += 1;
        }
    }

    /// External references are positional, so a variable named after
    /// another column of its source reads the wrong one (columns in a
    /// different order than the reference assumes). Rejected unless the
    /// variable also names the column it reads.
    fn checkColumnOrder(a: *Analyzer, table: []const u8, source_columns: []const Catalog.Column, term: Ast.Node.Index, position: usize) Error!void {
        if (a.tree.nodeTag(term) != .identifier) return;
        const token = a.tree.nodeMainToken(term);
        const name = a.tree.tokenSlice(token);
        if (sameColumnName(name, source_columns[position].name)) return;
        for (source_columns, 0..) |column, other| {
            if (other == position or !sameColumnName(name, column.name)) continue;
            return a.fail(.unknown_column, token, "'{s}' reads column {d} of '{s}', named '{s}', but column {d} is the one named '{s}'; a reference lists the source's columns in their order (rename the variable if it means column {d})", .{ name, position + 1, table, source_columns[position].name, other + 1, column.name, position + 1 });
        }
    }

    /// A reducer lowered inside a term, waiting for the innermost formula
    /// that reads its result (`wrapPending`): `formula` defines `result`.
    /// A term's result and the formula defining it, to quantify around the
    /// formula that reads it. `floats`: a read, field access or cast,
    /// quantified around the enclosing conjunction instead, through `and`,
    /// up to a branch of `or`, a `not`, a quantifier or a reducer. Its
    /// result is fresh, so this is the same as quantifying at the atom
    /// (`exists` distributes over `and`); it joins the row with the
    /// formula's other atoms.
    /// `extra`: further results of the same formula, quantified with
    /// `result` (the columns of a read of a composite key).
    const Pending = struct {
        local: ?*const Local = null,
        formula: Ref,
        result: Ref,
        extra: []const Ref = &.{},
        token: Ast.TokenIndex,
        floats: bool = false,
        /// Can this projection lose a binding? A fallback is total only
        /// if its own reads yield a value for every missing key.
        may_drop: bool = false,
    };

    fn mayDrop(a: *const Analyzer, mark: usize) bool {
        for (a.pending.items[mark..]) |item| if (item.may_drop) return true;
        return false;
    }

    /// A local can share witnesses only within one pending formula. Save
    /// the surrounding boundary until this formula has been wrapped.
    fn enterPending(a: *Analyzer) usize {
        const previous = a.pending_base;
        a.pending_base = a.pending.items.len;
        return previous;
    }

    fn lowerPredicate(a: *Analyzer, index: Ast.Node.Index, negative: bool) Error!Ref {
        const base = a.enterPending();
        defer a.pending_base = base;
        const mark = a.pending_base;
        const formula = try a.lowerFormula(index, negative);
        return a.wrapPending(mark, formula);
    }

    /// An operand of `and`: like `lowerPredicate`, but floating results
    /// stay pending for the formula around it, as `exists` distributes over
    /// `and`. The variables a floating result reads are bound outside (only
    /// quantifiers bind inside, and they wrap their own).
    fn lowerOperand(a: *Analyzer, index: Ast.Node.Index, negative: bool) Error!Ref {
        const base = a.enterPending();
        defer a.pending_base = base;
        const mark = a.pending_base;
        const formula = try a.lowerFormula(index, negative);
        return a.wrapOperand(mark, formula, false);
    }

    /// Compute the aggregate once, as in `let t = sum { ... }; if t > 0 ...`.
    /// Only the comparison belongs inside the branch and its negation.
    /// Ordinary reads must stay in the guard so absence selects `else`.
    fn lowerGuard(a: *Analyzer, index: Ast.Node.Index) Error!Ref {
        const n = a.tree.node(a.ungrouped(index));
        if (n.tag == .logical_and) {
            const lhs = try a.lowerGuard(n.data.node_and_node[0]);
            const rhs = try a.lowerGuard(n.data.node_and_node[1]);
            return a.emit(n.main_token, .{ .logical_and = .{ .lhs = lhs, .rhs = rhs } }, null);
        }
        const base = a.enterPending();
        defer a.pending_base = base;
        const mark = a.pending_base;
        // An equality in a guard compares values; it must not bind the
        // other side as the output of a reducer equation.
        const formula = if (n.tag == .equal) blk: {
            const lhs, const rhs = n.data.node_and_node;
            if (a.tree.nodeTag(a.ungrouped(lhs)) == .reducer or a.tree.nodeTag(a.ungrouped(rhs)) == .reducer)
                break :blk try a.lowerComparison(n.tag, n.main_token, lhs, rhs);
            break :blk try a.lowerFormula(index, true);
        } else try a.lowerFormula(index, true);
        return a.wrapOperand(mark, formula, true);
    }

    fn wrapOperand(a: *Analyzer, mark: usize, formula: Ref, guard: bool) Error!Ref {
        var floating: std.ArrayList(Pending) = .empty;
        var kept = mark;
        for (a.pending.items[mark..]) |pending| {
            const carry = if (guard) a.instructions.items[pending.formula].data == .reduce else pending.floats;
            if (carry) {
                // The conditional itself floats through enclosing `and`s.
                // Its aggregate result must remain in scope wherever it goes.
                var lifted = pending;
                // Only some of a local's witnesses may float out of a
                // guard. They cannot stand for the whole expression there.
                lifted.local = null;
                lifted.floats = true;
                try floating.append(a.scratch, lifted);
            } else {
                a.pending.items[kept] = pending;
                kept += 1;
            }
        }
        a.pending.shrinkRetainingCapacity(kept);
        const wrapped = try a.wrapPending(mark, formula);
        try a.pending.appendSlice(a.scratch, floating.items);
        return wrapped;
    }

    /// `exists results { reducers and formula }` for the reducers lowered
    /// since `mark`: a reducer in a term is computed around the innermost
    /// formula that reads it, so `not p(sum { ... })` negates the call only.
    fn wrapPending(a: *Analyzer, mark: usize, formula: Ref) Error!Ref {
        if (a.pending.items.len == mark) return formula;
        const pending = a.pending.items[mark..];
        var results: std.ArrayList(Ref) = .empty;
        for (pending) |item| {
            try results.append(a.gpa, item.result);
            try results.appendSlice(a.gpa, item.extra);
        }
        var body = formula;
        var i = pending.len;
        while (i != 0) {
            i -= 1;
            body = try a.emit(pending[i].token, .{ .logical_and = .{ .lhs = pending[i].formula, .rhs = body } }, null);
        }
        const token = pending[0].token;
        a.pending.shrinkRetainingCapacity(mark);
        return a.emit(token, .{ .exists = .{ .variables = results.items, .body = body } }, null);
    }

    /// A relation declared only by literal rows without a head takes the
    /// kind of its numeric columns from those rows, before anything that
    /// reads it is lowered: a column with a decimal literal holds reals, one
    /// of integers holds integers. So no use turns a table's `2` into `2.0`
    /// (and a mismatch is reported at the use). Only the width is inferred
    /// (`i64` and `f64` unless a use needs another). Columns that mix other
    /// kinds are left to the usual checks. Entities and changed relations
    /// have typed heads elsewhere.
    fn pinRowTypes(a: *Analyzer) Error!void {
        const Seen = struct { integer: bool = false, float: bool = false, other: bool = false };
        const headless = try a.scratch.alloc(bool, a.relations.items.len);
        @memset(headless, true);
        for (a.declarations.items) |entry| {
            a.scope = entry.scope;
            const def = a.tree.fullDefinition(entry.node).?;
            if (def.kind != .definition) continue;
            const id = try a.relation(def.name);
            if (!def.headless or a.isEntity(id) or a.findDelta(id) != null) headless[id] = false;
        }
        const seen = try a.scratch.alloc([]Seen, a.relations.items.len);
        @memset(seen, &.{});
        const first = try a.scratch.alloc(Ast.TokenIndex, a.relations.items.len);
        for (a.declarations.items) |entry| {
            a.scope = entry.scope;
            const def = a.tree.fullDefinition(entry.node).?;
            if (def.kind != .definition or !def.headless) continue;
            const id = try a.relation(def.name);
            if (!headless[id]) continue;
            if (seen[id].len == 0) {
                seen[id] = try a.scratch.alloc(Seen, a.columns.items[id].len);
                @memset(seen[id], .{});
                first[id] = a.tree.nodeMainToken(entry.node);
            }
            for (a.tree.listItems(def.body.?).?) |row| {
                const items: []const Ast.Node.Index = if (a.tree.nodeTag(row) == .range) &a.tree.nodeData(row).node_and_node else a.tree.listItems(row).?;
                // Arity mismatches are reported when the rows are lowered.
                if (a.tree.nodeTag(row) != .range and items.len != seen[id].len) continue;
                for (items, 0..) |item, i| {
                    const column = &seen[id][if (a.tree.nodeTag(row) == .range) 0 else i];
                    const literal = if (a.tree.nodeTag(item) == .negate) a.tree.nodeData(item).node else item;
                    switch (a.tree.nodeTag(literal)) {
                        .integer => column.integer = true,
                        .float => column.float = true,
                        else => column.other = true,
                    }
                }
            }
        }
        for (seen, 0..) |columns, id| for (columns, 0..) |column, index| {
            const ty = a.columns.items[id][index];
            if (column.other or !(column.integer or column.float)) continue;
            try a.constrain(ty, if (column.float) float_types else integer_types, first[id]);
            a.cells.items[a.root(ty)].rows = true;
        };
    }

    /// Types the head columns stated as entities (`j: Job`) before any body
    /// is lowered, so a field read on a value bound by a call (`j.cpu` with
    /// `assign(j, m, x)`) finds its entity whatever the declaration order.
    /// Scalar annotations still apply when their definition is lowered.
    fn annotateEntityHeads(a: *Analyzer) Error!void {
        if (a.entities.items.len == 0) return;
        for (a.declarations.items) |entry| {
            a.scope = entry.scope;
            const def = a.tree.fullDefinition(entry.node).?;
            if (def.headless) continue;
            const named = try a.relation(def.name);
            const id = if (a.findDelta(named)) |delta| delta.base else named;
            try a.annotateEntityParameters(if (entry.choice != null) a.head_parameters.items[id] else def.parameters, id);
        }
        // Query mode: the prelude defines a decision's saved values under its
        // name, keys first, with scalar key columns.
        for (a.skipped_decisions.items) |entry| {
            a.scope = entry.scope;
            const def = a.tree.fullDefinition(entry.node).?;
            const id = a.names.get(try a.headName(def.name)) orelse continue;
            try a.annotateEntityParameters(if (a.entityChoice(def)) a.head_parameters.items[id] else def.parameters, id);
        }
    }

    /// The first column of each of `count` head parameters of `id` (by
    /// its `layouts`), or null when the head does not fit its columns.
    fn paramColumns(a: *Analyzer, id: RelationId, count: usize) Allocator.Error!?[]const Param {
        if (a.layouts.get(id)) |layout| return if (layout.len == count) layout else null;
        if (a.columns.items[id].len != count) return null;
        const params = try a.scratch.alloc(Param, count);
        for (params, 0..) |*param, i| param.* = .{ .column = @intCast(i) };
        return params;
    }

    /// Query mode: fills `saved_decisions` from the decisions the prelude
    /// redefines as relations of their saved values.
    fn noteSavedDecisions(a: *Analyzer) Error!void {
        for (a.skipped_decisions.items) |entry| {
            a.scope = entry.scope;
            const def = a.tree.fullDefinition(entry.node).?;
            const id = a.names.get(try a.headName(def.name)) orelse continue;
            const params = (try a.paramColumns(id, def.parameters.len)) orelse continue;
            const logical = def.parameters.len - def.decisions.len;
            const keys = if (logical == 0) 0 else params[logical - 1].column + params[logical - 1].width;
            try a.saved_decisions.append(a.scratch, .{ .relation = id, .keys = keys });
            try a.noteHead(id, def.parameters);
        }
    }

    fn annotateEntityParameters(a: *Analyzer, parameters: []const Ast.Node.Index, id: RelationId) Error!void {
        const params = (try a.paramColumns(id, parameters.len)) orelse return;
        for (parameters, params) |marked, column| {
            const param = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
            if (a.tree.nodeTag(param) != .typed_binding or column.entity != no_entity) continue;
            const type_node = a.tree.nodeData(param).binding.value;
            const token = a.tree.nodeMainToken(type_node);
            const entity = a.findEntity(a.typeText(type_node)) orelse continue;
            const key = a.entities.items[entity];
            try a.unify(a.columns.items[id][column.column], a.columns.items[key.relation][key.key], token);
        }
    }

    /// The variable an argument or operand names, if it is one: `x`, `(x)`,
    /// or the `x` of `x else 0.0`.
    fn variableName(a: *const Analyzer, index: Ast.Node.Index) ?[]const u8 {
        const node = a.ungrouped(index);
        return switch (a.tree.nodeTag(node)) {
            .identifier => a.tree.tokenSlice(a.tree.nodeMainToken(node)),
            .defaulted => a.variableName(a.tree.nodeData(node).node_and_node[0]),
            else => null,
        };
    }

    /// A definition as `markSymbolicHeads` reads it. `parameters` are the
    /// head's variables when its columns can hold decision values (a `define`,
    /// not the keys of a `choose` or a requirement), else empty. `held` are the
    /// body's variables that hold decision values so far.
    const SymbolicBody = struct {
        relation: RelationId,
        parameters: []const ?[]const u8,
        calls: []const Call,
        /// The body's reads (`name[...]`): the relation and the name's token.
        reads: []const Read,
        equations: []const [2]Ast.Node.Index,
        held: std.ArrayList([]const u8) = .empty,

        const Call = struct { callee: RelationId, arguments: []const Ast.Node.Index };
        const Read = struct { callee: RelationId, token: Ast.TokenIndex };

        fn holds(body: *const SymbolicBody, name: []const u8) bool {
            for (body.held.items) |held| if (std.mem.eql(u8, held, name)) return true;
            return false;
        }
    };

    fn markHeld(a: *Analyzer, body: *SymbolicBody, name: []const u8) Allocator.Error!bool {
        if (std.mem.eql(u8, name, "_") or body.holds(name)) return false;
        try body.held.append(a.scratch, name);
        return true;
    }

    /// Fills `symbolic_heads` from syntax, before any body is lowered, so it
    /// does not depend on declaration order: the decision columns of a `choose`,
    /// an objective's value, and the `define` columns computed from those. In a
    /// body, a variable holds a decision value where
    /// - a call binds it at a marked column,
    /// - an equation relates it to a term that reads such a variable or
    ///   column (`t = 2.0 * x`, `t = sum { x for ... }`, `t = make[p]`), or
    /// - a call passes such a variable at an unmarked column, which only a
    ///   helper expanded at the call accepts, and passes it too.
    /// A head column is marked where a definition's parameter is such a
    /// variable. Marks only grow, to a fixed point; they cover what
    /// `decisions` infers from the lowered program (asserted there), and a
    /// mark too many only makes `reducerEquation` compare.
    fn markSymbolicHeads(a: *Analyzer) Error!void {
        const heads = try a.scratch.alloc([]bool, a.relations.items.len);
        for (heads, a.columns.items, a.relations.items) |*marks, columns, signature| {
            marks.* = try a.scratch.alloc(bool, columns.len);
            @memset(marks.*, false);
            if (signature.kind == .variable) @memset(marks.*[signature.key_count..], true);
        }
        // A chosen entity is represented by guarded data columns, but a
        // numeric field read from it can become a symbolic weighted sum.
        for (a.relations.items, heads) |signature, marks| if (signature.choice_bits != null) {
            @memset(marks[signature.key_columns.len..], true);
        };
        const Site = struct { token: Ast.TokenIndex, node: Ast.Node.Index };
        var call_sites: std.ArrayList(Site) = .empty;
        var equation_sites: std.ArrayList(Site) = .empty;
        var read_sites: std.ArrayList(Site) = .empty;
        for (a.tree.nodes.items(.tag), a.tree.nodes.items(.main_token), 0..) |tag, main_token, index| switch (tag) {
            .call => try call_sites.append(a.scratch, .{ .token = main_token, .node = @intCast(index) }),
            .read => try read_sites.append(a.scratch, .{ .token = main_token, .node = @intCast(index) }),
            .identifier => if (a.bare_reads[index]) try read_sites.append(a.scratch, .{ .token = main_token, .node = @intCast(index) }),
            .equal, .local_binding => try equation_sites.append(a.scratch, .{ .token = main_token, .node = @intCast(index) }),
            else => {},
        };
        // By token, so a body finds its sites by its tokens (`siteRange`):
        // a scan of every site per body would be quadratic in the program.
        for ([_]*std.ArrayList(Site){ &call_sites, &equation_sites, &read_sites }) |sites| {
            std.mem.sort(Site, sites.items, {}, struct {
                fn less(_: void, l: Site, r: Site) bool {
                    return l.token < r.token;
                }
            }.less);
        }
        var bodies: std.ArrayList(SymbolicBody) = try .initCapacity(a.scratch, a.declarations.items.len);
        for (a.declarations.items) |entry| {
            a.scope = entry.scope;
            const def = a.tree.fullDefinition(entry.node).?;
            if (def.headless) continue;
            const id = try a.relation(def.name);
            if (def.kind == .minimize_decl or def.kind == .maximize_decl) @memset(heads[id], true);
            const node = def.body orelse continue;
            const first = a.tree.firstToken(node);
            const last = a.tree.lastToken(node);
            var calls: std.ArrayList(SymbolicBody.Call) = .empty;
            for (siteRange(Site, call_sites.items, first, last)) |site| {
                const call = a.tree.fullCall(site.node).?;
                const callee = a.names.get(try a.resolveName(call.name)) orelse continue;
                if (callee >= heads.len) continue;
                const width = heads[callee].len;
                const arguments = call.arguments;
                if (arguments.len != width) continue;
                try calls.append(a.scratch, .{ .callee = callee, .arguments = arguments });
            }
            var reads: std.ArrayList(SymbolicBody.Read) = .empty;
            for (siteRange(Site, read_sites.items, first, last)) |site| {
                const callee = a.names.get(try a.resolveName(a.readOf(site.node).?.name)) orelse continue;
                if (callee < heads.len) try reads.append(a.scratch, .{ .callee = callee, .token = site.token });
            }
            var equations: std.ArrayList([2]Ast.Node.Index) = .empty;
            for (siteRange(Site, equation_sites.items, first, last)) |site| {
                const data = a.tree.nodeData(site.node);
                if (data == .binding) {
                    const binding = data.binding;
                    if (a.tree.listItems(binding.name)) |names| {
                        for (names) |name| try equations.append(a.scratch, .{ name, binding.value });
                    } else try equations.append(a.scratch, .{ binding.name, binding.value });
                } else try equations.append(a.scratch, data.node_and_node);
            }
            const keyed = def.kind == .choose_decl or def.kind == .require_decl or def.kind == .expect_decl;
            const parameters = try a.scratch.alloc(?[]const u8, if (keyed or def.parameters.len != heads[id].len) 0 else def.parameters.len);
            for (parameters, def.parameters[0..parameters.len]) |*name, marked| {
                const param = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
                name.* = switch (a.tree.nodeTag(param)) {
                    .typed_binding => a.tree.tokenSlice(a.tree.nodeMainToken(a.tree.nodeData(param).binding.name)),
                    .identifier => a.tree.tokenSlice(a.tree.nodeMainToken(param)),
                    else => null,
                };
            }
            bodies.appendAssumeCapacity(.{ .relation = id, .parameters = parameters, .calls = calls.items, .reads = reads.items, .equations = equations.items });
        }
        var helpers = false;
        while (true) {
            var changed = false;
            for (bodies.items) |*body| {
                var grew = true;
                while (grew) {
                    grew = false;
                    for (body.calls) |call| {
                        const marks = heads[call.callee];
                        var passes = false;
                        for (call.arguments, marks) |argument, mark| {
                            const name = a.variableName(argument) orelse continue;
                            if (mark) {
                                if (try a.markHeld(body, name)) grew = true;
                            } else if (body.holds(name)) passes = true;
                        }
                        if (!helpers or !passes) continue;
                        for (call.arguments) |argument| {
                            if (try a.markHeld(body, a.variableName(argument) orelse continue)) grew = true;
                        }
                    }
                    for (body.equations) |sides| for ([_]usize{ 0, 1 }) |side| {
                        if (!a.readsHeld(body, heads, sides[side])) continue;
                        if (try a.markOperands(body, sides[1 - side])) grew = true;
                    };
                }
                if (body.parameters.len == 0) continue;
                for (body.parameters, heads[body.relation]) |parameter, *mark| {
                    if (mark.* or !body.holds(parameter orelse continue)) continue;
                    mark.* = true;
                    changed = true;
                }
            }
            // Helpers last: by then a column still unmarked is one no
            // definition computes from decisions.
            if (changed) continue;
            if (helpers) break;
            helpers = true;
        }
        a.symbolic_heads = heads;
    }

    /// The declaration holding `node`: the first at or after it.
    fn declarationOf(a: *const Analyzer, node: Ast.Node.Index) ?Declaration {
        const entries = a.declarations.items;
        var low: usize = 0;
        var high: usize = entries.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (entries[mid].node < node) low = mid + 1 else high = mid;
        }
        return if (low < entries.len) entries[low] else null;
    }

    /// The nodes whose main token is from `first` to `last`, by token.
    fn nodesBetween(a: *const Analyzer, first: Ast.TokenIndex, last: Ast.TokenIndex) []const Ast.Node.Index {
        const tokens = a.tree.nodes.items(.main_token);
        const nodes = a.nodes_by_token;
        var low: usize = 0;
        var high: usize = nodes.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (tokens[nodes[mid]] < first) low = mid + 1 else high = mid;
        }
        var end = low;
        high = nodes.len;
        while (end < high) {
            const mid = end + (high - end) / 2;
            if (tokens[nodes[mid]] <= last) end = mid + 1 else high = mid;
        }
        return nodes[low..end];
    }

    /// The sites of `sites` (ordered by `token`) from token `first` to
    /// `last`.
    fn siteRange(comptime Site: type, sites: []const Site, first: Ast.TokenIndex, last: Ast.TokenIndex) []const Site {
        var low: usize = 0;
        var high: usize = sites.len;
        while (low < high) {
            const mid = low + (high - low) / 2;
            if (sites[mid].token < first) low = mid + 1 else high = mid;
        }
        var end = low;
        while (end < sites.len and sites[end].token <= last) end += 1;
        return sites[low..end];
    }

    /// Whether the term `index` reads a variable of `body.held` or a
    /// column marked in `heads` (`make[p]`), in a reducer too.
    fn readsHeld(a: *const Analyzer, body: *const SymbolicBody, heads: []const []const bool, index: Ast.Node.Index) bool {
        const first = a.tree.firstToken(index);
        const last = a.tree.lastToken(index);
        for (body.reads) |read| {
            if (read.token < first or read.token > last) continue;
            if (std.mem.indexOfScalar(bool, heads[read.callee], true) != null) return true;
        }
        if (body.held.items.len == 0) return false;
        for (first..last + 1) |token| {
            if (a.tree.tokenTag(@intCast(token)) == .identifier and body.holds(a.tree.tokenSlice(@intCast(token)))) return true;
        }
        return false;
    }

    /// Adds the variables the term `index` computes with to `body.held`:
    /// its identifiers outside reducers and outside the brackets of a read
    /// (keys are data), other than names of relations, the entity of a field
    /// read (`j.cpu` is data) and the field.
    fn markOperands(a: *Analyzer, body: *SymbolicBody, index: Ast.Node.Index) Allocator.Error!bool {
        if (a.tree.nodeTag(index) == .identifier and a.tree.nodeData(index) == .node) return a.markHeld(body, a.tree.tokenSlice(a.tree.nodeMainToken(index)));
        var grew = false;
        var depth: usize = 0;
        const last = a.tree.lastToken(index);
        for (a.tree.firstToken(index)..last + 1) |i| {
            const token: Ast.TokenIndex = @intCast(i);
            switch (a.tree.tokenTag(token)) {
                .brace_open, .bracket_open => depth += 1,
                .brace_close, .bracket_close => depth -= 1,
                .identifier => {
                    if (depth != 0) continue;
                    if (token > 0 and (a.tree.tokenTag(token - 1) == .period or a.tree.tokenTag(token - 1) == .double_colon)) continue;
                    if (token < last) switch (a.tree.tokenTag(token + 1)) {
                        .period, .brace_open, .bracket_open, .double_colon => continue,
                        else => {},
                    };
                    if (try a.markHeld(body, a.tree.tokenSlice(token))) grew = true;
                },
                else => {},
            }
        }
        return grew;
    }

    /// Whether the body being lowered passes the variable `name` to a call
    /// at a column that holds decision values (`symbolic_heads`): the call
    /// binds it, so `name = sum { ... }` compares the two and does not define
    /// `name`. Names are unique along a scope chain (no shadowing); a
    /// same-named variable of a sibling scope only costs the comparison.
    fn boundSymbolically(a: *Analyzer, name: []const u8) Error!bool {
        const tags = a.tree.nodes.items(.tag);
        for (a.nodesBetween(a.body_tokens[0], a.body_tokens[1])) |index| {
            if (tags[index] != .call) continue;
            const call = a.tree.fullCall(index).?;
            const id = a.names.get(try a.resolveName(call.name)) orelse continue;
            if (id >= a.symbolic_heads.len) continue;
            const marks = a.symbolic_heads[id];
            const arguments = call.arguments;
            if (marks.len != arguments.len) continue;
            for (arguments, marks) |argument, symbolic| {
                if (!symbolic or a.tree.nodeTag(argument) != .identifier) continue;
                if (std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(argument)), name)) return true;
            }
        }
        return false;
    }

    /// `x = sum { ... }` with `x` a variable the reducer does not read and a
    /// data value: the reducer defines `x` itself, as an aggregate result.
    /// Wherever something else binds `x`, the planner then joins on it, which
    /// for data is the same as comparing. Null otherwise: a reducer that reads
    /// decisions, or an `x` a call binds to a decision value
    /// (`boundSymbolically`), would join on a decision value, which selects no
    /// row. The equation is then an ordinary one, and `Core` decides whether
    /// it defines `x` or compares (`forall m, d where demand(m, d) { sum {
    /// ... } = d }` compares).
    fn reducerEquation(a: *Analyzer, n: Ast.Node, negative: bool) Error!?Ref {
        const operands = n.data.node_and_node;
        for ([_]usize{ 0, 1 }) |side| {
            const target = a.ungrouped(operands[side]);
            const other = a.ungrouped(operands[1 - side]);
            if (a.tree.nodeTag(target) != .reducer or a.tree.nodeTag(other) != .identifier or a.tree.nodeData(other) == .node) continue;
            const name = a.tree.tokenSlice(a.tree.nodeMainToken(other));
            if (std.mem.eql(u8, name, "_") or a.decisionOperand(other) != null) continue;
            const variable = a.lookup(name) orelse continue;
            const first = a.tree.nodeMainToken(target);
            const reads = for (first..a.tree.lastToken(target) + 1) |token| {
                if (a.tree.tokenTag(@intCast(token)) == .identifier and std.mem.eql(u8, a.tree.tokenSlice(@intCast(token)), name)) break true;
            } else false;
            if (reads) continue;
            if (a.readsDecisionValues(target) or try a.boundSymbolically(name)) continue;
            return try a.lowerReducer(target, variable, negative);
        }
        return null;
    }

    fn ungrouped(a: *const Analyzer, index: Ast.Node.Index) Ast.Node.Index {
        var current = index;
        while (a.tree.nodeTag(current) == .grouped) current = a.tree.nodeData(current).node;
        return current;
    }

    /// The innermost variable in scope named `name`.
    fn lookup(a: *const Analyzer, name: []const u8) ?Ref {
        const binding = a.lookupBinding(name) orelse return null;
        return if (binding.local == null and binding.domain_source == null) binding.ref else null;
    }

    /// How `lowerRelationCall` reads a defaulted argument (`v else d`):
    /// `.value` passes `v`; `.witness` passes a fresh variable, for the
    /// test whether the call has a row for its other arguments.
    const CallMode = enum { value, witness };

    /// The call `call` (of a relation, not a builtin) at `token`. Arguments
    /// that are neither variables nor constants (and `_`) become temporaries
    /// quantified around the call.
    fn lowerRelationCall(a: *Analyzer, token: Ast.TokenIndex, call: Ast.full.Call, negative: bool, mode: CallMode) Error!Ref {
        const id = try a.referencedRelation(call.name);
        const cols = a.columns.items[id];
        const arguments = try a.alignArguments(id, call.arguments, token);
        try a.checkArity(cols.len, arguments.len, token);
        const args = try a.gpa.alloc(Ref, cols.len);
        var computed: std.ArrayList(Ref) = .empty;
        var temporaries: std.ArrayList(Ref) = .empty;
        var column: usize = 0;
        while (column < cols.len) : (column += 1) {
            const argument = arguments[column];
            const col = cols[column];
            const ref = &args[column];
            if (a.compositeOf(argument)) |_| {
                // One argument, a key of an entity with a composite key,
                // fills its columns.
                const key = try a.lowerComposite(argument);
                for (key.parts, cols[column..][0..key.parts.len], args[column..][0..key.parts.len]) |part, ty, *dest| {
                    try a.unify(ty, a.inst_types.items[part].?, a.tree.firstToken(argument));
                    dest.* = part;
                }
                column += key.parts.len - 1;
                continue;
            }
            var arg = argument;
            if (a.tree.nodeTag(arg) == .defaulted) {
                const else_token = a.tree.nodeMainToken(arg);
                if (mode == .witness) {
                    ref.* = try a.emit(else_token, .{ .variable = "_" }, col);
                    try temporaries.append(a.gpa, ref.*);
                    continue;
                }
                arg = a.tree.nodeData(arg).node_and_node[0];
                if (a.tree.nodeTag(arg) != .identifier or a.isAnything(arg))
                    return a.fail(.invalid_literal, else_token, "`orelse` gives a variable a value when the call has no row; write a variable before it, e.g. `cost(l, c orelse 0.0)`", .{});
            }
            if (try a.anonymous(arg, col)) |fresh| {
                ref.* = fresh;
                try temporaries.append(a.gpa, fresh);
                continue;
            }
            ref.* = try a.lowerTerm(arg);
            try a.unifyColumn(id, column, a.inst_types.items[ref.*].?, a.tree.nodeMainToken(arg));
            if (!a.isVariable(ref.*) and a.instructions.items[ref.*].data != .constant) {
                const expression = ref.*;
                ref.* = try a.emit(token, .{ .variable = "$arithmetic" }, col);
                try temporaries.append(a.gpa, ref.*);
                try computed.append(a.scratch, try a.emit(token, .{ .equal = .{ .lhs = ref.*, .rhs = expression } }, null));
            }
        }
        var result = try a.rowCall(id, args, negative, token);
        for (computed.items) |comparison_ref|
            result = try a.emit(token, .{ .logical_and = .{ .lhs = result, .rhs = comparison_ref } }, null);
        return if (temporaries.items.len == 0) result else a.emit(token, .{ .exists = .{ .variables = temporaries.items, .body = result } }, null);
    }

    fn selection(a: *const Analyzer, id: RelationId) ?RelationId {
        return if (id < a.selections.len) a.selections[id] else null;
    }

    fn findSelections(a: *Analyzer) Error!void {
        if (a.choices.items.len == 0) return;
        a.selections = try a.scratch.alloc(?RelationId, a.relations.items.len);
        for (a.relations.items, a.selections) |signature, *bits| bits.* = signature.choice_bits;
        const seen = try a.scratch.alloc(bool, a.selections.len);
        @memset(seen, false);
        const forwards = try a.scratch.alloc(?RelationId, a.selections.len);
        @memset(forwards, null);
        for (a.declarations.items) |entry| {
            const def = a.tree.fullDefinition(entry.node).?;
            if (def.kind != .definition) continue;
            a.scope = entry.scope;
            const id = try a.relation(def.name);
            if (seen[id]) {
                // A union is not a transparent forwarding definition.
                forwards[id] = null;
                continue;
            }
            seen[id] = true;
            if (a.selection(id) != null or a.findDelta(id) != null or def.headless) continue;
            const body = a.ungrouped(def.body orelse continue);
            const args = try a.scratch.alloc(Ast.Node.Index, def.parameters.len);
            const target = if (a.tree.fullCall(body)) |call| blk: {
                if (args.len != call.arguments.len) continue;
                @memcpy(args, call.arguments);
                break :blk call.name;
            } else if (a.tree.nodeTag(body) == .equal) blk: {
                // `define f(j in Job) -> Machine { assigned[j] }` and
                // `define f(j: Job, m: Machine) { assigned[j] = m }`.
                const pair = a.tree.nodeData(body).node_and_node;
                const side: usize = if (a.isRead(pair[0])) 0 else 1;
                const read = a.readOf(pair[side]) orelse continue;
                if (args.len != read.arguments.len + 1) continue;
                @memcpy(args[0..read.arguments.len], read.arguments);
                args[args.len - 1] = pair[1 - side];
                break :blk read.name;
            } else continue;
            const callee = a.names.get(try a.resolveName(target)) orelse continue;
            if (a.columns.items[id].len != a.columns.items[callee].len) continue;
            for (args, def.parameters) |arg, marked| {
                const p = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
                const variable = if (a.tree.nodeTag(p) == .typed_binding) a.tree.nodeData(p).binding.name else p;
                if (variable == arg) continue;
                if (a.tree.nodeTag(arg) != .identifier or !std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(variable)), a.tree.tokenSlice(a.tree.nodeMainToken(arg)))) break;
            } else forwards[id] = callee;
        }
        var changed = true;
        while (changed) {
            changed = false;
            for (forwards, a.selections) |target, *bits| {
                if (bits.* != null) continue;
                bits.* = a.selection(target orelse continue) orelse continue;
                changed = true;
            }
        }
    }

    /// A chosen row is a candidate whose bit is set. In a solution the
    /// public view is ordinary data; during grounding keep the comparison
    /// in its consumer, where it can become a constraint or a sum weight.
    fn rowCall(a: *Analyzer, id: RelationId, args: []const Ref, negative: bool, token: Ast.TokenIndex) Error!Ref {
        if (a.selection(id)) |bits| {
            const ty = a.columns.items[bits][args.len];
            const one = try a.emit(token, .{ .constant = .{ .f64 = 1 } }, ty);
            const all = try a.gpa.alloc(Ref, args.len + 1);
            @memcpy(all[0..args.len], args);
            all[args.len] = one;
            try a.dependency(bits, negative, token);
            const ref = try a.emit(token, .{ .call = .{ .relation = bits, .arguments = all } }, null);
            a.instructions.items[ref].choice_test = true;
            return ref;
        }
        try a.dependency(id, negative, token);
        return a.emit(token, .{ .call = .{ .relation = id, .arguments = args } }, null);
    }

    /// The argument of each column of `id` for the arguments `nodes` of a
    /// call: a key of an entity with a composite key stands at the first of
    /// its columns (the others repeat it), and `_` can match a whole key
    /// when there are fewer arguments than columns. A
    /// key must stand where the relation holds keys of its entity. In
    /// `scratch`; `nodes` itself when every argument is one column.
    fn alignArguments(a: *Analyzer, id: RelationId, nodes: []const Ast.Node.Index, token: Ast.TokenIndex) Error![]const Ast.Node.Index {
        const width = a.columns.items[id].len;
        var composite = false;
        for (nodes) |node| composite = composite or a.compositeOf(node) != null;
        const groups = a.groupsOf(id);
        if (!composite and (groups.len == 0 or nodes.len == width)) return nodes;
        var used: usize = 0;
        for (nodes) |node| {
            used += if (a.compositeOf(node)) |entity| a.entities.items[entity].width else 1;
        }
        if (used > width) return a.fail(.arity_mismatch, token, "'{s}' has {d} columns; these arguments fill {d}", .{ a.relations.items[id].name, width, used });
        var missing = width - used;
        var aligned: std.ArrayList(Ast.Node.Index) = .empty;
        for (nodes) |node| {
            const column = aligned.items.len;
            if (a.compositeOf(node)) |entity| {
                const group = for (groups) |g| {
                    if (g.column == column) break g;
                } else null;
                if (group == null or group.?.entity != entity) {
                    const failure = a.fail(.type_mismatch, a.tree.firstToken(node), "this argument is a key of {s}, but column {d} of '{s}' does not hold keys of {s}", .{ a.entities.items[entity].name, column + 1, a.relations.items[id].name, a.entities.items[entity].name });
                    if (group) |g| if (failure == error.AnalysisFailed) {
                        a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "It holds keys of {s}.", .{a.entities.items[g.entity].name});
                    };
                    return failure;
                }
                try aligned.appendNTimes(a.scratch, node, a.entities.items[entity].width);
                continue;
            }
            const group_width: usize = for (groups) |g| {
                if (g.column == column) break a.entities.items[g.entity].width;
            } else 1;
            if (a.isAnything(node) and group_width > 1 and missing >= group_width - 1) {
                try aligned.appendNTimes(a.scratch, node, group_width);
                missing -= group_width - 1;
                continue;
            }
            try aligned.append(a.scratch, node);
        }
        if (aligned.items.len != width) {
            const failure = a.fail(.arity_mismatch, token, "'{s}' has {d} columns; these arguments fill {d}", .{ a.relations.items[id].name, width, aligned.items.len });
            if (failure == error.AnalysisFailed) {
                const e = a.entities.items[groups[0].entity];
                a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "A key of {s} fills {d} columns. A variable holds one when its head states it (`x: {s}`) or `in` ranges it over keys of {s} (`exists x in {s}`, `forall (x, y) in {s}`).", .{ e.name, e.width, e.name, e.name, e.name, a.relations.items[id].name });
            }
            return failure;
        }
        return aligned.items;
    }

    /// Where relation `id` holds keys of entities with composite keys: its
    /// parameters of them, and an entity's own key.
    fn groupsOf(a: *Analyzer, id: RelationId) []const Param {
        const target = a.describedBy(id);
        if (a.entityOf(target)) |entity| {
            if (!a.entities.items[entity].composite()) return &.{};
            const e = a.entities.items[entity];
            const groups = a.scratch.alloc(Param, 1) catch return &.{};
            groups[0] = .{ .column = e.key, .width = e.width, .entity = entity };
            return groups;
        }
        const layout = a.layouts.get(target) orelse return &.{};
        var groups: std.ArrayList(Param) = .empty;
        for (layout) |param| if (param.entity != no_entity) groups.append(a.scratch, param) catch return &.{};
        return groups.items;
    }

    /// Unifies column `column` of `id` with the type `argument` of the term
    /// at `token` that fills it. Where the column is one of several that a
    /// key of an entity fills (a parameter `f: E`, or the entity's own
    /// key), a scalar argument stands for one key column, and a mismatch
    /// names that column and lists the key's columns.
    fn unifyColumn(a: *Analyzer, id: RelationId, column: usize, argument: TypeVar, token: Ast.TokenIndex) Error!void {
        const column_mask = a.cells.items[a.root(a.columns.items[id][column])].mask;
        const argument_mask = a.cells.items[a.root(argument)].mask;
        a.unify(a.columns.items[id][column], argument, token) catch |err| {
            if (err != error.AnalysisFailed) return err;
            const diagnostic = &a.diagnostics.items[a.diagnostics.items.len - 1];
            if (diagnostic.tag != .type_mismatch or diagnostic.help != null) return err;
            const group = for (a.groupsOf(id)) |g| {
                if (column >= g.column and column < g.column + g.width) break g;
            } else return err;
            const name = a.relations.items[id].name;
            const column_name = a.columnName(id, column) orelse "?";
            const entity_name = a.entities.items[group.entity].name;
            if (column_mask & argument_mask == 0) {
                var column_type: [maskNameCapacity]u8 = undefined;
                var argument_type: [maskNameCapacity]u8 = undefined;
                diagnostic.message = try std.fmt.allocPrint(a.gpa, "column {d} of '{s}' is {s}, a {s} key column of {s}, and this is a {s}", .{ column + 1, name, column_name, maskName(&column_type, column_mask), entity_name, maskName(&argument_type, argument_mask) });
            } else {
                diagnostic.message = try std.fmt.allocPrint(a.gpa, "column {d} of '{s}' is {s}, a key column of {s}: {s}", .{ column + 1, name, column_name, entity_name, diagnostic.message });
            }
            diagnostic.help = try a.compositeHelp(id, group);
            return err;
        };
    }

    /// Help for a term that fills the key columns `group` of `id` one by
    /// one: those columns, in order, and how to pass a key whole.
    fn compositeHelp(a: *Analyzer, id: RelationId, group: Param) Error![]const u8 {
        const e = a.entities.items[group.entity];
        const fields = a.entityFields(a.entityOf(e.relation).?)[e.key..][0..e.width];
        var columns: std.Io.Writer.Allocating = .init(a.scratch);
        for (fields, 0..) |field, i| {
            var type_name: [maskNameCapacity]u8 = undefined;
            const mask = a.cells.items[a.root(a.columns.items[e.relation][e.key + i])].mask;
            columns.writer.print("{s}{s}: {s}", .{ if (i == 0) "" else ", ", field, maskName(&type_name, mask) }) catch return error.OutOfMemory;
        }
        if (a.entityOf(a.describedBy(id)) != null)
            return std.fmt.allocPrint(a.gpa, "The key of {s} fills {d} columns, in this order: {s}.", .{ e.name, e.width, columns.written() });
        const parameter = a.columnName(id, group.column) orelse "?";
        const end = std.mem.indexOfScalar(u8, parameter, '.') orelse parameter.len;
        return std.fmt.allocPrint(a.gpa, "'{s}' is a key of {s}, and fills {d} columns, in this order: {s}. Pass one key of {s} (a variable ranged with `x in {s}`, or a parameter `x: {s}`), or give each key column.", .{ parameter[0..end], e.name, e.width, columns.written(), e.name, e.name, e.name });
    }

    /// A call with defaulted arguments, `r(k, v else d)`, is
    /// `r(k, v) or (not r(k, _) and v = d)`: the call's values where it has a
    /// row for `k`, else the defaults. As for a reducer's `orelse`, the core
    /// and the planner see only constructs they already have; the other
    /// arguments must be bound around the call, as under `not`.
    fn lowerDefaultedCall(a: *Analyzer, token: Ast.TokenIndex, call: Ast.full.Call, negative: bool) Error!Ref {
        // The ordinary arguments are repeated under negation in the witness.
        const old = a.bounds_forbidden;
        a.bounds_forbidden = true;
        defer a.bounds_forbidden = old;
        const some = try a.lowerRelationCall(token, call, negative, .value);
        const witness = try a.lowerRelationCall(token, call, !negative, .witness);
        a.bounds_forbidden = old;
        var empty = try a.emit(token, .{ .logical_not = witness }, null);
        for (call.arguments) |arg| {
            if (a.tree.nodeTag(arg) != .defaulted) continue;
            const pair = a.tree.nodeData(arg).node_and_node;
            const else_token = a.tree.nodeMainToken(arg);
            const value = try a.lowerTerm(pair[0]);
            const base = a.enterPending();
            defer a.pending_base = base;
            const mark = a.pending_base;
            const default = try a.lowerTerm(pair[1]);
            empty = try a.guardedValue(else_token, empty, value, default, mark);
        }
        return a.emit(token, .{ .logical_or = .{ .lhs = some, .rhs = empty } }, null);
    }

    /// An inline keyed definition `(groups, keys) -> (value, criterion)`.
    /// The keys are exactly the `for` bindings. Extra locals implement the
    /// projection (reads, lets, nested aggregates), never row identity.
    /// All slices belong to AIR. No intermediate table is required.
    const Contribution = struct {
        groups: []const Ref,
        keys: []const Ref,
        locals: []const Ref,
        input: Ref,
        exact: bool,
        value: ?Ref,
        criterion: ?Ref,
    };

    fn projectionTerms(a: *const Analyzer, r: @FieldType(Ast.Node.Data, "reducer")) []const Ast.Node.Index {
        const value = if (a.tree.nodeTag(r.value) == .block) a.tree.nodeData(r.value).block.body else r.value;
        return a.tree.listItems(value).?;
    }

    /// Inline domains need their widths before their locals are lowered.
    /// Follow aliases back to the key, read or cast that supplies the width.
    fn projectionSource(a: *const Analyzer, r: @FieldType(Ast.Node.Data, "reducer"), term: Ast.Node.Index) Ast.Node.Index {
        var value = a.ungrouped(term);
        if (a.tree.nodeTag(r.value) != .block) return value;
        var items = a.tree.span(a.tree.nodeData(r.value).block.items);
        while (items.len != 0 and a.tree.nodeTag(value) == .identifier) {
            const b = a.tree.nodeData(items[items.len - 1]).binding;
            items = items[0 .. items.len - 1];
            const name = if (a.tree.nodeTag(b.name) == .typed_binding) a.tree.nodeData(b.name).binding.name else b.name;
            if (a.tree.nodeTag(name) == .identifier and std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(name)), a.tree.tokenSlice(a.tree.nodeMainToken(value))))
                value = a.ungrouped(b.value);
        }
        return value;
    }

    fn projectionDomain(a: *const Analyzer, r: @FieldType(Ast.Node.Data, "reducer")) ?Ast.Node.Index {
        const names = a.tree.listItems(r.variables).?;
        // Multiple domains already annotate their individual variables.
        return if (r.body == 0 or a.tree.nodeData(names[0]) == .binding) null else switch (a.tree.nodeTag(r.body)) {
            .range_binding => a.tree.nodeData(r.body).node_and_node[1],
            .logical_and => blk: {
                const first = a.tree.nodeData(r.body).node_and_node[0];
                break :blk if (a.tree.nodeTag(first) == .range_binding) a.tree.nodeData(first).node_and_node[1] else null;
            },
            else => null,
        };
    }

    fn projectionBinders(a: *Analyzer, r: @FieldType(Ast.Node.Data, "reducer")) Error![]Ref {
        return a.declareBinders(a.tree.listItems(r.variables).?, a.projectionDomain(r), a.bindings.items.len);
    }

    /// Only one selection can be multiplied into an affine contribution.
    /// Leave other filters relational: they may be used only after solving.
    fn selectionCount(a: *const Analyzer, ref: Ref) usize {
        const inst = a.instructions.items[ref];
        return switch (inst.data) {
            .logical_and => |pair| a.selectionCount(pair.lhs) + a.selectionCount(pair.rhs),
            .exists => |q| a.selectionCount(q.body),
            else => @intFromBool(inst.choice_test),
        };
    }

    /// In a positive conjunct of a sum, a choice test filters candidates
    /// by data and weights each surviving contribution by the selected bit.
    /// Lift read witnesses into the reduction; user quantifiers, negation and
    /// disjunction keep their original semantics and eligibility checks.
    fn weightSelection(a: *Analyzer, ref: Ref, locals: *std.ArrayList(Ref)) Error!?Ref {
        const inst = a.instructions.items[ref];
        switch (inst.data) {
            .logical_and => |pair| {
                const left = try a.weightSelection(pair.lhs, locals);
                const right = try a.weightSelection(pair.rhs, locals);
                assert(left == null or right == null);
                return left orelse right;
            },
            .exists => |q| {
                for (q.variables) |v| {
                    const data = a.instructions.items[v].data;
                    if (data != .variable or !(std.mem.eql(u8, data.variable, "$read") or std.mem.eql(u8, data.variable, "_"))) return null;
                }
                const weight = try a.weightSelection(q.body, locals) orelse return null;
                try locals.appendSlice(a.gpa, q.variables);
                a.instructions.items[ref] = a.instructions.items[q.body];
                return weight;
            },
            .call => |call| if (inst.choice_test) {
                const weight = call.arguments[call.arguments.len - 1];
                a.instructions.items[weight].data = .{ .variable = "$selected" };
                try locals.append(a.gpa, weight);
                return weight;
            },
            else => {},
        }
        return null;
    }

    // `for p in Product where active`: establish the entity of p before
    // checking `let active = p.stock > 0`, then use it in the filter.
    fn projectionFilter(a: *Analyzer, node: Ast.Node.Index, r: @FieldType(Ast.Node.Data, "reducer"), negative: bool) Error!?Ref {
        if (r.value == 0 or a.tree.nodeTag(r.value) != .block) {
            const predicate = if (node != 0) try a.lowerPredicate(node, negative) else null;
            if (r.value != 0) try a.typeReadKeys(r.value);
            return predicate;
        }
        var domain: ?Ref = null;
        var filter = node;
        if (node != 0) {
            const n = a.tree.node(node);
            if (n.tag == .logical_and and a.tree.tokenTag(n.main_token) == .keyword_in) {
                const lhs = try a.lowerPredicate(n.data.node_and_node[0], negative);
                const rhs = (try a.projectionFilter(n.data.node_and_node[1], r, negative)).?;
                return try a.emit(n.main_token, .{ .logical_and = .{ .lhs = lhs, .rhs = rhs } }, null);
            }
            if (n.tag == .range_binding) {
                const lhs = n.data.node_and_node[0];
                if (a.tree.nodeTag(lhs) == .variables or std.mem.indexOfScalar(Ast.Node.Index, a.tree.listItems(r.variables).?, lhs) != null) {
                    domain = try a.lowerPredicate(node, negative);
                    filter = 0;
                }
            }
        }
        try a.typeReadKeys(r.value);
        try a.lowerLocals(a.tree.nodeData(r.value).block.items);
        return if (filter == 0) domain else try a.lowerPredicate(filter, negative);
    }

    /// Both kinds of projection join the binder with reads of the projected
    /// expressions. Read results are private witnesses, never iteration keys.
    fn projectionRows(a: *Analyzer, r: @FieldType(Ast.Node.Data, "reducer"), keys: []const Ref, binder: ?Ref, mark: usize) Error!struct { input: Ref, locals: std.ArrayList(Ref) } {
        const pending = a.pending.items[mark..];
        var width = keys.len;
        for (pending) |item| width += 1 + item.extra.len;
        var locals: std.ArrayList(Ref) = try .initCapacity(a.gpa, width);
        locals.appendSliceAssumeCapacity(keys);
        var projection: ?Ref = null;
        for (pending) |item| {
            locals.appendAssumeCapacity(item.result);
            locals.appendSliceAssumeCapacity(item.extra);
            projection = if (projection) |lhs| try a.emit(item.token, .{ .logical_and = .{ .lhs = lhs, .rhs = item.formula } }, null) else item.formula;
        }
        const input = if (binder) |lhs| if (projection) |rhs|
            try a.emit(a.tree.nodeMainToken(r.variables), .{ .logical_and = .{ .lhs = lhs, .rhs = rhs } }, null)
        else
            lhs else projection orelse return a.unranged(r);
        return .{ .input = input, .locals = locals };
    }

    fn lowerContribution(a: *Analyzer, r: @FieldType(Ast.Node.Data, "reducer"), value_node: Ast.Node.Index, criterion_node: Ast.Node.Index, negative: bool, sum: bool) Error!Contribution {
        const top = a.bindings.items.len;
        defer a.bindings.shrinkRetainingCapacity(top);
        const keys = try a.projectionBinders(r);
        const base = a.enterPending();
        defer a.pending_base = base;
        const mark = a.pending_base;
        defer a.pending.shrinkRetainingCapacity(mark);
        const binder = try a.projectionFilter(r.body, r, negative);
        var value: ?Ref = if (value_node != 0) try a.lowerTerm(value_node) else null;
        const criterion = if (criterion_node != 0) try a.lowerTerm(criterion_node) else null;
        const rows = try a.projectionRows(r, keys, binder, mark);
        const input = rows.input;
        var locals = rows.locals;
        if (sum and a.choices.items.len != 0) if (binder) |filter| {
            const mask = a.cells.items[a.root(a.inst_types.items[value.?].?)].mask;
            if (mask & bit(.f64) != 0 and a.selectionCount(filter) == 1) if (try a.weightSelection(filter, &locals)) |weight| {
                const token = a.tree.nodeMainToken(value_node);
                const ty = a.inst_types.items[weight].?;
                try a.unify(ty, a.inst_types.items[value.?].?, token);
                value = try a.emit(token, .{ .multiply = .{ .lhs = value.?, .rhs = weight } }, ty);
            };
        };
        // With no relational projection the binder itself is the input.
        // Scalar operations report undefined results at evaluation time.
        const exact = binder != null and a.mayDrop(mark) and try a.rangesAll(binder.?, keys);
        const used = try RefMask.init(a.scratch, a.definition_start, @intCast(a.instructions.items.len));
        defer used.deinit(a.scratch);
        try a.freeVariables(input, used);
        if (value) |v| try a.freeVariables(v, used);
        if (criterion) |c| try a.freeVariables(c, used);
        for (locals.items) |local| used.set(local, false);
        var groups: std.ArrayList(Ref) = .empty;
        var refs = used.bits.iterator(.{});
        while (refs.next()) |offset| try groups.append(a.gpa, used.start + @as(Ref, @intCast(offset)));
        return .{ .groups = groups.items, .keys = keys, .locals = locals.items, .input = input, .exact = exact, .value = value, .criterion = criterion };
    }

    /// A decision value bound in the binder is determined by its data
    /// keys. It can be used in the value, but cannot identify a missing row.
    fn decisionBinding(a: *Analyzer, binder: Ref, key: Ref) bool {
        switch (a.instructions.items[binder].data) {
            .logical_and => |pair| return a.decisionBinding(pair.lhs, key) or a.decisionBinding(pair.rhs, key),
            .exists => |q| return a.decisionBinding(q.body, key),
            .call => |call| {
                if (call.relation >= a.symbolic_heads.len) return false;
                const marks = a.symbolic_heads[call.relation];
                if (marks.len != call.arguments.len) return false;
                for (call.arguments, marks) |arg, symbolic| if (arg == key and symbolic) return true;
            },
            else => {},
        }
        return false;
    }

    fn declareCoverage(a: *Analyzer, rows: Contribution, token: Ast.TokenIndex) Error!*const Coverage {
        const id: RelationId = @intCast(a.relations.items.len);
        var columns: std.ArrayList(TypeVar) = try .initCapacity(a.scratch, rows.groups.len + rows.keys.len);
        for (rows.groups) |group| columns.appendAssumeCapacity(a.inst_types.items[group].?);
        const binder = a.instructions.items[rows.input].data.logical_and.lhs;
        var positions: std.ArrayList(usize) = try .initCapacity(a.scratch, rows.keys.len);
        for (rows.keys, 0..) |key, i| {
            if (a.decisionBinding(binder, key)) continue;
            positions.appendAssumeCapacity(i);
            columns.appendAssumeCapacity(a.inst_types.items[key].?);
        }
        const name = try std.fmt.allocPrint(a.gpa, "{s}$contribution{d}", .{ a.relations.items[a.current_relation].name, id });
        try a.columns.append(a.scratch, columns.items);
        try a.relations.append(a.gpa, .{ .name = name, .columns = &.{} });
        a.has_coverage = true;
        // Keep site metadata out of the instruction union. Bound expansion
        // can share it: positions in the key list survive variable renaming.
        const site = try a.gpa.create(Coverage);
        site.* = .{ .report = id, .keys = rows.keys.len, .positions = try a.gpa.dupe(usize, positions.items), .token = token };
        return site;
    }

    /// Lower the reducer `index` (`sum { value for xs where body else default }`)
    /// to a `reduce` over the assignments of `xs` that satisfy `body`. Its
    /// groups are the variables bound outside it that it reads. With `into`,
    /// the reducer defines that variable and the formula is returned;
    /// otherwise a fresh result is returned and the formula waits in
    /// `pending` for the formula around the term.
    ///
    /// A constant `else default` (for groups without contributions) is the
    /// aggregate's `default`. Any other is
    /// `(exists xs { body } and reduce) or (not exists xs { body } and result = default)`,
    /// so the core and the planner see only constructs they already have.
    fn lowerReducer(a: *Analyzer, index: Ast.Node.Index, into: ?Ref, negative: bool) Error!Ref {
        const n = a.tree.node(index);
        const r = n.data.reducer;
        const token = n.main_token;
        // Resolved ahead of lowering, as the names of reads are.
        const kind = a.aggregate_kinds[index].?;
        const name = @tagName(kind);
        if (kind == .count and r.value != 0) return a.fail(.invalid_aggregate, a.tree.nodeMainToken(r.value), "count takes no value; it counts the assignments: count {{ for x where ... }}", .{});
        if (kind != .count and r.value == 0) return a.fail(.invalid_aggregate, token, "{s} needs a value: {s} {{ value for x where ... }}", .{ name, name });
        // `argmin { result, criterion for ... }`, `quantile { value, p for ... }`,
        // `stringAgg { value, separator for ... }`.
        const block = if (r.value != 0 and a.tree.nodeTag(r.value) == .block) a.tree.nodeData(r.value).block else null;
        const expr = if (block) |b| b.body else r.value;
        const value_node: Ast.Node.Index, const second_node: Ast.Node.Index = if (expr != 0 and a.tree.nodeTag(expr) == .reducer_arguments)
            a.tree.nodeData(expr).node_and_node
        else
            .{ expr, 0 };
        const second_usage: ?[]const u8 = switch (kind) {
            .argmin => "argmin { result, criterion for x where ... }",
            .argmax => "argmax { result, criterion for x where ... }",
            .quantile => "quantile { value, p for x where ... }, p a constant between 0 and 1",
            .stringAgg => "stringAgg { value, separator for x where ... }, the separator a constant string",
            else => null,
        };
        if (second_usage) |usage| {
            if (second_node == 0) return a.fail(.invalid_aggregate, token, "{s} takes two arguments: " ++ "{s}", .{ name, usage });
        } else if (second_node != 0) {
            return a.fail(.invalid_aggregate, a.tree.nodeMainToken(r.value), "{s} takes one value before `for`", .{name});
        }
        var parameter: ?Value = null;
        if (kind == .quantile or kind == .stringAgg) {
            const literal = (try a.literalValue(second_node)) orelse
                return a.fail(.invalid_aggregate, a.tree.firstToken(second_node), "the second argument of {s} must be a constant: {s}", .{ name, second_usage.? });
            parameter = switch (kind) {
                .quantile => blk: {
                    const p = literal.toF64() orelse return a.fail(.type_mismatch, a.tree.firstToken(second_node), "the quantile of quantile must be a number between 0 and 1", .{});
                    if (!(p >= 0 and p <= 1)) return a.fail(.invalid_literal, a.tree.firstToken(second_node), "the quantile of quantile must be between 0 and 1, found {d}", .{p});
                    break :blk .{ .f64 = p };
                },
                .stringAgg => if (literal == .string) literal else return a.fail(.type_mismatch, a.tree.firstToken(second_node), "the separator of stringAgg must be a constant string", .{}),
                else => unreachable,
            };
        }
        // Every group has a value: `sum` and `count` are 0 without
        // contributions; the others say what they are with `orelse`.
        const zero = kind == .sum or kind == .count;
        if (zero and r.default != 0) return a.fail(.invalid_aggregate, a.tree.firstToken(r.default) - 1, "{s} of a group without contributions is 0, so it takes no `orelse`", .{name});
        if (!zero and r.default == 0) {
            const failure = a.fail(.invalid_aggregate, token, "{s} of a group without contributions has no value: give it one with `orelse`", .{name});
            if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "Write the value of an empty group after the braces, e.g. `{s} {{ ... }} orelse 0.0`.", .{name});
            return failure;
        }
        const result = into orelse try a.emit(token, .{ .variable = try std.fmt.allocPrint(a.gpa, "@{s}", .{name}) }, try a.newType());
        const result_type = a.inst_types.items[result].?;
        const rows = try a.lowerContribution(r, value_node, if (kind == .argmin or kind == .argmax) second_node else 0, negative, kind == .sum);
        const value = rows.value;
        const criterion = rows.criterion;
        switch (kind) {
            .count => {
                // After the constraint, so a result declared otherwise fails
                // in `unify`'s terms, below.
                const cell = &a.cells.items[a.root(result_type)];
                if (cell.mask & bit(.u64) == 0 and cell.mask & ~numeric_types == 0) {
                    var type_name: [maskNameCapacity]u8 = undefined;
                    const failure = a.fail(.type_mismatch, token, "incompatible scalar types: count is a u64, and this is {s}", .{maskName(&type_name, cell.mask)});
                    if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = "Declare the column `u64`, or convert the count: `c = count { ... } as i64` (`as f64` for a real).";
                    return failure;
                }
                try a.constrain(result_type, bit(.u64), token);
                a.cells.items[a.root(result_type)].counted = true;
            },
            .sum, .min, .max => {
                const value_type = a.inst_types.items[value.?].?;
                try a.constrain(value_type, numeric_types, token);
                try a.unify(value_type, result_type, token);
            },
            .avg, .median, .quantile, .stddev => {
                try a.constrain(a.inst_types.items[value.?].?, numeric_types, token);
                try a.constrain(result_type, bit(.f64), token);
            },
            .argmin, .argmax => {
                try a.unify(a.inst_types.items[value.?].?, result_type, token);
                try a.constrain(a.inst_types.items[criterion.?].?, all_types & ~bit(.bool), token);
            },
            .stringAgg => {
                try a.constrain(a.inst_types.items[value.?].?, bit(.string), token);
                try a.constrain(result_type, bit(.string), token);
            },
        }
        const arguments = try a.gpa.alloc(Ref, rows.keys.len + @intFromBool(value != null) + @intFromBool(criterion != null));
        @memcpy(arguments[0..rows.keys.len], rows.keys);
        if (value) |v| arguments[rows.keys.len] = v;
        if (criterion) |c| arguments[rows.keys.len + 1] = c;
        const aggregates = try a.gpa.alloc(Aggregate, 1);
        // Diagnostics about the aggregate point at `sum`.
        var location = a.locations[token];
        location.end = a.locations[token].end;
        aggregates[0] = .{ .kind = kind, .arguments = arguments, .result = result, .location = location, .parameter = parameter };
        const base = a.enterPending();
        defer a.pending_base = base;
        const default_mark = a.pending_base;
        const default: ?Ref = if (r.default == 0) null else try a.lowerTerm(r.default);
        const may_drop = a.mayDrop(default_mark);
        if (default) |d| try a.unify(a.inst_types.items[d].?, result_type, a.tree.nodeMainToken(r.default));
        // A constant default is the reduce's own: it gives empty groups
        // their value as `sum` gives them 0.
        const constant = if (default) |d| a.instructions.items[d].data == .constant else false;
        if (constant) aggregates[0].default = a.instructions.items[default.?].data.constant;
        const reduce = try a.emit(token, .{ .reduce = .{
            .input = rows.input,
            .post = null,
            .groups = rows.groups,
            .locals = rows.locals,
            .aggregates = aggregates,
            .coverage = if (rows.exact) try a.declareCoverage(rows, token) else null,
        } }, null);
        const formula = if (default == null or constant) reduce else blk: {
            // An exact group is empty only if its binder is empty. Testing
            // projected rows instead would hide the coverage failure when
            // every required contribution is missing. Inferred groups need
            // the reads too, since those can supply the iteration keys.
            const witness = try a.emit(token, .{ .exists = .{
                .variables = if (rows.exact) rows.keys else rows.locals,
                .body = if (rows.exact) a.instructions.items[rows.input].data.logical_and.lhs else rows.input,
            } }, null);
            const some = try a.emit(token, .{ .logical_and = .{ .lhs = witness, .rhs = reduce } }, null);
            const none = try a.emit(token, .{ .logical_not = witness }, null);
            const empty = try a.guardedValue(token, none, result, default.?, default_mark);
            break :blk try a.emit(token, .{ .logical_or = .{ .lhs = some, .rhs = empty } }, null);
        };
        if (into != null) return formula;
        try a.pending.append(a.scratch, .{ .formula = formula, .result = result, .token = token, .may_drop = may_drop });
        return result;
    }

    /// The key columns a read `name[...]` supplies: a decision's keys, a
    /// relation's declared inputs, or none for a relation of one column (a
    /// scalar). Null where nothing says which columns are keys. Allocated
    /// in `scratch` or borrowed from the relation.
    fn readKeys(a: *Analyzer, base: RelationId) Allocator.Error!?[]const u32 {
        if (try a.declaredKeys(base)) |declared| return declared.keys;
        if (a.columns.items[a.describedBy(base)].len == 1) return &.{};
        return null;
    }

    /// The keys a declaration states: a decision's (whose other columns
    /// are decisions, `decision`), saved or not, or a relation's key
    /// columns. Null when it states none. Allocated in `scratch` or
    /// borrowed from the relation.
    fn declaredKeys(a: *Analyzer, base: RelationId) Allocator.Error!?struct { keys: []const u32, decision: bool } {
        const id = a.describedBy(base);
        const signature = a.relations.items[id];
        const leading: ?usize = if (signature.kind == .variable) signature.key_count else for (a.saved_decisions.items) |saved| {
            if (saved.relation == id) break saved.keys;
        } else null;
        if (leading) |count| {
            const keys = try a.scratch.alloc(u32, count);
            for (keys, 0..) |*key, i| key.* = @intCast(i);
            return .{ .keys = keys, .decision = true };
        }
        if (signature.key_columns.len != 0) return .{ .keys = signature.key_columns, .decision = false };
        if (signature.read_prefix == 0) return .{ .keys = &.{}, .decision = false };
        return null;
    }

    /// How many columns the bracket terms of `read` fill: one per term, or
    /// a composite key's columns for a key of an entity with one.
    fn readWidth(a: *const Analyzer, read: Ast.full.Call) usize {
        var width: usize = 0;
        for (read.arguments) |node| width += if (a.compositeOf(node)) |entity| a.entities.items[entity].width else 1;
        return width;
    }

    /// The columns of `id` that the brackets of a read of `width` columns
    /// fill, in order; the other columns are its values. The brackets give
    /// exactly the declared keys. Saved solution tables use leading keys.
    /// Some column must be left as the value. Null when the read is none
    /// of these; `readValues` reports why. Allocated in `scratch` or
    /// borrowed from the relation.
    fn readColumns(a: *Analyzer, id: RelationId, width: usize) Allocator.Error!?[]const u32 {
        const count = a.columns.items[id].len;
        if (width >= count) return null;
        if (try a.declaredKeys(id)) |declared| {
            if (width == declared.keys.len) return declared.keys;
            return null;
        }
        const prefix = try a.scratch.alloc(u32, width);
        for (prefix, 0..) |*column, c| column.* = @intCast(c);
        return prefix;
    }

    /// The relation whose declarations describe `id`: a changed relation
    /// for its base (which a change and the relation's own rules read),
    /// else `id`.
    fn describedBy(a: *const Analyzer, id: RelationId) RelationId {
        for (a.deltas.items) |delta| if (delta.base == id) return delta.target;
        return id;
    }

    /// The name the head of relation `id` gives `column`, if it has a head.
    fn columnName(a: *const Analyzer, base: RelationId, column: usize) ?[]const u8 {
        const id = a.describedBy(base);
        for (a.entities.items, 0..) |entity, e| if (entity.relation == id) return a.entityFields(@intCast(e))[column];
        if (id >= a.head_parameters.items.len) return null;
        const parameters = a.head_parameters.items[id];
        var index = column;
        var part: ?usize = null;
        if (a.layouts.get(id)) |layout| {
            index = for (layout, 0..) |param, i| {
                if (column >= param.column and column < param.column + param.width) break i;
            } else return null;
            if (layout[index].entity != no_entity) part = column - layout[index].column;
        }
        if (index >= parameters.len) return null;
        var node = parameters[index];
        if (a.tree.nodeTag(node) == .key_binding) node = a.tree.nodeData(node).node;
        if (a.tree.nodeTag(node) == .typed_binding) node = a.tree.nodeData(node).binding.name;
        if (a.tree.nodeTag(node) != .identifier) return null;
        const name = a.tree.tokenSlice(a.tree.nodeMainToken(node));
        const p = part orelse return name;
        const e = a.entities.items[a.layouts.get(id).?[index].entity];
        return std.fmt.allocPrint(a.gpa, "{s}.{s}", .{ name, a.entityFields(a.entityOf(e.relation).?)[e.key + p] }) catch name;
    }

    /// Records the head of a definition of `id`, for `columnName`.
    fn noteHead(a: *Analyzer, id: RelationId, parameters: []const Ast.Node.Index) Allocator.Error!void {
        while (a.head_parameters.items.len <= id) try a.head_parameters.append(a.scratch, &.{});
        if (a.head_parameters.items[id].len == 0) a.head_parameters.items[id] = parameters;
    }

    /// Reports why the brackets of a read of `width` columns fill no
    /// columns of `id` (`readColumns`).
    fn failRead(a: *Analyzer, id: RelationId, token: Ast.TokenIndex, width: usize) Error {
        const name = a.relations.items[id].name;
        const count = a.columns.items[id].len;
        if (try a.declaredKeys(id)) |declared| {
            const keys = declared.keys.len;
            const keys_plural = if (keys == 1) "" else "s";
            if (width < keys) {
                const failure = a.fail(.arity_mismatch, token, "'{s}' has {d} key column{s}, but {d} {s} given in the brackets; give every key", .{ name, keys, keys_plural, width, if (width == 1) "is" else "are" });
                // A key of an entity with a composite key, given as one
                // of its columns, is the likely cause.
                for (a.groupsOf(id)) |group| {
                    if (std.mem.indexOfScalar(u32, declared.keys, group.column) == null) continue;
                    if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = try a.compositeHelp(id, group);
                    break;
                }
                return failure;
            }
            if (keys == count)
                return a.fail(.invalid_declaration, token, "every column of '{s}' is a key, so it has no value to read; test membership with `{s}(...)`", .{ name, name });
            if (declared.decision)
                return a.fail(.arity_mismatch, token, "'{s}' has {d} key column{s}, but {d} {s} given in the brackets; the columns after its keys are decisions, which select no row", .{ name, keys, keys_plural, width, if (width == 1) "is" else "are" });
            if (width < count)
                return a.fail(.arity_mismatch, token, "'{s}' takes exactly {d} key column{s}, but {d} were given; select a result with `.field`", .{ name, keys, keys_plural, width });
        }
        return a.fail(.arity_mismatch, token, "'{s}' has {d} column{s}, and {d} {s} given in the brackets, which leaves no value to read; test membership with `{s}(...)`", .{ name, count, if (count == 1) "" else "s", width, if (width == 1) "is" else "are", name });
    }

    /// The column names of `id`, comma separated, in `scratch`, as the
    /// arguments of a call that binds them.
    fn callColumnNames(a: *Analyzer, id: RelationId) Allocator.Error![]const u8 {
        var names: std.Io.Writer.Allocating = .init(a.scratch);
        for (0..a.columns.items[id].len) |c| {
            names.writer.print("{s}{s}", .{ if (c == 0) "" else ", ", a.columnName(id, c) orelse "_" }) catch return error.OutOfMemory;
        }
        return names.written();
    }

    /// The names of the value columns of `id` (the columns not in `keys`),
    /// comma separated, in `scratch`.
    fn valueColumnNames(a: *Analyzer, id: RelationId, keys: []const u32) Allocator.Error![]const u8 {
        var names: std.Io.Writer.Allocating = .init(a.scratch);
        for (0..a.columns.items[id].len) |c| {
            if (std.mem.indexOfScalar(u32, keys, @intCast(c)) != null) continue;
            names.writer.print("{s}{s}", .{ if (names.written().len == 0) "" else ", ", a.columnName(id, c) orelse "?" }) catch return error.OutOfMemory;
        }
        return names.written();
    }

    /// `name[k, ...]`: a fresh result bound by the row of `name` with these
    /// keys, the formula `exists _ { name(k, ..., result, ...) }` waiting in
    /// `pending` like a field read, so it joins the formula around the term:
    /// without a row there is no value, and that formula does not hold.
    /// `name[k] orelse default` is the value where the row exists and
    /// `default` where it does not, as for a field.
    fn lowerRead(a: *Analyzer, index: Ast.Node.Index, default: ?Ast.Node.Index) Error!Ref {
        if (a.constants.count() != 0) {
            const read = a.readOf(index).?;
            const name = try a.resolveName(read.name);
            if (a.names.get(name)) |id| if (a.constants.contains(id)) {
                if (read.arguments.len != 0 or default != null) return a.fail(.invalid_declaration, a.tree.nodeMainToken(index), "a constant has no keys or default", .{});
                const value = try a.constantValue(id);
                return a.emit(a.tree.nodeMainToken(index), .{ .constant = value }, a.columns.items[id][0]);
            };
            if (a.evaluating_constant) return a.fail(.invalid_declaration, a.tree.nodeMainToken(index), "a module let may only reference constants", .{});
        }
        return (try a.readValues(index, default, null))[0];
    }

    /// The parameter of relation `id` holding a key of an entity with a
    /// composite key that makes up all its value columns, so `id[k]` is
    /// such a key (`next[j]`).
    fn valueGroup(a: *const Analyzer, id: RelationId) ?Param {
        const target = a.describedBy(id);
        const signature = a.relations.items[target];
        const width = a.columns.items[id].len;
        const leading: usize = if (signature.kind == .variable) signature.key_count else for (a.saved_decisions.items) |saved| {
            if (saved.relation == target) break saved.keys;
        } else 0;
        const layout = a.layouts.get(target) orelse return null;
        for (layout) |param| {
            if (param.entity == no_entity or param.width + (if (leading != 0) leading else signature.key_columns.len) != width) continue;
            const keyed = for (param.column..param.column + param.width) |c| {
                if (leading != 0 and c < leading) break true;
                if (std.mem.indexOfScalar(u32, signature.key_columns, @intCast(c)) != null) break true;
            } else false;
            if (!keyed and (leading != 0 or signature.key_columns.len != 0 or signature.read_prefix == 0)) return param;
        }
        return null;
    }

    /// The values `name[k, ...]` reads: its one value column, or the
    /// columns of `group` (`valueGroup`), each a fresh result.
    fn readValues(a: *Analyzer, index: Ast.Node.Index, default: ?Ast.Node.Index, value_group: ?Param) Error![]const Ref {
        return a.readProjection(index, default, value_group, .scalar);
    }

    const Projection = union(enum) { scalar, all, field: []const u8, position: usize };

    fn readProjection(a: *Analyzer, index: Ast.Node.Index, default: ?Ast.Node.Index, value_group: ?Param, projection: Projection) Error![]const Ref {
        const read = a.readOf(index).?;
        const token = a.tree.nodeMainToken(index);
        const resolved = try a.resolveName(read.name);
        if (isStandard(resolved)) {
            if (default) |node| return a.fail(.invalid_declaration, a.tree.nodeMainToken(node), "'{s}' is a function and has a value for every input; `orelse` gives a default to a relation's missing row", .{resolved});
            return a.gpa.dupe(Ref, &.{try a.lowerStandardRead(token, resolved, read.arguments)});
        }
        const id = try a.referencedRelation(read.name);
        const name = a.relations.items[id].name;
        const columns = a.columns.items[id];
        if (a.isBareRead(index)) {
            const text = a.tree.tokenSlice(token);
            if (a.isEntity(id)) return a.fail(.entity, token, "'{s}' is an entity, not a value: range its keys with `x in {s}`, or read a field of a key, `x.field`", .{ text, text });
            if (try a.readKeys(id)) |keys| if (keys.len != 0)
                return a.fail(.arity_mismatch, token, "'{s}' has {d} key column{s}: read its value with `{s}[...]`; a name alone reads a relation without keys", .{ name, keys.len, if (keys.len == 1) "" else "s", text });
        }
        for (read.arguments) |node| if (a.tree.nodeTag(node) == .identifier and std.mem.eql(u8, a.tree.tokenSlice(a.tree.nodeMainToken(node)), "_"))
            return a.fail(.unbound_variable, a.tree.nodeMainToken(node), "'_' (any value) cannot select the row of a read, which has at most one value; call '{s}' to take any row, e.g. `{s}(..., _, ...)`", .{ name, name });
        const width = a.readWidth(read);
        const declared = try a.declaredKeys(id);
        if (declared == null and width < columns.len and a.relations.items[a.describedBy(id)].user_definition)
            return a.fail(.invalid_declaration, token, "'{s}' is a set; use a relational call or declare its value with `->`", .{name});
        const keys = (try a.readColumns(id, width)) orelse return a.failRead(id, token, width);
        // Generated solution tables carry their key width at the read site.
        if (declared == null and a.relations.items[id].kind == .relation) {
            const prefix: u32 = @intCast(width);
            const old = a.relations.items[id].read_prefix;
            a.relations.items[id].read_prefix = if (old) |o| @min(o, prefix) else prefix;
        }
        // A key of an entity with a composite key fills its key columns.
        var key_nodes: std.ArrayList(Ast.Node.Index) = .empty;
        for (read.arguments) |node| {
            const column = keys[key_nodes.items.len];
            const entity = a.compositeOf(node) orelse {
                try key_nodes.append(a.scratch, node);
                continue;
            };
            const group = for (a.groupsOf(id)) |g| {
                if (g.column == column) break g;
            } else null;
            if (group == null or group.?.entity != entity)
                return a.fail(.type_mismatch, a.tree.firstToken(node), "this is a key of {s}, but column {d} of '{s}' does not hold keys of {s}", .{ a.entities.items[entity].name, column + 1, name, a.entities.items[entity].name });
            try key_nodes.appendNTimes(a.scratch, node, a.entities.items[entity].width);
        }
        assert(key_nodes.items.len == keys.len);
        if (value_group) |g| for (g.column..g.column + g.width) |c| {
            if (std.mem.indexOfScalar(u32, keys, @intCast(c)) != null)
                return a.fail(.entity, token, "'{s}[...]' with {d} column{s} in the brackets reads no key of {s}", .{ name, width, if (width == 1) "" else "s", a.entities.items[g.entity].name });
        };
        const value_columns: []const usize = if (projection != .scalar) projected: {
            var list: std.ArrayList(usize) = .empty;
            try list.ensureTotalCapacity(a.scratch, columns.len - keys.len);
            for (0..columns.len) |c| {
                if (std.mem.indexOfScalar(u32, keys, @intCast(c)) != null) continue;
                if (projection == .field and !std.mem.eql(u8, a.columnName(id, c) orelse continue, projection.field)) continue;
                list.appendAssumeCapacity(c);
            }
            if (list.items.len == 0) return a.fail(.invalid_declaration, token, "'{s}' has no such result field", .{name});
            if (projection == .position) break :projected list.items[projection.position..][0..1];
            break :projected list.items;
        } else if (value_group) |g| grouped: {
            if (default) |node| return a.fail(.entity, a.tree.nodeMainToken(node), "a key of {s} read from '{s}' takes no default", .{ a.entities.items[g.entity].name, name });
            const list = try a.scratch.alloc(usize, g.width);
            for (list, g.column..) |*c, column| c.* = column;
            break :grouped list;
        } else try a.scratch.dupe(usize, &.{column: {
            if (columns.len - keys.len != 1) {
                return a.fail(.invalid_declaration, token, "'{s}' has several value columns ({s}), and brackets read one value; bind them with a call, `{s}({s})`", .{ name, try a.valueColumnNames(id, keys), a.tree.tokenSlice(token), try a.callColumnNames(id) });
            }
            for (0..columns.len) |c| if (std.mem.indexOfScalar(u32, keys, @intCast(c)) == null) break :column c;
            unreachable;
        }});
        const results = try a.gpa.alloc(Ref, value_columns.len);
        for (results, value_columns) |*result, c| result.* = try a.emit(token, .{ .variable = "$read" }, columns[c]);
        const result = results[0];
        const arguments = try a.gpa.alloc(Ref, columns.len);
        const anything = try a.gpa.alloc(Ref, columns.len);
        var others: std.ArrayList(Ref) = .empty;
        var fresh: std.ArrayList(Ref) = .empty;
        var computed: std.ArrayList(Ref) = .empty;
        var temporaries: std.ArrayList(Ref) = .empty;
        var next: usize = 0;
        var composite: ?Composite = null;
        for (arguments, anything, columns, 0..) |*argument, *any, ty, c| {
            if (std.mem.indexOfScalar(u32, keys, @intCast(c)) != null) {
                const node = key_nodes.items[next];
                next += 1;
                if (a.compositeOf(node) != null) {
                    if (next == 1 or key_nodes.items[next - 2] != node) composite = .{ .entity = 0, .parts = (try a.lowerComposite(node)).parts };
                    const parts = composite.?.parts;
                    const part = parts[parts.len - (std.mem.count(Ast.Node.Index, key_nodes.items[next..], &.{node})) - 1];
                    try a.unify(ty, a.inst_types.items[part].?, a.tree.firstToken(node));
                    argument.* = part;
                    any.* = part;
                    continue;
                }
                var key = try a.lowerTerm(node);
                try a.unifyColumn(id, c, a.inst_types.items[key].?, a.tree.firstToken(node));
                if (!a.isVariable(key) and a.instructions.items[key].data != .constant) {
                    // A computed key is a temporary equal to it, as for a
                    // call's argument; the witness of `orelse` reuses it.
                    const expression = key;
                    key = try a.emit(token, .{ .variable = "$arithmetic" }, ty);
                    try temporaries.append(a.gpa, key);
                    try computed.append(a.scratch, try a.emit(token, .{ .equal = .{ .lhs = key, .rhs = expression } }, null));
                }
                argument.* = key;
                any.* = key;
                continue;
            }
            if (std.mem.indexOfScalar(usize, value_columns, c)) |position| {
                argument.* = results[position];
            } else {
                argument.* = try a.emit(token, .{ .variable = "_" }, ty);
                try others.append(a.gpa, argument.*);
            }
            any.* = try a.emit(token, .{ .variable = "_" }, ty);
            try fresh.append(a.gpa, any.*);
        }
        assert(next == key_nodes.items.len);
        // Negative, as for a field: a read needs the relation's rows
        // complete, and may stand under `not`.
        var formula = try a.rowCall(id, arguments, true, token);
        if (others.items.len != 0) formula = try a.emit(token, .{ .exists = .{ .variables = try others.toOwnedSlice(a.gpa), .body = formula } }, null);
        var may_drop = default == null;
        if (default) |node| {
            const base = a.enterPending();
            defer a.pending_base = base;
            const mark = a.pending_base;
            const value = try a.lowerTerm(node);
            may_drop = a.mayDrop(mark);
            const row = try a.emit(token, .{ .call = .{ .relation = id, .arguments = anything } }, null);
            const witness = try a.emit(token, .{ .exists = .{ .variables = try fresh.toOwnedSlice(a.gpa), .body = row } }, null);
            const none = try a.emit(token, .{ .logical_not = witness }, null);
            const missing = try a.guardedValue(token, none, result, value, mark);
            formula = try a.emit(token, .{ .logical_or = .{ .lhs = formula, .rhs = missing } }, null);
        }
        for (computed.items) |equation| formula = try a.emit(token, .{ .logical_and = .{ .lhs = equation, .rhs = formula } }, null);
        if (temporaries.items.len != 0) formula = try a.emit(token, .{ .exists = .{ .variables = try temporaries.toOwnedSlice(a.gpa), .body = formula } }, null);
        try a.pending.append(a.scratch, .{ .formula = formula, .result = result, .extra = results[1..], .token = token, .floats = true, .may_drop = may_drop });
        return results;
    }

    /// `d.field`: a fresh result bound by the entity row of key `d`, the
    /// formula `exists _ { E(d, ..., result, ...) }` waiting in `pending`
    /// for the formula around the term, as for a reducer. The entity is
    /// `d`'s type, which must be known at the dot.
    ///
    /// `d.field orelse default` is the field where `d` has a row and `default`
    /// where it has none: `E(d, ..., result, ...) or (not E(d, _, ...) and
    /// result = default)`, as for a defaulted call argument.
    fn lowerField(a: *Analyzer, n: Ast.Node, default: ?Ast.Node.Index) Error!Ref {
        if (a.choices.items.len == 0 or default != null) return a.fieldValue(n, default);
        const mark = a.pending.items.len;
        const field = try a.fieldValue(n, default);
        const ty = a.inst_types.items[field].?;
        const cell = a.cells.items[a.root(ty)];
        if (cell.entity != no_entity or cell.mask & bit(.f64) == 0) return field;
        // `assigned[j].rate` is the sum of each candidate's rate times
        // its selection. The entire candidate tuple identifies the row.
        const token = n.main_token;
        var locals: std.ArrayList(Ref) = .empty;
        var input: ?Ref = null;
        var weight: ?Ref = null;
        var arguments: std.ArrayList(Ref) = .empty;
        var first = mark;
        for (a.pending.items[mark..], mark..) |item, i| {
            if (weight == null) {
                if (a.selectionCount(item.formula) != 1) continue;
                const before = locals.items.len;
                weight = try a.weightSelection(item.formula, &locals) orelse continue;
                first = i;
                try arguments.append(a.gpa, item.result);
                try arguments.appendSlice(a.gpa, item.extra);
                for (locals.items[before..]) |part| if (part != weight.?) {
                    try arguments.append(a.gpa, part);
                };
            }
            try locals.append(a.gpa, item.result);
            try locals.appendSlice(a.gpa, item.extra);
            input = if (input) |lhs| try a.emit(token, .{ .logical_and = .{ .lhs = lhs, .rhs = item.formula } }, null) else item.formula;
        }
        const selected = weight orelse return field;
        // A sum defaults to zero, but a read of an absent key has no row.
        // Project the candidate keys independently of the selected bit.
        const scan = a.instructions.items[a.pending.items[first].formula].data;
        const present = if (scan == .call) blk: {
            const id = a.relations.items[scan.call.relation].choice_view.?;
            const member = try a.keyCall(scan.call.relation, scan.call.arguments, a.relations.items[id].key_columns, true, token);
            a.instructions.items[member].domain_projection = true;
            break :blk member;
        } else null;
        try a.unify(ty, a.inst_types.items[selected].?, token);
        const value = try a.emit(token, .{ .multiply = .{ .lhs = field, .rhs = selected } }, ty);
        try arguments.append(a.gpa, value);
        const used = try RefMask.init(a.scratch, a.definition_start, @intCast(a.instructions.items.len));
        defer used.deinit(a.scratch);
        try a.freeVariables(input.?, used);
        for (locals.items) |local| used.set(local, false);
        var groups: std.ArrayList(Ref) = .empty;
        var refs = used.bits.iterator(.{});
        while (refs.next()) |offset| try groups.append(a.gpa, used.start + @as(Ref, @intCast(offset)));
        const result = try a.emit(token, .{ .variable = "$chosenField" }, ty);
        const aggregates = try a.gpa.dupe(Aggregate, &.{.{ .kind = .sum, .arguments = arguments.items, .result = result, .location = a.locations[token] }});
        const formula = try a.emit(token, .{ .reduce = .{ .input = input, .post = null, .groups = groups.items, .locals = locals.items, .aggregates = aggregates } }, null);
        a.pending.shrinkRetainingCapacity(first);
        const guarded = if (present) |guard| try a.emit(token, .{ .logical_and = .{ .lhs = guard, .rhs = formula } }, null) else formula;
        try a.pending.append(a.scratch, .{ .formula = guarded, .result = result, .token = token, .floats = true, .may_drop = true });
        return result;
    }

    fn fieldValue(a: *Analyzer, n: Ast.Node, default: ?Ast.Node.Index) Error!Ref {
        const token = n.main_token;
        const field = a.tree.tokenSlice(a.tree.nodeMainToken(n.data.node_and_node[1]));
        const base = n.data.node_and_node[0];
        if (try a.recordRead(base) != null) return (try a.readProjection(base, default, null, .{ .field = field }))[0];
        if (a.tree.nodeTag(base) == .identifier) if (a.lookupBinding(a.tree.tokenSlice(a.tree.nodeMainToken(base)))) |binding| if (binding.record) |id| {
            if (default != null) return (try a.readProjection(binding.local.?.source, default, null, .{ .field = field }))[0];
            const keys = (try a.declaredKeys(id)).?.keys;
            var i: usize = 0;
            for (0..a.columns.items[id].len) |c| {
                if (std.mem.indexOfScalar(u32, keys, @intCast(c)) != null) continue;
                if (std.mem.eql(u8, a.columnName(id, c) orelse "", field)) return (try binding.local.?.use(a)).map(binding.parts[i]);
                i += 1;
            }
            return a.fail(.invalid_declaration, token, "unknown result field '{s}'", .{field});
        };
        if (a.compositeOf(n.data.node_and_node[0])) |_| {
            // `j.order`, `j.hours` of a key of an entity with a composite key.
            const key = try a.lowerComposite(n.data.node_and_node[0]);
            const column = a.fieldIndex(key.entity, field) orelse return a.noField(token, key.entity, field);
            return a.entityField(token, key.entity, key.parts, column, default);
        }
        const operand = try a.lowerTerm(n.data.node_and_node[0]);
        const cell = a.cells.items[a.root(a.inst_types.items[operand].?)];
        const entity = cell.entity;
        if (entity == no_entity) {
            if (a.readOf(n.data.node_and_node[0])) |read| if (!isStandard(try a.resolveName(read.name))) {
                const id = try a.referencedRelation(read.name);
                return a.fail(.entity, token, "'{s}[...]' is already its value, not a key of an entity: a dot reads a field of an entity's key", .{a.relations.items[id].name});
            };
            if (cell.plain) {
                var name: [maskNameCapacity]u8 = undefined;
                return a.fail(.entity, token, "a dot reads a field of an entity's key, but this value is a {s}; state its entity type, or convert it with `as`", .{maskName(&name, cell.mask)});
            }
            return a.unknownEntity(token, n.data.node_and_node[0], field);
        }
        const e = a.entities.items[entity];
        const column = a.fieldIndex(entity, field) orelse return a.noField(token, entity, field);
        try a.unify(a.columns.items[e.relation][e.key], a.inst_types.items[operand].?, token);
        return a.entityField(token, entity, &.{operand}, column, default);
    }

    /// Reports a dot at `token` on `operand`, whose entity is not known
    /// there. Names the variable, an entity that declares `field`, and a
    /// read of the body that passes the variable (`x[n, s]`): a read gives
    /// its value and binds nothing, a call (`x(n, s, _)`) binds and types it.
    fn unknownEntity(a: *Analyzer, token: Ast.TokenIndex, operand: Ast.Node.Index, field: []const u8) Error {
        const variable = a.variableName(operand) orelse
            return a.fail(.entity, token, "a dot reads a field of an entity's key, and this value is not known to be one here; state its entity, e.g. `d: Depot` in its head or `d in Depot` before the dot", .{});
        const entity = for (a.entities.items, 0..) |e, i| {
            if (a.fieldIndex(@intCast(i), field) != null) break e.name;
        } else "Depot";
        const tags = a.tree.nodes.items(.tag);
        const read: ?Ast.Node.Index = search: for (a.nodesBetween(a.body_tokens[0], a.body_tokens[1])) |index| {
            if (tags[index] != .read) continue;
            for (a.tree.fullRead(index).?.arguments) |argument| {
                if (std.mem.eql(u8, a.variableName(argument) orelse continue, variable)) break :search index;
            }
        } else null;
        const node = read orelse return a.fail(.entity, token, "'{s}' is not known to be a key of an entity at this dot; state its entity, e.g. `{s}: {s}` in its head or `{s} in {s}` before the dot", .{ variable, variable, entity, variable, entity });
        const call = try a.callForm(node);
        return a.fail(.entity, token, "'{s}' is not known to be a key of an entity at this dot: the read `{s}` gives a value and binds none of its keys; bind '{s}' before the dot, e.g. with `{s} in {s}`{s}{s}{s}", .{
            variable,
            a.tree.getNodeSource(node),
            variable,
            variable,
            entity,
            if (call.len == 0) "" else " or `",
            call,
            if (call.len == 0) "" else "`",
        });
    }

    /// The call that binds the keys and values of read `index`, `x(n, s, _)`
    /// for `x[n, s]`, when its keys lead the relation's columns; else empty.
    /// Scratch-owned.
    fn callForm(a: *Analyzer, index: Ast.Node.Index) Error![]const u8 {
        const read = a.tree.fullRead(index).?;
        const id = a.names.get(try a.resolveName(read.name)) orelse return "";
        for (read.arguments) |argument| if (a.compositeOf(argument) != null) return "";
        const keys = (try a.readColumns(id, read.arguments.len)) orelse return "";
        for (keys, 0..) |key, i| if (key != i) return "";
        var text: std.Io.Writer.Allocating = .init(a.scratch);
        const w = &text.writer;
        w.print("{s}(", .{a.tree.getNodeSource(read.name)}) catch return error.OutOfMemory;
        for (read.arguments, 0..) |argument, i| w.print("{s}{s}", .{ if (i == 0) "" else ", ", a.tree.getNodeSource(argument) }) catch return error.OutOfMemory;
        for (keys.len..a.columns.items[id].len) |_| w.writeAll(", _") catch return error.OutOfMemory;
        w.writeAll(")") catch return error.OutOfMemory;
        return text.written();
    }

    /// Reports that `entity` has no field `field`, pointing at the relation
    /// of that name where one is visible: a dot reads only the fields an
    /// entity declares, and a relation keyed by it is read with brackets.
    fn noField(a: *Analyzer, token: Ast.TokenIndex, entity: u32, field: []const u8) Error {
        const e = a.entities.items[entity];
        const fields = try a.fieldNames(entity);
        const listed = if (fields.len == 0) try std.fmt.allocPrint(a.scratch, "it has no fields besides its key", .{}) else try std.fmt.allocPrint(a.scratch, "its fields are {s}", .{fields});
        if (try a.visibleName(field, token + 1)) |resolved| if (a.names.get(resolved)) |id| if (!a.isEntity(id)) {
            if (a.columns.items[id].len <= e.width)
                return a.fail(.entity, token, "'{s}' has no field '{s}' ({s}), and a dot reads only fields; test the relation '{s}' with `{s}(...)`", .{ e.name, field, listed, a.relations.items[id].name, field });
            return a.fail(.entity, token, "'{s}' has no field '{s}' ({s}), and a dot reads only fields; read the relation '{s}' with brackets, `{s}[...]`", .{ e.name, field, listed, a.relations.items[id].name, field });
        };
        return a.fail(.entity, token, "'{s}' has no field '{s}'; {s}", .{ e.name, field, listed });
    }

    /// The fields of `entity` besides its key, comma separated, in `scratch`.
    fn fieldNames(a: *Analyzer, entity: u32) Allocator.Error![]const u8 {
        const e = a.entities.items[entity];
        var names: std.Io.Writer.Allocating = .init(a.scratch);
        for (a.entityFields(entity), 0..) |name, i| if (i < e.key or i >= e.key + e.width or e.composite()) {
            names.writer.print("{s}{s}", .{ if (names.written().len == 0) "" else ", ", name }) catch return error.OutOfMemory;
        };
        return names.written();
    }

    /// Field `column` of the row of `entity` with key `key` (its key
    /// columns' values): a fresh result bound by the formula `exists _ {
    /// E(key, ..., result, ...) }` waiting in `pending`, or a value of the
    /// key itself. The one key field of an entity is the key as its declared
    /// scalar type, `d as u64`: the key itself is of type `E`.
    ///
    /// `d.field else default` is the field where `d` has a row and `default`
    /// where it has none: `E(d, ..., result, ...) or (not E(d, _, ...) and
    /// result = default)`, as for a defaulted call argument.
    fn entityField(a: *Analyzer, token: Ast.TokenIndex, entity: u32, key: []const Ref, column: usize, default: ?Ast.Node.Index) Error!Ref {
        const e = a.entities.items[entity];
        assert(key.len == e.width);
        const columns = a.columns.items[e.relation];
        if (column >= e.key and column < e.key + e.width) {
            if (default) |node| return a.fail(.entity, a.tree.nodeMainToken(node), "'{s}' is the key of '{s}', which is the value itself and needs no default", .{ a.entityFields(entity)[column], e.name });
            if (e.composite()) return key[column - e.key];
            return a.plainKey(token, entity, key[0]);
        }
        const result = try a.emit(token, .{ .variable = "$field" }, columns[column]);
        const arguments = try a.gpa.alloc(Ref, columns.len);
        var others: std.ArrayList(Ref) = .empty;
        for (arguments, columns, 0..) |*argument, ty, i| {
            if (i >= e.key and i < e.key + e.width) {
                argument.* = key[i - e.key];
            } else if (i == column) {
                argument.* = result;
            } else {
                argument.* = try a.emit(token, .{ .variable = "_" }, ty);
                try others.append(a.gpa, argument.*);
            }
        }
        // Negative: entities are data, never recursive with their readers,
        // and a field may be read under `not`.
        try a.dependency(e.relation, true, token);
        var formula = try a.emit(token, .{ .call = .{ .relation = e.relation, .arguments = arguments } }, null);
        if (others.items.len != 0) formula = try a.emit(token, .{ .exists = .{ .variables = try others.toOwnedSlice(a.gpa), .body = formula } }, null);
        var may_drop = false;
        if (default) |node| {
            const base = a.enterPending();
            defer a.pending_base = base;
            const mark = a.pending_base;
            const value = try a.lowerTerm(node);
            may_drop = a.mayDrop(mark);
            const anything = try a.gpa.alloc(Ref, columns.len);
            const fresh = try a.gpa.alloc(Ref, columns.len - e.width);
            var next: usize = 0;
            for (anything, columns, 0..) |*argument, ty, i| {
                if (i >= e.key and i < e.key + e.width) {
                    argument.* = key[i - e.key];
                    continue;
                }
                argument.* = try a.emit(token, .{ .variable = "_" }, ty);
                fresh[next] = argument.*;
                next += 1;
            }
            assert(next == fresh.len);
            const row = try a.emit(token, .{ .call = .{ .relation = e.relation, .arguments = anything } }, null);
            const witness = try a.emit(token, .{ .exists = .{ .variables = fresh, .body = row } }, null);
            const none = try a.emit(token, .{ .logical_not = witness }, null);
            const missing = try a.guardedValue(token, none, result, value, mark);
            formula = try a.emit(token, .{ .logical_or = .{ .lhs = formula, .rhs = missing } }, null);
        }
        try a.pending.append(a.scratch, .{ .formula = formula, .result = result, .token = token, .floats = true, .may_drop = may_drop });
        return result;
    }

    /// `key as T` for the key `key` of `entity` with one key column, whose
    /// field states the scalar type `T`: a fresh result equal to `key`,
    /// waiting in `pending`. Unchecked, as it always holds.
    fn plainKey(a: *Analyzer, token: Ast.TokenIndex, entity: u32, key: Ref) Error!Ref {
        const e = a.entities.items[entity];
        assert(!e.composite());
        const fields = a.tree.listItems(a.tree.nodeData(e.node).definition.variables).?;
        const type_node = a.tree.nodeData(a.tree.nodeData(fields[e.key]).node).binding.value;
        const ty = try a.newType();
        try a.annotate(ty, type_node, null);
        const key_type = a.inst_types.items[key].?;
        try a.constrain(ty, a.cells.items[a.root(key_type)].mask, token);
        const result = try a.emit(token, .{ .variable = "$cast" }, ty);
        const formula = try a.emit(token, .{ .equal = .{ .lhs = result, .rhs = key } }, null);
        try a.casts.append(a.scratch, .{ .lhs = ty, .rhs = key_type, .token = token });
        try a.pending.append(a.scratch, .{ .formula = formula, .result = result, .token = token, .floats = true });
        return result;
    }

    /// The entity with a composite key that the term `index` is a key of:
    /// a variable of it, or a cast to it. Null for other terms, which are
    /// one value.
    fn compositeOf(a: *const Analyzer, index: Ast.Node.Index) ?u32 {
        const node = a.ungrouped(index);
        const n = a.tree.node(node);
        switch (if (a.isBareRead(node)) Ast.Node.Tag.read else n.tag) {
            .identifier => {
                const binding = a.identifierBinding(n) orelse return null;
                return if (binding.entity == no_entity) null else binding.entity;
            },
            .cast => return a.compositeType(n.data.node_and_node[1]),
            .field => return (a.compositeResult(n) orelse return null).entity,
            .read => {
                const read = a.readOf(node) orelse return null;
                const resolved = a.resolved_names[read.name] orelse return null;
                const id = a.names.get(resolved) orelse return null;
                const group = a.valueGroup(id) orelse return null;
                return group.entity;
            },
            else => return null,
        }
    }

    /// A named result of a multi-column read can itself span several
    /// physical columns. Match its logical parameter before flattening.
    fn compositeResult(a: *const Analyzer, n: Ast.Node) ?Param {
        const pair = n.data.node_and_node;
        const read = a.readOf(pair[0]) orelse return null;
        const id = a.names.get(a.resolved_names[read.name] orelse return null) orelse return null;
        const target = a.describedBy(id);
        if (a.valueGroup(id) != null or target >= a.head_parameters.items.len) return null;
        const field = a.tree.tokenSlice(a.tree.nodeMainToken(pair[1]));
        const params = a.head_parameters.items[target];
        for (a.layouts.get(target) orelse return null, 0..) |group, i| {
            if (group.entity == no_entity or i >= params.len or a.tree.nodeTag(params[i]) != .typed_binding) continue;
            const name = a.tree.nodeData(params[i]).binding.name;
            if (std.mem.eql(u8, field, a.tree.tokenSlice(a.tree.nodeMainToken(name)))) return group;
        }
        return null;
    }

    /// The key of an entity with a composite key that `index` is
    /// (`compositeOf`).
    fn lowerComposite(a: *Analyzer, index: Ast.Node.Index) Error!Composite {
        const node = a.ungrouped(index);
        const n = a.tree.node(node);
        switch (if (a.isBareRead(node)) Ast.Node.Tag.read else n.tag) {
            .identifier => {
                const binding = a.identifierBinding(n).?;
                if (binding.local) |local| return .{ .entity = binding.entity, .parts = try optimize.mapRefs(a.gpa, binding.parts, try local.use(a)) };
                return .{ .entity = binding.entity, .parts = binding.parts };
            },
            .cast => return a.lowerCompositeCast(node),
            .field => {
                const group = a.compositeResult(n).?;
                return .{ .entity = group.entity, .parts = try a.readValues(n.data.node_and_node[0], null, group) };
            },
            .read => {
                const read = a.readOf(node).?;
                const group = a.valueGroup(a.names.get(a.resolved_names[read.name].?).?).?;
                return .{ .entity = group.entity, .parts = try a.readValues(node, null, group) };
            },
            else => unreachable,
        }
    }

    /// The field names of `entity`, in column order.
    fn entityFields(a: *const Analyzer, entity: u32) []const []const u8 {
        const fields = a.tree.listItems(a.tree.nodeData(a.entities.items[entity].node).definition.variables).?;
        const names = a.scratch.alloc([]const u8, fields.len) catch return &.{};
        for (fields, names) |field, *name| {
            const inner = if (a.tree.nodeTag(field) == .key_binding) a.tree.nodeData(field).node else field;
            name.* = a.tree.tokenSlice(a.tree.nodeMainToken(a.tree.nodeData(inner).binding.name));
        }
        return names;
    }

    fn fieldIndex(a: *const Analyzer, entity: u32, field: []const u8) ?usize {
        for (a.entityFields(entity), 0..) |name, i| if (std.mem.eql(u8, name, field)) return i;
        return null;
    }

    /// `x as T`: a fresh result of type `T` (an entity or a scalar type)
    /// equal to `x`, the formula waiting in `pending`. Both must resolve to
    /// the same scalar type (`checkCasts`); only their nominal types differ.
    /// To an entity `E` the cast is checked: `r = x and E$as{n}(r)`, so a
    /// value that is not a key of `E` has no result, and `buildCastReports`
    /// reports it. A cast of a value already of type `E` is the identity.
    fn lowerCast(a: *Analyzer, index: Ast.Node.Index) Error!Ref {
        const n = a.tree.node(index);
        const token = n.main_token;
        if (a.compositeType(n.data.node_and_node[1])) |entity| {
            const e = a.entities.items[entity];
            return a.fail(.type_mismatch, token, "a key of {s} is {d} values, not one; pass it whole to a relation, compare it, or read a field, e.g. `(({s}) as {s}).{s}`", .{ e.name, e.width, try a.keyFieldNames(entity), e.name, a.entityFields(entity)[e.key] });
        }
        const operand = try a.lowerTerm(n.data.node_and_node[0]);
        const type_node = n.data.node_and_node[1];
        const ty = try a.newType();
        if (a.scalarTarget(type_node)) |target| {
            // `x as f64`, `s as i64`, `n as string`: a conversion, which
            // keeps the value or has none (`evaluation/conversion.zig`).
            // A value already of a `string` or `bool` type, such as an
            // entity's key, is cast as to an entity: it keeps its value
            // and loses the entity.
            const operand_mask = a.cells.items[a.root(a.inst_types.items[operand].?)].mask;
            if (target.isNumeric() or operand_mask != bit(target)) {
                try a.annotate(ty, type_node, null);
                return a.emit(token, .{ .convert = .{ .function = .into(target), .input = operand } }, ty);
            }
        }
        try a.annotate(ty, type_node, null);
        const operand_type = a.inst_types.items[operand].?;
        try a.constrain(ty, a.cells.items[a.root(operand_type)].mask, token);
        try a.constrain(operand_type, a.cells.items[a.root(ty)].mask, token);
        const result = try a.emit(token, .{ .variable = "$cast" }, ty);
        var formula = try a.emit(token, .{ .equal = .{ .lhs = result, .rhs = operand } }, null);
        const site = a.castSite(index);
        if (site) |i| {
            const id = a.cast_sites.items[i].check;
            try a.dependency(id, false, token);
            const check = try a.emit(token, .{ .call = .{ .relation = id, .arguments = try a.gpa.dupe(Ref, &.{result}) } }, null);
            formula = try a.emit(token, .{ .logical_and = .{ .lhs = formula, .rhs = check } }, null);
            try a.cast_checks.append(a.scratch, .{ .site = i, .formula = formula });
        }
        try a.casts.append(a.scratch, .{ .lhs = ty, .rhs = operand_type, .token = token, .site = site });
        try a.pending.append(a.scratch, .{ .formula = formula, .result = result, .token = token, .floats = true });
        return result;
    }

    /// The scalar type a cast's `type_node` names, unless an entity of
    /// that name is in scope.
    fn scalarTarget(a: *const Analyzer, type_node: Ast.Node.Index) ?Type {
        const text = a.typeText(type_node);
        if (a.findEntity(text) != null) return null;
        const ty = std.meta.stringToEnum(Type, text) orelse return null;
        return if (ty == .unknown) null else ty;
    }

    fn projectionBounds(a: *Analyzer, binder: Ref, variables: []const Ref) Error!RefMask {
        const bound = try RefMask.init(a.scratch, a.definition_start, @intCast(a.instructions.items.len));
        errdefer bound.deinit(a.scratch);
        // The enclosing formula supplies the groups. `where i = group`
        // therefore states a singleton domain for each group.
        try a.freeVariables(binder, bound);
        for (variables) |v| bound.set(v, false);
        try a.saturate(binder, bound);
        return bound;
    }

    /// Whether formula `binder` binds every variable of `variables`.
    fn rangesAll(a: *Analyzer, binder: Ref, variables: []const Ref) Error!bool {
        const bound = try a.projectionBounds(binder, variables);
        defer bound.deinit(a.scratch);
        for (variables) |v| if (!bound.get(v)) return false;
        return true;
    }

    /// `(a, b) as E` for an entity `E` with a composite key: one fresh
    /// result per key column, each equal to its value, waiting in
    /// `pending`; the last also checks that they are a key of `E`
    /// (`CastSite`). A key of `E` cast to `E` is itself.
    fn lowerCompositeCast(a: *Analyzer, index: Ast.Node.Index) Error!Composite {
        const n = a.tree.node(index);
        const token = n.main_token;
        const entity = a.compositeType(n.data.node_and_node[1]).?;
        const e = a.entities.items[entity];
        const operand = n.data.node_and_node[0];
        if (a.compositeOf(operand)) |from| {
            if (from != entity) return a.fail(.type_mismatch, token, "`as` does not turn a key of {s} into a key of {s}; build it from its key values, e.g. `({s}) as {s}`", .{ a.entities.items[from].name, e.name, try a.keyFieldNames(entity), e.name });
            return a.lowerComposite(operand);
        }
        const inner = a.ungrouped(operand);
        if (a.tree.nodeTag(inner) != .tuple or a.tree.listItems(inner).?.len != e.width)
            return a.fail(.type_mismatch, token, "a key of {s} is {d} values; build it from its key values, e.g. `({s}) as {s}`", .{ e.name, e.width, try a.keyFieldNames(entity), e.name });
        const site = a.castSite(index);
        const parts = try a.gpa.alloc(Ref, e.width);
        const operands = try a.scratch.alloc(Ref, e.width);
        for (a.tree.listItems(inner).?, parts, 0..) |item, *part, i| {
            const value = try a.lowerTerm(item);
            operands[i] = value;
            const ty = try a.newType();
            try a.unify(ty, a.columns.items[e.relation][e.key + i], token);
            const value_type = a.inst_types.items[value].?;
            try a.constrain(ty, a.cells.items[a.root(value_type)].mask, token);
            try a.constrain(value_type, a.cells.items[a.root(ty)].mask, token);
            part.* = try a.emit(token, .{ .variable = "$cast" }, ty);
            try a.casts.append(a.scratch, .{ .lhs = ty, .rhs = value_type, .token = token });
        }
        for (parts, 0..) |part, i| {
            var formula = try a.emit(token, .{ .equal = .{ .lhs = part, .rhs = operands[i] } }, null);
            if (i + 1 == parts.len) if (site) |number| {
                const id = a.cast_sites.items[number].check;
                try a.dependency(id, false, token);
                const check = try a.emit(token, .{ .call = .{ .relation = id, .arguments = parts } }, null);
                formula = try a.emit(token, .{ .logical_and = .{ .lhs = formula, .rhs = check } }, null);
            };
            try a.pending.append(a.scratch, .{ .formula = formula, .result = part, .token = token, .floats = true });
        }
        return .{ .entity = entity, .parts = parts };
    }

    /// The key fields of `entity`, comma separated, in `scratch`.
    fn keyFieldNames(a: *Analyzer, entity: u32) Allocator.Error![]const u8 {
        const e = a.entities.items[entity];
        var names: std.Io.Writer.Allocating = .init(a.scratch);
        for (a.entityFields(entity)[e.key..][0..e.width]) |name| names.writer.print("{s}{s}", .{ if (names.written().len == 0) "" else ", ", name }) catch return error.OutOfMemory;
        return names.written();
    }

    /// An epigraph makes the iteration keys requirement parameters. Only
    /// the private results of the value's reads are existential here.
    fn valueRows(a: *Analyzer, r: @FieldType(Ast.Node.Data, "reducer")) Error!Ref {
        const token = a.tree.nodeMainToken(r.variables);
        const mark = a.pending.items.len;
        if (r.value != 0) {
            const value_node: Ast.Node.Index, const second_node: Ast.Node.Index = if (a.tree.nodeTag(r.value) == .reducer_arguments) a.tree.nodeData(r.value).node_and_node else .{ r.value, 0 };
            try a.typeReadKeys(r.value);
            _ = try a.lowerTerm(value_node);
            if (second_node != 0) _ = try a.lowerTerm(second_node);
        }
        const reads = a.pending.items[mark..];
        if (reads.len == 0) return a.unranged(r);
        var rows = reads[0].formula;
        var results: std.ArrayList(Ref) = .empty;
        for (reads) |read| {
            try results.append(a.gpa, read.result);
            try results.appendSlice(a.gpa, read.extra);
        }
        const bound = results.items;
        for (reads[1..]) |read| rows = try a.emit(read.token, .{ .logical_and = .{ .lhs = rows, .rhs = read.formula } }, null);
        a.pending.shrinkRetainingCapacity(mark);
        return a.emit(token, .{ .exists = .{ .variables = bound, .body = rows } }, null);
    }

    /// Gives the variables that are keys of a read in the term `index`
    /// the types of those keys, ahead of lowering it. A term is lowered
    /// left to right, and a field read needs the entity of its key: in
    /// `sum { j.cpu * assign[j, m] for j }` the read after it says what `j`
    /// is, as a `where` before the value would.
    fn typeReadKeys(a: *Analyzer, index: Ast.Node.Index) Error!void {
        const first = a.tree.firstToken(index);
        const last = a.tree.lastToken(index);
        const tags = a.tree.nodes.items(.tag);
        for (a.nodesBetween(first, last)) |node| {
            if (tags[node] != .read) continue;
            const read = a.readOf(node).?;
            const resolved = try a.resolveName(read.name);
            if (isStandard(resolved)) continue;
            // What is wrong with a read, lowering it reports.
            const id = a.names.get(resolved) orelse continue;
            const keys = (try a.readColumns(id, a.readWidth(read))) orelse continue;
            if (keys.len != read.arguments.len) continue;
            for (read.arguments, keys) |argument, key| {
                if (a.tree.nodeTag(argument) != .identifier) continue;
                const token = a.tree.nodeMainToken(argument);
                const variable = a.lookup(a.tree.tokenSlice(token)) orelse continue;
                try a.unifyColumn(id, key, a.inst_types.items[variable].?, token);
            }
        }
    }

    /// A reducer without `where` or `in` whose value reads no relation:
    /// nothing ranges its `for` variables.
    fn unranged(a: *Analyzer, r: @FieldType(Ast.Node.Data, "reducer")) Error {
        const variable = a.tree.listItems(r.variables).?[0];
        const token = a.tree.nodeMainToken(variable);
        return a.fail(.unbound_variable, token, "nothing ranges '{s}': give it a domain (`for {s} in relation`) or a formula (`for {s} where ...`), or read a relation with it in the value", .{ a.tree.tokenSlice(token), a.tree.tokenSlice(token), a.tree.tokenSlice(token) });
    }

    /// The comparison `lhs tag rhs` of two terms.
    fn lowerComparison(a: *Analyzer, tag: Ast.Node.Tag, token: Ast.TokenIndex, lhs_node: Ast.Node.Index, rhs_node: Ast.Node.Index) Error!Ref {
        const left = a.compositeOf(lhs_node);
        const right = a.compositeOf(rhs_node);
        if (left != null or right != null) {
            if (left != right) {
                const entity = (left orelse right).?;
                if (left != null and right != null) return a.fail(.type_mismatch, token, "a key of {s} is compared with a key of {s}", .{ a.entities.items[left.?].name, a.entities.items[right.?].name });
                return a.fail(.type_mismatch, token, "a key of {s} is {d} values and compares only with another key of {s}; compare a field, e.g. `x.{s}`", .{ a.entities.items[entity].name, a.entities.items[entity].width, a.entities.items[entity].name, a.entityFields(entity)[a.entities.items[entity].key] });
            }
            const lhs = try a.lowerComposite(lhs_node);
            const rhs = try a.lowerComposite(rhs_node);
            return a.compareKeys(tag, token, lhs.parts, rhs.parts);
        }
        const lhs = try a.lowerTerm(lhs_node);
        const rhs = try a.lowerTerm(rhs_node);
        return a.compare(tag, token, lhs, rhs);
    }

    /// Two keys of an entity with a composite key, column by column: equal
    /// when every column is, and ordered lexicographically.
    fn compareKeys(a: *Analyzer, tag: Ast.Node.Tag, token: Ast.TokenIndex, lhs: []const Ref, rhs: []const Ref) Error!Ref {
        assert(lhs.len == rhs.len and lhs.len > 1);
        switch (tag) {
            .equal, .not_equal => {
                var result: ?Ref = null;
                for (lhs, rhs) |l, r| {
                    const part = try a.compare(tag, token, l, r);
                    result = if (result) |previous| try a.emit(token, if (tag == .equal) .{ .logical_and = .{ .lhs = previous, .rhs = part } } else .{ .logical_or = .{ .lhs = previous, .rhs = part } }, null) else part;
                }
                return result.?;
            },
            .less, .less_equal, .greater, .greater_equal => {
                // From the last column: `l0 < r0 or (l0 = r0 and rest)`,
                // where the last column compares with `tag` itself.
                const strict: Ast.Node.Tag = if (tag == .less or tag == .less_equal) .less else .greater;
                var i = lhs.len - 1;
                var result = try a.compare(tag, token, lhs[i], rhs[i]);
                while (i != 0) {
                    i -= 1;
                    const before = try a.compare(strict, token, lhs[i], rhs[i]);
                    const same = try a.compare(.equal, token, lhs[i], rhs[i]);
                    const then = try a.emit(token, .{ .logical_and = .{ .lhs = same, .rhs = result } }, null);
                    result = try a.emit(token, .{ .logical_or = .{ .lhs = before, .rhs = then } }, null);
                }
                return result;
            },
            else => unreachable,
        }
    }

    fn compare(a: *Analyzer, tag: Ast.Node.Tag, token: Ast.TokenIndex, lhs: Ref, rhs: Ref) Error!Ref {
        try a.unify(a.inst_types.items[lhs].?, a.inst_types.items[rhs].?, token);
        if (tag != .equal and tag != .not_equal) try a.constrain(a.inst_types.items[lhs].?, all_types & ~bit(.bool), token);
        const binary: Inst.Binary = .{ .lhs = lhs, .rhs = rhs };
        const data: Inst.Data = switch (tag) {
            .equal => .{ .equal = binary },
            .not_equal => .{ .not_equal = binary },
            .less => .{ .less = binary },
            .less_equal => .{ .less_equal = binary },
            .greater => .{ .greater = binary },
            .greater_equal => .{ .greater_equal = binary },
            else => unreachable,
        };
        return a.emit(token, data, null);
    }

    /// `x >= std::math::abs[e]` is `x >= e and x >= -e`, `x >= max[a, b]` is
    /// `x >= a and x >= b`, and `x <= min[a, b]` is `x <= a and x <= b`
    /// (either way round): the same for data, and linear where the function
    /// of a decision value is not. Null for any other comparison.
    fn functionBound(a: *Analyzer, n: Ast.Node) Error!?Ref {
        if (n.tag != .greater_equal and n.tag != .less_equal) return null;
        const larger = n.data.node_and_node[@intFromBool(n.tag == .less_equal)];
        const smaller = n.data.node_and_node[@intFromBool(n.tag == .greater_equal)];
        for ([_]bool{ true, false }) |upper| {
            const read = a.readOf(a.ungrouped(if (upper) smaller else larger)) orelse continue;
            const function = builtinFunction(try a.resolveName(read.name)) orelse continue;
            if (function != (if (upper) types.Builtin.max else types.Builtin.min) and !(upper and function == .abs)) continue;
            if (read.arguments.len != function.arity().?) continue;
            const bound = try a.lowerTerm(if (upper) larger else smaller);
            const bound_type = a.inst_types.items[bound].?;
            var formula: ?Ref = null;
            for (read.arguments) |argument| {
                const input = try a.lowerTerm(argument);
                var part = try a.compare(if (upper) .greater_equal else .less_equal, n.main_token, bound, input);
                if (function == .abs) {
                    // Negation needs a signed type.
                    try a.constrain(bound_type, bit(.i32) | bit(.i64) | bit(.f32) | bit(.f64), n.main_token);
                    const zero = try a.emit(n.main_token, .{ .constant = .{ .u64 = 0 } }, bound_type);
                    const negated = try a.emit(n.main_token, .{ .subtract = .{ .lhs = zero, .rhs = input } }, bound_type);
                    const other = try a.compare(.greater_equal, n.main_token, bound, negated);
                    part = try a.emit(n.main_token, .{ .logical_and = .{ .lhs = part, .rhs = other } }, null);
                }
                formula = if (formula) |so_far| try a.emit(n.main_token, .{ .logical_and = .{ .lhs = so_far, .rhs = part } }, null) else part;
            }
            return formula;
        }
        return null;
    }

    fn membershipTerms(a: *Analyzer, token: Ast.TokenIndex, target: Ast.Node.Index, nodes: []const Ast.Node.Index, negative: bool) Error!Ref {
        const layout = try a.binderParams(target, nodes.len);
        var values: std.ArrayList(Ref) = try .initCapacity(a.scratch, nodes.len);
        var computed: std.ArrayList(Ref) = .empty;
        var temporaries: std.ArrayList(Ref) = .empty;
        for (nodes, 0..) |node, i| {
            const expected = if (layout) |list| list[i].entity else no_entity;
            const given = a.compositeOf(node);
            if (given != null or expected != no_entity) {
                if (given != expected) {
                    const name = a.tree.tokenSlice(a.tree.nodeMainToken(target));
                    if (expected == no_entity) return a.fail(.type_mismatch, a.tree.firstToken(node), "this is a key of {s}, but '{s}' does not hold keys of {s} here", .{ a.entities.items[given.?].name, name, a.entities.items[given.?].name });
                    if (given == null) return a.fail(.type_mismatch, a.tree.firstToken(node), "'{s}' holds keys of {s} here, which are {d} values: bind a variable of {s} (`x in {s}`), or one variable per column", .{ name, a.entities.items[expected].name, a.entities.items[expected].width, a.entities.items[expected].name, name });
                    return a.fail(.type_mismatch, a.tree.firstToken(node), "this is a key of {s}, but '{s}' holds keys of {s} here", .{ a.entities.items[given.?].name, name, a.entities.items[expected].name });
                }
                try values.appendSlice(a.scratch, (try a.lowerComposite(node)).parts);
                continue;
            }
            var value = try a.lowerTerm(node);
            if (!a.isVariable(value) and a.instructions.items[value].data != .constant) {
                const expression = value;
                value = try a.emit(token, .{ .variable = "$arithmetic" }, a.inst_types.items[expression].?);
                try temporaries.append(a.gpa, value);
                try computed.append(a.scratch, try a.emit(token, .{ .equal = .{ .lhs = value, .rhs = expression } }, null));
            }
            try values.append(a.scratch, value);
        }
        var result = try a.membership(target, values.items, negative);
        for (computed.items) |equation| result = try a.emit(token, .{ .logical_and = .{ .lhs = result, .rhs = equation } }, null);
        if (temporaries.items.len == 0) return result;
        return a.emit(token, .{ .exists = .{ .variables = temporaries.items, .body = result } }, null);
    }

    fn lowerFormula(a: *Analyzer, index: Ast.Node.Index, negative: bool) Error!Ref {
        const n = a.tree.node(index);
        switch (n.tag) {
            .is_true => {
                const operand = a.tree.node(a.ungrouped(n.data.node));
                if (operand.tag == .identifier) if (a.identifierBinding(operand)) |binding| {
                    if (binding.formula) {
                        const shift = try binding.local.?.predicate(a, negative, n.main_token);
                        return shift.map(binding.ref);
                    }
                };
                const lhs = try a.lowerTerm(n.data.node);
                const ty = try a.newType();
                try a.constrain(ty, bit(.bool), n.main_token);
                const rhs = try a.emit(n.main_token, .{ .constant = .{ .bool = true } }, ty);
                return a.compare(.equal, n.main_token, lhs, rhs);
            },
            .block => {
                const top = a.bindings.items.len;
                defer a.bindings.shrinkRetainingCapacity(top);
                try a.lowerLocals(n.data.block.items);
                return a.lowerFormula(n.data.block.body, negative);
            },
            .external => {
                const external = n.data.external;
                const table_ref = try a.lowerTerm(external.table);
                const table = a.instructions.items[table_ref].data.constant.string;
                const table_token = a.tree.nodeMainToken(external.table);
                if (table.len == 0) return a.fail(.invalid_literal, n.main_token, "external table name must not be empty", .{});
                const schema: ?[]const Catalog.Column = if (a.catalog) |catalog| switch (try catalog.resolve(a.scratch, table)) {
                    .columns => |cols| cols,
                    .failure => |failure| return a.fail(switch (failure.kind) {
                        .invalid_name => .invalid_literal,
                        .unknown_table => .unknown_table,
                        .catalog_error => .catalog_error,
                    }, table_token, "{s}", .{failure.message}),
                } else null;
                const terms = a.tree.span(external.arguments);
                if (schema) |source_columns| if (source_columns.len != terms.len)
                    return a.fail(.arity_mismatch, table_token, "'{s}' has {d} column{s}; the reference lists {d}", .{ table, source_columns.len, if (source_columns.len == 1) "" else "s", terms.len });
                var read: usize = 0;
                for (terms) |term| read += @intFromBool(!a.isAnything(term));
                const columns = try a.gpa.alloc(u32, read);
                const arguments = try a.gpa.alloc(Ref, read);
                try a.external_columns.ensureUnusedCapacity(a.scratch, read);
                var next: usize = 0;
                for (terms, 0..) |term, i| {
                    if (a.isAnything(term)) continue;
                    const token = a.tree.nodeMainToken(term);
                    const source: ?Type = if (schema) |source_columns| switch (source_columns[i].kind) {
                        .typed => |source| source,
                        .text => null,
                        .unsupported => return a.fail(.unsupported_column_type, token, "column {d} of '{s}' ({s}) has unsupported source type {s}", .{ i + 1, table, source_columns[i].name, source_columns[i].type_name }),
                        .missing => return a.fail(.unknown_column, token, "column {d} of '{s}' is not in this run's input snapshot (expressions read only the columns the model read)", .{ i + 1, table }),
                    } else null;
                    if (schema) |source_columns| try a.checkColumnOrder(table, source_columns, term, i);
                    const value = try a.lowerTerm(term);
                    a.external_columns.appendAssumeCapacity(.{
                        .type_var = a.inst_types.items[value].?,
                        .source = source,
                        .source_name = if (schema) |source_columns| source_columns[i].name else "",
                        .source_type_name = if (schema) |source_columns| source_columns[i].type_name else "",
                        .table = table,
                        .column = @intCast(i),
                        .token = token,
                    });
                    columns[next] = @intCast(i);
                    arguments[next] = value;
                    next += 1;
                }
                assert(next == read);
                return a.emit(n.main_token, .{ .external = .{ .table = table, .width = @intCast(terms.len), .columns = columns, .arguments = arguments } }, null);
            },
            // Parentheses group; floating results pass through them.
            .grouped => return a.lowerFormula(n.data.node, negative),
            .range_binding => {
                const bound = n.data.node_and_node[0];
                const nodes: []const Ast.Node.Index = if (a.tree.nodeTag(bound) == .variables or a.tree.nodeTag(bound) == .tuple) a.tree.listItems(bound).? else &.{bound};
                return a.membershipTerms(n.main_token, n.data.node_and_node[1], nodes, negative);
            },
            .call => {
                const call = a.tree.fullCall(index).?;
                if (a.localNameBinding(call.name)) |binding| {
                    if (binding.domain != null or binding.domain_source != null)
                        return a.fail(.type_mismatch, n.main_token, "'{s}' is a local domain, not a callable relation; use `in`", .{binding.name});
                    if (binding.formula) return a.fail(.type_mismatch, n.main_token, "'{s}' is a formula; use its name without parentheses", .{binding.name});
                }
                const name = try a.resolveName(call.name);
                if (isStandard(name)) {
                    if (stringFunction(name)) |function| {
                        try a.checkArity(2, call.arguments.len, n.main_token);
                        const lhs = try a.lowerTerm(call.arguments[0]);
                        const rhs = try a.lowerTerm(call.arguments[1]);
                        try a.constrain(a.inst_types.items[lhs].?, bit(.string), n.main_token);
                        try a.constrain(a.inst_types.items[rhs].?, bit(.string), n.main_token);
                        const ty = try a.newType();
                        try a.constrain(ty, bit(.bool), n.main_token);
                        const expression = try a.emit(n.main_token, .{ .string_match = .{ .function = function, .lhs = lhs, .rhs = rhs } }, ty);
                        const value = try a.emit(n.main_token, .{ .constant = .{ .bool = true } }, ty);
                        return a.emit(n.main_token, .{ .equal = .{ .lhs = expression, .rhs = value } }, null);
                    }
                    if (std.mem.eql(u8, name, "std::math::pi")) {
                        try a.checkArity(1, call.arguments.len, n.main_token);
                        const result = try a.lowerTerm(call.arguments[0]);
                        if (!a.isVariable(result)) return a.fail(.invalid_declaration, n.main_token, "the result of a std::math function goes in a variable, e.g. `std::math::sqrt(x, root)`", .{});
                        const ty = a.inst_types.items[result].?;
                        try a.constrain(ty, bit(.f64), n.main_token);
                        const value = try a.emit(n.main_token, .{ .constant = .{ .f64 = std.math.pi } }, ty);
                        return a.emit(n.main_token, .{ .equal = .{ .lhs = result, .rhs = value } }, null);
                    }
                    if (mathFunction(name)) |function| {
                        try a.checkArity(2, call.arguments.len, n.main_token);
                        const input = try a.lowerTerm(call.arguments[0]);
                        const result = try a.lowerTerm(call.arguments[1]);
                        if (!a.isVariable(result)) return a.fail(.invalid_declaration, n.main_token, "the result of a std::math function goes in a variable, e.g. `std::math::sqrt(x, root)`", .{});
                        try a.constrain(a.inst_types.items[input].?, numeric_types, n.main_token);
                        const result_type = a.inst_types.items[result].?;
                        try a.constrain(result_type, bit(.f64), n.main_token);
                        const expression = try a.emit(n.main_token, .{ .math = .{ .function = function, .input = input } }, result_type);
                        return a.emit(n.main_token, .{ .equal = .{ .lhs = result, .rhs = expression } }, null);
                    }
                    if (builtinFunction(name)) |function| return a.lowerBuiltin(n.main_token, function, call.arguments);
                    return a.fail(.unknown_builtin, n.main_token, "unknown builtin '{s}'", .{name});
                }
                for (call.arguments) |arg| {
                    if (a.tree.nodeTag(arg) == .defaulted) return a.lowerDefaultedCall(n.main_token, call, negative);
                }
                return a.lowerRelationCall(n.main_token, call, negative, .value);
            },
            .logical_not => {
                const old = a.bounds_forbidden;
                a.bounds_forbidden = true;
                defer a.bounds_forbidden = old;
                // Reads, fields and casts stay inside the negation, scoped at
                // the comparison or call that reads them: `not cap[m] > 0.0`
                // is `not exists c { cap(m, c) and c > 0.0 }`, so `not` is
                // classical (`a implies b` is `not a or b`, De Morgan holds)
                // and holds for a key without the row.
                const operand = try a.lowerPredicate(n.data.node, !negative);
                return a.emit(n.main_token, .{ .logical_not = operand }, null);
            },
            .logical_and, .logical_or => {
                const old = a.bounds_forbidden;
                a.bounds_forbidden = old or n.tag == .logical_or;
                defer a.bounds_forbidden = old;
                // A field read belongs to its own branch of `or`: the other
                // branch holds for keys without that row. Under `and` it
                // floats on to the formula around the conjunction.
                const disjunct = n.tag == .logical_or;
                const lhs = if (disjunct) try a.lowerPredicate(n.data.node_and_node[0], negative) else try a.lowerOperand(n.data.node_and_node[0], negative);
                const rhs = if (disjunct) try a.lowerPredicate(n.data.node_and_node[1], negative) else try a.lowerOperand(n.data.node_and_node[1], negative);
                const binary: Inst.Binary = .{ .lhs = lhs, .rhs = rhs };
                return a.emit(n.main_token, if (n.tag == .logical_and) .{ .logical_and = binary } else .{ .logical_or = binary }, null);
            },
            .exists, .forall => {
                const old = a.bounds_forbidden;
                a.bounds_forbidden = old or n.tag == .forall;
                defer a.bounds_forbidden = old;
                const q = a.tree.fullQuantifier(index).?;
                const top = a.bindings.items.len;
                defer {
                    assert(a.bindings.items.len >= top);
                    a.bindings.shrinkRetainingCapacity(top);
                }
                const variables = try a.declareBinders(q.variables, q.relation, top);
                // A unary relation, a range or an entity is the domain of a
                // `forall` instruction; `in` over keys or several columns
                // selects like a filter.
                const direct = if (q.relation) |relation_node| unary: {
                    if (a.tree.nodeTag(relation_node) == .comprehension or a.localDomain(relation_node) != null) break :unary false;
                    const named = try a.referencedRelation(a.domainSource(relation_node));
                    break :unary variables.len == 1 and (a.isEntity(named) or a.columns.items[named].len == 1);
                } else false;
                if (n.tag == .exists) {
                    // `exists x in r where f { b }` is `exists x { x in r and f and b }`.
                    var body: ?Ref = null;
                    if (q.relation) |relation_node| body = try a.membership(relation_node, variables, negative);
                    for ([_]?Ast.Node.Index{ q.filter, q.body }) |part| if (part) |node| {
                        const lowered = try a.lowerPredicate(node, negative);
                        body = if (body) |lhs| try a.emit(n.main_token, .{ .logical_and = .{ .lhs = lhs, .rhs = lowered } }, null) else lowered;
                    };
                    assert(a.bindings.items.len == top + q.variables.len);
                    return a.emit(n.main_token, .{ .exists = .{ .variables = variables, .body = body.? } }, null);
                }
                if (!direct or q.filter != null) {
                    // `forall v where d { b }` is `not exists v { d and not b }`.
                    // The body keeps its field reads: an instance without
                    // the row does not satisfy it.
                    var selected: ?Ref = if (q.relation) |relation_node| try a.membership(relation_node, variables, !negative) else null;
                    if (q.filter) |filter| {
                        const lowered = try a.lowerPredicate(filter, !negative);
                        selected = if (selected) |lhs| try a.emit(n.main_token, .{ .logical_and = .{ .lhs = lhs, .rhs = lowered } }, null) else lowered;
                    }
                    const holds = try a.lowerPredicate(q.body, negative);
                    const fails = try a.emit(n.main_token, .{ .logical_not = holds }, null);
                    const counterexample = try a.emit(n.main_token, .{ .logical_and = .{ .lhs = selected.?, .rhs = fails } }, null);
                    const found = try a.emit(n.main_token, .{ .exists = .{ .variables = variables, .body = counterexample } }, null);
                    return a.emit(n.main_token, .{ .logical_not = found }, null);
                }
                // A unary relation, a range or an entity, unfiltered.
                const relation_node = q.relation.?;
                const named = try a.referencedRelation(a.domainSource(relation_node));
                const id = if (a.isEntity(named)) a.keysOf(named).? else named;
                try a.checkArity(1, a.columns.items[id].len, a.tree.nodeMainToken(relation_node));
                try a.unify(a.inst_types.items[variables[0]].?, a.columns.items[id][0], n.main_token);
                // forall is antitone in its domain, monotone in its body.
                try a.dependency(id, !negative, a.tree.nodeMainToken(relation_node));
                const body = try a.lowerPredicate(q.body, negative);
                assert(a.bindings.items.len == top + q.variables.len);
                return a.emit(n.main_token, .{ .forall = .{ .variable = variables[0], .relation = id, .body = body } }, null);
            },
            .implies => {
                // `a implies b` is `not a or b`. Leading an expectation or a
                // requirement it selects instances instead (`lowerCheck`),
                // which holds for the same assignments.
                const old = a.bounds_forbidden;
                a.bounds_forbidden = true;
                defer a.bounds_forbidden = old;
                const antecedent = try a.lowerPredicate(n.data.node_and_node[0], !negative);
                const fails = try a.emit(n.main_token, .{ .logical_not = antecedent }, null);
                const consequent = try a.lowerPredicate(n.data.node_and_node[1], negative);
                return a.emit(n.main_token, .{ .logical_or = .{ .lhs = fails, .rhs = consequent } }, null);
            },
            .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => {
                // Directly targeting a variable is only an optimization in
                // a conjunctive scope. In particular, `not` cannot bind it
                // and a `forall` variable already has a value to compare.
                if (n.tag == .equal and !a.bounds_forbidden) if (try a.reducerEquation(n, negative)) |formula| return formula;
                const operands = n.data.node_and_node;
                const left = a.decisionOperand(operands[0]);
                const right = a.decisionOperand(operands[1]);
                if (left orelse right) |decision| {
                    if (a.bounds_forbidden or (left != null and right != null) or
                        (n.tag != .equal and n.tag != .less_equal and n.tag != .greater_equal))
                        return a.fail(.invalid_declaration, n.main_token, "a `choose` body bounds its decisions with `=`, `<=` or `>=` comparisons against data, joined by `and`; state other conditions in a `require`", .{});
                    const endpoint = try a.lowerTerm(operands[@intFromBool(left != null)]);
                    const ty = a.inst_types.items[endpoint].?;
                    try a.constrain(ty, numeric_types, n.main_token);
                    // A fresh, free output carries the endpoint out of any enclosing exists.
                    const value = try a.emit(n.main_token, .{ .variable = "$bound" }, ty);
                    try a.decision_bounds.append(a.scratch, .{
                        .decision = decision,
                        .side = if (n.tag == .equal) .fixed else if ((n.tag == .greater_equal) == (left != null)) .lower else .upper,
                        .value = value,
                    });
                    return a.emit(n.main_token, .{ .equal = .{ .lhs = value, .rhs = endpoint } }, null);
                }
                if (try a.functionBound(n)) |formula| return formula;
                return a.lowerComparison(n.tag, n.main_token, n.data.node_and_node[0], n.data.node_and_node[1]);
            },
            else => return a.fail(.invalid_literal, n.main_token, "expected a predicate or comparison", .{}),
        }
    }

    fn freeVariables(a: *Analyzer, ref: Ref, used: RefMask) Allocator.Error!void {
        switch (a.instructions.items[ref].data) {
            .math => |math| try a.freeVariables(math.input, used),
            .convert => |conv| try a.freeVariables(conv.input, used),
            .builtin => |b| for (b.inputs) |input| try a.freeVariables(input, used),
            .string_match => |s| {
                try a.freeVariables(s.lhs, used);
                try a.freeVariables(s.rhs, used);
            },
            .arg, .variable => used.set(ref, true),
            .call => |call| for (call.arguments) |arg| {
                try a.freeVariables(arg, used);
            },
            .external => |external| for (external.arguments) |arg| {
                try a.freeVariables(arg, used);
            },
            .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .logical_and, .logical_or => |b| {
                try a.freeVariables(b.lhs, used);
                try a.freeVariables(b.rhs, used);
            },
            .logical_not => |r| try a.freeVariables(r, used),
            .exists => |q| {
                try a.freeVariables(q.body, used);
                for (q.variables) |v| used.set(v, false);
            },
            .forall => |q| {
                try a.freeVariables(q.body, used);
                used.set(q.variable, false);
            },
            .reduce => |r| {
                for (r.groups) |v| used.set(v, true);
                for (r.aggregates) |agg| used.set(agg.result, true);
            },
            else => {},
        }
    }

    /// Defaults among several numeric candidates, most preferred first.
    const numeric_preference = [_]Type{ .i64, .u64, .f64, .u128, .i32, .u32, .u8, .f32 };

    /// A single candidate is the type. Several numeric candidates default by
    /// `numeric_preference`, except that a variable only known to be numeric
    /// (no literal narrowed it) stays uninferred.
    fn resolvedType(a: *Analyzer, id: TypeVar, loc: Location) Error!Type {
        const cell = a.cells.items[a.root(id)];
        if (@popCount(cell.mask) == 1) return @fromBackingInt(@intCast(@ctz(cell.mask)));
        if (!inferred(cell)) return a.failAt(.uninferred_type, loc, "cannot infer scalar type; add a type to the head, literal rows, or a constraining literal", .{});
        for (numeric_preference) |ty| if (cell.mask & bit(ty) != 0) return ty;
        unreachable;
    }

    /// A numeric literal constant in the type inference chose. The literal's
    /// mask admitted `ty`, so integers fit and floats are in range.
    fn coerceConstant(value: Value, ty: Type) Value {
        return switch (ty) {
            inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |target| blk: {
                const T = comptime Type.Native(target);
                const converted: T = switch (value) {
                    inline .u8, .u32, .u64, .u128, .i32, .i64 => |v| if (comptime target.isFloat()) @floatFromInt(v) else @intCast(v),
                    inline .f32, .f64 => |v| if (comptime target.isFloat()) @floatCast(v) else unreachable,
                    .string, .bool => unreachable,
                };
                break :blk @unionInit(Value, @tagName(target), converted);
            },
            .string, .bool, .unknown => value,
        };
    }

    /// Whether `resolvedType` picks a type for a cell with `cell`'s mask.
    fn inferred(cell: Cell) bool {
        if (@popCount(cell.mask) == 1) return true;
        return cell.mask != 0 and cell.mask & ~numeric_types == 0 and
            (cell.mask != numeric_types or cell.integer_literal);
    }

    /// Types every external column from inference over the whole program.
    /// A typed source column (DuckDB) admits only the types that read every
    /// value of it (`Catalog.accepts`) and is read as its own type when
    /// inference would not pick one. Text columns (CSV) parse as any type, so
    /// the model has to determine theirs.
    fn typeExternalColumns(a: *Analyzer) Error!void {
        for (a.external_columns.items) |column| {
            if (column.source) |source| {
                var accepted: Mask = 0;
                for (Type.numerics ++ [_]Type{ .string, .bool }) |ty| {
                    if (Catalog.accepts(source, ty)) accepted |= bit(ty);
                }
                const current = a.cells.items[a.root(column.type_var)].mask;
                if (current & accepted == 0) {
                    var buffer: [maskNameCapacity]u8 = undefined;
                    return a.fail(.type_mismatch, column.token, "column {d} of '{s}' ({s}) is {s}, which does not read as {s}", .{ column.column + 1, column.table, column.source_name, column.source_type_name, maskName(&buffer, current) });
                }
                try a.constrain(column.type_var, accepted, column.token);
                if (!inferred(a.cells.items[a.root(column.type_var)]) and current & bit(source) != 0)
                    try a.constrain(column.type_var, bit(source), column.token);
            }
            if (!inferred(a.cells.items[a.root(column.type_var)]))
                return a.fail(.uninferred_type, column.token, "cannot infer the type of column {d} of '{s}'; bind it to a head parameter or compare it with a typed value", .{ column.column + 1, column.table });
        }
    }

    fn resolveTypes(a: *Analyzer) Error!void {
        assert(a.instructions.items.len == a.inst_types.items.len);
        assert(a.relations.items.len == a.columns.items.len);
        const status = progress.start("Resolving types", 0);
        defer status.end();
        const block = profile.beginBlock("air.resolve_types");
        defer profile.endBlock(block);
        for (a.instructions.items, a.inst_types.items) |*inst, ty| {
            if (ty) |id| {
                inst.result_kind = .{ .scalar = try a.resolvedType(id, inst.location) };
                if (inst.data == .constant) inst.data.constant = coerceConstant(inst.data.constant, inst.result_kind.scalar);
            }
        }
        // A constant `orelse` takes the type of its aggregate's result.
        for (a.instructions.items) |inst| if (inst.data == .reduce) for (@constCast(inst.data.reduce.aggregates)) |*agg| {
            if (agg.default) |value| agg.default = coerceConstant(value, try a.resolvedType(a.inst_types.items[agg.result].?, inst.location));
        };
        for (a.relations.items, a.columns.items) |*relation_item, cols| {
            const schema = try a.gpa.alloc(Type, cols.len);
            for (cols, schema) |col, *ty| ty.* = try a.resolvedType(col, a.locations[0]);
            relation_item.columns = schema;
        }
    }

    fn isVariable(a: *const Analyzer, ref: Ref) bool {
        return switch (a.instructions.items[ref].data) {
            .arg, .variable => true,
            else => false,
        };
    }

    fn isBound(a: *const Analyzer, ref: Ref, bound: RefMask) bool {
        return valueKnown(a.instructions.items, ref, bound);
    }

    fn bind(a: *const Analyzer, ref: Ref, bound: RefMask) bool {
        if (!a.isVariable(ref) or bound.get(ref)) return false;
        bound.set(ref, true);
        return true;
    }

    // Binding analysis is a monotone fixed point, independent of conjunction
    // order. OR exports only the intersection; NOT and forall export nothing.
    fn saturate(a: *Analyzer, ref: Ref, bound: RefMask) Allocator.Error!void {
        // Expansion may append instructions while checks still use template refs.
        assert(bound.start + bound.bits.bit_length <= a.instructions.items.len);
        assert(ref >= bound.start and ref - bound.start < bound.bits.bit_length);
        // Each successful round must bind at least one previously unbound ref.
        var rounds: usize = 0;
        while (try a.propagate(ref, bound)) {
            rounds += 1;
            assert(rounds <= bound.bits.bit_length);
        }
    }

    fn propagate(a: *Analyzer, ref: Ref, bound: RefMask) Allocator.Error!bool {
        var changed = false;
        switch (a.instructions.items[ref].data) {
            .reduce => |reduce| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                if (reduce.input) |input| try a.saturate(input, inner);
                if (!a.ranging_heads) for (reduce.groups) |group| if (inner.get(group)) {
                    changed = a.bind(group, bound) or changed;
                };
                for (reduce.aggregates) |agg| {
                    const ready = for (agg.arguments) |arg| {
                        if (!a.isBound(arg, inner)) break false;
                    } else true;
                    if (ready) changed = a.bind(agg.result, bound) or changed;
                }
            },
            .call => |call| {
                if (a.bound_relations.len != 0 and a.bound_relations[call.relation]) {
                    changed = try a.propagateBoundCall(call.relation, call.arguments, bound);
                } else for (call.arguments) |arg| {
                    changed = a.bind(arg, bound) or changed;
                }
            },
            .external => |external| for (external.arguments) |arg| {
                changed = a.bind(arg, bound) or changed;
            },
            .equal => |b| {
                if (a.isBound(b.lhs, bound)) changed = a.bind(b.rhs, bound) or changed;
                if (a.isBound(b.rhs, bound)) changed = a.bind(b.lhs, bound) or changed;
            },
            .logical_and => |b| {
                // Branch-local reads cannot replace the domain that the
                // guard partitions, even if both branches mention the key.
                if (a.ranging_heads and a.instructions.items[b.lhs].value_guard) return false;
                changed = try a.propagate(b.lhs, bound);
                changed = (try a.propagate(b.rhs, bound)) or changed;
            },
            .logical_or => |b| {
                const left = try bound.copy(a.scratch);
                defer left.deinit(a.scratch);
                const right = try bound.copy(a.scratch);
                defer right.deinit(a.scratch);
                try a.saturate(b.lhs, left);
                try a.saturate(b.rhs, right);
                left.intersect(right);
                changed = bound.merge(left) or changed;
            },
            .exists => |q| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                try a.saturate(q.body, inner);
                for (q.variables) |variable| inner.set(variable, false);
                changed = bound.merge(inner) or changed;
            },
            else => {},
        }
        return changed;
    }

    fn requireBound(a: *Analyzer, ref: Ref, bound: RefMask) Error!void {
        switch (a.instructions.items[ref].data) {
            .math => |math| return a.requireBound(math.input, bound),
            .convert => |conv| return a.requireBound(conv.input, bound),
            .builtin => |b| for (b.inputs) |input| try a.requireBound(input, bound),
            .string_match => |s| {
                try a.requireBound(s.lhs, bound);
                try a.requireBound(s.rhs, bound);
            },
            .add, .subtract, .multiply, .divide, .remainder => |pair| {
                try a.requireBound(pair.lhs, bound);
                return a.requireBound(pair.rhs, bound);
            },
            else => {},
        }
        if (a.isBound(ref, bound)) return;
        const inst = a.instructions.items[ref];
        const name = switch (inst.data) {
            .arg, .variable => |name| name,
            else => unreachable,
        };
        const failure = a.failAt(.unsafe_variable, inst.location, "variable '{s}' has no finite range in this branch", .{name});
        if (failure == error.AnalysisFailed and inst.data == .variable and a.expanded_formals.contains(ref))
            a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "'{s}' is a parameter of the helper called here, whose body computes from it and does not bind it; pass a value that is bound around the call.", .{name});
        if (failure == error.AnalysisFailed and inst.data == .arg)
            a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "'{s}' is a head parameter, and only an entity type ranges a parameter over its rows; a scalar type does not. Bind '{s}' in the body, e.g. `{s} in 1..10` or a relation call `r({s})`.", .{ name, name, name, name });
        return failure;
    }

    /// Check free references under NOT/forall without mistaking locally
    /// quantified variables for inputs supplied by the enclosing scope.
    fn requireInputs(a: *Analyzer, ref: Ref, bound: RefMask) Error!void {
        switch (a.instructions.items[ref].data) {
            .math => |math| try a.requireInputs(math.input, bound),
            .convert => |conv| try a.requireInputs(conv.input, bound),
            .builtin => |b| for (b.inputs) |input| try a.requireInputs(input, bound),
            .string_match => |s| {
                try a.requireInputs(s.lhs, bound);
                try a.requireInputs(s.rhs, bound);
            },
            // Source restrictions are checked by lowerReducer. The generated
            // absence test can contain a nested contribution definition.
            .reduce => |reduce| for (reduce.groups) |group| try a.requireBound(group, bound),
            .arg, .variable => try a.requireBound(ref, bound),
            .call => |call| for (call.arguments) |arg| {
                try a.requireBound(arg, bound);
            },
            .external => |external| for (external.arguments) |arg| {
                try a.requireBound(arg, bound);
            },
            .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .logical_and, .logical_or => |b| {
                try a.requireInputs(b.lhs, bound);
                try a.requireInputs(b.rhs, bound);
            },
            .logical_not => |operand| try a.requireInputs(operand, bound),
            .exists => |q| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                for (q.variables) |variable| inner.set(variable, true);
                try a.requireInputs(q.body, inner);
            },
            .forall => |q| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                inner.set(q.variable, true);
                try a.requireInputs(q.body, inner);
            },
            else => {},
        }
    }

    fn validatePredicate(a: *Analyzer, ref: Ref, bound: RefMask) Error!void {
        try a.saturate(ref, bound);
        return a.validateSaturated(ref, bound);
    }

    /// `validatePredicate` with `bound` already saturated for `ref`: the
    /// fixed point of a conjunction holds for each of its conjuncts, so they
    /// are not saturated again (that would cost O(k²) for k conjuncts).
    fn validateSaturated(a: *Analyzer, ref: Ref, bound: RefMask) Error!void {
        switch (a.instructions.items[ref].data) {
            .external => |external| for (external.arguments) |arg| {
                try a.requireBound(arg, bound);
            },
            .reduce => |reduce| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                for (reduce.aggregates) |agg| inner.set(agg.result, false);
                if (reduce.input) |input| try a.validatePredicate(input, inner);
                for (reduce.locals) |local| try a.requireBound(local, inner);
                for (reduce.groups) |group| try a.requireBound(group, inner);
                for (reduce.aggregates) |agg| for (agg.arguments) |arg| {
                    try a.requireBound(arg, inner);
                };
                inner.clear();
                for (reduce.groups) |group| inner.set(group, true);
                for (reduce.aggregates) |agg| inner.set(agg.result, true);
                if (reduce.post) |post| try a.validatePredicate(post, inner);
            },
            .logical_and => |b| {
                try a.validateSaturated(b.lhs, bound);
                try a.validateSaturated(b.rhs, bound);
            },
            .logical_or => |b| {
                const left = try bound.copy(a.scratch);
                defer left.deinit(a.scratch);
                const right = try bound.copy(a.scratch);
                defer right.deinit(a.scratch);
                try a.validatePredicate(b.lhs, left);
                try a.validatePredicate(b.rhs, right);
            },
            .logical_not => |operand| {
                try a.requireInputs(operand, bound);
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                try a.validatePredicate(operand, inner);
            },
            .exists => |q| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                try a.validatePredicate(q.body, inner);
                if (a.instructions.items[q.body].data != .reduce)
                    for (q.variables) |variable| try a.requireBound(variable, inner);
            },
            .forall => |q| {
                const inner = try bound.copy(a.scratch);
                defer inner.deinit(a.scratch);
                inner.set(q.variable, true);
                try a.requireInputs(q.body, inner);
                try a.validatePredicate(q.body, inner);
            },
            .equal, .not_equal, .less, .less_equal, .greater, .greater_equal => |b| {
                try a.requireBound(b.lhs, bound);
                try a.requireBound(b.rhs, bound);
            },
            else => {},
        }
    }

    /// Infer the bindings a symbolic call can produce from its caller's inputs.
    /// Every union branch must provide a finite binding for an exported column.
    fn propagateBoundCall(a: *Analyzer, relation_id: RelationId, arguments: []const Ref, bound: RefMask) Allocator.Error!bool {
        assert(arguments.len == a.relations.items[relation_id].columns.len);
        if (a.binding_active[relation_id]) return false;
        a.binding_active[relation_id] = true;
        defer a.binding_active[relation_id] = false;
        const outputs = try a.scratch.alloc(bool, arguments.len);
        defer a.scratch.free(outputs);
        @memset(outputs, true);
        for (a.definition_index.get(relation_id)) |index| {
            const definition = a.definitions.items[index];
            switch (a.instructions.items[definition.body].data) {
                .facts, .empty => continue,
                else => {},
            }
            const inner = try RefMask.init(a.scratch, definition.start, definition.end);
            defer inner.deinit(a.scratch);
            for (definition.parameters, arguments) |parameter, arg| inner.set(parameter, a.isBound(arg, bound));
            try a.saturate(definition.body, inner);
            for (definition.parameters, outputs) |parameter, *output| output.* = output.* and inner.get(parameter);
        }
        var changed = false;
        for (arguments, outputs) |arg, output| if (output) {
            changed = a.bind(arg, bound) or changed;
        };
        return changed;
    }

    /// Relations that cannot be enumerated independently become call-site
    /// predicates. This semantic expansion runs even with plan optimization off.
    fn inlineBoundRelations(a: *Analyzer) Error!void {
        const block = profile.beginBlock("air.inline_bound_relations");
        defer profile.endBlock(block);
        const has_predicates = for (a.definitions.items) |definition| {
            switch (a.instructions.items[definition.body].data) {
                .facts, .empty => {},
                else => break true,
            }
        } else false;
        if (!has_predicates) return;
        a.definition_index = try DefinitionIndex.init(a.scratch, a.relations.items.len, a.definitions.items);
        a.bound_relations = try a.scratch.alloc(bool, a.relations.items.len);
        a.binding_active = try a.scratch.alloc(bool, a.relations.items.len);
        @memset(a.bound_relations, false);
        @memset(a.binding_active, false);
        while (true) {
            var changed = false;
            for (a.definitions.items) |definition| {
                if (a.bound_relations[definition.relation] or a.relations.items[definition.relation].kind != .relation) continue;
                // An expectation's instances are enumerated, never a predicate of
                // its callers: an unbounded one is an error (`checkSafety`).
                if (a.relations.items[definition.relation].instances) continue;
                switch (a.instructions.items[definition.body].data) {
                    .facts, .empty => continue,
                    else => {},
                }
                const bound = try RefMask.init(a.scratch, definition.start, definition.end);
                defer bound.deinit(a.scratch);
                try a.saturate(definition.body, bound);
                for (definition.parameters) |parameter| if (!bound.get(parameter)) {
                    a.bound_relations[definition.relation] = true;
                    changed = true;
                    break;
                };
            }
            if (!changed) break;
        }
        if (std.mem.indexOfScalar(bool, a.bound_relations, true) == null) return;
        var expansion: BoundExpansion = .{
            .a = a,
            .templates = try a.scratch.dupe(Definition, a.definitions.items),
            .active = try a.scratch.alloc(bool, a.bound_relations.len),
            .used = try a.scratch.alloc(bool, a.bound_relations.len),
            .fact_relations = try a.scratch.alloc(?RelationId, a.definitions.items.len),
        };
        @memset(expansion.active, false);
        @memset(expansion.used, false);
        @memset(expansion.fact_relations, null);
        for (expansion.templates) |definition| {
            if (a.bound_relations[definition.relation]) continue;
            if (!expansion.needsExpansion(definition.body)) {
                try expansion.definitions.append(a.gpa, definition);
                continue;
            }
            var mapping: std.AutoHashMapUnmanaged(Ref, Ref) = .empty;
            defer mapping.deinit(a.scratch);
            const start: Ref = @intCast(a.instructions.items.len);
            const parameters = try expansion.refs(definition.parameters, &mapping);
            const body = try expansion.clone(definition.body, &mapping);
            const bounds = try a.gpa.dupe(Definition.Bound, definition.bounds);
            for (bounds) |*bound| bound.value = mapping.get(bound.value).?;
            try expansion.definitions.append(a.gpa, .{
                .relation = definition.relation,
                .parameters = parameters,
                .bounds = bounds,
                .start = start,
                .end = @intCast(a.instructions.items.len),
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
            if (a.skipped_outputs.count() != 0 or a.skipped_expects.count() != 0) break;
            if (!a.bound_relations[definition.relation] or expansion.used[definition.relation]) continue;
            const has_caller = for (a.edges.items) |edge| {
                if (edge.to == definition.relation and edge.from != edge.to) break true;
            } else false;
            if (has_caller != called) continue;
            const bound = try RefMask.init(a.scratch, definition.start, definition.end);
            defer bound.deinit(a.scratch);
            try a.saturate(definition.body, bound);
            for (definition.parameters) |parameter| try a.requireBound(parameter, bound);
        };
        a.definitions = expansion.definitions;
        for (a.bound_relations, a.relations.items[0..a.bound_relations.len]) |symbolic, *signature|
            signature.requires_binding = symbolic;
        // All remaining calls enumerate finite relations; symbolic calls are gone.
        a.bound_relations = &.{};
    }

    const BoundExpansion = struct {
        a: *Analyzer,
        templates: []const Definition,
        active: []bool,
        used: []bool,
        fact_relations: []?RelationId,
        definitions: std.ArrayList(Definition) = .empty,

        fn needsExpansion(e: *const BoundExpansion, ref: Ref) bool {
            return switch (e.a.instructions.items[ref].data) {
                .call => |call| e.a.bound_relations[call.relation],
                .logical_and, .logical_or => |pair| e.needsExpansion(pair.lhs) or e.needsExpansion(pair.rhs),
                .logical_not => |operand| e.needsExpansion(operand),
                .exists => |q| e.needsExpansion(q.body),
                .forall => |q| e.a.bound_relations[q.relation] or e.needsExpansion(q.body),
                .reduce => |r| (if (r.input) |input| e.needsExpansion(input) else false) or (if (r.post) |post| e.needsExpansion(post) else false),
                else => false,
            };
        }

        fn emit(e: *BoundExpansion, original: Inst, data: Inst.Data) Allocator.Error!Ref {
            assert(e.a.instructions.items.len == e.a.inst_types.items.len);
            const ref: Ref = @intCast(e.a.instructions.items.len);
            var inst = original;
            inst.data = data;
            try e.a.instructions.ensureUnusedCapacity(e.a.gpa, 1);
            try e.a.inst_types.ensureUnusedCapacity(e.a.scratch, 1);
            e.a.instructions.appendAssumeCapacity(inst);
            e.a.inst_types.appendAssumeCapacity(null);
            return ref;
        }

        fn refs(e: *BoundExpansion, source: []const Ref, mapping: *std.AutoHashMapUnmanaged(Ref, Ref)) Error![]const Ref {
            const result = try e.a.gpa.alloc(Ref, source.len);
            for (source, result) |ref, *dest| dest.* = try e.clone(ref, mapping);
            return result;
        }

        fn clone(e: *BoundExpansion, ref: Ref, mapping: *std.AutoHashMapUnmanaged(Ref, Ref)) Error!Ref {
            assert(ref < e.a.instructions.items.len);
            if (mapping.get(ref)) |result| return result;
            const original = e.a.instructions.items[ref];
            const data: Inst.Data = switch (original.data) {
                .arg, .variable, .constant, .empty, .unit => original.data,
                .external => |external| .{ .external = .{ .table = external.table, .width = external.width, .columns = external.columns, .arguments = try e.refs(external.arguments, mapping) } },
                .call => |call| blk: {
                    const args = try e.refs(call.arguments, mapping);
                    if (e.a.bound_relations[call.relation]) {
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
                    if (e.a.bound_relations[q.relation]) return e.a.failAt(.unsafe_variable, original.location, "this forall needs a finite range, but '{s}' only filters values given to it; range over a relation with rows", .{e.a.relations.items[q.relation].name});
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
            assert(e.a.bound_relations[relation_id]);
            assert(args.len == e.a.relations.items[relation_id].columns.len);
            assert(e.templates.len == e.fact_relations.len);
            if (e.active[relation_id]) return e.a.failAt(.unsafe_variable, call.location, "'{s}' is recursive, so it needs its own range for these columns; it cannot take them from the caller", .{e.a.relations.items[relation_id].name});
            e.active[relation_id] = true;
            e.used[relation_id] = true;
            defer e.active[relation_id] = false;
            var combined: ?Ref = null;
            for (e.a.definition_index.get(relation_id)) |index| {
                const definition = e.templates[index];
                const branch = if (e.a.instructions.items[definition.body].data == .facts or e.a.instructions.items[definition.body].data == .empty) blk: {
                    // Keep finite fact/range branches as ordinary scans, even
                    // when another definition makes their union symbolic.
                    const finite_id = e.fact_relations[index] orelse create: {
                        const id: RelationId = @intCast(e.a.relations.items.len);
                        var signature = e.a.relations.items[relation_id];
                        signature.name = try std.fmt.allocPrint(e.a.gpa, "$boundFacts{d}", .{index});
                        try e.a.relations.append(e.a.gpa, signature);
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
                        const inst = e.a.instructions.items[parameter];
                        assert(inst.data == .arg);
                        // Located at the call: a parameter the call leaves
                        // without a finite range is reported there.
                        var located = inst;
                        located.location = call.location;
                        formal.* = try e.emit(located, .{ .variable = inst.data.arg });
                        try e.a.expanded_formals.put(e.a.scratch, formal.*, {});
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

    /// After inference: `as` to an entity, or of a `string` or `bool` to
    /// its own type, keeps a value's scalar type (other casts convert). To
    /// an entity, it converts a scalar value; a value already of that
    /// entity needs no check (the cast is the identity), and one of another
    /// entity is an error, since the keys of two entities are unrelated.
    fn checkCasts(a: *Analyzer) Error!void {
        for (a.casts.items) |cast| {
            const lhs = try a.resolvedType(cast.lhs, a.locations[cast.token]);
            const rhs = try a.resolvedType(cast.rhs, a.locations[cast.token]);
            if (lhs != rhs) return a.fail(.type_mismatch, cast.token, "a key of this entity is {t}, not {t}; convert the value first: `x as {t} as ...`", .{ lhs, rhs, lhs });
            const index = cast.site orelse {
                // A key value of `(a, b) as E` may be of its column's entity.
                const into = a.cells.items[a.root(cast.lhs)].entity;
                const from = a.cells.items[a.root(cast.rhs)].entity;
                if (into != no_entity and from != no_entity and into != from)
                    return a.fail(.type_mismatch, cast.token, "`as` does not turn a key of {s} into a key of {s}; convert through its scalar type: `x as {t} as {s}`", .{ a.entities.items[from].name, a.entities.items[into].name, rhs, a.entities.items[into].name });
                continue;
            };
            const site = &a.cast_sites.items[index];
            const from = a.cells.items[a.root(cast.rhs)].entity;
            if (from == no_entity) continue;
            if (from != site.entity) return a.fail(.type_mismatch, cast.token, "`as` does not turn a key of {s} into a key of {s}; convert through its scalar type: `x as {t} as {s}`", .{ a.entities.items[from].name, a.entities.items[site.entity].name, rhs, a.entities.items[site.entity].name });
            site.redundant = true;
        }
        for (a.cast_checks.items) |cast| {
            if (!a.cast_sites.items[cast.site].redundant) continue;
            // `r = x and check(r)` becomes `r = x`; the call is unused.
            const pair = a.instructions.items[cast.formula].data.logical_and;
            const equation = a.instructions.items[pair.lhs].data;
            a.instructions.items[cast.formula].data = equation;
            a.instructions.items[pair.rhs].data = equation;
        }
        var kept: usize = 0;
        for (a.definitions.items) |definition| {
            const unused = for (a.cast_sites.items) |site| {
                if (site.redundant and site.check == definition.relation) break true;
            } else false;
            if (unused) continue;
            a.definitions.items[kept] = definition;
            kept += 1;
        }
        a.definitions.shrinkRetainingCapacity(kept);
    }

    /// Per relation: whether it reads a decision, through any number of
    /// calls (`edges`).
    fn decisionReaders(a: *Analyzer) Allocator.Error![]bool {
        const reads = try a.scratch.alloc(bool, a.relations.items.len);
        for (reads, a.relations.items) |*read, signature| read.* = signature.kind == .variable;
        var changed = true;
        while (changed) {
            changed = false;
            for (a.edges.items) |edge| if (edge.from < reads.len and reads[edge.to] and !reads[edge.from]) {
                reads[edge.from] = true;
                changed = true;
            };
        }
        return reads;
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
    /// conjunct binds. Built after bound relations are inlined, so a cast
    /// in a helper is reported in the context of each caller.
    fn buildCastReports(a: *Analyzer) Error!void {
        if (a.cast_sites.items.len == 0 and !a.has_coverage) return;
        const owners = try a.scratch.alloc(std.ArrayList(RelationId), a.relations.items.len);
        @memset(owners, .empty);
        var reports: CastReports = .{ .a = a, .decisions = try a.decisionReaders(), .owners = owners };
        const count = a.definitions.items.len;
        for (0..count) |i| {
            const definition = a.definitions.items[i];
            switch (a.instructions.items[definition.body].data) {
                .facts, .empty, .unit => continue,
                else => {},
            }
            reports.path.clearRetainingCapacity();
            reports.owner = definition.relation;
            reports.start = definition.start;
            reports.end = definition.end;
            try reports.find(definition.body);
        }
        for (a.integrity_checks.items) |*check| check.owners = try a.gpa.dupe(RelationId, owners[check.report].items);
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
            for (r.a.cast_sites.items) |*s| if (s.check == id and !s.redundant) return s;
            return null;
        }

        /// A report per checked cast or exact contribution in the formula.
        fn find(r: *CastReports, ref: Ref) Error!void {
            try r.path.append(r.a.scratch, ref);
            defer _ = r.path.pop();
            switch (r.a.instructions.items[ref].data) {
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
            switch (r.a.instructions.items[ref].data) {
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
            const insts = r.a.instructions.items;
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
            const insts = a.instructions.items;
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
            const pair = a.instructions.items[reduce.input.?].data.logical_and;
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
            const insts = a.instructions.items;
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
                        const added = if (atom.formula) |f| try a.propagate(f, bound) else a.bind(atom.variable, bound);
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
            if (owners.items.len == 0) try a.integrity_checks.append(a.gpa, .{
                .report = report_id,
                .location = a.locations[token],
                .kind = switch (test_for) {
                    .relation => |id| .{ .cast = a.entities.items[r.castSiteFor(id).?.entity].relation },
                    .projection => .contribution,
                },
                .owners = &.{},
            });
            if (std.mem.indexOfScalar(RelationId, owners.items, r.owner) == null) try owners.append(a.scratch, r.owner);
            a.current_relation = report_id;
            const start: Ref = @intCast(a.instructions.items.len);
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
                    try a.dependency(atom.domain, false, token);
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
                    try a.dependency(id, true, token);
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
            try a.definitions.append(a.gpa, .{ .relation = report_id, .parameters = parameters, .start = start, .end = @intCast(a.instructions.items.len), .body = body });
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
            const data = r.a.instructions.items[ref].data;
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
            const data = r.a.instructions.items[ref].data;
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
            const inst = r.a.instructions.items[variable];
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
            const a = r.a;
            const ref: Ref = @intCast(a.instructions.items.len);
            var inst = like;
            inst.data = data;
            if (data != .arg and data != .variable and data != .constant and !isTerm(data)) inst.result_kind = .formula;
            try a.instructions.append(a.gpa, inst);
            try a.inst_types.append(a.scratch, null);
            return ref;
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
            const inst = r.a.instructions.items[ref];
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
                .call => |call| try r.a.dependency(call.relation, false, 0),
                .forall => |q| try r.a.dependency(q.relation, false, 0),
                else => {},
            }
            const data = try optimize.mapData(r.a.gpa, inst.data, Map{ .r = r, .mapping = mapping });
            const copy = try r.emit(inst, data);
            try mapping.put(r.a.scratch, ref, copy);
            return copy;
        }
    };

    fn checkSafety(a: *Analyzer) Error!void {
        const status = progress.start("Checking bindings", 0);
        defer status.end();
        const block = profile.beginBlock("air.check_safety");
        defer profile.endBlock(block);
        for (a.definitions.items) |def| {
            switch (a.instructions.items[def.body].data) {
                .facts, .empty => continue,
                else => {},
            }
            const bound = try RefMask.init(a.scratch, def.start, def.end);
            defer bound.deinit(a.scratch);
            try a.validatePredicate(def.body, bound);
            const signature = a.relations.items[def.relation];
            const parameters = if (signature.kind == .variable) def.parameters[0..signature.key_count] else def.parameters;
            for (parameters) |param| try a.requireBound(param, bound);
        }
    }

    /// The dependency edges collected while lowering, as a graph.
    fn dependencies(a: *Analyzer, reverse: bool) Allocator.Error!Calls.Graph {
        const edges = try a.scratch.alloc(Calls.Edge, a.edges.items.len);
        for (edges, a.edges.items) |*edge, source| edge.* = .{ .from = source.from, .to = source.to };
        return .init(a.scratch, a.relations.items.len, edges, reverse);
    }

    fn checkRecursion(a: *Analyzer) Error!void {
        const status = progress.start("Checking recursion", 0);
        defer status.end();
        const block = profile.beginBlock("air.check_recursion");
        defer profile.endBlock(block);
        if (a.edges.items.len == 0) return;

        // A negative edge is illegal exactly when both ends belong to one SCC.
        const components = (try Calls.components(a.scratch, try a.dependencies(false))).of;
        // Preserve the original source-order diagnostic when multiple edges fail.
        for (a.edges.items) |edge| {
            if (!edge.negative or components[edge.from] != components[edge.to]) continue;
            const from = a.relations.items[edge.from].name;
            const to = a.relations.items[edge.to].name;
            if (edge.from == edge.to) return a.fail(.recursion, edge.token, "'{s}' reads itself under a negation or aggregate: such a recursion has no well-defined result; break the cycle", .{from});
            return a.fail(.recursion, edge.token, "'{s}' reads '{s}' under a negation or aggregate, and '{s}' depends on '{s}' again: such a recursion has no well-defined result; break the cycle", .{ from, to, to, from });
        }
        try a.checkValueInvention(components);
    }

    /// Recursion reaches a fixed point because rules only recombine values
    /// that exist. A recursive rule that computes a head column from its own
    /// rows (`n(j) and i = j + 1`) makes a new value each round and need not
    /// stop, so each such column must be fenced: held by the rule's own
    /// conjunction to a relation outside the recursion (`day(i)`), which has
    /// finitely many values.
    ///
    /// A computed column may stay open when the rounds themselves are
    /// counted: the relation calls only itself, once per recursive rule, and
    /// every recursive rule moves one fenced column by a positive constant in
    /// one direction (`h = h0 + 1 and steps(h)`). No chain of rounds is then
    /// longer than that column's fence, so the values computed along the
    /// chains (`c = c0 + w`) are finitely many.
    /// `components` names each relation's strongly connected component.
    fn checkValueInvention(a: *Analyzer, components: []const RelationId) Error!void {
        // Per relation, over its recursive rules: the columns every rule
        // steps up or down, whether each has one call into the recursion,
        // and the first computed parameter left open.
        const count = a.relations.items.len;
        const up = try a.scratch.alloc(u64, count);
        defer a.scratch.free(up);
        const down = try a.scratch.alloc(u64, count);
        defer a.scratch.free(down);
        const linear = try a.scratch.alloc(bool, count);
        defer a.scratch.free(linear);
        const open = try a.scratch.alloc(?Ref, count);
        defer a.scratch.free(open);
        @memset(up, std.math.maxInt(u64));
        @memset(down, std.math.maxInt(u64));
        @memset(linear, true);
        @memset(open, null);
        var conjuncts: std.ArrayList(Ref) = .empty;
        defer conjuncts.deinit(a.scratch);
        for (a.definitions.items) |definition| {
            const component = components[definition.relation];
            const instructions = a.instructions.items[definition.start..definition.end];
            const recursive = for (instructions) |inst| {
                if (inst.data == .call and components[inst.data.call.relation] == component and a.inCycle(inst.data.call.relation, definition.relation)) break true;
            } else false;
            if (!recursive) continue;
            // `read`: variables holding values of the recursion's rows;
            // `made`: values computed from those, and variables equal to them.
            const read = try RefMask.init(a.scratch, definition.start, definition.end);
            defer read.deinit(a.scratch);
            const made = try RefMask.init(a.scratch, definition.start, definition.end);
            defer made.deinit(a.scratch);
            const Range = struct {
                start: Ref,
                end: Ref,
                fn in(range: @This(), mask: RefMask, ref: Ref) bool {
                    return ref >= range.start and ref < range.end and mask.get(ref);
                }
            };
            const range: Range = .{ .start = definition.start, .end = definition.end };
            for (instructions) |inst| {
                if (inst.data != .call or components[inst.data.call.relation] != component) continue;
                for (inst.data.call.arguments) |argument| if (argument >= range.start and argument < range.end and a.isVariable(argument)) read.set(argument, true);
            }
            var changed = true;
            while (changed) {
                changed = false;
                for (instructions, definition.start..) |inst, index| {
                    const ref: Ref = @intCast(index);
                    switch (inst.data) {
                        .add, .subtract, .multiply, .divide, .remainder => |pair| {
                            const derived = range.in(read, pair.lhs) or range.in(made, pair.lhs) or range.in(read, pair.rhs) or range.in(made, pair.rhs);
                            if (derived and !made.get(ref)) {
                                made.set(ref, true);
                                changed = true;
                            }
                        },
                        .math => |math| if (!made.get(ref) and (range.in(read, math.input) or range.in(made, math.input))) {
                            made.set(ref, true);
                            changed = true;
                        },
                        // The smaller or larger of two values is one of them.
                        .builtin => |builtin| if (builtin.function != .min and builtin.function != .max and !made.get(ref)) {
                            for (builtin.inputs) |input| if (range.in(read, input) or range.in(made, input)) {
                                made.set(ref, true);
                                changed = true;
                                break;
                            };
                        },
                        .equal => |pair| for ([_][2]Ref{ .{ pair.lhs, pair.rhs }, .{ pair.rhs, pair.lhs } }) |sides| {
                            const target, const source = sides;
                            if (target < range.start or target >= range.end or !a.isVariable(target)) continue;
                            if (range.in(made, source) and !made.get(target)) {
                                made.set(target, true);
                                changed = true;
                            }
                            if (range.in(read, source) and a.isVariable(source) and !read.get(target)) {
                                read.set(target, true);
                                changed = true;
                            }
                        },
                        else => {},
                    }
                }
            }
            const fenced = try RefMask.init(a.scratch, definition.start, definition.end);
            defer fenced.deinit(a.scratch);
            while (try a.fence(definition.body, component, components, fenced)) {}
            for (definition.parameters) |parameter| {
                if (made.get(parameter) and !fenced.get(parameter) and open[definition.relation] == null) open[definition.relation] = parameter;
            }
            conjuncts.clearRetainingCapacity();
            try a.conjunctsOf(definition.body, &conjuncts);
            var self: ?Ref = null;
            var calls: u32 = 0;
            for (instructions, definition.start..) |inst, index| {
                if (inst.data != .call or components[inst.data.call.relation] != component) continue;
                calls += 1;
                if (inst.data.call.relation == definition.relation) self = @intCast(index);
            }
            var steps_up: u64 = 0;
            var steps_down: u64 = 0;
            if (calls == 1 and self != null and std.mem.indexOfScalar(Ref, conjuncts.items, self.?) != null) {
                const previous = a.instructions.items[self.?].data.call.arguments;
                for (conjuncts.items) |conjunct| {
                    const pair = switch (a.instructions.items[conjunct].data) {
                        .equal => |pair| pair,
                        else => continue,
                    };
                    for ([_][2]Ref{ .{ pair.lhs, pair.rhs }, .{ pair.rhs, pair.lhs } }) |sides| {
                        const target, const source = sides;
                        const column = std.mem.indexOfScalar(Ref, definition.parameters, target) orelse continue;
                        if (column >= 64 or !fenced.get(target)) continue;
                        const flag = @as(u64, 1) << @intCast(column);
                        switch (a.instructions.items[source].data) {
                            .add => |sum| {
                                if ((sum.lhs == previous[column] and a.positive(sum.rhs)) or (sum.rhs == previous[column] and a.positive(sum.lhs))) steps_up |= flag;
                            },
                            .subtract => |difference| {
                                if (difference.lhs == previous[column] and a.positive(difference.rhs)) steps_down |= flag;
                            },
                            else => {},
                        }
                    }
                }
            } else linear[definition.relation] = false;
            up[definition.relation] &= steps_up;
            down[definition.relation] &= steps_down;
        }
        for (open, 0..) |parameter, id| {
            const invented = parameter orelse continue;
            var members: u32 = 0;
            for (components) |member| members += @intFromBool(member == components[id]);
            if (members == 1 and linear[id] and (up[id] | down[id]) != 0) continue;
            const name = a.instructions.items[invented].data.arg;
            const failure = a.failAt(.unsafe_variable, a.instructions.items[invented].location, "recursive '{s}' computes '{s}' from its own rows, so each round can make a new value and the recursion need not end", .{ a.relations.items[id].name, name });
            if (failure == error.AnalysisFailed) a.diagnostics.items[a.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "Hold it to a relation or range outside the recursion: `define steps {{ 0..100 }}` and `steps({s})` in this rule. A computed value may stay open only when every recursive rule of '{s}' calls it once and steps one such column by a positive constant (`h = h0 + 1 and steps(h)`).", .{ name, a.relations.items[id].name });
            return failure;
        }
    }

    fn positive(a: *const Analyzer, ref: Ref) bool {
        return switch (a.instructions.items[ref].data) {
            .constant => |value| switch (value) {
                .string, .bool => false,
                inline else => |number| number > 0,
            },
            else => false,
        };
    }

    /// Appends the atoms of the conjunction at `ref`: what holds of every row
    /// of the rule, reached through `and` and `exists` only.
    fn conjunctsOf(a: *Analyzer, ref: Ref, out: *std.ArrayList(Ref)) Allocator.Error!void {
        switch (a.instructions.items[ref].data) {
            .logical_and => |pair| {
                try a.conjunctsOf(pair.lhs, out);
                try a.conjunctsOf(pair.rhs, out);
            },
            .exists => |exists| try a.conjunctsOf(exists.body, out),
            else => try out.append(a.scratch, ref),
        }
    }

    /// Marks in `fenced` the variables the formula at `ref` holds to finitely
    /// many values: arguments of a relation outside `component`, variables
    /// equal to a term of constants and fenced variables, and what both
    /// branches of an `or` fence. Returns whether a mark was added, so the
    /// caller repeats it until equalities have carried every fence.
    fn fence(a: *Analyzer, ref: Ref, component: RelationId, components: []const RelationId, fenced: RefMask) Allocator.Error!bool {
        const end = fenced.start + fenced.bits.bit_length;
        var changed = false;
        switch (a.instructions.items[ref].data) {
            .logical_and => |pair| {
                changed = try a.fence(pair.lhs, component, components, fenced);
                changed = try a.fence(pair.rhs, component, components, fenced) or changed;
            },
            .exists => |exists| changed = try a.fence(exists.body, component, components, fenced),
            .logical_or => |pair| {
                const left = try fenced.copy(a.scratch);
                defer left.deinit(a.scratch);
                const right = try fenced.copy(a.scratch);
                defer right.deinit(a.scratch);
                while (try a.fence(pair.lhs, component, components, left)) {}
                while (try a.fence(pair.rhs, component, components, right)) {}
                for (fenced.start..end) |index| {
                    const variable: Ref = @intCast(index);
                    if (fenced.get(variable) or !left.get(variable) or !right.get(variable)) continue;
                    fenced.set(variable, true);
                    changed = true;
                }
            },
            .call, .external => {
                const arguments = switch (a.instructions.items[ref].data) {
                    .call => |call| if (components[call.relation] == component) return false else call.arguments,
                    .external => |external| external.arguments,
                    else => unreachable,
                };
                for (arguments) |argument| {
                    if (argument < fenced.start or argument >= end or !a.isVariable(argument) or fenced.get(argument)) continue;
                    fenced.set(argument, true);
                    changed = true;
                }
            },
            .equal => |pair| for ([_][2]Ref{ .{ pair.lhs, pair.rhs }, .{ pair.rhs, pair.lhs } }) |sides| {
                const target, const source = sides;
                if (target < fenced.start or target >= end or !a.isVariable(target) or fenced.get(target)) continue;
                if (!a.finite(source, fenced)) continue;
                fenced.set(target, true);
                changed = true;
            },
            else => {},
        }
        return changed;
    }

    /// Whether the term at `ref` takes finitely many values given `fenced`.
    fn finite(a: *const Analyzer, ref: Ref, fenced: RefMask) bool {
        return switch (a.instructions.items[ref].data) {
            .constant => true,
            .arg, .variable => ref >= fenced.start and ref < fenced.start + fenced.bits.bit_length and fenced.get(ref),
            .add, .subtract, .multiply, .divide, .remainder => |pair| a.finite(pair.lhs, fenced) and a.finite(pair.rhs, fenced),
            .math => |math| a.finite(math.input, fenced),
            .convert => |conv| a.finite(conv.input, fenced),
            .builtin => |builtin| for (builtin.inputs) |input| {
                if (!a.finite(input, fenced)) break false;
            } else true,
            else => false,
        };
    }

    /// Whether `from` and `to` are on one cycle of calls: in one strongly
    /// connected component, which for a single relation needs a self call.
    fn inCycle(a: *const Analyzer, from: RelationId, to: RelationId) bool {
        if (from != to) return true;
        for (a.edges.items) |edge| if (edge.from == from and edge.to == to) return true;
        return false;
    }

    /// Why `start` is decision-dependent, as notes along a shortest chain of
    /// reads (`edges`) from it to a decision; `Air.decisionChain` before AIR
    /// exists. Notes are owned by AIR.
    fn edgeChain(a: *Analyzer, start: RelationId) Error![]const Diagnostic.Note {
        const parents = try a.scratch.alloc(?Edge, a.relations.items.len);
        @memset(parents, null);
        var queue: std.ArrayList(RelationId) = .empty;
        try queue.append(a.scratch, start);
        var head: usize = 0;
        const found: ?RelationId = search: while (head < queue.items.len) : (head += 1) {
            const id = queue.items[head];
            if (a.relations.items[id].kind == .variable) break :search id;
            for (a.edges.items) |edge| {
                if (edge.from != id or edge.to == start or parents[edge.to] != null) continue;
                parents[edge.to] = edge;
                try queue.append(a.scratch, edge.to);
            }
        } else null;
        const decision = found orelse return &.{};
        var notes: std.ArrayList(Diagnostic.Note) = .empty;
        var to = decision;
        while (parents[to]) |edge| : (to = edge.from) {
            const from_name = displayName(a.relations.items[edge.from].name);
            const to_name = displayName(a.relations.items[to].name);
            if (from_name.len == 0 or std.mem.eql(u8, from_name, to_name)) continue;
            try notes.append(a.gpa, .{ .location = a.locations[edge.token], .message = if (to == decision)
                try std.fmt.allocPrint(a.gpa, "'{s}' reads '{s}', a decision", .{ from_name, to_name })
            else
                try std.fmt.allocPrint(a.gpa, "'{s}' reads '{s}'", .{ from_name, to_name }) });
        }
        std.mem.reverse(Diagnostic.Note, notes.items);
        return notes.items;
    }
};

test "`as` converts between scalar types and keeps the type of entity keys" {
    try snaptest.snapOwned(@src(),
        \\1: ok
        \\2: ok
        \\3: ok
        \\4: type_mismatch: 1:22: incompatible scalar types: i64 and f64; convert integer data with `as f64` (`n as f64`)
        \\5: ok
        \\6: ok
        \\7: ok
        \\8: ok
        \\
    , outcomesFor(&.{
        "define r(x: f64) { x = 1 as f64 } define s(y: u8) { exists x { r(x) and y = (x * 2.0) as u8 } }",
        "define r(x: i64) { x = true as i64 }",
        "define r(x: u64) { x = \"1\" as u64 }",
        "define r(x: i64) { x = 1.0 as f64 }",
        "define r(x: string) { x = 1 as string }",
        "entity Month(m: u64); define Month(m) { m in 1..12 } define r(x: Month) { exists i { i in 1..3 and x = i as Month } }",
        "entity Month(m: u64); define Month(m) { m in 1..12 } define r(x: Month) { exists i { i in 1..3 and x = i as u64 as Month } }",
        "entity Month(m: u64); define Month(m) { m in 1..12 } define r(m: Month, f: f64) { Month(m) and f = m as f64 }",
    }));
}

fn analyzeSource(gpa: Allocator, source: [:0]const u8) Allocator.Error!Air {
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    return Air.analyze(gpa, &tree);
}

fn renderSource(source: [:0]const u8) ![]u8 {
    var air = try analyzeSource(std.testing.allocator, source);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    return air.renderAlloc(std.testing.allocator);
}

fn diagnosticsFor(sources: []const [:0]const u8) ![]u8 {
    var writer: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer writer.deinit();
    for (sources, 0..) |source, i| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
        const diagnostic = air.diagnostics[0];
        try writer.writer.print("{d}: {s}: ", .{ i + 1, @tagName(diagnostic.tag) });
        try renderDiagnostic(diagnostic, &writer.writer);
        try writer.writer.writeByte('\n');
    }
    return writer.toOwnedSlice();
}

/// Like `diagnosticsFor`, but a source may also have none: `{i}: ok`.
fn outcomesFor(sources: []const [:0]const u8) ![]u8 {
    var writer: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer writer.deinit();
    for (sources, 0..) |source, i| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        if (air.diagnostics.len == 0) {
            try writer.writer.print("{d}: ok\n", .{i + 1});
            continue;
        }
        const diagnostic = air.diagnostics[0];
        try writer.writer.print("{d}: {s}: ", .{ i + 1, @tagName(diagnostic.tag) });
        try renderDiagnostic(diagnostic, &writer.writer);
        try writer.writer.writeByte('\n');
    }
    return writer.toOwnedSlice();
}

test "forward references, recursive union, types and owned rendering" {
    try snaptest.snapOwned(@src(),
        \\relation @0 reachable(string, string)
        \\relation @1 edge(string, string)
        \\relation @2 out(string)
        \\# Begin Relation AIR: reachable:
        \\  %0: string = arg("x") // 1:18
        \\  %1: string = arg("z") // 1:28
        \\  %2: formula = call(@1, %0, %1) // 1:41
        \\  yield %2
        \\# End Relation AIR: reachable
        \\# Begin Relation AIR: reachable:
        \\  %3: string = arg("x") // 2:18
        \\  %4: string = arg("z") // 2:28
        \\  %5: string = variable("y") // 2:48
        \\  %6: formula = call(@0, %3, %5) // 2:51
        \\  %7: formula = call(@1, %5, %4) // 2:70
        \\  %8: formula = logical_and(%6, %7) // 2:66
        \\  %9: formula = exists(%5; %8) // 2:41
        \\  yield %9
        \\# End Relation AIR: reachable
        \\# Begin Relation AIR: edge:
        \\  %10: string = arg("x") // 3:13
        \\  %11: string = arg("y") // 3:23
        \\  %12: string = constant("a") // 3:41
        \\  %13: formula = equal(%10, %12) // 3:39
        \\  %14: string = constant("b") // 3:53
        \\  %15: formula = equal(%11, %14) // 3:51
        \\  %16: formula = logical_and(%13, %15) // 3:45
        \\  %17: string = constant("b") // 3:66
        \\  %18: formula = equal(%10, %17) // 3:64
        \\  %19: string = constant("c") // 3:78
        \\  %20: formula = equal(%11, %19) // 3:76
        \\  %21: formula = logical_and(%18, %20) // 3:70
        \\  %22: formula = logical_or(%16, %21) // 3:58
        \\  yield %22
        \\# End Relation AIR: edge
        \\# Begin Relation AIR: out:
        \\  %23: string = arg("x") // 4:12
        \\  %24: string = constant("a") // 4:35
        \\  %25: formula = call(@0, %24, %23) // 4:25
        \\  %26: string = constant("a") // 4:54
        \\  %27: formula = equal(%23, %26) // 4:52
        \\  %28: formula = logical_not(%27) // 4:46
        \\  %29: formula = logical_and(%25, %28) // 4:42
        \\  yield %29
        \\# End Relation AIR: out
        \\
    , renderSource(
        \\define reachable(x: string,z: string) { edge(x,z) }
        \\define reachable(x: string,z: string) { exists y {reachable(x,y) and edge(y,z)} }
        \\define edge(x: string,y: string) { (x = "a" and y = "b") or (x = "b" and y = "c") }
        \\define out(x: string) { reachable("a",x) and not x = "a" }
    ));
}

test "deterministic typed render" {
    try snaptest.snapOwned(@src(),
        \\relation @0 p(i64)
        \\# Begin Relation AIR: p:
        \\  %0: i64 = arg("x") // 1:10
        \\  %1: i64 = constant(1) // 1:24
        \\  %2: formula = equal(%0, %1) // 1:22
        \\  yield %2
        \\# End Relation AIR: p
        \\
    , renderSource("define p(x: i64) { x = 1 }"));
}

test "annotated parameters fix column types" {
    try snaptest.snapOwned(@src(),
        \\relation @0 test(u64, f64, string)
        \\# Begin Relation AIR: test:
        \\  %0: u64 = arg("a") // 1:13
        \\  %1: f64 = arg("b") // 1:21
        \\  %2: string = arg("c") // 1:29
        \\  %3: relation = empty() // 1:1
        \\  yield %3
        \\# End Relation AIR: test
        \\
    , renderSource("define test(a: u64, b: f64, c: string) {}"));
    for ([_][:0]const u8{
        "define p(x: u64) { x = 1 }",
        "define p(x: f64) { x = 1 }",
        "define p(x: i64, y: string) { x = 1 and y = \"a\" }",
        "define p(x: bool) { x = true } expect r { forall x where p(x) { x = true } }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
    try snaptest.snapOwned(@src(),
        \\1: invalid_declaration: 1:13: unknown type 'continuous'; expected u8, u32, u64, u128, i32, i64, f32, f64, string, or bool
        \\2: type_mismatch: 1:25: incompatible scalar types: string and numeric
        \\3: type_mismatch: 1:33: incompatible scalar types: u64 and i64
        \\4: type_mismatch: 1:22: incompatible scalar types: u64 and i32/i64/float
        \\5: syntax_error: 1:12: expected identifier, found ')'
        \\
    , diagnosticsFor(&.{
        "define p(x: continuous) {}",
        "define p(x: string) { x = 1 }",
        "define p(x: u64) {} define p(x: i64) {}",
        "define p(x: u64) { x = -1 }",
        "define p(x:) {}",
    }));
}

test "semantic diagnostics" {
    const Case = struct { source: [:0]const u8, tag: Diagnostic.Tag };
    for ([_]Case{
        .{ .source = "define p(x: i64) { missing(x) }", .tag = .unknown_relation },
        .{ .source = "define p(x: i64) { x = y }", .tag = .unbound_variable },
        .{ .source = "define p(x: i64,x: i64) { x = 1 and x = 2 }", .tag = .duplicate_variable },
        .{ .source = "define p(x: i64) { exists y,y {x = y and y = 1} }", .tag = .duplicate_variable },
        .{ .source = "define p(x: i64) { x = 1 } define p(x: i64,y: i64) { x = 1 and y = 2 }", .tag = .arity_mismatch },
        .{ .source = "define p(x: i64,y: i64) { x = 1 and y < 2 }", .tag = .unsafe_variable },
        .{ .source = "define p(x: i64) { x = 1 } define q(x: i64) { p(x,2) }", .tag = .arity_mismatch },
        .{ .source = "define p(x: i64,y: i64) { x = 1 and y = 2 } define q(x: i64) { x = 1 and forall y in p {x = y} }", .tag = .arity_mismatch },
        .{ .source = "define p(x: i64) { x = 1 or x = \"a\" }", .tag = .type_mismatch },
        .{ .source = "define p(x: i64) { x in 0..2 } define p(x: i64) { x = 2.0 }", .tag = .type_mismatch },
        .{ .source = "define p(x: i64) { x = 1 } define q(x: i64) { p(\"a\") and x = 1 }", .tag = .type_mismatch },
        .{ .source = "define p(x: bool) { x = true and true < false }", .tag = .type_mismatch },
        .{ .source = "define p(x: i64) { x < 3 }", .tag = .unsafe_variable },
        .{ .source = "define p(x: i64) { not x = 1 }", .tag = .unsafe_variable },
        .{ .source = "define p(x: i64) { x = 1 or 1 = 1 }", .tag = .unsafe_variable },
        .{ .source = "define p(x: i64) { exists y {x = 1 and y != 2} }", .tag = .unsafe_variable },
        .{ .source = "define p(x: i64) { exists y {y = 1} and x = y }", .tag = .unbound_variable },
        .{ .source = "define p(x: i64) { exists x {x = 1} }", .tag = .duplicate_variable },
        .{ .source = "define p(x: i64) { x = 1 and exists y { y = 1 and exists y { y = 2 } } }", .tag = .duplicate_variable },
        .{ .source = "use std::{count}; define q(x: i64) { x = 1 } define p(x: i64, n: u64) { q(x) and n = count { for x where q(x) } }", .tag = .duplicate_variable },
        .{ .source = "choose v -> (x: continuous) { exists x { x = 1.0 } }", .tag = .duplicate_variable },
        .{ .source = "define domain(x: i64) { x = 1 } define p(x: i64) { forall y in domain {x = y} }", .tag = .unsafe_variable },
        .{ .source = "module data { define item { 1 } } module plan { define data::item { 4 } }", .tag = .name },
        .{ .source = "module plan { module data { define item { 4 } } } module data { define item { 1 } }", .tag = .name },
        .{ .source = "use std::{count}; define q(x: i64) { x = 1 } define p(n: i64) { n = count { for x where q(x) } }", .tag = .type_mismatch },
        .{ .source = "use std::{count}; define q(x: i64) { x = 1 } define p(n: i64) { n = count { for x where q(x) } + 1 }", .tag = .type_mismatch },
        // A recursive rule that computes a head column from its own rows.
        .{ .source = "define n(i: i64) { i = 0 } define n(i: i64) { exists j { n(j) and i = j + 1 } }", .tag = .unsafe_variable },
        // An expectation has no head; `implies` is `not a or b`, which binds nothing.
        .{ .source = "define d { 1; 2 } expect c(k: i64) { d(k) and k > 0 }", .tag = .syntax_error },
        .{ .source = "define d { 1; 2 } define p(k: i64) { d(k) implies k > 0 }", .tag = .unsafe_variable },
        // An expectation's instances are enumerated: a filter or antecedent that
        // only compares gives them no finite range.
        .{ .source = "define d { 1; 2 } expect c { forall k where k > 5 { d(k) } }", .tag = .unsafe_variable },
        .{ .source = "define d { 1; 2 } expect c { forall k, j where d(k) { d(j) } }", .tag = .unsafe_variable },
        .{ .source = "define d { 1; 2 } expect c {}", .tag = .invalid_declaration },
        // A `forall` filter binds the variables it declares, no others.
        .{ .source = "define m { (1, 2.0) } expect c { forall k where m(k, h) { h > 0.0 } }", .tag = .unbound_variable },
        // A comparison leaves the other direction open.
        .{ .source = "define n(i: i64) { i = 0 } define n(i: i64) { exists j { n(j) and i = j - 1 and i < 5 } }", .tag = .unsafe_variable },
        // A fence on one branch of an `or` only.
        .{ .source = "define day { 0..4 } define n(i: i64) { i = 0 } define n(i: i64) { exists j { n(j) and i = j + 1 and (day(i) or i > 0) } }", .tag = .unsafe_variable },
        // An open column whose step column another rule moves back.
        .{ .source = "define e { (1, 2, 0.5) } define step { 0..9 } define d(n: i64, h: i64, c: f64) { n = 1 and h = 0 and c = 0.0 } define d(n: i64, h: i64, c: f64) { exists m, h0, c0, w { d(m, h0, c0) and e(m, n, w) and h = h0 + 1 and step(h) and c = c0 + w } } define d(n: i64, h: i64, c: f64) { exists h0 { d(n, h0, c) and h = h0 - 1 and step(h) } }", .tag = .unsafe_variable },
        // An open column with no step column.
        .{ .source = "define e { (1, 2, 0.5) } define d(n: i64, c: f64) { n = 1 and c = 0.0 } define d(n: i64, c: f64) { exists m, c0, w { d(m, c0) and e(m, n, w) and c = c0 + w } }", .tag = .unsafe_variable },
        .{ .source = "define a(i: i64) { i = 0 } define a(i: i64) { exists j { b(j) and i = j * 2 } } define b(i: i64) { a(i) }", .tag = .unsafe_variable },
        .{ .source = "define s(t: string) { t = \"a\" } define s(t: string) { exists u { s(u) and std::string::concat(u, \"a\", t) } }", .tag = .unsafe_variable },
        // A reducer that hides a key of the decision value it adds up.
        .{ .source = "use std::{sum}; define k { 1; 2 } choose u(i: i64) -> (x: continuous) { k(i) } minimize tot { sum { x for x where u(_, x) } }", .tag = .invalid_aggregate },
        .{ .source = "use std::{sum}; define k { 1; 2 } define pair { (1, 7) } choose u(i: i64) -> (x: continuous) { k(i) } minimize tot { sum { x for p, x where exists i { pair(i, p) and u(i, x) } } }", .tag = .invalid_aggregate },
        .{ .source = "define p(x: i64) { x }", .tag = .type_mismatch },
        .{ .source = "define p(x: i64) { x + 1 }", .tag = .type_mismatch },
        .{ .source = "expect e { not 1 }", .tag = .type_mismatch },
        .{ .source = "define price(i: i64) -> i64 { (1, 5) } define f -> i64 { let unused: bool = price[1]; 7 }", .tag = .type_mismatch },
        // A headless table's integers are integers, whatever reads them.
        .{ .source = "define w { (1, 5) } define p(x: f64) { w(_, x) }", .tag = .type_mismatch },
        .{ .source = "define w { (1, 5.0) } define p(x: i64) { w(_, x) }", .tag = .type_mismatch },
        .{ .source = "define p(x: i64) { x = 1 and not p(x) }", .tag = .recursion },
        .{ .source = "define p(x: i64) { x = 1 and not q(x) } define q(x: i64) { p(x) }", .tag = .recursion },
        .{ .source = "define p(x: i64) { x = 1 and forall y in p {y = x} }", .tag = .recursion },
        .{ .source = "define p(x: i64) { x = 340282366920938463463374607431768211456 }", .tag = .invalid_literal },
        .{ .source = "define p(x: i64) { x = -9223372036854775809 }", .tag = .invalid_literal },
        .{ .source = "define p(x: u64) { x = -1 or x =  18446744073709551615 }", .tag = .type_mismatch },
        .{ .source = "define p(x: i64) { x = 1e9999 }", .tag = .invalid_literal },
        .{ .source = "define p(x: i64) { x = \"\\ud800\" }", .tag = .invalid_literal },
        .{ .source = "define p(x: string) { x = \"\xff\" }", .tag = .invalid_literal },
        .{ .source = "define p(x: i64) {", .tag = .syntax_error },
    }) |case| {
        var air = try analyzeSource(std.testing.allocator, case.source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
        try std.testing.expectEqual(case.tag, air.diagnostics[0].tag);
        try std.testing.expect(air.diagnostics[0].message.len != 0);
    }
}

test "finite ranges are order independent and respect boolean scopes" {
    for ([_][:0]const u8{
        "",
        "define p(x: i64) { x = 1 or x = 2 }",
        "define p(x: i64) { exists y,z {x = y and y = z and z = 1} }",
        "define domain(x: i64) { x = 1 } define p(x: i64) { not x = 2 and domain(x) }",
        "define domain(x: i64) { x = 1 } define p(x: i64) { (not x = 2 or x = 3) and domain(x) }",
        "define domain(x: i64) { x = 1 } define p(x: i64) { x = 1 and not exists y {domain(y) and x = y} }",
        "define domain(x: i64) { x = 1 } define p(x: i64) { x = 1 and forall y in domain {y = x} }",
        "define p(x: i64) {} define q(x: i64) { p(x) and x = 1 }",
        "define p(x: i64) { x = 1 } define p(x: i64) { not not p(x) and x = 1 }",
        "define p(x: i64) { exists y {y = 1} and exists y {y = \"sibling\"} and x = 1 }",
        "module ns { define p(x: i64) { x = 1 } } define q(x: i64) { ns::p(x) }",
        // Recursion that computes values within a bound, or only selects.
        // Checks: a closed formula, `forall` over rows and over an entity's
        // keys, a head with `implies`, and both nested.
        "define m { (1, 2.0) } expect c { exists k { m(k, _) } }",
        "define m { (1, 2.0) } expect c { forall k, h where m(k, h) { h > 0.0 } }",
        "define m { (1, 2.0) } expect c { forall k, h where m(k, h) { h > 0.0 } }",
        "entity E(id: i64) { w: f64 } define E { (1, 2.0) } define m { (1, 2.0) } expect c { forall e in E { e.w > 0.0 implies forall k, h where m(k, h) { h >= e.w } } }",
        "entity E(id: i64) { w: f64 } define E { (1, 2.0) } define p() { forall e in E { e.w > 0.0 } }",
        "define m { (1, 2.0) } define p() { forall k, h where m(k, h) { h > 0.0 } }",
        // Each conjunct of an expectation has its own instances.
        "define m { (1, 2.0) } expect c { forall k, h where m(k, h) { h > 0.0 } and (m(1, _) implies m(1, 2.0)) and exists k { m(k, _) } }",
        // `in` an entity ranges over its keys, in every position.
        "use std::{count}; entity E(id: i64) { w: f64 } define E { (1, 2.0) } define p(n: u64) { n = count { for e where e in E } and exists e2 in E { e2.w > 0.0 } }",
        // An open computed column beside a fenced step column.
        "define e { (1, 2, 0.5) } define step { 0..9 } define d(n: i64, h: i64, c: f64) { n = 1 and h = 0 and c = 0.0 } define d(n: i64, h: i64, c: f64) { exists m, h0, c0, w { d(m, h0, c0) and e(m, n, w) and h = h0 + 1 and step(h) and c = c0 + w } }",
        "define day { 0..9 } define n(i: i64) { i = 0 } define n(i: i64) { exists j { n(j) and ((i = j + 1 and day(i)) or (i = j + 2 and day(i))) } }",
        "define day { 0..4 } define n(i: i64) { i = 0 } define n(i: i64) { exists j { n(j) and i = j + 1 and day(i) } }",
        "define e { (1, 2) } define r(a: i64, b: i64) { e(a, b) } define r(a: i64, b: i64) { exists c { r(a, c) and e(c, b) and b != a + 1 } }",
        "define m(i: i64) { i = 3 } define m(i: i64) { exists j, k { m(j) and m(k) and std::math::min(j, k, i) } }",
        // The width of a headless table's numbers is inferred; their kind is not.
        "define w { (1, 5); (2, 6.5) } define p(x: f32) { w(_, x) } define q(k: u8) { w(k, _) }",
        "use std::{sum}; define k { 1; 2 } choose u(i: i64) -> (x: continuous) { k(i) } define per(i: i64, t: f64) { k(i) and t = sum { x for x where u(i, x) } }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
}

test "scalar types, integer boundaries and decoded strings" {
    var air = try analyzeSource(
        std.testing.allocator,
        "define signed(x: i64) { x = -9223372036854775808 or x =  9223372036854775807 } " ++
            "define unsigned(x: u64) { x = 0 or x =  18446744073709551615 } " ++
            "define floats(x: f64) { x = -1.25 or x =  2e3 } define bools(x: bool) { x = true or x = false } " ++
            "define strings(x: string) { x = \"hello\\n\\u0061\\ud83d\\ude00\" or x = \"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa\" }",
    );
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    const expected_types = [_]Type{ .i64, .u64, .f64, .bool, .string };
    for (air.relations, expected_types) |relation, ty| try std.testing.expectEqual(ty, relation.columns[0]);
    var saw_decoded = false;
    for (air.instructions) |inst| {
        if (inst.data == .constant) switch (inst.data.constant) {
            .string => |value| {
                if (std.mem.eql(u8, value, "hello\na😀")) saw_decoded = true;
            },
            inline else => |_, tag| try std.testing.expectEqual(@field(Type, @tagName(tag)), inst.result_kind.scalar),
        };
    }
    try std.testing.expect(saw_decoded);
    const text = try air.renderAlloc(std.testing.allocator);
    defer std.testing.allocator.free(text);
    try std.testing.expect(std.mem.indexOf(u8, text, "hello\\na😀") != null);
}

test "diagnostic locations survive AST teardown" {
    var air = try analyzeSource(std.testing.allocator, "// first\r\ndefine p(x: i64) {\n  missing(x)\n}");
    defer air.deinit();
    const diagnostic = air.diagnostics[0];
    try std.testing.expectEqual(@as(usize, 2), diagnostic.location.line);
    try std.testing.expectEqual(@as(usize, 2), diagnostic.location.column);
    var buffer: [128]u8 = undefined;
    var writer = std.Io.Writer.fixed(&buffer);
    try renderDiagnostic(diagnostic, &writer);
    try std.testing.expectEqualStrings("3:3: unknown relation 'missing'", writer.buffered());
}

fn allocationCheck(gpa: Allocator, source: [:0]const u8) !void {
    var air = try analyzeSource(gpa, source);
    defer air.deinit();
    if (air.diagnostics.len == 0) {
        const text = try air.renderAlloc(gpa);
        defer gpa.free(text);
    }
}

test "allocation failure cleanup" {
    // Arena growth can resize in place depending on allocator history. Force
    // the allocate/copy path so failure indices are reproducible across runs.
    var backing = std.testing.FailingAllocator.init(std.testing.allocator, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), allocationCheck, .{
        "define addOne(x: i64,y: i64) { y=x+1 } define addOne(x: i64,y: i64) { x = 0 and y = 0 } define out(x: i64,y: i64) { x in 0..3 and addOne(x,y) }",
    });
    try std.testing.checkAllAllocationFailures(backing.allocator(), allocationCheck, .{
        "define p(x: string) { x = \"a\" } define q(x: string) { p(x) and exists y {y = x or y = \"b\"} }",
    });
    try std.testing.checkAllAllocationFailures(backing.allocator(), allocationCheck, .{
        "define p(x: i64) { x = 1 and not p(x) }",
    });
    try std.testing.checkAllAllocationFailures(backing.allocator(), allocationCheck, .{"define p(x: i64) {"});
}

test "ranges require unary integer facts" {
    try snaptest.snapOwned(@src(),
        \\1: arity_mismatch: 1:28: expected 1 columns, found 2
        \\2: type_mismatch: 1:28: incompatible scalar types: integer and float; convert integer data with `as f64` (`n as f64`)
        \\3: type_mismatch: 1:30: incompatible scalar types: integer and bool
        \\4: type_mismatch: 1:28: incompatible scalar types: integer and string
        \\
    , diagnosticsFor(&.{
        "define p(x: i64,y: i64) { 1..3 }",
        "define p(x: i64) { x in 1.0..3.0 }",
        "define p(x: i64) { x in false..true }",
        "define p(x: i64) { x in \"a\"..\"z\" }",
    }));
}

test "module and use diagnostics" {
    try snaptest.snapOwned(@src(),
        \\1: name: 1:1: 'std' is reserved for the standard library; rename 'std'
        \\2: name: 1:1: 'std' is reserved for the standard library; rename 'std::sum'
        \\3: name: 1:15: 'std' is reserved for the standard library; rename 'plan::std'
        \\4: name: 1:1: 'std' is reserved for the standard library; rename 'plan::std'
        \\5: unknown_relation: 1:5: `use` names 'missing', which does not exist
        \\6: unknown_relation: 1:17: `use` names 'std::math::median', which does not exist
        \\7: name: 1:17: `use` of 'sqrt' conflicts with a local definition
        \\8: name: 1:47: `use` of 'sqrt' conflicts with a local definition
        \\9: name: 1:101: `use` brings 'f' into scope twice
        \\10: unknown_relation: 1:60: unknown relation 'sqrt'
        \\11: unknown_relation: 1:11: `use` names 'std::mode', which does not exist
        \\12: unknown_relation: 1:64: unknown relation 'p'
        \\
    , diagnosticsFor(&.{
        "module std {}",
        "define std::sum(x: i64) { x = 1 }",
        "module plan { define std(x: i64) { x = 1 } }",
        "module plan::std {}",
        "use missing;",
        "use std::math::{median};",
        "use std::math::{sqrt}; define sqrt(x: i64) { x = 1 }",
        "define sqrt(x: i64) { x = 1 } use std::math::{sqrt};",
        "module a { define f(x: i64) { x = 1 } } module b { define f(x: i64) { x = 1 } } use a::{f}; use b::{f};",
        "module app { use std::math::{sqrt}; } define out(n: f64) { sqrt(1.0,n) }",
        "use std::{mode};",
        "module app { define p(x: i64) { x = 1 } } define out(x: i64) { p(x) }",
    }));
}

test "names of types and aggregates: diagnostics" {
    try snaptest.snapOwned(@src(),
        \\1: name: 1:10: 'continuous' is a type and cannot be a name; rename this variable
        \\2: name: 1:8: 'f64' is a type and cannot be a name; rename 'f64'
        \\3: invalid_aggregate: 1:24: the aggregate 'sum' is not in scope
        \\4: invalid_aggregate: 1:40: 'mode' is not an aggregate; the aggregates in std are sum, count, min, max, avg, argmin, argmax, median, quantile, stddev, stringAgg
        \\5: invalid_aggregate: 1:68: 'max' is not an aggregate; the aggregates in std are sum, count, min, max, avg, argmin, argmax, median, quantile, stddev, stringAgg
        \\6: invalid_aggregate: 1:57: 'sum' names the aggregate 'std::sum' here, so it is no variable; an aggregate takes braces, sum { value for x where ... }
        \\7: arity_mismatch: 1:72: 'machine' has 1 key column: read its value with `machine[...]`; a name alone reads a relation without keys
        \\8: entity: 1:72: 'Site' is an entity, not a value: range its keys with `x in Site`, or read a field of a key, `x.field`
        \\
    , diagnosticsFor(&.{
        "define t(continuous: f64) { continuous = 1.0 }",
        "define f64(x: f64) { x = 1.0 }",
        "define t(x: f64) { x = sum { 1.0 for k in 0..3 } }",
        "use std::{sum}; define t(x: f64) { x = mode { 1.0 for k in 0..3 } }",
        "use std::math::{max}; define r { 1.0; 2.0 } define t(x: f64) { x = max { v for v in r } }",
        "use std::{sum}; define r { 1.0 } define t(x: f64) { x = sum }",
        "define machine(m: i64) -> (h: f64) { (1, 2.0) } define t(x: f64) { x = machine }",
        "entity Site(id: string); define Site { \"a\" } define t(s: string) { s = Site }",
    }));
}

test "a variable shadows a relation of its name, as in Rel; variables never shadow each other" {
    try snaptest.snapOwned(@src(),
        \\relation @0 day(i64)
        \\relation @1 week(i64)
        \\relation @2 weeks(u64)
        \\relation @3 fee(f64)
        \\relation @4 costs(f64, f64)
        \\relation @5 charged(f64)
        \\relation @6 tally(i64, u64)
        \\relation @7 $range20(i64)
        \\relation @8 $range32(i64)
        \\# Begin Relation AIR: $range20:
        \\  %0: i64 = arg("$value") // 2:32
        \\  %1: i64 = constant(0) // 2:31
        \\  %2: i64 = constant(3) // 2:34
        \\  %3: relation = range(%1, %2) // 2:32
        \\  %4: relation = facts(%3) // 2:32
        \\  yield %4
        \\# End Relation AIR: $range20
        \\# Begin Relation AIR: $range32:
        \\  %5: i64 = arg("$value") // 3:29
        \\  %6: i64 = constant(0) // 3:28
        \\  %7: i64 = constant(2) // 3:31
        \\  %8: relation = range(%6, %7) // 3:29
        \\  %9: relation = facts(%8) // 3:29
        \\  yield %9
        \\# End Relation AIR: $range32
        \\# Begin Relation AIR: day:
        \\  %10: i64 = arg("day") // 2:12
        \\  %11: formula = call(@7, %10) // 2:32
        \\  yield %11
        \\# End Relation AIR: day
        \\# Begin Relation AIR: week:
        \\  %12: i64 = arg("w") // 3:13
        \\  %13: formula = call(@8, %12) // 3:29
        \\  yield %13
        \\# End Relation AIR: week
        \\# Begin Relation AIR: weeks:
        \\  %14: u64 = arg("n") // 4:14
        \\  %15: i64 = variable("week") // 4:40
        \\  %16: formula = call(@1, %15) // 4:48
        \\  %17: formula = reduce(groups=; input=%16; @count -> %14) // 4:28
        \\  yield %17
        \\# End Relation AIR: weeks
        \\# Begin Relation AIR: fee:
        \\  %18: f64 = arg("f") // 5:16
        \\  %19: f64 = constant(1.5) // 5:30
        \\  %20: formula = equal(%18, %19) // 5:28
        \\  yield %20
        \\# End Relation AIR: fee
        \\# Begin Relation AIR: costs:
        \\  %21: f64 = arg("fee") // 6:14
        \\  %22: f64 = arg("total") // 6:24
        \\  %23: f64 = constant(2) // 6:44
        \\  %24: formula = equal(%21, %23) // 6:42
        \\  %25: f64 = variable("@sum") // 6:66
        \\  %26: i64 = variable("d") // 6:80
        \\  %27: formula = call(@0, %26) // 6:85
        \\  %28: f64 = constant(1) // 6:72
        \\  %29: formula = reduce(groups=; input=%27; @sum -> %25) // 6:66
        \\  %30: f64 = add(%21, %25) // 6:64
        \\  %31: formula = equal(%22, %30) // 6:58
        \\  %32: formula = logical_and(%29, %31) // 6:66
        \\  %33: formula = exists(%25; %32) // 6:66
        \\  %34: formula = logical_and(%24, %33) // 6:48
        \\  yield %34
        \\# End Relation AIR: costs
        \\# Begin Relation AIR: charged:
        \\  %35: f64 = arg("t") // 7:16
        \\  %36: f64 = variable("$read") // 7:30
        \\  %37: f64 = variable("_") // 7:30
        \\  %38: formula = call(@3, %36) // 7:30
        \\  %39: f64 = constant(1) // 7:36
        \\  %40: f64 = add(%36, %39) // 7:34
        \\  %41: formula = equal(%35, %40) // 7:28
        \\  %42: formula = logical_and(%38, %41) // 7:30
        \\  %43: formula = exists(%36; %42) // 7:30
        \\  yield %43
        \\# End Relation AIR: charged
        \\# Begin Relation AIR: tally:
        \\  %44: i64 = arg("k") // 8:14
        \\  %45: u64 = arg("count") // 8:22
        \\  %46: formula = call(@0, %44) // 8:36
        \\  %47: u64 = variable("@count") // 8:55
        \\  %48: i64 = variable("d") // 8:67
        \\  %49: formula = call(@0, %48) // 8:75
        \\  %50: formula = less_equal(%48, %44) // 8:88
        \\  %51: formula = logical_and(%49, %50) // 8:82
        \\  %52: formula = reduce(groups=%44; input=%51; @count -> %47) // 8:55
        \\  %53: formula = equal(%45, %47) // 8:53
        \\  %54: formula = logical_and(%52, %53) // 8:55
        \\  %55: formula = exists(%47; %54) // 8:55
        \\  %56: formula = logical_and(%46, %55) // 8:43
        \\  yield %56
        \\# End Relation AIR: tally
        \\
    , renderSource(
        \\use std::{count, sum};
        \\define day(day: i64) { day in 0..3 }
        \\define week(w: i64) { w in 0..2 }
        \\define weeks(n: u64) { n = count { for week in week } }
        \\define fee -> (f: f64) { f = 1.5 }
        \\define costs(fee: f64, total: f64) { fee = 2.0 and total = fee + sum { 1.0 for d in day } }
        \\define charged(t: f64) { t = fee + 1.0 }
        \\define tally(k: i64, count: u64) { day(k) and count = count { for d where day(d) and d <= k } }
    ));
    try snaptest.snapOwned(@src(),
        \\1: duplicate_variable: 1:47: variable 'day' is already declared in an enclosing scope, and a variable cannot shadow another; rename this one
        \\
    , diagnosticsFor(&.{
        "define day(day: i64) { day in 0..3 and exists day { day = 1 } }",
    }));
}

test "functional lookups require declared dependencies" {
    try snaptest.snapOwned(@src(),
        \\1: invalid_declaration: 1:52: 'routes' is a set; use a relational call or declare its value with `->`
        \\
    , diagnosticsFor(&.{"define routes { (1, 2, 1.0) } define cost -> f64 { routes[1, 2] }"}));
}

test "constant dependencies, lexical scope and conditional guards" {
    try snaptest.snapOwned(@src(),
        \\1: invalid_declaration: 1:16: cyclic constant definition
        \\2: invalid_declaration: 1:29: a module let may only reference constants
        \\3: type_mismatch: 1:10: incompatible scalar types: f64 and i64; convert integer data with `as f64` (`n as f64`)
        \\4: duplicate_variable: 1:34: local 'n' cannot shadow another binding
        \\5: invalid_declaration: 1:55: an if condition must depend only on data before solving
        \\6: type_mismatch: 1:19: incompatible scalar types: numeric and string
        \\7: arity_mismatch: 1:73: 'pair' takes exactly 1 key column, but 2 were given; select a result with `.field`
        \\8: invalid_declaration: 1:68: an if condition must depend only on data before solving
        \\
    , diagnosticsFor(&.{
        "let a = b + 1; let b = a;",
        "define values { 1 } let n = values;",
        "define x -> f64 { let n = 2; n }",
        "define x -> i64 { let n = 2; let n = 3; n }",
        "choose x -> binary; define y -> i64 { let choice = x; if choice = 1 { 2 } else { 3 } } minimize cost { y as f64 }",
        "define y -> i64 { if 1 = 1 { 2 } else { \"bad\" } }",
        "define pair(k: i64) -> (a: i64, b: i64) { (1, 2, 3) } define y -> i64 { pair[1, 2] }",
        "choose x -> binary; define y -> (v:f64) { exists t { t = x and v = if t = 1 { 1 } else { 2 } } } minimize cost { y }",
    }));
}

test "a name alone reads a relation without keys, as its brackets do" {
    try snaptest.snapOwned(@src(),
        \\relation @0 fee(f64)
        \\relation @1 plan::base(f64)
        \\relation @2 plan::total(f64)
        \\# Begin Relation AIR: fee:
        \\  %0: f64 = arg("f") // 1:16
        \\  %1: f64 = constant(1.5) // 1:30
        \\  %2: formula = equal(%0, %1) // 1:28
        \\  yield %2
        \\# End Relation AIR: fee
        \\# Begin Relation AIR: plan::base:
        \\  %3: f64 = arg("v") // 4:21
        \\  %4: f64 = constant(2) // 4:35
        \\  %5: formula = equal(%3, %4) // 4:33
        \\  yield %5
        \\# End Relation AIR: plan::base
        \\# Begin Relation AIR: plan::total:
        \\  %6: f64 = arg("t") // 5:22
        \\  %7: f64 = variable("$read") // 5:37
        \\  %8: f64 = variable("_") // 5:37
        \\  %9: formula = call(@0, %7) // 5:37
        \\  %10: f64 = variable("$read") // 5:43
        \\  %11: f64 = variable("_") // 5:43
        \\  %12: formula = call(@1, %10) // 5:43
        \\  %13: f64 = add(%7, %10) // 5:41
        \\  %14: f64 = variable("$read") // 5:51
        \\  %15: f64 = variable("_") // 5:51
        \\  %16: formula = call(@0, %14) // 5:51
        \\  %17: f64 = multiply(%13, %14) // 5:49
        \\  %18: formula = equal(%6, %17) // 5:34
        \\  %19: formula = logical_and(%16, %18) // 5:51
        \\  %20: formula = logical_and(%12, %19) // 5:43
        \\  %21: formula = logical_and(%9, %20) // 5:37
        \\  %22: formula = exists(%7, %10, %14; %21) // 5:37
        \\  yield %22
        \\# End Relation AIR: plan::total
        \\
    , renderSource(
        \\define fee -> (f: f64) { f = 1.5 }
        \\module plan {
        \\    use fee;
        \\    define base -> (v: f64) { v = 2.0 }
        \\    define total -> (t: f64) { t = (fee + base) * fee[] }
        \\}
    ));
}

test "aggregates are in scope per file; the same use twice is one" {
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    const cases = [_][]const SourceSet.File{
        &.{
            .{ .path = "src/model.mica", .text = "use std::sum;\nmodule data;\ndefine t(x: f64) { x = sum { v for v in data::r } }\n" },
            .{ .path = "src/data.mica", .text = "use std::sum;\ndefine r { 1.0; 2.0 }\ndefine s(x: f64) { x = sum { v for v in r } }\n", .module = "data" },
        },
        // The root file's `use` does not serve the file of `data`.
        &.{
            .{ .path = "src/model.mica", .text = "use std::sum;\nmodule data;\ndefine t(x: f64) { x = sum { v for v in data::r } }\n" },
            .{ .path = "src/data.mica", .text = "define r { 1.0; 2.0 }\ndefine s(x: f64) { x = sum { v for v in r } }\n", .module = "data" },
        },
        &.{.{ .path = "src/model.mica", .text = "use std::sum;\nuse std::sum;\ndefine r { 1.0; 2.0 }\ndefine t(x: f64) { x = sum { v for v in r } }\n" }},
    };
    for (cases) |files| try renderFiles(&out.writer, files);
    try snaptest.snap(@src(),
        \\ok
        \\src/data.mica:2: the aggregate 'sum' is not in scope
        \\  help: Add `use std::sum;` to this file, or write std::sum.
        \\ok
        \\
    ).diff(out.written());
}

test "use follows Rust: paths, groups, nested groups, renames and modules" {
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    const sources = [_][]const u8{
        "use std::sum;\ndefine r { 1.0; 4.0 }\ndefine t(x: f64) { x = sum { v for v in r } }\n",
        "use std::{count, math::{sqrt as root}};\ndefine r { 1.0; 4.0 }\ndefine t(x: f64, y: f64) { r(x) and root(x, y) }\ndefine n(c: u64) { c = count { for v in r } }\n",
        "use std::sum as total;\ndefine r { 1.0; 4.0 }\ndefine t(x: f64) { x = total { v for v in r } }\n",
        "module data { define r { 1.0; 4.0 } }\nmodule plan { use std::math; define t(x: f64, y: f64) { data::r(x) and math::floor(x, y) } }\n",
        "module data { define r { 1.0 } define s { 2.0 } }\nmodule plan { use data::{r, s as other}; define t(x: f64) { r(x) or other(x) } }\n",
        "module data { define r { 1.0 } }\nuse data;\n",
        "use std::{sum, math::sum};\n",
        "use std::{sum as std};\n",
        "use std::{sum, sum};\n",
    };
    for (sources) |text| try renderFiles(&out.writer, &.{.{ .path = "src/model.mica", .text = text }});
    try snaptest.snap(@src(),
        \\ok
        \\ok
        \\ok
        \\ok
        \\ok
        \\ok
        \\src/model.mica:1: `use` names 'std::math::sum', which does not exist
        \\src/model.mica:1: 'std' is reserved for the standard library; `use` cannot bring it in as a name
        \\ok
        \\
    ).diff(out.written());
}

/// Analyzes `files` as one model with per-file name scoping and renders the
/// first diagnostic (or `ok`) with its file and line.
fn renderFiles(out: *std.Io.Writer, files: []const SourceSet.File) !void {
    const gpa = std.testing.allocator;
    var set = try SourceSet.init(gpa, files);
    defer set.deinit(gpa);
    var tree = try Ast.parse(gpa, set.text);
    defer tree.deinit(gpa);
    var air = try analyzeWithOptions(gpa, &tree, .{ .files = .{ .paths = set.paths, .starts = set.regions, .modules = set.modules } });
    defer air.deinit();
    if (air.diagnostics.len == 0) return out.writeAll("ok\n");
    const diagnostic = air.diagnostics[0];
    const at = set.position(diagnostic.location.start);
    try out.print("{s}:{d}: {s}\n", .{ at.path, at.line, diagnostic.message });
    if (diagnostic.help) |help| try out.print("  help: {s}\n", .{help});
}

test "files are modules: every file names every declaration, and owns its module" {
    const model: SourceSet.File = .{ .path = "src/model.mica", .text = "module data;\ndefine top { 5 }\n" };
    const data: SourceSet.File = .{ .path = "src/data.mica", .text = "define item { 1; 2 }\n", .module = "data" };
    const cases = [_][]const SourceSet.File{
        // By a `use` and qualified; files may read each other.
        &.{ .{ .path = "src/model.mica", .text = "module data;\nmodule plan {\n    use data::item;\n    define both(k: i64) { item(k) and data::item(k) }\n}\n" }, .{ .path = data.path, .text = "define item { 1; 2 }\ndefine back(k: i64) { plan::both(k) }\n", .module = "data" } },
        // A nested file brings in the declarations around it.
        &.{ model, .{ .path = data.path, .text = "module inputs;\ndefine item { 1 }\n", .module = "data" }, .{ .path = "src/data/inputs.mica", .text = "use super::item;\nuse top;\ndefine x(k: i64) { item(k) or top(k) }\n", .module = "data::inputs" } },
        // A module, and a qualified head into it, belong to one file.
        &.{ .{ .path = "src/model.mica", .text = "module data;\nmodule data { define extra { 3 } }\n" }, data },
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "define data::item { 3 }\n" } },
        // So do declarations outside any module of the root files.
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "define top { 3 }\n" } },
        // A module in a file cannot hide a top-level one.
        &.{ .{ .path = "src/model.mica", .text = "module data;\nmodule source { define s { 1 } }\n" }, .{ .path = data.path, .text = "module source { define t { 2 } }\n", .module = "data" } },
    };
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    for (cases) |files| try renderFiles(&out.writer, files);
    try snaptest.snap(@src(),
        \\ok
        \\ok
        \\src/model.mica:2: 'data' is the module of the file 'src/data.mica', so it is declared there
        \\  help: Move these declarations into 'src/data.mica', or rename this module.
        \\src/what_if.mica:1: 'data' is the module of the file 'src/data.mica', so it is declared there
        \\  help: Move these declarations into 'src/data.mica', or rename this module.
        \\src/what_if.mica:1: 'top' is declared in 'src/model.mica'; a declaration belongs to one file
        \\src/data.mica:1: this declares the module 'data::source', which would hide the module 'source' inside 'data'; a name cannot shadow another
        \\  help: To add to 'source', declare it inside `module source` in the file that owns it; otherwise rename one of the two.
        \\
    ).diff(out.written());
}

test "a module sees its declarations and its file's `use`; a path starts at `super`, the module, or the root" {
    const model: SourceSet.File = .{ .path = "src/model.mica", .text = "module data;\ndefine top { 5 }\n" };
    const data: SourceSet.File = .{ .path = "src/data.mica", .text = "module inputs;\nentity Site(name: string);\ndefine item { 1 }\ndefine z(k: i64) { inputs::x(k) }\n", .module = "data" };
    const cases = [_][]const SourceSet.File{
        // `super::` steps out one module per segment, a child module is in
        // scope by name, and other paths start at the root.
        &.{ model, data, .{ .path = "src/data/inputs.mica", .text = "define x(k: i64) { super::item(k) or data::item(k) or super::super::top(k) }\n", .module = "data::inputs" } },
        // The modules around are not searched, for relations and entities.
        &.{ model, data, .{ .path = "src/data/inputs.mica", .text = "define x(k: i64) { top(k) }\n", .module = "data::inputs" } },
        &.{ model, data, .{ .path = "src/data/inputs.mica", .text = "define x(k: i64) { k = top }\n", .module = "data::inputs" } },
        &.{ model, data, .{ .path = "src/data/inputs.mica", .text = "define x(k: i64) { k = 1 }\ndefine y(s: Site) { s = \"a\" }\n", .module = "data::inputs" } },
        // Nor are those of a file's inline modules; its `use` serves them.
        &.{.{ .path = "src/model.mica", .text = "define top { 5 }\nmodule plan { define t(k: i64) { top(k) } }\n" }},
        &.{.{ .path = "src/model.mica", .text = "define top { 5 }\nuse top;\nmodule plan { define t(k: i64) { top(k) } }\n" }},
        &.{.{ .path = "src/model.mica", .text = "use std::sum;\nmodule plan { define r { 1.0; 2.0 } define t(x: f64) { x = sum { v for v in r } } }\n" }},
        // `super` leads nowhere past the root, and is no name.
        &.{.{ .path = "src/model.mica", .text = "define top { 5 }\ndefine t(k: i64) { super::top(k) }\n" }},
        &.{.{ .path = "src/model.mica", .text = "module super { define a { 1 } }\n" }},
        &.{.{ .path = "src/model.mica", .text = "module plan { use std::sum as super; }\n" }},
    };
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    for (cases) |files| try renderFiles(&out.writer, files);
    try snaptest.snap(@src(),
        \\ok
        \\src/data/inputs.mica:1: unknown relation 'top'
        \\  help: 'top' is declared in a module around this one; add `use top;` to this file.
        \\src/data/inputs.mica:1: variable 'top' is not declared; use a head parameter or quantifier
        \\  help: 'top' is declared in a module around this one; add `use top;` to this file.
        \\src/data/inputs.mica:2: unknown type 'Site'; expected u8, u32, u64, u128, i32, i64, f32, f64, string, or bool
        \\  help: 'Site' is declared in a module around this one; add `use data::Site;` to this file.
        \\src/model.mica:2: unknown relation 'top'
        \\  help: 'top' is declared in a module around this one; add `use top;` to this file.
        \\ok
        \\ok
        \\src/model.mica:2: unknown relation 'super::top'
        \\src/model.mica:1: 'super' names the module around this one; rename 'super'
        \\src/model.mica:1: 'super' names the module around this one; `use` cannot bring it in as a name
        \\
    ).diff(out.written());
}

test "insert and remove change relations of other files" {
    const data: SourceSet.File = .{ .path = "src/data.mica", .module = "data", .text = "define lease { (\"a\", 1.0); (\"b\", 2.0) }\ndefine doubled(d: string, c: f64) { exists x { lease(d, x) and c = 2.0 * x } }\ndefine edge { (1, 2) }\ndefine reach(a: i64, b: i64) { edge(a, b) or exists m { reach(a, m) and edge(m, b) } }\nchoose buy(d: string) -> (x: continuous) { lease(d, _) }\nrequire some { exists x { buy(\"a\", x) and x >= 1.0 } }\n" };
    const model: SourceSet.File = .{ .path = "src/model.mica", .text = "module data;\n" };
    const cases = [_][]const SourceSet.File{
        // Rows, a filter with `_`, untyped heads typed by the target, an
        // brought in name inside a module, and changes from two files.
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "insert data::lease { (\"c\", 3) }\nmodule w {\n    use data::lease;\n    remove lease(d, _) { d = \"a\" }\n}\n" }, .{ .path = "src/other.mica", .text = "insert data::lease(d, c) { d = \"e\" and c = 5.0 }\n" } },
        // Derived and recursive relations change after their fixed point.
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "remove data::doubled(d, _) { d = \"a\" }\ninsert data::reach { (5, 6) }\n" } },
        // Unknown target, wrong arity and type.
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "insert data::leases { (\"c\", 3.0) }\n" } },
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "insert data::lease { (\"c\", 3.0, 1) }\n" } },
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "remove data::lease(d, c) { d = 1 }\n" } },
        // Only relations: not decisions or requirements.
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "remove data::buy(d, _) { d = \"a\" }\n" } },
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "remove data::some() { 1 = 1 }\n" } },
        // A change reads the relation it changes unchanged, but not what is
        // computed from it.
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "remove data::lease(d, _) { exists c { data::doubled(d, c) and c > 3.0 } }\n" } },
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "insert data::reach(a, b) { data::reach(b, a) }\n" } },
    };
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    for (cases) |files| try renderFiles(&out.writer, files);
    try snaptest.snap(@src(),
        \\ok
        \\ok
        \\src/what_if.mica:1: unknown relation 'data::leases'
        \\src/what_if.mica:1: expected 2 columns, found 3
        \\src/what_if.mica:1: incompatible scalar types: string and numeric
        \\src/what_if.mica:1: insert, remove and update change relations declared with 'define'; 'data::buy' is a decision
        \\src/what_if.mica:1: insert, remove and update change relations declared with 'define'; 'data::some' is a requirement
        \\src/what_if.mica:1: a change to 'data::lease' cannot read what is computed from 'data::lease'
        \\  help: A change may read the relation it changes itself, which it sees unchanged.
        \\ok
        \\
    ).diff(out.written());
}

test "keys, entities, and updates: diagnostics" {
    for ([_][:0]const u8{
        // Every head that marks keys marks the same ones.
        "define r(a: i64) -> (b: f64) { (1, 2.0) } define r(a: i64) -> (b: f64) { (2, 3.0) }",
        // Literals take an entity's type; its own definitions state its key's scalar type.
        "entity E(id: string); define fine(e: E) { E(e) and e = \"a\" }",
        "entity E(id: string); define E(id: string) { id = \"a\" } define ok(e: E) { E(e) }",
        "entity E(id: string) { cost: f64 } define E { (\"a\", 1.0) } update E(e, c) { e = \"a\" and exists old { E(e, old) and c = 2.0 * old } }",
        // The key field of a one-column key is of its stated scalar type, as a composite key's are.
        "entity D(m: u64) { q: f64 } entity F(id: string, m: u64); define ok(f: F, d: D, n: u64) { f.m = d.m and n = d.m }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
    try snaptest.snapOwned(@src(),
        \\1: invalid_declaration: 1:61: 'r' has other key columns in another definition
        \\2: change: 1:39: 'r' has no key; update replaces rows by key
        \\3: entity: 1:24: duplicate field 'id' in entity 'E'
        \\4: syntax_error: 1:29: head parameter 'cost' needs a type, e.g. cost: i64; `mica fmt --add-types` adds inferred ones
        \\5: type_mismatch: 1:87: incompatible types: E and F
        \\6: type_mismatch: 1:95: incompatible types: string and E
        \\
    , diagnosticsFor(&.{
        "define r(a: i64) -> (b: i64, c: i64) { (1, 2, 3) } define r(a: i64, b: i64) -> i64 { (2, 3, 4) }",
        // Updates need a key, and take theirs from the relation.
        "define r(a: i64, b: f64) { (1, 2.0) } update r(a, b) { a = 1 and b = 3.0 }",
        // Entities: one typed key field; a nominal key type.
        "entity E(id: string) { id: string }",
        "entity E(id: string) { cost }",
        "entity E(id: string); entity F(id: string); define same(e: E) { exists f { F(f) and e = f } }",
        "entity E(id: string); define plain(s: string) { s = \"a\" } define mixed(e: E) { E(e) and plain(e) }",
    }));
}

test "field access and casts: diagnostics" {
    for ([_][:0]const u8{
        // The value's entity type picks the entity.
        "entity E(id: string) { cost: f64 } define big(e: E) { E(e, _) and e.cost > 1.0 }",
        "entity E(id: string) { cost: f64 } define costs(c: f64) { exists e { E(e, _) and c = e.cost } }",
        // A head's entity types hold before its body is lowered, so a call
        // to a relation declared later types the variables it binds.
        "use std::{sum}; entity E(id: string) { cost: f64 } entity F(id: string) { cost: f64 } define total -> (t: f64) { t = sum { e.cost for e where pick(e) } } define pick(e: E) { E(e, _) }",
        // `as` converts between an entity's keys and their scalar type.
        "entity E(id: string); define raw(s: string) { s = \"a\" } define keys(e: E) { exists s { raw(s) and e = s as E } }",
        "entity E(id: string); define ids(s: string) { exists e { E(e) and s = e as string } }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
    try snaptest.snapOwned(@src(),
        \\1: entity: 1:78: 'E' has no field 'price'; its fields are cost
        \\2: entity: 1:48: a dot reads a field of an entity's key, but this value is a string; state its entity type, or convert it with `as`
        \\3: entity: 1:202: 'z' is not known to be a key of an entity at this dot; state its entity, e.g. `z: E` in its head or `z in E` before the dot
        \\4: type_mismatch: 1:64: incompatible scalar types: string and i64
        \\5: type_mismatch: 1:88: `as` does not turn a key of E into a key of F; convert through its scalar type: `x as string as F`
        \\6: entity: 1:205: 'n' is not known to be a key of an entity at this dot: the read `x[n, s]` gives a value and binds none of its keys; bind 'n' before the dot, e.g. with `n in N` or `x(n, s, _)`
        \\
    , diagnosticsFor(&.{
        "entity E(id: string) { cost: f64 } define r(e: E, c: f64) { E(e, _) and c = e.price }",
        "define r(s: string, c: f64) { s = \"a\" and c = s.cost }",
        "entity E(id: string) { cost: f64 } entity F(id: string) { cost: f64 } define r(c: f64) { exists x { E(x, _) and c = x.cost } or exists y { F(y, _) and c = y.cost } } define s(c: f64) { exists z { c = z.cost and E(z, _) } }",
        "entity E(id: string); define r(n: i64, e: E) { n = 1 and e = n as E }",
        "entity E(id: string); entity F(id: string); define r(f: F) { exists e { E(e) and f = e as F } }",
        // A read binds none of its keys: the dot names the variable and a call that binds it.
        "use std::sum; entity N(id: string) { avoid: string } define shift(s: string) { s = \"a\" } choose x(n: N, s: string) -> (on: binary) { shift(s) } minimize c { sum { x[n, s] for n, s where shift(s) and s = n.avoid } }",
    }));
}

test "a type names an entity of another module by its path" {
    for ([_][:0]const u8{
        "module data { entity C(n: string) { r: string } define C { (\"a\", \"x\") } entity O(i: i64) { c: C } define O { (1, \"a\") } } module plan { define p(c: data::C) { c.r = \"x\" } define q(o: data::O) { o.c.r = \"x\" } define s(t: string, c: data::C) { t = \"a\" and c = t as data::C } define u(c: super::data::C) { c.r = \"x\" } }",
        "module m { module data { entity C(n: string); define C { \"a\" } } } module plan { use m::data; define p(c: data::C) { c = \"a\" } } define q(c: m::data::C) { c = \"a\" }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
    try snaptest.snapOwned(@src(),
        \\1: invalid_declaration: 1:67: 'data::D' names no entity; a path in a type names an entity of another module, e.g. `data::Customer`
        \\2: type_mismatch: 1:112: incompatible types: string and data::C
        \\
    , diagnosticsFor(&.{
        "module data { entity C(n: string); define C { \"a\" } } define p(c: data::D) { c = \"a\" }",
        "module data { entity C(n: string); define C { \"a\" } } define p(c: string) { c = \"a\" } define q(c: data::C) { p(c) }",
    }));
}

test "a dot reads only fields an entity declares: diagnostics" {
    // A relation keyed by an entity is read with brackets.
    for ([_][:0]const u8{
        "entity E(id: string) { cap: f64 } define load(e: E) -> (l: f64) { e in E and l = 1.0 } define r(e: E) { e in E and load[e] <= e.cap }",
        "entity E(id: string) { cap: f64 } choose x(e: E) -> (v: continuous) { v >= 0.0 } require fits { forall e in E { x[e] <= e.cap } }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        for (air.diagnostics) |diagnostic| std.debug.print("{s}\n", .{diagnostic.message});
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
    try snaptest.snapOwned(@src(),
        \\1: entity: 1:117: 'E' has no field 'load' (it has no fields besides its key), and a dot reads only fields; read the relation 'load' with brackets, `load[...]`
        \\2: entity: 1:114: 'E' has no field 'x' (its fields are cap), and a dot reads only fields; read the relation 'x' with brackets, `x[...]`
        \\3: entity: 1:135: 'E' has no field 'route' (it has no fields besides its key), and a dot reads only fields; read the relation 'route' with brackets, `route[...]`
        \\4: entity: 1:93: 'E' has no field 'big' (it has no fields besides its key), and a dot reads only fields; test the relation 'big' with `big(...)`
        \\
    , diagnosticsFor(&.{
        "entity E(id: string); define load(e: E) -> (l: f64) { e in E and l = 1.0 } define r(e: E, l: f64) { e in E and l = e.load }",
        "entity E(id: string) { cap: f64 } choose x(e: E) -> (v: continuous) { v >= 0.0 } require fits { forall e in E { e.x <= e.cap } }",
        "entity E(id: string); define route(a: E, b: E) -> (c: f64) { a in E and b in E and c = 1.0 } define r(e: E, c: f64) { e in E and c = e.route }",
        "entity E(id: string); define big(e: E) { e in E } define r(e: E, b: bool) { e in E and b = e.big }",
    }));
}

test "composite keys: diagnostics" {
    const op = "entity O(id: string); entity Op(order: O, step: i64) { hours: f64 } ";
    for ([_][:0]const u8{
        // A key passes whole, `in` declares one, and its parts destructure.
        op ++ "define next(j: Op) -> (n: Op) { j in Op and n = (j.order, j.step + 1) as Op } define last(j: Op) { j in Op and not next(j, _) }",
        op ++ "define steps(o: O, s: i64) { (o, s) in Op } define long(j: Op) { exists k in Op { k = j and k.hours > 1.0 } }",
        op ++ "define pair(i: Op, k: Op) { i in Op and k in Op and i < k } define firsts(i: Op) { i in Op and not exists k in Op { pair(k, i) } }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        for (air.diagnostics) |diagnostic| std.debug.print("{s}\n", .{diagnostic.message});
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
    try snaptest.snapOwned(@src(),
        \\1: type_mismatch: 1:111: 'j' is a key of Op, which has 2 key columns, so it is not one value here; pass it whole to a relation, compare it, or read a field, e.g. `j.order`
        \\2: type_mismatch: 1:101: a key of Op is 2 values and compares only with another key of Op; compare a field, e.g. `x.order`
        \\3: type_mismatch: 1:158: this argument is a key of P, but column 1 of 'r' does not hold keys of P
        \\4: arity_mismatch: 1:119: 'r' has 2 columns; these arguments fill 1
        \\5: type_mismatch: 1:103: a key of Op is 2 values; build it from its key values, e.g. `(order, step) as Op`
        \\6: type_mismatch: 1:95: a key of Op is 2 values; build it from its key values, e.g. `(order, step) as Op`
        \\7: invalid_declaration: 1:82: unknown type 'Op'; expected u8, u32, u64, u128, i32, i64, f32, f64, string, or bool
        \\8: type_mismatch: 1:105: `as` does not turn a key of E into a key of F; build it from its key values, e.g. `(a, b) as F`
        \\
    , diagnosticsFor(&.{
        op ++ "define r(j: Op, v: i64) { j in Op and v = j + 1 }",
        op ++ "define r(j: Op) { j in Op and j = \"a\" }",
        op ++ "entity P(order: O, step: i64); define r(j: Op) { j in Op } define s(p: P) { p in P and r(p) }",
        op ++ "define r(j: Op) { j in Op } define s(x: string) { r(x) }",
        op ++ "define r(j: Op) { j = (\"a\", 1, 2) as Op }",
        op ++ "define r(j: Op) { j = \"a\" as Op }",
        op ++ "entity V(op: Op);",
        "entity E(a: string, b: string); entity F(a: string, b: string); define r(e: E, f: F) { e in E and f = e as F }",
    }));
}

test "composite keys: a forall over a range in an expectation" {
    var air = try analyzeSource(std.testing.allocator, "entity E(a: string, b: string); expect x { forall p in 1..2 { p = 1 } }");
    defer air.deinit();
    try std.testing.expectEqual(0, air.diagnostics.len);
}

test "composite keys: a scalar argument names the key column it fills" {
    const fm = "use std::sum; entity FM(id: string, month: u64) { c: f64 } choose production(f: FM) -> (x: integer) { f in FM } ";
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    for ([_][:0]const u8{
        // Key columns swapped in a read, a call, and a read of the entity.
        fm ++ "minimize cost { sum { c * production[m, f] for m, f, c where FM(f, m, c) } }",
        fm ++ "define p(f: FM, y: f64) { FM(f, _) and y = 1.0 } expect e { forall m, f, y where FM(f, m, _) and p(m, f, y) { y > 0.0 } }",
        fm ++ "expect e { forall m, f where FM(f, m, _) { FM[m, f] > 0.0 } }",
        // One key column where the key takes two.
        fm ++ "minimize cost { sum { c * production[f] for m, f, c where FM(f, m, c) } }",
    }, 1..) |source, i| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
        try out.writer.print("{d}: {s}\n  help: {s}\n", .{ i, air.diagnostics[0].message, air.diagnostics[0].help.? });
    }
    try snaptest.snapOwned(@src(),
        \\1: column 1 of 'production' is f.id, a string key column of FM, and this is a u64
        \\  help: 'f' is a key of FM, and fills 2 columns, in this order: id: string, month: u64. Pass one key of FM (a variable ranged with `x in FM`, or a parameter `x: FM`), or give each key column.
        \\2: column 1 of 'p' is f.id, a string key column of FM, and this is a u64
        \\  help: 'f' is a key of FM, and fills 2 columns, in this order: id: string, month: u64. Pass one key of FM (a variable ranged with `x in FM`, or a parameter `x: FM`), or give each key column.
        \\3: column 1 of 'FM' is id, a string key column of FM, and this is a u64
        \\  help: The key of FM fills 2 columns, in this order: id: string, month: u64.
        \\4: 'production' has 2 key columns, but 1 is given in the brackets; give every key
        \\  help: 'f' is a key of FM, and fills 2 columns, in this order: id: string, month: u64. Pass one key of FM (a variable ranged with `x in FM`, or a parameter `x: FM`), or give each key column.
        \\
    , try out.toOwnedSlice());
}

test "requirements constrain decisions, expectations read data or the solution" {
    for ([_][:0]const u8{
        "define d { 1; 2 } choose x(k: i64) -> (v: continuous) { d(k) } require r { forall k where d(k) { exists v { x(k, v) and v >= 1.0 } } }",
        "define d { 1; 2 } expect c { forall k in d { k > 0 } }",
        "define d { 1; 2 } choose x(k: i64) -> (v: continuous) { d(k) } expect c { forall k in d { exists v { x(k, v) and v >= 1.0 } } }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
    try snaptest.snapOwned(@src(),
        \\1: stage: 1:19: requirement 'r' reads no decision, so the solver has nothing to choose: it is data, and holds or not before solving
        \\
    , diagnosticsFor(&.{
        "define d { 1; 2 } require r { forall k where d(k) { k > 0 } }",
    }));
}

test "expectations that read a decision or the solution hold after solving" {
    const gpa = std.testing.allocator;
    var air = try analyzeSource(gpa,
        \\define d { 1; 2 }
        \\choose x(k: i64) -> (v: continuous) { d(k) }
        \\define total -> (t: f64) { t = std::sum { v for k, v where x(k, v) } }
        \\require r { forall k in d { x[k] >= 1.0 } }
        \\expect data { forall k in d { k > 0 } }
        \\expect values { forall k in d { x[k] * x[k] <= 4.0 } }
        \\expect keys { forall k where x(k, _) { k > 1 } }
        \\expect selected { forall k where x[k] > 1.5 { k = 2 } }
        \\expect derived { total[] <= 3.0 }
        \\expect parts { forall k in d { k > 0 } and forall k in d { x[k] < 5.0 } }
        \\use solution;
        \\expect solved { solution::status("optimal") }
        \\module report {
        \\    use solution::objective;
        \\    expect worth { objective >= 1.0 }
        \\}
    );
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    // Before solving, only `data` keeps definitions: the others, with their
    // instances and conjuncts, are evaluated with the outputs.
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    try out.writer.writeAll("after solving:");
    for (air.after_solve) |name| try out.writer.print(" {s}", .{name});
    try out.writer.writeAll("\nbefore solving:");
    for (air.relations, 0..) |relation, id| {
        if (!relation.expect and !relation.instances) continue;
        const defined = for (air.definitions) |definition| {
            if (definition.relation == id) break true;
        } else false;
        if (defined) try out.writer.print(" {s}", .{relation.name});
    }
    try out.writer.writeByte('\n');
    try snaptest.snap(@src(),
        \\after solving: solved report::worth values keys selected derived parts
        \\before solving: r$domain data data$domain
        \\
    ).diff(out.written());
}

test "`solution` is reserved for the run's results" {
    try snaptest.snapOwned(@src(),
        \\1: name: 1:1: 'solution' is reserved for the run's results; rename 'solution'
        \\2: name: 1:1: 'solution' is reserved for the run's results; rename 'solution::mine'
        \\3: name: 1:1: 'solution' is reserved for the run's results; rename 'solution'
        \\4: name: 1:1: 'solution' is reserved for the run's results; rename 'solution'
        \\5: name: 1:56: 'solution' is reserved for the run's results; `use` cannot bring in 'data' as it
        \\6: name: 1:19: `use` of 'solution' conflicts with the module 'plan::solution'; rename the module
        \\7: ok
        \\8: ok
        \\
    , outcomesFor(&.{
        "module solution { define mine(x: i64) { x = 1 } }",
        "define solution::mine(x: i64) { x = 1 }",
        "define solution(x: i64) { x = 1 }",
        "entity solution(n: string);",
        "module data { define k(x: i64) { x = 1 } } use data as solution;",
        "module plan { use solution; module solution { define mine(x: i64) { x = 1 } } }",
        // Only the top-level name is reserved.
        "module plan { module solution { define mine(x: i64) { x = 1 } } define r(x: i64) { solution::mine(x) } }",
        "define r(solution: i64) { solution = 1 }",
    }));
}

test "help for a function of std used without `use`" {
    const gpa = std.testing.allocator;
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    for ([_][:0]const u8{
        "define r(x: f64) { std::math::sqrt(2.0, x) } define s(x: f64) { sqrt(2.0, x) }",
        "define r(x: f64) { x = abs[-2.0] }",
        "define r(x: f64) { x = pi }",
        "define r(x: i64) { length(\"ab\", x) }",
    }) |source| {
        var air = try analyzeSource(gpa, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
        try renderDiagnostic(air.diagnostics[0], &out.writer);
        try out.writer.print("\n  help: {s}\n", .{air.diagnostics[0].help.?});
    }
    try snaptest.snap(@src(),
        \\1:65: unknown relation 'sqrt'
        \\  help: Add `use std::math::sqrt;` to this file, or write std::math::sqrt.
        \\1:24: unknown relation 'abs'
        \\  help: Add `use std::math::abs;` to this file, or write std::math::abs.
        \\1:24: variable 'pi' is not declared; use a head parameter or quantifier
        \\  help: Add `use std::math::pi;` to this file, or write std::math::pi.
        \\1:20: unknown relation 'length'
        \\  help: Add `use std::string::length;` to this file, or write std::string::length.
        \\
    ).diff(out.written());
}

test "a model reads the run's results through `use solution`" {
    const gpa = std.testing.allocator;
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    for ([_][:0]const u8{
        "expect solved { solution::status(\"optimal\") }",
        "module data { use solution; } expect solved { solution::status = \"optimal\" }",
        "module data { use solution; define s(t: string) { solution::status(t) } } define state(s: string) { solution::status(s) }",
        // Between solves a model reads a few results only.
        "use solution; choose x -> (v: continuous); require r { x >= 1.0 } define tight(s: string) { solution::r::status(s) }",
        "use solution::metric; define nodes(n: f64) { metric(\"mip_nodes\", n) }",
    }) |source| {
        var air = try analyzeSource(gpa, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
        try renderDiagnostic(air.diagnostics[0], &out.writer);
        try out.writer.print("\n  help: {s}\n", .{air.diagnostics[0].help.?});
    }
    try snaptest.snap(@src(),
        \\1:17: unknown relation 'solution::status'
        \\  help: The run's results are no part of the model; add `use solution;` to this file.
        \\1:47: unknown relation 'solution::status'
        \\  help: The run's results are no part of the model; add `use solution;` to this file.
        \\1:101: unknown relation 'solution::status'
        \\  help: The run's results are no part of the model; add `use solution;` to this file.
        \\1:93: unknown relation 'solution::r::status'
        \\  help: Between solves a `define` or a `require` reads `solution::<decision>::value`, `solution::round`, `solution::objective` and `solution::status`; the run's other results exist after the last solve, where an `output` or an `expect` reads them.
        \\1:46: unknown relation 'metric'
        \\  help: Between solves a `define` or a `require` reads `solution::<decision>::value`, `solution::round`, `solution::objective` and `solution::status`; the run's other results exist after the last solve, where an `output` or an `expect` reads them.
        \\
    ).diff(out.written());
}

test "defs and requirements read the run's results between solves" {
    const gpa = std.testing.allocator;
    var air = try analyzeSource(gpa,
        \\use solution;
        \\use solution::round;
        \\define d { 1; 2 }
        \\choose x(k: i64) -> (v: continuous) { d(k) and v >= 0.0 and v <= 9.0 }
        \\define high(k: i64) { solution::x::value[k] > 1.5 }
        \\define later(k: i64) { high(k) and round > 1 }
        \\define state(s: string) { solution::status(s) and solution::objective > 0.0 }
        \\require floor { forall k in d { x[k] >= 1.0 } }
        \\require cap { forall k in later { x[k] <= 1.0 } }
        \\expect low { not high(_) }
        \\expect data { forall k in d { k > 0 } }
        \\minimize total { std::sum { x[k] for k } }
    );
    defer air.deinit();
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    for (air.diagnostics) |diagnostic| {
        try renderDiagnostic(diagnostic, &out.writer);
        try out.writer.writeByte('\n');
    }
    // What reads the results is evaluated again after each solve; `cap`
    // is lazy, and `low` holds after the last solve.
    try out.writer.writeAll("after solving:");
    for (air.after_solve) |name| try out.writer.print(" {s}", .{name});
    try out.writer.writeAll("\nresults:");
    for (air.relations) |relation| if (relation.results) {
        try out.writer.print(" {s}/{d}", .{ relation.name, relation.columns.len });
    };
    try out.writer.writeAll("\nreads results:");
    for (air.relations) |relation| if (relation.reads_results and !relation.results) try out.writer.print(" {s}", .{relation.name});
    try out.writer.writeByte('\n');
    try snaptest.snap(@src(),
        \\after solving: low
        \\results: solution::x::value/2 solution::round/1 solution::objective/1 solution::status/1
        \\reads results: high later state cap cap$domain low
        \\
    ).diff(out.written());
}

test "decisions, objectives and changes do not read the run's results" {
    try snaptest.snapOwned(@src(),
        \\1: stage: 1:168: the keys of a decision are known before the first solve, but this reads 'high', which is computed from the run's results
        \\2: stage: 1:80: the keys of a decision are known before the first solve, but this reads 'solution::round', a result of the run
        \\3: stage: 1:125: an objective is stated before the first solve, but this reads 'last', which is computed from the run's results
        \\4: stage: 1:92: a change applies before the first solve, but this reads 'solution::x::value', a result of the run
        \\5: ok
        \\
    , outcomesFor(&.{
        // Through a definition.
        "use solution; define d { 1; 2 } choose x(k: i64) -> (v: continuous) { d(k) } define high(k: i64) { solution::x::value[k] > 1.5 } choose y(k: i64) -> (v: continuous) { high(k) }",
        // Directly.
        "use solution; define d { 1; 2 } choose x(k: i64) -> (v: continuous) { d(k) and solution::round > 1 }",
        "use solution; choose x -> (v: continuous) { v >= 0.0 } define last -> (o: f64) { o = solution::objective } minimize t { x + last }",
        "use solution; define d { 1; 2 } choose x(k: i64) -> (v: continuous) { d(k) } insert d(k) { solution::x::value(k, _) }",
        // A requirement's body reads them as data, like its selecting part.
        "use solution; define d { 1; 2 } choose x(k: i64) -> (v: continuous) { d(k) } require r { forall k in d { x[k] >= solution::x::value[k] orelse 0.0 } }",
    }));
}

test "a change applies after the fixed point of the relation it changes" {
    // `reach` reads itself unchanged; `twice` reads it changed. The removed
    // pair (1, 3) still extends to (1, 4) inside the recursion, and the
    // inserted (9, 1) does not extend to (9, 2).
    var air = try analyzeSource(std.testing.allocator,
        \\define edge { (1, 2); (2, 3); (3, 4) }
        \\define reach(a: i64, b: i64) { edge(a, b) or exists m { reach(a, m) and edge(m, b) } }
        \\remove reach(a, b) { a = 1 and b = 3 }
        \\insert reach { (9, 1) }
        \\define twice(a: i64, b: i64) { exists m { reach(a, m) and reach(m, b) } }
    );
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    const rendered = try air.renderAlloc(std.testing.allocator);
    defer std.testing.allocator.free(rendered);
    try snaptest.snap(@src(),
        \\relation @0 edge(i64, i64)
        \\relation @1 reach(i64, i64)
        \\relation @2 remove$0(i64, i64)
        \\relation @3 insert$1(i64, i64)
        \\relation @4 twice(i64, i64)
        \\relation @5 reach$base(i64, i64)
        \\# Begin Relation AIR: edge:
        \\  %0: i64 = arg("k0") // 1:1
        \\  %1: i64 = arg("k1") // 1:1
        \\  %2: i64 = constant(1) // 1:16
        \\  %3: i64 = constant(2) // 1:19
        \\  %4: tuple = row(%2, %3) // 1:15
        \\  %5: i64 = constant(2) // 1:24
        \\  %6: i64 = constant(3) // 1:27
        \\  %7: tuple = row(%5, %6) // 1:23
        \\  %8: i64 = constant(3) // 1:32
        \\  %9: i64 = constant(4) // 1:35
        \\  %10: tuple = row(%8, %9) // 1:31
        \\  %11: relation = facts(%4, %7, %10) // 1:15
        \\  yield %11
        \\# End Relation AIR: edge
        \\# Begin Relation AIR: reach$base:
        \\  %12: i64 = arg("a") // 2:14
        \\  %13: i64 = arg("b") // 2:22
        \\  %14: formula = call(@0, %12, %13) // 2:32
        \\  %15: i64 = variable("m") // 2:53
        \\  %16: formula = call(@5, %12, %15) // 2:57
        \\  %17: formula = call(@0, %15, %13) // 2:73
        \\  %18: formula = logical_and(%16, %17) // 2:69
        \\  %19: formula = exists(%15; %18) // 2:46
        \\  %20: formula = logical_or(%14, %19) // 2:43
        \\  yield %20
        \\# End Relation AIR: reach$base
        \\# Begin Relation AIR: twice:
        \\  %21: i64 = arg("a") // 5:14
        \\  %22: i64 = arg("b") // 5:22
        \\  %23: i64 = variable("m") // 5:39
        \\  %24: formula = call(@1, %21, %23) // 5:43
        \\  %25: formula = call(@1, %23, %22) // 5:59
        \\  %26: formula = logical_and(%24, %25) // 5:55
        \\  %27: formula = exists(%23; %26) // 5:32
        \\  yield %27
        \\# End Relation AIR: twice
        \\# Begin Relation AIR: remove$0:
        \\  %28: i64 = arg("a") // 3:14
        \\  %29: i64 = arg("b") // 3:17
        \\  %30: i64 = constant(1) // 3:26
        \\  %31: formula = equal(%28, %30) // 3:24
        \\  %32: i64 = constant(3) // 3:36
        \\  %33: formula = equal(%29, %32) // 3:34
        \\  %34: formula = logical_and(%31, %33) // 3:28
        \\  %35: formula = call(@5, %28, %29) // 3:1
        \\  %36: formula = logical_and(%35, %34) // 3:1
        \\  yield %36
        \\# End Relation AIR: remove$0
        \\# Begin Relation AIR: insert$1:
        \\  %37: i64 = arg("k0") // 4:1
        \\  %38: i64 = arg("k1") // 4:1
        \\  %39: i64 = constant(9) // 4:17
        \\  %40: i64 = constant(1) // 4:20
        \\  %41: tuple = row(%39, %40) // 4:16
        \\  %42: relation = facts(%41) // 4:16
        \\  yield %42
        \\# End Relation AIR: insert$1
        \\# Begin Relation AIR: reach:
        \\  %43: i64 = arg("a") // 3:1
        \\  %44: i64 = arg("b") // 3:1
        \\  %45: formula = call(@5, %43, %44) // 3:1
        \\  %46: formula = call(@2, %43, %44) // 3:1
        \\  %47: formula = logical_not(%46) // 3:1
        \\  %48: formula = logical_and(%45, %47) // 3:1
        \\  %49: formula = call(@3, %43, %44) // 3:1
        \\  %50: formula = logical_or(%48, %49) // 3:1
        \\  yield %50
        \\# End Relation AIR: reach
        \\
    ).diff(rendered);
}

test "module analysis allocation failure cleanup" {
    const Check = struct {
        fn run(gpa: Allocator) !void {
            var air = try analyzeSource(gpa, "use std::{sum}; module app {define p(x: i64) { x = 1 or x =  2 } define total(s: i64) { s = sum { x for x where p(x) } } } use app::{total}; define out(s: i64) { total(s) }");
            defer air.deinit();
            try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
        }
    };
    // Arena growth can resize in place depending on allocator history.
    var backing = std.testing.FailingAllocator.init(std.testing.allocator, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), Check.run, .{});
}

test "aggregate and expanded AIR own their data after scratch and source teardown" {
    const Check = struct {
        fn run(gpa: Allocator) !void {
            var air = blk: {
                const source = try gpa.dupeSentinel(u8,
                    \\use std::{sum};
                    \\module app {
                    \\    define pricedItem(id: string, cost: i64) { (id = "a" and cost =  10) or (id = "b" and cost =  20) }
                    \\    define adjust(x: i64, y: i64) { y = x + 1 }
                    \\    define total(value: i64) {
                    \\        value = sum { adjusted for id, cost, adjusted where
                    \\            pricedItem(id, cost) and adjust(cost, adjusted) }
                    \\    }
                    \\}
                    \\define out(value: i64) { app::total(value) }
                , 0);
                defer gpa.free(source);
                break :blk try analyzeSource(gpa, source);
            };
            defer air.deinit();
            try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
            // Exercise every retained instruction operand after both source/AST
            // and analyzer scratch have been freed, including cloned reductions.
            const rendered = try air.renderAlloc(gpa);
            defer gpa.free(rendered);
            var summary_buffer: [512]u8 = undefined;
            var summary = std.Io.Writer.fixed(&summary_buffer);
            for (air.relations) |relation| {
                try summary.print("{s}: ", .{relation.name});
                for (relation.columns, 0..) |ty, i| {
                    if (i != 0) try summary.writeAll(", ");
                    try summary.writeAll(@tagName(ty));
                }
                try summary.writeByte('\n');
            }
            try snaptest.snap(@src(),
                \\app::pricedItem: string, i64
                \\app::adjust: i64, i64
                \\app::total: i64
                \\out: i64
                \\
            ).diff(summary.buffered());
            try std.testing.expect(std.mem.indexOf(u8, rendered, "constant(\"a\")") != null);
            try std.testing.expect(std.mem.indexOf(u8, rendered, "sum") != null);
        }
    };
    var backing = std.testing.FailingAllocator.init(std.testing.allocator, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), Check.run, .{});
}

test "inline range type diagnostics and allocation failure cleanup" {
    for ([_][:0]const u8{
        "define out(x: i64) { x in 1.0..3.0 }",
        "define out(x: i64) { x in false..true }",
        "define out(x: i64) { x in -1..18446744073709551615 }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
        try std.testing.expectEqual(Diagnostic.Tag.type_mismatch, air.diagnostics[0].tag);
    }
    const Check = struct {
        fn run(gpa: Allocator) !void {
            var air = try analyzeSource(gpa, "define out(x: i64) { x in 1..4 and exists y in 2..5 { x < y } and forall z in 0..1 { z < x } }");
            defer air.deinit();
            try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
        }
    };
    // Arena growth may resize in place depending on the allocator's history;
    // failing every resize makes the allocation sequence deterministic.
    var backing = std.testing.FailingAllocator.init(std.testing.allocator, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), Check.run, .{});
}

test "an objective has no head, and its value is one number" {
    try snaptest.snapOwned(@src(),
        \\1: syntax_error: 1:43: an objective has no head: its body is its value, e.g. minimize cost { sum { price[k] * buy[k] for k } }, or minimize cost { fixed + running }
        \\2: syntax_error: 1:46: expected identifier or literal, found '}'
        \\3: syntax_error: 1:48: an objective is one term, without `for` or `where`: add up values over rows in a sum, e.g. minimize cost { fixed + sum { price[k] * buy[k] for k in item } }, and define a relation for anything else
        \\4: unbound_variable: 1:46: variable 'v' is not declared; use a head parameter or quantifier
        \\5: syntax_error: 1:48: an objective is one term, without `for` or `where`: add up values over rows in a sum, e.g. minimize cost { fixed + sum { price[k] * buy[k] for k in item } }, and define a relation for anything else
        \\6: type_mismatch: 1:47: incompatible scalar types: f64 and string
        \\7: invalid_declaration: 1:75: 'cost' is a requirement or objective, not a callable relation
        \\
    , diagnosticsFor(&.{
        "choose x -> (v: continuous); minimize cost(t: f64) { x(t) }",
        "choose x -> (v: continuous); minimize cost { }",
        "choose x -> (v: continuous); minimize cost { v for v }",
        "choose x -> (v: continuous); minimize cost { v }",
        "choose x -> (v: continuous); minimize cost { v where x(v) }",
        "define name -> string { \"a\" } minimize cost { name[] }",
        "choose x -> (v: continuous); minimize cost { x[] } define twice(t: f64) { cost(t) }",
    }));
}

test "a group defined from the reducer's own result is not bound outside it" {
    try snaptest.snapOwned(@src(),
        \\1: invalid_aggregate: 1:78: sum reads 'g', but nothing outside it binds 'g'; range 'g' over its domain outside the aggregate, e.g. a head parameter `g: Entity` or `forall g in relation`
        \\2: invalid_aggregate: 1:113: sum reads 'g', but nothing outside it binds 'g'; range 'g' over its domain outside the aggregate, e.g. a head parameter `g: Entity` or `forall g in relation`
        \\
    , diagnosticsFor(&.{
        "use std::{sum}; define r { (5, 2); (3, 2) } define out(g: i64, t: i64) { t = sum { x for x where r(g, x) } and g = t + 1 }",
        "use std::{sum}; define r { (5, 2); (3, 2) } define out(g: i64, t: i64) { exists u { g = u and u = t + 1 and t = sum { x for x where r(g, x) } } }",
    }));
}

test "comprehensions must range their own variables before membership" {
    try snaptest.snapOwned(@src(),
        \\1: unbound_variable: 1:31: nothing ranges 'p': give it a domain (`for p in relation`) or a formula (`for p where ...`), or read a relation with it in the value
        \\2: unbound_variable: 1:35: nothing ranges 'p': give it a domain (`for p in relation`) or a formula (`for p where ...`), or read a relation with it in the value
        \\3: unsafe_variable: 1:86: variable 'p' has no finite range in this branch
        \\4: unsafe_variable: 1:31: variable 'p' has no finite range in this branch
        \\
    , diagnosticsFor(&.{
        "define x() { let xs = { p for p }; 1 in xs }",
        "define x() { let xs = { p + 1 for p }; 1 in xs }",
        "define price(p: i64) -> i64 { (1, 5) } define x() { let xs = { price[p] orelse 0 for p }; 1 in xs }",
        "define x() { let xs = { p for p where true }; 1 in xs }",
    }));
}

test "local formula and domain names have no parameters or scalar results" {
    try snaptest.snapOwned(@src(),
        \\1: type_mismatch: 1:31: 'ok' is a formula, not a value; use it as a condition
        \\2: type_mismatch: 1:25: 'ok' is a formula; use its name without parentheses
        \\3: type_mismatch: 1:28: 'days' is a local domain, not a callable relation; use `in`
        \\4: unbound_variable: 1:22: variable 'm' is not declared; use a head parameter or quantifier
        \\
    , diagnosticsFor(&.{
        "define x -> bool {let ok=1=2; ok}",
        "define x() {let ok=1=2; ok()}",
        "define x() {let days=1..4; days(1)}",
        "define x() {let ok = m > 0; exists m in 1..3 {ok}}",
    }));
}

test "rejects invalid builtin aggregates" {
    try snaptest.snapOwned(@src(),
        \\1: invalid_aggregate: 1:26: 'mode' is not an aggregate; the aggregates in std are sum, count, min, max, avg, argmin, argmax, median, quantile, stddev, stringAgg
        \\2: invalid_aggregate: 1:42: sum needs a value: sum { value for x where ... }
        \\3: invalid_aggregate: 1:52: count takes no value; it counts the assignments: count { for x where ... }
        \\4: type_mismatch: 1:42: incompatible scalar types: string and numeric
        \\5: duplicate_variable: 1:57: duplicate variable 'x'
        \\6: type_mismatch: 1:81: incompatible scalar types: string and i64
        \\7: unbound_variable: 1:105: variable 'x' is not declared; use a head parameter or quantifier
        \\8: uninferred_type: 1:56: cannot infer scalar type; add a type to the head, literal rows, or a constraining literal
        \\9: unsafe_variable: 1:28: variable 's' has no finite range in this branch
        \\10: arity_mismatch: 1:74: expected 1 columns, found 2
        \\11: type_mismatch: 1:59: 'r' is a domain; use it after `in`
        \\12: invalid_aggregate: 1:95: sum reads 'k', but nothing outside it binds 'k'; range 'k' over its domain outside the aggregate, e.g. a head parameter `k: Entity` or `forall k in relation`
        \\13: invalid_aggregate: 1:107: 'k' takes its values from a call that leaves a key column open (`_` or a variable it hides), so sum has groups only for the values the data happens to have; range 'k' over its domain: an entity (`k: Entity`), a relation's keys (`k in relation`), or a call of every column
        \\14: invalid_aggregate: 1:42: max of a group without contributions has no value: give it one with `orelse`
        \\15: invalid_aggregate: 1:74: sum of a group without contributions is 0, so it takes no `orelse`
        \\16: recursion: 1:87: 'p' reads itself under a negation or aggregate: such a recursion has no well-defined result; break the cycle
        \\17: recursion: 1:87: 'q' reads 'p' under a negation or aggregate, and 'p' depends on 'q' again: such a recursion has no well-defined result; break the cycle
        \\18: invalid_aggregate: 1:45: argmin takes two arguments: argmin { result, criterion for x where ... }
        \\19: invalid_aggregate: 1:55: median takes one value before `for`
        \\20: invalid_aggregate: 1:61: the second argument of quantile must be a constant: quantile { value, p for x where ... }, p a constant between 0 and 1
        \\21: invalid_literal: 1:61: the quantile of quantile must be between 0 and 1, found 1.5
        \\22: type_mismatch: 1:68: the separator of stringAgg must be a constant string
        \\23: type_mismatch: 1:45: incompatible scalar types: string and numeric
        \\24: type_mismatch: 1:45: incompatible scalar types: bool and string/numeric
        \\
    , diagnosticsFor(&.{
        "define out(s: i64) { s = mode { x for x where x in 1..3 } }",
        "use std::{sum}; define out(s: i64) { s = sum { for x where x in 1..3 } }",
        "use std::{count}; define out(s: u64) { s = count { x for x where x in 1..3 } }",
        "use std::{sum}; define out(s: i64) { s = sum { \"text\" for x where x in 1..3 } }",
        "use std::{sum}; define out(s: i64) { s = sum { x for x, x where x in 1..3 } }",
        "use std::{max}; define out(s: i64) { s = max { x for x where x in 1..3 } orelse \"none\" }",
        "use std::{sum}; define p(x: i64) { x = 1 } define out(s: i64) { (s = sum { x for x where p(x) } and s > x) }",
        "use std::{count}; define out(s: u64) { s = count { for x where x = x } }",
        "use std::{sum}; define out(s: i64) { not s = sum { x for x where x in 1..3 } }",
        "define f -> i64 { let r = { x for x in 1..3 }; std::sum { a for (a,b) in r } }",
        "define f -> i64 { let r = { x for x in 1..3 }; std::sum { r for a in 1..3 } }",
        "use std::{sum}; define e(k: i64, v: i64) { k = 1 and v = 2 } define out(k: i64, s: i64) { s = sum { v for v where e(k, v) } }",
        "use std::{sum}; define e(k: i64, v: i64) { k = 1 and v = 2 } define out(k: i64, s: i64) { e(k, _) and s = sum { v for v where e(k, v) } }",
        "use std::{max}; define out(s: i64) { s = max { x for x where x in 1..3 } }",
        "use std::{sum}; define out(s: i64) { s = sum { x for x where x in 1..3 } orelse 0 }",
        "use std::{sum}; define p(x: i64) { x = 1 } define p(s: i64) { s = sum { x for x where p(x) } }",
        "use std::{sum}; define p(x: i64) { x = 1 } define q(s: i64) { s = sum { x for x where p(x) } } define p(x: i64) { q(x) }",
        "use std::{argmin}; define out(s: i64) { s = argmin { x for x where x in 1..3 } orelse 0 }",
        "use std::{median}; define out(s: f64) { s = median { x, 2 for x where x in 1..3 } orelse 0.0 }",
        "use std::{quantile}; define out(s: f64) { s = quantile { x, x for x where x in 1..3 } orelse 0.0 }",
        "use std::{quantile}; define out(s: f64) { s = quantile { x, 1.5 for x where x in 1..3 } orelse 0.0 }",
        "use std::{stringAgg}; define out(s: string) { s = stringAgg { \"a\", 1 for x where x in 1..3 } orelse \"\" }",
        "use std::{median}; define out(s: f64) { s = median { \"a\" for x where x in 1..3 } orelse 0.0 }",
        "use std::{argmax}; define out(s: i64) { s = argmax { x, true for x where x in 1..3 } orelse 0 }",
    }));
}

test "min max avg require numeric contributions" {
    inline for (.{ "min", "max", "avg" }) |name| {
        var air = try analyzeSource(std.testing.allocator, "define out(s: f64) { s = @" ++ name ++ "(\"text\" for x where x in 1..3) }");
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
    }
}

test "arithmetic rejects nonnumeric mixed and unbound operands" {
    for ([_][:0]const u8{
        "define out(x: i64) { x=\"a\"+\"b\" }",
        "define out(x: i64) { x=true*false }",
        "define out(x: i64) { exists i { i in 0..2 and x=1.0+i } }",
        "define out(x: i64) { exists y {x=y+1} }",
        "define out(x: i64) { x+1=2 }",
        "define p(x: i64) { x = 1 } define out(x: i64) { p(x+1) }",
        "use std::{sum}; define out(s: i64) { s = sum { s + 1 for x where x in 1..3 } }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
    }
}

test "JSON extraction is not a language builtin" {
    try snaptest.snapOwned(@src(),
        \\1: unknown_builtin: 1:20: unknown builtin 'std::json::i64'
        \\2: unknown_relation: 1:17: `use` names 'std::json::i64', which does not exist
        \\
    , diagnosticsFor(&.{
        "define p(x: i64) { std::json::i64(\"{}\",\"/x\",x) }",
        "use std::json::{i64};",
    }));
}

test "string builtins reject invalid arity types and unbound inputs" {
    for ([_][:0]const u8{
        "define out(x: i64) { x=1 and std::string::contains(1,\"x\") }",
        "define out(x: i64) { x=1 and std::string::like(\"x\") }",
        "define out(x: string) { std::string::startsWith(x,\"x\") }",
        "use std::string::{unknown}; define out(x: i64) { x=1 }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expect(air.diagnostics.len != 0);
    }
}

test "math builtins validate arity types names and bound inputs" {
    for ([_][:0]const u8{
        "define out(x: i64) { std::math::pi(x,x) }",
        "define out(x: i64) { x=0 and std::math::pi(1) }",
        "define out(x: f64) { std::math::pi(x) and x in 0..3 }",
        "define out(y: i64) { std::math::sin(y) }",
        "define out(y: i64) { std::math::sin(0,1,y) }",
        "define out(y: i64) { std::math::sin(\"text\",y) }",
        "define out(y: i64) { std::math::sqrt(true,y) }",
        "define out(y: i64) { y = 1 as i64 and std::math::sin(0,y) }",
        "define out(y: f64) { exists x { std::math::sin(x,y) } }",
        "define out(y: i64) { y=0 and std::math::sin(0,1) }",
        "define out(y: i64) { std::math::unknown(0,y) }",
        "use std::math::{unknown}; define out(y: i64) { y=0 }",
    }) |source| {
        errdefer std.debug.print("Rejected-model test source: {s}\n", .{source});
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
    }
}

test "symbolic relations reject callers without finite inputs" {
    for ([_][:0]const u8{
        "define addOne(x: i64,y: i64) { y=x+1 } define out(x: i64,y: i64) { addOne(x,y) }",
        "define addOne(x: i64,y: i64) { y=x+1 } define out(x: i64) { addOne(x,2) }",
        "define positive(x: i64) { x>0 } define out(x: i64) { forall y in positive { x=y } }",
        "define nextValue(x: i64,y: i64) { y=x+1 } define nextValue(x: i64,y: i64) { nextValue(x,y) } define out(y: i64) { nextValue(1,y) }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
        try std.testing.expectEqual(Diagnostic.Tag.unsafe_variable, air.diagnostics[0].tag);
    }
}

test "range allocation failure cleanup" {
    // Arena growth can resize in place depending on allocator history.
    var backing = std.testing.FailingAllocator.init(std.testing.allocator, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), allocationCheck, .{"define p(x: i64) { x in -2..3 or x =  9 }"});
}

test "integer literals infer exact real values in decision arithmetic" {
    for ([_][:0]const u8{
        "choose x -> (v: integer); require bound { exists v { x(v) and v/2>=1 } }",
        "choose x -> (v: binary); require bound { exists v { x(v) and v>=-1 } }",
        "define p(x: f64) { x=9007199254740994+0.0 }",
        "define p(x: f64) { x=-9223372036854775808+0.0 }",
        "define p(x: f64) { x=9223372036854775808+0.0 }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
        for (air.instructions) |inst| if (inst.data == .constant) {
            try std.testing.expectEqual(Type.f64, inst.result_kind.scalar);
            try std.testing.expect(inst.data.constant == .f64);
        };
    }
    for ([_][:0]const u8{
        "define p(x: i64) { x=9007199254740993+0.0 }",
        "define p(x: i64) { x=-9007199254740993+0.0 }",
        "define p(x: i64) { x=18446744073709551615+0.0 }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
        try std.testing.expectEqual(Diagnostic.Tag.type_mismatch, air.diagnostics[0].tag);
    }
}

test "model declarations and external columns retain their meaning in AIR" {
    try snaptest.snapOwned(@src(),
        \\relation @0 worker(string)
        \\variable @1 assigned(string, f64) keys=1 decisions=binary
        \\variable @2 schedule(string, f64, f64) keys=1 decisions=continuous,continuous
        \\variable @3 limit(f64) keys=0 decisions=integer
        \\requirement @4 capacity(string)
        \\relation @5 capacity$domain(string)
        \\minimize @6 cost(f64)
        \\maximize @7 budget(f64)
        \\# Begin Relation AIR: worker:
        \\  %0: string = arg("w") // 2:15
        \\  %1: string = constant("duckdb://unattached.workers") // 2:29
        \\  %2: formula = external("duckdb://unattached.workers"/2, 1: %0) // 2:28
        \\  yield %2
        \\# End Relation AIR: worker
        \\# Begin Relation AIR: assigned:
        \\  %3: string = arg("w") // 3:17
        \\  %4: f64 = arg("selected") // 3:32
        \\  %5: formula = call(@0, %3) // 3:52
        \\  yield %5
        \\# End Relation AIR: assigned
        \\# Begin Relation AIR: schedule:
        \\  %6: string = arg("w") // 4:17
        \\  %7: f64 = arg("start") // 4:32
        \\  %8: f64 = arg("end") // 4:51
        \\  %9: formula = call(@0, %6) // 4:70
        \\  yield %9
        \\# End Relation AIR: schedule
        \\# Begin Relation AIR: limit:
        \\  %10: f64 = arg("value") // 5:18
        \\  %11: relation = unit() // 5:1
        \\  yield %11
        \\# End Relation AIR: limit
        \\# Begin Relation AIR: capacity$domain:
        \\  %12: string = arg("w") // 6:27
        \\  %13: formula = call(@0, %12) // 7:5
        \\  yield %13
        \\# End Relation AIR: capacity$domain
        \\# Begin Relation AIR: capacity:
        \\  %14: string = arg("w") // 6:27
        \\  %15: formula = call(@5, %14) // 6:1
        \\  %16: f64 = variable("selected") // 7:24
        \\  %17: f64 = variable("value") // 7:34
        \\  %18: formula = call(@1, %14, %16) // 8:9
        \\  %19: formula = call(@3, %17) // 8:35
        \\  %20: formula = logical_and(%18, %19) // 8:31
        \\  %21: formula = less_equal(%16, %17) // 8:61
        \\  %22: formula = logical_and(%20, %21) // 8:48
        \\  %23: formula = exists(%16, %17; %22) // 7:17
        \\  %24: formula = logical_and(%15, %23) // 6:1
        \\  yield %24
        \\# End Relation AIR: capacity
        \\# Begin Relation AIR: cost:
        \\  %25: f64 = arg("value") // 11:1
        \\  %26: string = variable("w") // 11:36
        \\  %27: f64 = variable("selected") // 11:39
        \\  %28: formula = call(@1, %26, %27) // 11:54
        \\  %29: formula = reduce(groups=; input=%28; @sum -> %25) // 11:17
        \\  yield %29
        \\# End Relation AIR: cost
        \\# Begin Relation AIR: budget:
        \\  %30: f64 = arg("value") // 12:1
        \\  %31: f64 = variable("$read") // 12:19
        \\  %32: f64 = variable("_") // 12:19
        \\  %33: formula = call(@3, %31) // 12:19
        \\  %34: formula = equal(%30, %31) // 12:19
        \\  %35: formula = logical_and(%33, %34) // 12:19
        \\  %36: formula = exists(%31; %35) // 12:19
        \\  yield %36
        \\# End Relation AIR: budget
        \\
    , renderSource(
        \\use std::{sum};
        \\define worker(w: string) { @"duckdb://unattached.workers"(_, w) }
        \\choose assigned(w: string) -> (selected: binary) { worker(w) }
        \\choose schedule(w: string) -> (start: continuous, end: continuous) { worker(w) }
        \\choose limit -> (value: integer);
        \\require capacity { forall w where
        \\    worker(w) { exists selected, value {
        \\        assigned(w, selected) and limit(value) and selected <= value
        \\    }
        \\} }
        \\minimize cost { sum { selected for w, selected where assigned(w, selected) } }
        \\maximize budget { limit[] }
    ));
}

test "declaration bounds must be conjunctive comparisons with data" {
    for ([_][:0]const u8{
        "choose x -> (v: continuous) { v > 1 }",
        "choose x -> (v: continuous) { v <= 1 or v >= 3 }",
        "choose x -> (v: continuous) { not v = 0 }",
        "choose x -> (v: continuous, w: continuous) { v <= w }",
        "choose x -> (v: continuous, w: continuous) { v <= w+1 }",
        "define data { 1 } choose x -> (v: continuous) { data(v) }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(1, air.diagnostics.len);
        try std.testing.expectEqual(Diagnostic.Tag.invalid_declaration, air.diagnostics[0].tag);
    }
}

test "model declaration diagnostics" {
    try snaptest.snapOwned(@src(),
        \\1: syntax_error: 1:15: expected ':', found ')'
        \\2: invalid_declaration: 1:17: unknown decision type 'string'; expected binary, integer, or continuous
        \\3: invalid_declaration: 1:1: a keyed decision declaration requires a domain body
        \\4: invalid_declaration: 1:1: a keyed decision declaration requires a domain body
        \\5: syntax_error: 1:15: expected ':', found ','
        \\6: syntax_error: 1:24: expected '{', found ':'
        \\7: duplicate_variable: 1:25: duplicate variable 'a'
        \\8: name: 1:28: duplicate declaration 'x'
        \\9: name: 1:26: duplicate declaration 'x'
        \\10: syntax_error: 1:35: literal rows belong in a definition, e.g. define prices(item: i64) -> (price: f64) { (1, 5.0); (2, 7.5) }
        \\11: stage: 1:60: the keys of 'y' must be data (known before solving), but this reads 'x', a decision
        \\12: stage: 1:90: the keys of 'y' must be data (known before solving), but this reads 'alias', which is decision-dependent
        \\13: type_mismatch: 1:17: incompatible scalar types: f64 and string
        \\14: invalid_declaration: 1:34: 'r' is a requirement or objective, not a callable relation
        \\15: syntax_error: 1:26: external columns take their types from the definition; remove the `: type`
        \\16: invalid_literal: 1:20: external table name must not be empty
        \\17: uninferred_type: 1:42: cannot infer the type of column 3 of 't'; bind it to a head parameter or compare it with a typed value
        \\18: type_mismatch: 1:60: incompatible scalar types: string and numeric
        \\
    , diagnosticsFor(&.{
        "choose x -> (a);",
        "choose x -> (a: string);",
        "choose x(i: i64) -> (a: binary);",
        "choose x(i: i64) -> (a: binary) {}",
        "choose x -> (a, b): binary;",
        "choose x -> (a: binary): binary;",
        "choose x -> (a: binary, a: continuous);",
        "define x(a: i64) { a = 1 } choose x -> (a: binary);",
        "choose x -> (a: binary); choose x -> (b: binary);",
        "choose x(i: i64) -> (a: binary) { (1, 0) }",
        "choose x -> (a: binary); choose y(i: f64) -> (b: binary) { x(i) }",
        "choose x -> (a: binary); define alias(i: f64) { x(i) } choose y(i: f64) -> (b: binary) { alias(i) }",
        "maximize cost { \"bad\" }",
        "require r { 1 = 1 } define p() { r() }",
        "define p(x: i64) { @\"t\"(x: i64) }",
        "define p(x: i64) { @\"\"(x) }",
        "define p(x: i64) { exists y { @\"t\"(x, _, y) } }",
        "define p(x: i64) { exists y { @\"t\"(x, y) and y = \"a\" and y > 1 } }",
    }));
}

test "a head column computed from decisions is an f64, in every definition of a union" {
    const gpa = std.testing.allocator;
    var writer: std.Io.Writer.Allocating = .init(gpa);
    defer writer.deinit();
    for ([_][:0]const u8{
        "choose x(k: i64) -> (v: continuous) { k = 1 } define c(k: i64, s: f64) { exists v { x(k, v) and s = 2.0 * v } }",
        "choose x -> (v: continuous); define c(s: f64) { x(s) } define c(s: f64) { s = 1.0 }",
        "choose x(k: i64) -> (v: continuous) { k = 1 } define c(k: i64, s: i64) { exists v { x(k, v) and s = 2 * v } }",
        "choose x -> (v: integer); define c(s: i64) { x(s) }",
    }, 1..) |source, i| {
        var air = try analyzeSource(gpa, source);
        defer air.deinit();
        try writer.writer.print("{d}:", .{i});
        for (air.diagnostics) |diagnostic| {
            try writer.writer.print(" {s}: ", .{@tagName(diagnostic.tag)});
            try renderDiagnostic(diagnostic, &writer.writer);
        }
        try writer.writer.writeByte('\n');
    }
    try snaptest.snap(@src(),
        \\1:
        \\2:
        \\3: type_mismatch: 1:99: incompatible scalar types: i64 and f64; a decision value is an f64, and so is a column computed from one: declare that column f64, and convert integer data with `as f64` (`n as f64`)
        \\4: type_mismatch: 1:48: incompatible scalar types: f64 and i64; a decision value is an f64, and so is a column computed from one: declare that column f64, and convert integer data with `as f64` (`n as f64`)
        \\
    ).diff(writer.written());
}

test "a definition of a decision value does not select rows" {
    // `t = 2.0 * v` defines `t` (a `Core` bind), so `doubled` has data rows
    // and an aggregate may range over them; `t >= 2.0` tests a decision value
    // and selects rows, which an aggregate may not range over.
    var air = try analyzeSource(std.testing.allocator,
        \\use std::{sum};
        \\define item { 1; 2 }
        \\choose x(k: i64) -> (v: continuous) { item(k) and v >= 1.0 }
        \\define doubled(k: i64, t: f64) { exists v { x(k, v) and t = 2.0 * v } }
        \\minimize total { sum { t for k, t where doubled(k, t) } }
    );
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    try std.testing.expectEqualSlices(bool, &.{ false, true }, air.relations[2].symbolic);
    var tested = try analyzeSource(std.testing.allocator,
        \\use std::{sum};
        \\define item { 1; 2 }
        \\choose x(k: i64) -> (v: continuous) { item(k) and v >= 1.0 }
        \\define large(k: i64, t: f64) { x(k, t) and t >= 2.0 }
        \\minimize total { sum { t for k, t where large(k, t) } }
    );
    defer tested.deinit();
    try std.testing.expectEqual(@as(usize, 1), tested.diagnostics.len);
    try std.testing.expectEqualStrings("the filter of this sum decides which contributions it has, so it must be data (known before solving), but it is decision-dependent", tested.diagnostics[0].message);
}

test "a group ranges over a domain, not over a projection of data" {
    try snaptest.snapOwned(@src(),
        \\1: ok
        \\2: invalid_aggregate: 1:99: 'k' takes its values from a call that leaves a key column open (`_` or a variable it hides), so sum has groups only for the values the data happens to have; range 'k' over its domain: an entity (`k: Entity`), a relation's keys (`k in relation`), or a call of every column
        \\3: invalid_aggregate: 1:122: 'k' takes its values from a call that leaves a key column open (`_` or a variable it hides), so sum has groups only for the values the data happens to have; range 'k' over its domain: an entity (`k: Entity`), a relation's keys (`k in relation`), or a call of every column
        \\4: ok
        \\5: ok
        \\6: ok
        \\7: invalid_aggregate: 1:151: 'k' takes its values from a call that leaves a key column open (`_` or a variable it hides), so sum has groups only for the values the data happens to have; range 'k' over its domain: an entity (`k: Entity`), a relation's keys (`k in relation`), or a call of every column
        \\8: ok
        \\9: ok
        \\
    , outcomesFor(&.{
        "use std::{sum}; define e { (1, 2); (1, 3); (2, 4) } define keys(k: i64) { k = 1 or k = 2 or k = 3 } define every(k: i64, s: i64) { keys(k) and s = sum { v for v where e(k, v) } }",
        "use std::{sum}; define e { (1, 2); (1, 3); (2, 4) } define some(k: i64, s: i64) { e(k, _) and s = sum { v for v where e(k, v) } }",
        "use std::{sum}; define e { (1, 2); (1, 3); (2, 4) } define some(k: i64, s: i64) { exists v { e(k, v) and v > 2 } and s = sum { v for v where e(k, v) } }",
        "use std::{sum}; define e { (1, 2); (1, 3); (2, 4) } define p(k: i64) -> (v: i64) { (1, 2); (2, 3) } define keyed(k: i64, s: i64) { p(k, _) and s = sum { v for v where e(k, v) } }",
        "use std::{sum}; define e { (1, 2); (1, 3); (2, 4) } define p(k: i64) -> (v: i64) { (1, 2); (2, 3) } define derived(j: i64, s: i64) { exists k { p(k, _) and j = k + 1 and s = sum { v for v where e(j, v) } } }",
        "use std::{sum}; entity Item(id: i64); define Item { 1; 2 } define e(k: Item, v: i64) { (1, 2) } define typed(k: Item, s: i64) { e(k, _) and s = sum { v for v where e(k, v) } }",
        "use std::{sum}; define e { (1, 2); (2, 3) } define keys { 1; 2 } choose x(k: i64) -> (v: continuous) { keys(k) } require r { forall k where e(k, _) { sum { x[j] for j where e(j, k) } <= 1.0 } }",
        "use std::{sum}; define e { (1, 2); (2, 3) } define keys { 1; 2 } choose x(k: i64) -> (v: continuous) { keys(k) } require r { forall k in keys where e(k, _) { sum { x[j] for j where e(j, k) } <= 1.0 } }",
        // An expectation checked after solving keeps the domains of the
        // definitions it reaches (`optimize.retain`).
        "use std::{sum}; entity Item(id: i64); define Item { 1; 2 } define e(k: Item, v: i64) { (1, 2) } define typed(k: Item, s: i64) { e(k, _) and s = sum { v for v where e(k, v) } } choose x(k: Item, s: i64) -> (on: binary) { typed(k, s) } expect known { forall (k, s) in x { typed(k, s) } }",
    }));
}

test "a decision-valued reducer variable must be used in the value" {
    // `v` depends on a decision: it identifies nothing, so rows of `x` that
    // differ only in `v` would merge unless the value reads it.
    for ([_]struct { source: [:0]const u8, ok: bool }{
        .{ .source = "use std::{sum}; define item { 1; 2 } choose x(k: i64) -> (v: continuous) { item(k) } minimize t { sum { v for k, v where x(k, v) } }", .ok = true },
        .{ .source = "use std::{count}; define item { 1; 2 } choose x(k: i64) -> (v: continuous) { item(k) } minimize t { count { for k where x(k, _) } as f64 }", .ok = true },
        .{ .source = "use std::{count}; define item { 1; 2 } choose x(k: i64) -> (v: continuous) { item(k) } minimize t { count { for k, v where x(k, v) } as f64 }", .ok = false },
        .{ .source = "use std::{sum}; define item { 1; 2 } choose x(k: i64) -> (v: continuous) { item(k) } minimize t { sum { k for k, v where x(k, v) } as f64 }", .ok = false },
    }) |case| {
        var air = try analyzeSource(std.testing.allocator, case.source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, @intFromBool(!case.ok)), air.diagnostics.len);
        if (!case.ok) try std.testing.expectEqual(Diagnostic.Tag.stage, air.diagnostics[0].tag);
    }
}

test "columns that hold decision values are read off the syntax before lowering, in any declaration order" {
    // `total` is called before it, its alias and the decision are declared,
    // and `t = sum { ... }` must compare, not define `t`.
    var air = try analyzeSource(std.testing.allocator,
        \\use std::{sum};
        \\define k { 1; 2 }
        \\require cap { forall i where k(i) { exists t, d { total(i, t) and t = sum { x for x where u(i, x) } and double(t, d) and d <= 8.0 } } }
        \\define total(i: i64, t: f64) { exists s { alias(i, s) and t = 2.0 * s } }
        \\define total(i: i64, t: f64) { k(i) and i > 5 and t = 0.0 }
        \\define alias(i: i64, s: f64) { exists x { u(i, x) and s = x + 1.0 } }
        \\define double(a: f64, b: f64) { b = 2.0 * a }
        \\choose u(i: i64) -> (x: continuous) { k(i) }
    );
    defer air.deinit();
    var writer: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer writer.deinit();
    for (air.diagnostics) |diagnostic| {
        try renderDiagnostic(diagnostic, &writer.writer);
        try writer.writer.writeByte('\n');
    }
    for (air.relations) |relation| {
        if (relation.symbolic.len == 0) continue;
        try writer.writer.print("{s}:", .{relation.name});
        for (relation.symbolic) |symbolic| try writer.writer.print(" {s}", .{if (symbolic) "symbolic" else "data"});
        try writer.writer.writeByte('\n');
    }
    try snaptest.snap(@src(),
        \\k: data
        \\cap: data
        \\cap$domain: data
        \\total: data symbolic
        \\alias: data symbolic
        \\double: data data
        \\u: data symbolic
        \\
    ).diff(writer.written());
}

test "the columns that depend on decisions are inferred" {
    const gpa = std.testing.allocator;
    var air = try analyzeSource(gpa,
        \\choose x(k: i64) -> (v: continuous) { k = 1 or k = 2 }
        \\define weight(k: i64, w: f64) { k = 1 and w = 2.0 }
        \\define spend(k: i64, s: f64) { exists v, w { x(k, v) and weight(k, w) and s = w * v } }
        \\define spend(k: i64, s: f64) { k = 2 and s = 0.0 }
        \\define double(a: f64, b: f64) { b = 2.0 * a }
        \\define doubled(k: i64, d: f64) { exists w { weight(k, w) and double(w, d) } }
        \\require cap { forall k where x(k, _) { exists s, d { spend(k, s) and double(s, d) and d <= 1.0 } } }
        \\minimize constant { 1.0 }
    );
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var writer: std.Io.Writer.Allocating = .init(gpa);
    defer writer.deinit();
    for (air.relations) |relation| {
        if (relation.symbolic.len == 0) continue;
        try writer.writer.print("{s}:", .{relation.name});
        for (relation.symbolic) |symbolic| try writer.writer.print(" {s}", .{if (symbolic) "symbolic" else "data"});
        try writer.writer.writeByte('\n');
    }
    try snaptest.snap(@src(),
        \\x: data symbolic
        \\weight: data data
        \\spend: data symbolic
        \\double: data data
        \\doubled: data data
        \\cap: data
        \\cap$domain: data
        \\constant: data
        \\
    ).diff(writer.written());
}

test "outputs are sinks skipped before solving" {
    var air = try analyzeSource(std.testing.allocator, "choose x -> (v: continuous) { v >= 0 } module report { output shown { for v where x(v) { v } } }");
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    try std.testing.expectEqual(@as(usize, 1), air.output_count);
    try std.testing.expectEqual(@as(usize, 0), air.outputs.len);
    try std.testing.expect(for (air.relations) |relation| {
        if (std.mem.eql(u8, relation.name, "report::shown")) break false;
    } else true);
    try snaptest.snapOwned(@src(),
        \\1: stage: 1:87: 'shown' is an output: it is solved (evaluated after solving), so no declaration can read it; move the shared part into a definition
        \\2: name: 1:68: duplicate declaration 'shown'
        \\3: name: 1:32: duplicate declaration 'shown'
        \\4: name: 1:42: duplicate declaration 'shown'
        \\
    , diagnosticsFor(&.{
        "define p(x: i64) { x = 1 } output shown { for x where p(x) { x } } define q(x: i64) { shown(x) }",
        "define p(x: i64) { x = 1 } output shown { for x where p(x) { x } } define shown(x: i64) { p(x) }",
        "define shown(x: i64) { x = 1 } output shown { for x where x = 2 { x } }",
        "output shown { for x where x = 1 { x } } output shown { for x where x = 2 { x } }",
    }));
}

test "model compiler allocation failures and borrowed source teardown" {
    const Check = struct {
        fn run(gpa: Allocator) !void {
            var air = blk: {
                const source = try gpa.dupeSentinel(u8,
                    \\module app {
                    \\    define source(id: string, name: string) { @"duckdb://not_attached"(id, _, name) }
                    \\    choose assigned(id: string) -> (selected: binary, amount: integer) {
                    \\        exists name { source(id, name) }
                    \\    }
                    \\    choose scalar -> (value: continuous);
                    \\    define offset(x: f64, y: f64) { y = x + 1 }
                    \\    require capacity { forall id where
                    \\        source(id, _) { exists selected, amount, adjusted {
                    \\            assigned(id, selected, amount) and offset(amount, adjusted) and adjusted >= selected
                    \\        }
                    \\    } }
                    \\    minimize cost { scalar[] }
                    \\}
                , 0);
                defer gpa.free(source);
                break :blk try analyzeSource(gpa, source);
            };
            defer air.deinit();
            try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
            const text = try air.renderAlloc(gpa);
            defer gpa.free(text);
            try std.testing.expect(std.mem.indexOf(u8, text, "external(\"duckdb://not_attached\"/3, 0: %") != null);
            try std.testing.expect(std.mem.indexOf(u8, text, "decisions=binary,integer") != null);
        }
    };
    var backing = std.testing.FailingAllocator.init(std.testing.allocator, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), Check.run, .{});
}

test "staffing example compiles without an attached database" {
    var air = try analyzeSource(std.testing.allocator, @embedFile("staffing_example"));
    defer air.deinit();
    for (air.diagnostics) |diagnostic| std.debug.print("{s}\n", .{diagnostic.message});
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var variables: usize = 0;
    var requirements: usize = 0;
    var objectives: usize = 0;
    for (air.relations) |signature| switch (signature.kind) {
        .variable => variables += 1,
        .requirement => requirements += 1,
        .minimize, .maximize => objectives += 1,
        .relation => {},
    };
    try snaptest.snap(@src(),
        \\variables=6 requirements=4 objectives=3
    ).diff_fmt("variables={d} requirements={d} objectives={d}", .{ variables, requirements, objectives });
}

test "binding analysis crosses bitset words and preserves branch intersections" {
    const gpa = std.testing.allocator;
    for ([_]bool{ false, true }) |unsafe| {
        var source: std.Io.Writer.Allocating = .init(gpa);
        defer source.deinit();
        // The aggregate's definition starts after another definition, so both
        // the window offset and its second/third machine words are exercised.
        try source.writer.writeAll("use std::{sum}; define domain(x: i64) { x in 0..10 } define result(total: i64) { total = sum { v79 for ");
        for (0..80) |i| {
            if (i != 0) try source.writer.writeAll(",");
            try source.writer.print("v{d}", .{i});
        }
        try source.writer.writeAll(" where ");
        for (0..79) |i| try source.writer.print("v{d}={d} and ", .{ i, i });
        const op = if (unsafe) ">" else "=";
        try source.writer.print("(v79{s}79 or v79{s}80) and not v0=1 and forall z in domain {{ z>=0 }} }} }}", .{ op, op });
        const text = try gpa.dupeSentinel(u8, source.written(), 0);
        defer gpa.free(text);
        var air = try analyzeSource(gpa, text);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, @intFromBool(unsafe)), air.diagnostics.len);
        if (unsafe) try std.testing.expectEqual(Diagnostic.Tag.unsafe_variable, air.diagnostics[0].tag);
    }
}

test "negative edges between components are legal but closing a cycle is not" {
    const gpa = std.testing.allocator;
    for ([_]bool{ false, true }) |cycle| {
        var source: std.Io.Writer.Allocating = .init(gpa);
        defer source.deinit();
        try source.writer.writeAll("define p0(x: i64) { x=1 and not p1(x) } ");
        // A long positive SCC is legal when the negative edge only enters it.
        // Redirecting its final edge to p0 puts that negative edge inside an SCC.
        for (1..1024) |i| try source.writer.print("define p{d}(x: i64) {{ p{d}(x) }} ", .{ i, i + 1 });
        try source.writer.print("define p1024(x: i64) {{ p{d}(x) }}", .{@as(usize, if (cycle) 0 else 1)});
        const text = try gpa.dupeSentinel(u8, source.written(), 0);
        defer gpa.free(text);
        var air = try analyzeSource(gpa, text);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, @intFromBool(cycle)), air.diagnostics.len);
        if (cycle) {
            try std.testing.expectEqual(Diagnostic.Tag.recursion, air.diagnostics[0].tag);
            try snaptest.snap(@src(),
                \\'p0' reads 'p1' under a negation or aggregate, and 'p1' depends on 'p0' again: such a recursion has no well-defined result; break the cycle
            ).diff(air.diagnostics[0].message);
        }
    }
}

test "use lookup finds the relations it names and retains local conflicts" {
    var air = try analyzeSource(std.testing.allocator, "module data { define item(x: i64) { x = 1 or x = 2 } } " ++
        "use data::{item}; define result(x: i64) { item(x) and x > 1 }");
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var conflict = try analyzeSource(std.testing.allocator, "module data { define item(x: i64) { x = 1 } } use data::{item}; define item(x: i64) { x = 2 }");
    defer conflict.deinit();
    try std.testing.expectEqual(@as(usize, 1), conflict.diagnostics.len);
    try snaptest.snap(@src(),
        \\`use` of 'item' conflicts with a local definition
    ).diff(conflict.diagnostics[0].message);
}

test "a dot after a read, terms before `in`, a reducer's default: diagnostics" {
    const prefix = "entity E(id: string) { w: f64 } define E { (\"a\", 1.0) } define one(i: i64) -> (w: f64) { (1, 2.0) } define owner(i: i64) -> (e: E) { (1, \"a\") } choose x(i: i64) -> (v: continuous) { i in one } ";
    try snaptest.snapOwned(@src(),
        \\1: entity: 1:223: 'one[...]' is already its value, not a key of an entity: a dot reads a field of an entity's key
        \\2: entity: 1:210: 'x[...]' is already its value, not a key of an entity: a dot reads a field of an entity's key
        \\3: entity: 1:225: 'E' has no field 'nope'; its fields are w
        \\4: syntax_error: 1:212: `forall`, `exists` and `for` declare variables: write names here, e.g. forall k in r { ... } or forall (a, b) in r { ... }; to test a term, write `k + 1 in r` as a formula, e.g. after `where`
        \\5: syntax_error: 1:251: `forall`, `exists` and `for` declare variables: write names here, e.g. forall k in r { ... } or forall (a, b) in r { ... }; to test a term, write `k + 1 in r` as a formula, e.g. after `where`
        \\6: type_mismatch: 1:236: incompatible types: i64 and E
        \\7: syntax_error: 1:266: a reducer's default follows its braces: `min { ... } orelse 0.0`
        \\8: invalid_aggregate: 1:287: sum of a group without contributions is 0, so it takes no `orelse`
        \\
    , diagnosticsFor(&.{
        // A dot after a read reads a field of the entity its value is a key of.
        prefix ++ "define p(v: f64) { v = one[1].nope }",
        prefix ++ "require r { x[1].nope <= 1.0 }",
        prefix ++ "define p(v: f64) { v = owner[1].nope }",
        // A binder declares names; a term is a membership formula.
        prefix ++ "expect c { forall i + 1 in one { true } }",
        prefix ++ "use std::{sum}; define p(t: f64) { t = sum { 1.0 for (i, 1) in owner } }",
        // A term before `in` is typed as a call's argument is.
        prefix ++ "define p(i: i64) { one(i, _) and i + 1 in E }",
        // One default, inside the braces or after them; a sum takes none.
        prefix ++ "use std::{min}; define p(t: f64) { t = min { w for i, w where one(i, w) orelse 0.0 } orelse 0.0 }",
        prefix ++ "use std::{sum}; define p(i: i64, t: f64) { one(i, _) and t = sum { w for w where one(i, w) } orelse 0.0 }",
    }));
}

test "reads, key iteration and bounding reducers: diagnostics" {
    const prefix = "define item(i: i64) -> (w: f64, t: f64) { (1, 2.0, 3.0) } define pair { (1, 2) } define set(i: i64) { i = 1 } choose x(i: i64) -> (v: continuous) { i in item } choose peak -> (v: continuous); ";
    try snaptest.snapOwned(@src(),
        \\1: arity_mismatch: 1:216: 'pair' has 2 columns, and 2 are given in the brackets, which leaves no value to read; test membership with `pair(...)`
        \\2: arity_mismatch: 1:216: 'set' has 1 column, and 1 is given in the brackets, which leaves no value to read; test membership with `set(...)`
        \\3: arity_mismatch: 1:216: 'x' has 1 key column, but 2 are given in the brackets; the columns after its keys are decisions, which select no row
        \\4: arity_mismatch: 1:216: 'item' has 1 key column, but 0 are given in the brackets; give every key
        \\5: unbound_variable: 1:221: '_' (any value) cannot select the row of a read, which has at most one value; call 'pair' to take any row, e.g. `pair(..., _, ...)`
        \\6: invalid_declaration: 1:216: 'item' has several value columns (w, t), and brackets read one value; bind them with a call, `item(i, w, t)`
        \\7: invalid_declaration: 1:217: 'std::string::contains' is a test, not a value: write it as a formula, std::string::contains(text, fragment)
        \\8: invalid_declaration: 1:244: 'std::math::sqrt' is a function and has a value for every input; `orelse` gives a default to a relation's missing row
        \\9: arity_mismatch: 1:216: 'std::math::sqrt' takes 1 input in its brackets, found 2
        \\10: arity_mismatch: 1:217: 'pair' has 2 columns and declares no keys, but 1 variable is bound with `in`; bind every column, declare keys with `->`, or use `where pair(...)`
        \\11: arity_mismatch: 1:230: 'item' has 3 columns, 1 of them keys, but 2 variables are bound with `in`; bind its keys or every column
        \\12: syntax_error: 1:219: `in` binds one variable, or several in parentheses: forall (a, b) in relation { ... }; `forall a, b where ...` takes a filter
        \\13: syntax_error: 1:202: a requirement or expectation has no head: `forall` states its instances, e.g. require cap { forall m in machine { load[m] <= machine[m] } }, or forall m, h where machine(m, h) { ... }
        \\14: stage: 1:259: 'v' holds a value of decision 'x', but the `for` variables of a max that bounds a requirement name its constraints, one per element, so they must be data
        \\15: nonlinear: 1:231: a max of decision-dependent values is linear only as a requirement's whole constraint, bounded from above: `require r { forall ... { x >= max { ... } } }`, one constraint per element
        \\16: nonlinear: 1:236: a max of decision-dependent values is linear only as a requirement's whole constraint, bounded from above: `require r { forall ... { x >= max { ... } } }`, one constraint per element
        \\17: nonlinear: 1:214: the absolute value of a decision-dependent value is linear only as a lower bound's other side: write `x >= std::math::abs[...]`
        \\18: nonlinear: 1:215: the larger of decision-dependent values is linear only as a lower bound's other side: write `x >= std::math::max[a, b]`
        \\19: unbound_variable: 1:246: nothing ranges 'i': give it a domain (`for i in relation`) or a formula (`for i where ...`), or read a relation with it in the value
        \\20: unbound_variable: 1:246: nothing ranges 'i': give it a domain (`for i in relation`) or a formula (`for i where ...`), or read a relation with it in the value
        \\21: unbound_variable: 1:245: nothing ranges 'i': give it a domain (`for i in relation`) or a formula (`for i where ...`), or read a relation with it in the value
        \\
    , diagnosticsFor(&.{
        // No value left, the wrong number of keys, `_`, several values.
        prefix ++ "define p(v: i64) { v = pair[1, 2] }",
        prefix ++ "define p(v: i64) { v = set[1] and v = 1 }",
        prefix ++ "define p(v: f64) { v = x[1, 2] }",
        prefix ++ "define p(v: f64) { v = item[] }",
        prefix ++ "define p(v: i64) { v = pair[_] }",
        prefix ++ "define p(v: f64) { v = item[1] }",
        // Functions: a test is no value, and a function needs no default.
        prefix ++ "define p(v: bool) { v = std::string::contains[\"a\", \"b\"] }",
        prefix ++ "define p(v: f64) { v = std::math::sqrt[4.0] orelse 0.0 }",
        prefix ++ "define p(v: f64) { v = std::math::sqrt[4.0, 2.0] }",
        // `in` binds the keys or every column.
        prefix ++ "define p(a: i64) { a in pair }",
        prefix ++ "define p(a: i64, b: i64) { (a, b) in item }",
        prefix ++ "expect c { forall a, b in pair { a < b } }",
        prefix ++ "require r(i: i64) { x[i] >= 0.0 }",
        // A bounding reducer's elements are named by data.
        prefix ++ "use std::{max}; require r { peak[] >= max { v for i, v where x(i, v) } }",
        // The other direction, an equation, and part of a constraint are not linear.
        prefix ++ "use std::{max}; require r { peak[] <= max { x[i] for i where i in item } orelse 0.0 }",
        prefix ++ "use std::{max}; require r { exists m { m = max { x[i] for i where i in item } orelse 0.0 and peak[] >= m } }",
        prefix ++ "require r { peak[] = std::math::abs[x[1]] }",
        prefix ++ "require r { peak[] <= std::math::max[x[1], 2.0] }",
        // Without `where` or `in`, the reads of the value range the `for` variables.
        prefix ++ "use std::{sum}; define p(t: f64) { t = sum { 1.0 for i } }",
        prefix ++ "use std::{count}; define p(n: u64) { n = count { for i } }",
        prefix ++ "use std::{max}; require r { peak[] >= max { 1.0 for i } }",
    }));
}

test "a scalar-typed head parameter the body does not bind explains that only entity types range" {
    var air = try analyzeSource(std.testing.allocator, "entity Job(id: string); define Job { \"a\" } define f(j: Job, x: i64) { x > 0 }");
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try out.writer.print("{s}: ", .{@tagName(air.diagnostics[0].tag)});
    try renderDiagnostic(air.diagnostics[0], &out.writer);
    try out.writer.print("\nhelp: {s}\n", .{air.diagnostics[0].help.?});
    try snaptest.snap(@src(),
        \\unsafe_variable: 1:61: variable 'x' has no finite range in this branch
        \\help: 'x' is a head parameter, and only an entity type ranges a parameter over its rows; a scalar type does not. Bind 'x' in the body, e.g. `x in 1..10` or a relation call `r(x)`.
        \\
    ).diff(out.written());
}
