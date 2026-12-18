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
const Analyzer = @import("air/Analyzer.zig");
const Allocator = std.mem.Allocator;
const profile = @import("../diagnostics/profile.zig");
const Calls = @import("Calls.zig");
const progress = @import("../diagnostics/progress.zig");
const types = @import("../types.zig");
const constant_fold = @import("constant_fold.zig");
const decision_analysis = @import("decisions.zig");
const domain_analysis = @import("domains.zig");
const snaptest = @import("../testing/snaptest.zig");
const SourceSet = @import("../diagnostics/SourceSet.zig");
const SourceDiagnostic = @import("../diagnostics/source.zig");
const Catalog = @import("Catalog.zig");
const optimize = @import("optimize.zig");

arena: std.heap.ArenaAllocator,
relations: []const Relation = &.{},
definitions: []const Definition = &.{},
/// Arena-owned, in sync with `definitions` through `setDefinitions`.
definition_index: DefinitionIndex = .{},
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
/// (not literal rows, whose columns `RelationMetadata.Entities.key_of` covers): a run reports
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
pub const EntityLiteral = struct {
    entity: RelationId,
    value: Value,
    location: Location,
    /// An output-only local is checked when that output is evaluated.
    output: ?RelationId = null,
};
pub const IntegrityCheck = struct {
    report: RelationId,
    location: Location,
    kind: union(enum) { cast: RelationId, contribution },
    /// After inlining, one source site can occur in multiple definitions.
    owners: []const RelationId,
};
pub const Coverage = struct { report: RelationId, keys: usize, positions: []const usize, token: Ast.TokenIndex };
pub const KeyGroup = struct { column: u32, entity: RelationId };
pub const Relation = struct {
    name: []const u8,
    columns: []const Type,
    kind: Kind = .relation,
    key: Key = .none,
    metadata: RelationMetadata = .{},

    pub const Kind = union(DeclarationKind) {
        relation,
        /// Each tuple of leading keys identifies one family of solver variables.
        /// Unlike `key`, this split does not request a uniqueness check on rows.
        variable: struct { key_count: usize, decisions: []const DecisionType },
        requirement,
        minimize,
        maximize,
    };

    pub fn choiceBits(r: *const Relation) ?RelationId {
        return if (r.metadata.role == .choice_view) r.metadata.role.choice_view else null;
    }

    pub fn choiceView(r: *const Relation) ?RelationId {
        return r.metadata.role.choiceView();
    }

    pub fn headDomain(r: *const Relation) ?RelationMetadata.HeadDomain {
        return if (r.metadata.role == .expectation) r.metadata.role.expectation.head_domain else null;
    }

    /// Columns identifying a logical row. Decisions are indexed by their
    /// domain; that does not impose a duplicate check on the input rows.
    pub fn identity(r: *const Relation) Key {
        return if (r.kind == .variable) .{ .prefix = @intCast(r.kind.variable.key_count) } else r.key;
    }
};

/// At most one row per key. Keep declared columns distinct from a prefix
/// required by a value read: they have different read syntax and diagnostics.
pub const Key = union(enum) {
    none,
    columns: []const u32,
    /// Zero for a scalar; otherwise the leading columns of a solution table.
    prefix: u32,

    pub fn declared(key: Key) []const u32 {
        return key.declaredKey() orelse &.{};
    }

    /// Null for sets and inferred solution-table prefixes. A declared
    /// scalar has a real key with zero columns.
    pub fn declaredKey(key: Key) ?[]const u32 {
        return switch (key) {
            .none => null,
            .columns => |cols| cols,
            .prefix => |width| if (width == 0) &.{} else null,
        };
    }

    pub fn readPrefix(key: Key) ?u32 {
        return if (key == .prefix) key.prefix else null;
    }

    /// Without a narrower key, only the full tuple identifies a row.
    pub fn includes(key: Key, column: usize) bool {
        return switch (key) {
            .none => true,
            .prefix => |width| column < width,
            .columns => |cols| std.mem.indexOfScalar(u32, cols, @intCast(column)) != null,
        };
    }

    pub fn isPrefix(key: Key, width: usize) bool {
        return switch (key) {
            .none => false,
            .prefix => |n| n == width,
            .columns => |cols| blk: {
                if (cols.len != width) return false;
                for (cols, 0..) |col, i| if (col != i) return false;
                break :blk true;
            },
        };
    }

    /// Owned by `a`. Null means no uniqueness obligation; an empty
    /// slice requires at most one row in the entire relation.
    pub fn copyColumns(key: Key, a: Allocator) Allocator.Error!?[]const u32 {
        switch (key) {
            .none => return null,
            .columns => |cols| return try a.dupe(u32, cols),
            .prefix => |n| {
                const cols = try a.alloc(u32, n);
                for (cols, 0..) |*col, i| col.* = @intCast(i);
                return cols;
            },
        }
    }
};

pub const RelationMetadata = struct {
    role: Role = .ordinary,
    /// Labels for reported instances and comparison sides, in column order.
    names: []const []const u8 = &.{},
    entities: Entities = .{},
    properties: Properties = .{},

    /// Independent of declaration kind: an expectation is a requirement
    /// when solving and an ordinary relation when querying saved results.
    pub const Role = union(enum) {
        ordinary,
        module_constant,
        /// Supplied by the latest solve, empty before the first.
        results,
        /// Public entity choice: the backing binary relation.
        choice_view: RelationId,
        /// Candidate bits or their exactly-one requirement: the public view.
        choice_member: RelationId,
        /// False instances are reported rather than making the model infeasible.
        expectation: struct {
            /// Report the instance as a key of its enclosing entity.
            entity: ?RelationId = null,
            head_domain: ?HeadDomain = null,
        },
        /// The quantified domain of a check. Never inline its identifying call.
        instances,
        /// Instance keys followed by one operand of a reported comparison.
        side,

        pub fn choiceView(role: Role) ?RelationId {
            return if (role == .choice_member) role.choice_member else null;
        }
    };

    /// Generated check on the final keys of an exact head. The promised
    /// domain is the instance relation of the completeness check.
    pub const HeadDomain = struct { target: RelationId, promised: RelationId, complete: bool };

    pub const Entities = struct {
        /// Per column of a data relation (one defined by literal rows or
        /// external data): the entity relation whose keys the column holds, so
        /// a run can report values that are not keys of it. Empty otherwise. An
        /// entity's own key column is null: its rows define those keys.
        key_of: []const ?RelationId = &.{},
        /// Of a data relation, as `key_of`: the columns holding keys of an
        /// entity with a composite key, one group per key (as many columns as
        /// the entity has key columns, from `column`).
        key_groups: []const KeyGroup = &.{},
    };

    pub const Properties = struct {
        /// A `function`: callers supply the keys and expansion substitutes
        /// the body. The signature remains for name resolution only.
        requires_binding: bool = false,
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
        /// Reads the latest solve, directly or transitively. Such a requirement is lazy.
        reads_results: bool = false,
    };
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
    /// `present` is a 0/1 column guarding the immediately following bound.
    pub const Bound = struct { decision: usize, side: enum { lower, upper, fixed, present }, value: Ref };
    bounds: []const Bound = &.{},
    relation: RelationId,
    parameters: []const Ref,
    /// Half-open range of instructions belonging to this definition.
    start: Ref,
    end: Ref,
    body: Ref,
    /// The positions in `parameters` of explicit `in` keys: a domain for the
    /// groups of the body's aggregates (`Core.Reduce.undomained`).
    /// Positions, not refs, so passes that renumber instructions
    /// (`optimize`) copy them unchanged.
    domain_columns: []const u32 = &.{},
};

/// Compressed rows of indices into `definitions`, preserving their order.
/// A relation with no definitions has two equal consecutive offsets.
pub const DefinitionIndex = struct {
    offsets: []const u32 = &.{0},
    indices: []const u32 = &.{},

    pub fn init(a: Allocator, relation_count: usize, definitions: []const Definition) Allocator.Error!DefinitionIndex {
        const offsets = try a.alloc(u32, relation_count + 1);
        errdefer a.free(offsets);
        const indices = try a.alloc(u32, definitions.len);
        @memset(offsets, 0);
        for (definitions) |d| offsets[d.relation] += 1;
        // Inclusive sums give the end of each row. Fill backwards so the
        // ends become starts without allocating a separate cursor array.
        for (1..offsets.len) |i| offsets[i] += offsets[i - 1];
        assert(offsets[relation_count] == definitions.len);
        var i = definitions.len;
        while (i != 0) {
            i -= 1;
            const id = definitions[i].relation;
            offsets[id] -= 1;
            indices[offsets[id]] = @intCast(i);
        }
        assert(offsets[0] == 0);
        return .{ .offsets = offsets, .indices = indices };
    }

    pub fn get(index: DefinitionIndex, id: RelationId) []const u32 {
        assert(id < index.offsets.len - 1);
        return index.indices[index.offsets[id]..index.offsets[id + 1]];
    }
};

/// Indices into `air.definitions`, also into the corresponding Core declarations.
pub fn definitionsOf(air: *const Air, id: RelationId) []const u32 {
    return air.definition_index.get(id);
}

pub fn definitionCount(air: *const Air, id: RelationId) usize {
    return air.definitionsOf(id).len;
}

pub fn firstDefinition(air: *const Air, id: RelationId) ?*const Definition {
    const indices = air.definitionsOf(id);
    return if (indices.len == 0) null else &air.definitions[indices[0]];
}

/// Install arena-owned slices together with both derived indexes. If an
/// allocation fails, the previous definitions and indexes still agree.
pub fn setDefinitions(air: *Air, definitions: []const Definition, instructions: []const Inst) Allocator.Error!void {
    const owned = air.arena.allocator();
    const index = try DefinitionIndex.init(owned, air.relations.len, definitions);
    const calls: Calls = if (air.diagnostics.len == 0)
        try .init(owned, air.relations.len, definitions, instructions)
    else
        .{};
    air.definitions = definitions;
    air.instructions = instructions;
    air.definition_index = index;
    air.calls = calls;
}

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
    /// The written reference, so clients can suggest names from their own
    /// catalog without interpreting the diagnostic text.
    unresolved_name: ?[]const u8 = null,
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

/// Seed for the post-solve floating-point range proof. Both the assignment
/// and every named data relation in `bounded_inputs` satisfy this bound.
pub const input_exponent = 64;
pub const input_limit: f64 = 1 << input_exponent;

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
    /// Concrete relations whose floating columns are bounded for this
    /// assignment. Used only to prove deferred exact-head checks.
    bounded_inputs: ?*const std.StringHashMapUnmanaged(void) = null,
    /// Only the differential generator infers types for template parameters
    /// before emitting a fully typed program.
    require_types: bool = true,
    /// Run every optimization pass: AIR rewrites (`optimize.zig`), plan
    /// rewrites, and evaluator strategies (join ordering, leapfrog joins,
    /// fused filters). `mica run` optimizes; queries do not.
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
    var a = Analyzer.init(result.arena.allocator(), scratch.allocator(), tree, options);
    try a.analyze(&result);
    if (result.diagnostics.len == 0) {
        var decisions: std.ArrayList(RelationId) = .empty;
        for (a.builder.relations.items, 0..) |relation, id| if (relation.kind == .variable) try decisions.append(scratch.allocator(), @intCast(id));
        {
            const span = profile.beginBlock("air.reads_decisions");
            defer profile.endBlock(span);
            for (a.builder.relations.items, try result.calls.callers.reach(scratch.allocator(), decisions.items)) |*relation, reads| relation.metadata.properties.reads_decisions = reads;
        }
        if (a.mode.resultRelations().len != 0) {
            const sources = try scratch.allocator().alloc(RelationId, a.mode.resultRelations().len);
            for (sources, a.mode.resultRelations()) |*source, declared| source.* = declared.relation;
            for (a.builder.relations.items, try result.calls.callers.reach(scratch.allocator(), sources)) |*relation, reads| relation.metadata.properties.reads_results = reads;
        }
        // The passes below rewrite instructions in place.
        var instructions: []Inst = a.builder.instructions.items;
        if (options.query_start == null) {
            if (try groundingSlice(scratch.allocator(), a.gpa, &result, &a.builder.after_solve, options.bounded_inputs)) |keep| {
                // A later query can use a definition no solver root reads.
                result.unoptimized_sources = try optimize.externalSources(a.gpa, &result);
                instructions = try optimize.retain(&result, keep);
            }
        }
        result.after_solve = a.builder.after_solve.items;
        {
            const span = profile.beginBlock("air.constant_fold");
            defer profile.endBlock(span);
            constant_fold.run(instructions);
        }
        const decisions_span = profile.beginBlock("air.decision_analysis");
        const checked = try decision_analysis.run(scratch.allocator(), result.arena.allocator(), &result);
        profile.endBlock(decisions_span);
        for (a.builder.relations.items, checked.symbolic, checked.guarded) |*relation, symbolic, guarded| {
            relation.metadata.properties.symbolic = symbolic;
            relation.metadata.properties.guarded = guarded;
        }
        // Lowering relied on provisional heads covering the inferred columns.
        // A requirement's keys and instances are not marked: planning
        // rejects a decision value bound there.
        const heads = a.provisional.heads;
        for (heads, checked.symbolic[0..heads.len], a.builder.relations.items[0..heads.len]) |marks, symbolic, relation| {
            if (marks.len != symbolic.len) continue;
            if (relation.kind == .requirement or relation.metadata.role == .instances or checked.diagnostic != null) continue;
            for (marks, symbolic) |mark, inferred| assert(mark or !inferred);
        }
        {
            const span = profile.beginBlock("air.drop_decision_identities");
            defer profile.endBlock(span);
            try dropDecisionIdentities(result.arena.allocator(), instructions, checked.variables);
        }
        if (checked.diagnostic) |diagnostic| {
            try a.builder.diagnostics.append(a.gpa, diagnostic);
            result.diagnostics = a.builder.diagnostics.items;
        } else if (options.query_start == null) {
            const span = profile.beginBlock("air.decision_use");
            defer profile.endBlock(span);
            if (try decisionUse(&result, checked.symbolic)) |diagnostic| {
                try a.builder.diagnostics.append(a.gpa, diagnostic);
                result.diagnostics = a.builder.diagnostics.items;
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
fn groundingSlice(scratch: Allocator, owned: Allocator, air: *const Air, after_solve: *std.ArrayList([]const u8), bounded_inputs: ?*const std.StringHashMapUnmanaged(void)) Allocator.Error!?[]bool {
    // An expectation of several conjuncts is several relations
    // (`{name}${i}`), each with its instances (`{name}$domain`): if one reads
    // a decision, all of them hold after solving.
    var names: std.StringArrayHashMapUnmanaged(void) = .empty;
    var redundant: ?[]const bool = null;
    for (air.relations, 0..) |relation, id| {
        if (relation.headDomain()) |check| if (air.relations[check.target].kind == .variable) continue;
        const props = relation.metadata.properties;
        if (relation.metadata.role != .expectation or relation.kind != .requirement or !(props.reads_decisions or props.reads_results)) continue;
        const name = displayName(relation.name);
        const entry = try names.getOrPut(scratch, name);
        if (entry.found_existing) continue;
        if (air.optimized and relation.headDomain() != null and name.len == relation.name.len) {
            if (redundant == null) redundant = try domain_analysis.redundantDeferred(scratch, air, bounded_inputs);
            if (redundant.?[id]) continue;
        }
        try after_solve.append(owned, name);
    }
    var roots: std.ArrayList(RelationId) = try .initCapacity(scratch, air.relations.len);
    for (air.relations, 0..) |relation, id| {
        const role = relation.metadata.role;
        const props = relation.metadata.properties;
        if ((role == .expectation or role == .instances or role == .side) and names.contains(displayName(relation.name))) continue;
        // Keep data definitions (including their independent checks) and
        // all solver declarations, including lazy requirements. A report
        // belongs to its use site, even when its own body is data-only.
        if (relation.kind == .relation and role != .instances and role != .side and
            (props.reads_decisions or props.reads_results or isIntegrityReport(air, @intCast(id)))) continue;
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
            if (std.mem.indexOfScalar(bool, symbolic[callee], true) != null or air.relations[callee].metadata.properties.guarded) {
                reads[id] = true;
                break;
            }
        }
    }
    for (air.relations, 0..) |relation, id| {
        if (relation.kind != .requirement or relation.metadata.role == .expectation or reads[id]) continue;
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
        for (air.definitionsOf(id)) |i| {
            const definition = air.definitions[i];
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
        .relation => if (relation.metadata.role == .side or relation.key != .none or relation.metadata.entities.key_of.len != 0 or relation.metadata.entities.key_groups.len != 0 or isIntegrityReport(air, @intCast(id))) roots.appendAssumeCapacity(@intCast(id)),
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
    for (air.entity_literals) |literal| if (literal.output) |output|
        try edges.append(arena, .{ .from = output, .to = literal.entity });
    for (air.integrity_checks) |check| for (check.owners) |owner|
        try edges.append(arena, .{ .from = owner, .to = check.report });
    for (air.relations, 0..) |relation, id| {
        for (relation.metadata.entities.key_of) |key| if (key) |entity| {
            try edges.append(arena, .{ .from = @intCast(id), .to = entity });
        };
        for (relation.metadata.entities.key_groups) |group| try edges.append(arena, .{ .from = @intCast(id), .to = group.entity });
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
/// or generated relation). The outer slice belongs to `a`; names point
/// into `air` or are allocated in `a`.
pub fn columnNames(air: *const Air, a: Allocator, id: RelationId) Allocator.Error![][]const u8 {
    const width = air.relations[id].columns.len;
    const names = try a.alloc([]const u8, width);
    const parameters: []const Ref = if (air.firstDefinition(id)) |d| d.parameters else &.{};
    for (names, 0..) |*name, i| name.* = if (parameters.len == width) switch (air.instructions[parameters[i]].data) {
        .arg => |text| text,
        else => try std.fmt.allocPrint(a, "k{d}", .{i}),
    } else try std.fmt.allocPrint(a, "k{d}", .{i});
    return names;
}

test "definition index preserves interleaved heads and follows reachability compaction" {
    const gpa = std.testing.allocator;
    var air = try analyzeSource(gpa,
        \\define item(x: i64) { x = 1 }
        \\define unused(x: i64) { x = 2 }
        \\define item(y: i64) { y = 3 }
        \\define picked(x: i64) { x in item }
    );
    defer air.deinit();
    try std.testing.expectEqual(0, air.diagnostics.len);
    try std.testing.expectEqualSlices(u32, &.{ 0, 2 }, air.definitionsOf(0));
    try air.retainReachable(gpa, &.{2});
    try std.testing.expectEqualSlices(u32, &.{ 0, 1 }, air.definitionsOf(0));
    try std.testing.expectEqual(0, air.definitionCount(1));
    try std.testing.expect(air.firstDefinition(1) == null);
    try std.testing.expectEqual(2, air.firstDefinition(2).?.relation);
    const names = try air.columnNames(gpa, 0);
    defer gpa.free(names);
    try std.testing.expectEqualStrings("x", names[0]);
}

test "observable relations include the dependencies of disconnected decisions" {
    const gpa = std.testing.allocator;
    const source =
        \\use std::{sum};
        \\define node { 0..4 }
        \\define edge { (0, 1); (1, 2) }
        \\define reach(x: i64, y: i64) { (x, y) in edge or exists z { (x, z) in reach and (z, y) in edge } }
        \\define dead(x: i64) { x in node and x > 1 }
        \\define deader(x: i64) { x in dead }
        \\define safe(x: i64) { forall y in node { y >= 0 } and x in node }
        \\choose pick(x: i64) -> (v: binary) { x in node }
        \\choose unused(x: i64) -> (v: binary) { x in dead }
        \\require covered { forall x where (0, x) in reach { exists v { (x, v) in pick and v >= 1 } } }
        \\minimize cost { sum { v for x, v where x in safe and (x, v) in pick } }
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
    var tree = try Ast.parse(gpa, "define prices { (1, 5.0); (2, 7.5) } define price(i: i64, c: f64) { (i, c) in prices } define price { (3, 8.0) } define week { 0..7 }");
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
        \\require first { (1, "A") in assigned }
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
        \\  %37: i64 = constant(1) // 5:18
        \\  %38: string = constant("A") // 5:21
        \\  %39: f64 = constant(1) // 5:29
        \\  %40: formula = call(@3, %37, %38, %39) // 5:29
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
        "choose x -> (v: continuous); minimize cost { x*x }",
        "choose x -> (v: continuous); define square -> (t: f64) { exists v { v in x and t=v*v } } minimize cost { square }",
        "choose x -> (v: continuous); require bound { exists v { v in x and 1.0/v>=2.0 } }",
        "choose x -> (v: continuous); require bound { exists v { v in x and v>2.0 } }",
        "choose x -> (v: continuous); require bound { exists v { v in x and not (v<=1.0) } }",
        "choose x -> (v: continuous); choose b -> (u: binary); require bound { b >= 1 implies x != 2.0 }",
        "choose n -> (v: integer); choose x -> (v: continuous); require bound { total > 1 } define total -> f64 { n + part } define part -> f64 { x }",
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
        "choose x -> (v: continuous); require bound { exists v { v in x and (v<=1.0 or v>=2.0) } }",
        "choose n -> (v: integer); require bound { not (n <= 1 and n >= -1) }",
        "choose n -> (v: integer); require bound { n != 3 and not (n > 7) }",
        "choose x -> (v: continuous); choose b -> (u: binary); require link { b >= 1 implies x <= 5.0 }",
        "choose n -> (v: integer); choose x -> (v: integer); require bound { total > 1 } define total -> f64 { n + part } define part -> f64 { x }",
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
        "choose x -> (v: integer); require even { exists v { v in x and v % 2.0 = 0.0 } }",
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
        \\model.mica:1:66: error: '%' takes integer operands, found f64
        \\  |
        \\1 | choose x -> (v: integer); require even { exists v { v in x and v % 2.0 = 0.0 } }
        \\  |                                                                  ^
        \\
    ).diff(out.written());
}

test "HiGHS eligibility preserves concrete products and affine MILP" {
    const source = "define data(k: i64,c: i64) { k in 0..3 and c=k*k } choose x(k: i64) -> (v: integer) { exists c { (k,c) in data } } " ++
        "require bound { forall k where (k,_) in data { exists c,r,v { (k,c) in data and r = c as f64 and (k,v) in x and r*v+2>=0 } } }";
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
        \\minimize count { sum { 1 for k, selected where (k, selected) in chosen and selected = 1 } }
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
        \\3 | minimize count { sum { 1 for k, selected where (k, selected) in chosen and selected = 1 } }
        \\  |                  ^~~
        \\model.mica:3:85: note: this condition is decision-dependent
        \\  |
        \\3 | minimize count { sum { 1 for k, selected where (k, selected) in chosen and selected = 1 } }
        \\  |                                                                                     ^
        \\help: Keep an aggregate's range and filter data. To count selected items, sum a binary decision over a fixed range instead of filtering on selected = 1; for a weighted total, sum data_weight * selected. State conditions on decision values in a `require`.
        \\
    ).diff(out.written());

    var fixed = try analyzeSource(std.testing.allocator, "use std::{sum}; choose chosen(k: i64) -> (selected: binary) { k in 0..3 } " ++
        "minimize count { sum { selected for k, selected where (k, selected) in chosen } }");
    defer fixed.deinit();
    try std.testing.expectEqual(@as(usize, 0), fixed.diagnostics.len);
}

test "reducer membership diagnostic identifies a filtered helper relation" {
    var air = try analyzeSource(std.testing.allocator, "use std::{sum}; choose chosen(k: i64) -> (selected: binary) { k in 0..3 } " ++
        "define picked(k: i64) { exists selected { (k, selected) in chosen and selected = 1 } } " ++
        "minimize count { sum { 1 for k where k in picked } }");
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
            try w.print(" keys={d} decisions=", .{relation.kind.variable.key_count});
            for (relation.kind.variable.decisions, 0..) |decision, i| {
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
        "define r(x: f64) { x = 1 as f64 } define s(y: u8) { exists x { x in r and y = (x * 2.0) as u8 } }",
        "define r(x: i64) { x = true as i64 }",
        "define r(x: u64) { x = \"1\" as u64 }",
        "define r(x: i64) { x = 1.0 as f64 }",
        "define r(x: string) { x = 1 as string }",
        "entity Month(m: u64); define Month(m) { m in 1..12 } define r(x: Month) { exists i { i in 1..3 and x = i as Month } }",
        "entity Month(m: u64); define Month(m) { m in 1..12 } define r(x: Month) { exists i { i in 1..3 and x = i as u64 as Month } }",
        "entity Month(m: u64); define Month(m) { m in 1..12 } define r(m: Month, f: f64) { m in Month and f = m as f64 }",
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
        \\  %2: formula = call(@1, %0, %1) // 1:50
        \\  yield %2
        \\# End Relation AIR: reachable
        \\# Begin Relation AIR: reachable:
        \\  %3: string = arg("x") // 2:18
        \\  %4: string = arg("z") // 2:28
        \\  %5: string = variable("y") // 2:48
        \\  %6: formula = call(@0, %3, %5) // 2:60
        \\  %7: formula = call(@1, %5, %4) // 2:83
        \\  %8: formula = logical_and(%6, %7) // 2:70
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
        \\  %24: string = constant("a") // 4:26
        \\  %25: formula = call(@0, %24, %23) // 4:36
        \\  %26: string = constant("a") // 4:58
        \\  %27: formula = equal(%23, %26) // 4:56
        \\  %28: formula = logical_not(%27) // 4:50
        \\  %29: formula = logical_and(%25, %28) // 4:46
        \\  yield %29
        \\# End Relation AIR: out
        \\
    , renderSource(
        \\define reachable(x: string,z: string) { (x,z) in edge }
        \\define reachable(x: string,z: string) { exists y {(x,y) in reachable and (y,z) in edge} }
        \\define edge(x: string,y: string) { (x = "a" and y = "b") or (x = "b" and y = "c") }
        \\define out(x: string) { ("a",x) in reachable and not x = "a" }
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
        "define p(x: bool) { x = true } expect r { forall x where x in p { x = true } }",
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
        .{ .source = "define p(x: i64) { x in missing }", .tag = .unknown_relation },
        .{ .source = "define p { 1 } expect test { p(1) }", .tag = .invalid_declaration },
        .{ .source = "define p(i: i64) -> (v: i64, w: i64) { (1, 2, 3) } expect test { (1, 2) in p }", .tag = .arity_mismatch },
        .{ .source = "function f(i: i64) -> i64 { i } expect test { 1 in f }", .tag = .invalid_declaration },
        .{ .source = "define p(x: i64) { x = y }", .tag = .unbound_variable },
        .{ .source = "define p(x: i64,x: i64) { x = 1 and x = 2 }", .tag = .duplicate_variable },
        .{ .source = "define p(x: i64) { exists y,y {x = y and y = 1} }", .tag = .duplicate_variable },
        .{ .source = "define p(x: i64) { x = 1 } define p(x: i64,y: i64) { x = 1 and y = 2 }", .tag = .arity_mismatch },
        .{ .source = "define p(x: i64,y: i64) { x = 1 and y < 2 }", .tag = .unsafe_variable },
        .{ .source = "define p(x: i64) { x = 1 } define q(x: i64) { (x,2) in p }", .tag = .arity_mismatch },
        .{ .source = "define p(x: i64,y: i64) { x = 1 and y = 2 } define q(x: i64) { x = 1 and forall y in p {x = y} }", .tag = .arity_mismatch },
        .{ .source = "define p(x: i64) { x = 1 or x = \"a\" }", .tag = .type_mismatch },
        .{ .source = "let n = 256; define x -> u8 { n }", .tag = .type_mismatch },
        .{ .source = "let n = 9007199254740993; define x -> f64 { n }", .tag = .type_mismatch },
        .{ .source = "let n: i64 = 2; define x -> f64 { n }", .tag = .type_mismatch },
        .{ .source = "entity M(id: string); entity N(id: string); define x(m: M) { \"a\" as N }", .tag = .type_mismatch },
        .{ .source = "define p(x: i64) { x in 0..2 } define p(x: i64) { x = 2.0 }", .tag = .type_mismatch },
        .{ .source = "define p(x: i64) { x = 1 } define q(x: i64) { \"a\" in p and x = 1 }", .tag = .type_mismatch },
        .{ .source = "define p(x: bool) { x = true and true < false }", .tag = .type_mismatch },
        .{ .source = "define p(x: i64) { x < 3 }", .tag = .unsafe_variable },
        .{ .source = "define p(x: i64) { not x = 1 }", .tag = .unsafe_variable },
        .{ .source = "define p(x: i64) { x = 1 or 1 = 1 }", .tag = .unsafe_variable },
        .{ .source = "define p(x: i64) { exists y {x = 1 and y != 2} }", .tag = .unsafe_variable },
        .{ .source = "define p(x: i64) { exists y {y = 1} and x = y }", .tag = .unbound_variable },
        .{ .source = "define p(x: i64) { exists x {x = 1} }", .tag = .duplicate_variable },
        .{ .source = "define p(x: i64) { x = 1 and exists y { y = 1 and exists y { y = 2 } } }", .tag = .duplicate_variable },
        .{ .source = "use std::{count}; define q(x: i64) { x = 1 } define p(x: i64, n: u64) { x in q and n = count { for x where x in q } }", .tag = .duplicate_variable },
        .{ .source = "choose v -> (x: continuous) { exists x { x = 1.0 } }", .tag = .duplicate_variable },
        .{ .source = "define domain(x: i64) { x = 1 } define p(x: i64) { forall y in domain {x = y} }", .tag = .unsafe_variable },
        .{ .source = "module data { define item { 1 } } module plan { define data::item { 4 } }", .tag = .name },
        .{ .source = "module plan { module data { define item { 4 } } } module data { define item { 1 } }", .tag = .name },
        .{ .source = "use std::{count}; define q(x: i64) { x = 1 } define p(n: i64) { n = count { for x where x in q } }", .tag = .type_mismatch },
        .{ .source = "use std::{count}; define q(x: i64) { x = 1 } define p(n: i64) { n = count { for x where x in q } + 1 }", .tag = .type_mismatch },
        // A recursive rule that computes a head column from its own rows.
        .{ .source = "define n(i: i64) { i = 0 } define n(i: i64) { exists j { j in n and i = j + 1 } }", .tag = .unsafe_variable },
        // An expectation has no head; `implies` is `not a or b`, which binds nothing.
        .{ .source = "define d { 1; 2 } expect c(k: i64) { k in d and k > 0 }", .tag = .syntax_error },
        .{ .source = "define d { 1; 2 } define p(k: i64) { k in d implies k > 0 }", .tag = .unsafe_variable },
        // An expectation's instances are enumerated: a filter or antecedent that
        // only compares gives them no finite range.
        .{ .source = "define d { 1; 2 } expect c { forall k where k > 5 { k in d } }", .tag = .unsafe_variable },
        .{ .source = "define d { 1; 2 } expect c { forall k, j where k in d { j in d } }", .tag = .unsafe_variable },
        .{ .source = "define d { 1; 2 } expect c {}", .tag = .invalid_declaration },
        // A `forall` filter binds the variables it declares, no others.
        .{ .source = "define m { (1, 2.0) } expect c { forall k where (k, h) in m { h > 0.0 } }", .tag = .unbound_variable },
        // A comparison leaves the other direction open.
        .{ .source = "define n(i: i64) { i = 0 } define n(i: i64) { exists j { j in n and i = j - 1 and i < 5 } }", .tag = .unsafe_variable },
        // A fence on one branch of an `or` only.
        .{ .source = "define day { 0..4 } define n(i: i64) { i = 0 } define n(i: i64) { exists j { j in n and i = j + 1 and (i in day or i > 0) } }", .tag = .unsafe_variable },
        // An open column whose step column another rule moves back.
        .{ .source = "define e { (1, 2, 0.5) } define step { 0..9 } define d(n: i64, h: i64, c: f64) { n = 1 and h = 0 and c = 0.0 } define d(n: i64, h: i64, c: f64) { exists m, h0, c0, w { (m, h0, c0) in d and (m, n, w) in e and h = h0 + 1 and h in step and c = c0 + w } } define d(n: i64, h: i64, c: f64) { exists h0 { (n, h0, c) in d and h = h0 - 1 and h in step } }", .tag = .unsafe_variable },
        // An open column with no step column.
        .{ .source = "define e { (1, 2, 0.5) } define d(n: i64, c: f64) { n = 1 and c = 0.0 } define d(n: i64, c: f64) { exists m, c0, w { (m, c0) in d and (m, n, w) in e and c = c0 + w } }", .tag = .unsafe_variable },
        .{ .source = "define a(i: i64) { i = 0 } define a(i: i64) { exists j { j in b and i = j * 2 } } define b(i: i64) { i in a }", .tag = .unsafe_variable },
        .{ .source = "define s(t: string) { t = \"a\" } define s(t: string) { exists u { u in s and t = std::string::concat(u, \"a\") } }", .tag = .unsafe_variable },
        // A reducer that hides a key of the decision value it adds up.
        .{ .source = "use std::{sum}; define k { 1; 2 } choose u(i: i64) -> (x: continuous) { i in k } minimize tot { sum { x for x where (_, x) in u } }", .tag = .invalid_aggregate },
        .{ .source = "use std::{sum}; define k { 1; 2 } define pair { (1, 7) } choose u(i: i64) -> (x: continuous) { i in k } minimize tot { sum { x for p, x where exists i { (i, p) in pair and (i, x) in u } } }", .tag = .invalid_aggregate },
        .{ .source = "define p(x: i64) { x }", .tag = .type_mismatch },
        .{ .source = "define p(x: i64) { x + 1 }", .tag = .type_mismatch },
        .{ .source = "expect e { not 1 }", .tag = .type_mismatch },
        .{ .source = "define price(i: i64) -> i64 { (1, 5) } define f -> i64 { let unused: bool = price[1]; 7 }", .tag = .type_mismatch },
        // A headless table's integers are integers, whatever reads them.
        .{ .source = "define w { (1, 5) } define p(x: f64) { (_, x) in w }", .tag = .type_mismatch },
        .{ .source = "define w { (1, 5.0) } define p(x: i64) { (_, x) in w }", .tag = .type_mismatch },
        .{ .source = "define p(x: i64) { x = 1 and not x in p }", .tag = .recursion },
        .{ .source = "define p(x: i64) { x = 1 and not x in q } define q(x: i64) { x in p }", .tag = .recursion },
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
        "define domain(x: i64) { x = 1 } define p(x: i64) { not x = 2 and x in domain }",
        "define domain(x: i64) { x = 1 } define p(x: i64) { (not x = 2 or x = 3) and x in domain }",
        "define domain(x: i64) { x = 1 } define p(x: i64) { x = 1 and not exists y {y in domain and x = y} }",
        "define domain(x: i64) { x = 1 } define p(x: i64) { x = 1 and forall y in domain {y = x} }",
        "define p(x: i64) {} define q(x: i64) { x in p and x = 1 }",
        "define p(x: i64) { x = 1 } define p(x: i64) { not not x in p and x = 1 }",
        "define p(x: i64) { exists y {y = 1} and exists y {y = \"sibling\"} and x = 1 }",
        "module ns { define p(x: i64) { x = 1 } } define q(x: i64) { x in ns::p }",
        // Recursion that computes values within a bound, or only selects.
        // Checks: a closed formula, `forall` over rows and over an entity's
        // keys, a head with `implies`, and both nested.
        "define m { (1, 2.0) } expect c { exists k { (k, _) in m } }",
        "define m { (1, 2.0) } expect c { forall k, h where (k, h) in m { h > 0.0 } }",
        "define m { (1, 2.0) } expect c { forall k, h where (k, h) in m { h > 0.0 } }",
        "entity E(id: i64) { w: f64 } define E { (1, 2.0) } define m { (1, 2.0) } expect c { forall e in E { e.w > 0.0 implies forall k, h where (k, h) in m { h >= e.w } } }",
        "entity E(id: i64) { w: f64 } define E { (1, 2.0) } define p -> bool { forall e in E { e.w > 0.0 } }",
        "define m { (1, 2.0) } define p -> bool { forall k, h where (k, h) in m { h > 0.0 } }",
        // Each conjunct of an expectation has its own instances.
        "define m { (1, 2.0) } expect c { forall k, h where (k, h) in m { h > 0.0 } and ((1, _) in m implies (1, 2.0) in m) and exists k { (k, _) in m } }",
        // `in` an entity ranges over its keys, in every position.
        "use std::{count}; entity E(id: i64) { w: f64 } define E { (1, 2.0) } define p(n: u64) { n = count { for e where e in E } and exists e2 in E { e2.w > 0.0 } }",
        // An open computed column beside a fenced step column.
        "define e { (1, 2, 0.5) } define step { 0..9 } define d(n: i64, h: i64, c: f64) { n = 1 and h = 0 and c = 0.0 } define d(n: i64, h: i64, c: f64) { exists m, h0, c0, w { (m, h0, c0) in d and (m, n, w) in e and h = h0 + 1 and h in step and c = c0 + w } }",
        "define day { 0..9 } define n(i: i64) { i = 0 } define n(i: i64) { exists j { j in n and ((i = j + 1 and i in day) or (i = j + 2 and i in day)) } }",
        "define day { 0..4 } define n(i: i64) { i = 0 } define n(i: i64) { exists j { j in n and i = j + 1 and i in day } }",
        "define e { (1, 2) } define r(a: i64, b: i64) { (a, b) in e } define r(a: i64, b: i64) { exists c { (a, c) in r and (c, b) in e and b != a + 1 } }",
        "define m(i: i64) { i = 3 } define m(i: i64) { exists j, k { j in m and k in m and i = std::math::min(j, k) } }",
        // The width of a headless table's numbers is inferred; their kind is not.
        "define w { (1, 5); (2, 6.5) } define p(x: f32) { (_, x) in w } define q(k: u8) { (k, _) in w }",
        "use std::{sum}; define k { 1; 2 } choose u(i: i64) -> (x: continuous) { i in k } define per(i: i64, t: f64) { i in k and t = sum { x for x where (i, x) in u } }",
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
        "function addOne(x: i64) -> i64 { x+1 } define out(x: i64,y: i64) { x in 0..3 and y=addOne(x) }",
    });
    try std.testing.checkAllAllocationFailures(backing.allocator(), allocationCheck, .{
        "define p(x: string) { x = \"a\" } define q(x: string) { x in p and exists y {y = x or y = \"b\"} }",
    });
    try std.testing.checkAllAllocationFailures(backing.allocator(), allocationCheck, .{
        "define p(x: i64) { x = 1 and not x in p }",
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
        \\10: unknown_relation: 1:64: unknown relation 'sqrt'
        \\11: unknown_relation: 1:11: `use` names 'std::mode', which does not exist
        \\12: unknown_relation: 1:69: unknown relation 'p'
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
        "module app { use std::math::{sqrt}; } define out(n: f64) { n = sqrt(1.0) }",
        "use std::{mode};",
        "module app { define p(x: i64) { x = 1 } } define out(x: i64) { x in p }",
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
        \\  %15: u64 = variable("@count") // 4:28
        \\  %16: i64 = variable("week") // 4:40
        \\  %17: formula = call(@1, %16) // 4:48
        \\  %18: formula = reduce(groups=; input=%17; @count -> %15) // 4:28
        \\  %19: formula = equal(%14, %15) // 4:26
        \\  %20: formula = logical_and(%18, %19) // 4:28
        \\  %21: formula = exists(%15; %20) // 4:28
        \\  yield %21
        \\# End Relation AIR: weeks
        \\# Begin Relation AIR: fee:
        \\  %22: f64 = arg("f") // 5:16
        \\  %23: f64 = constant(1.5) // 5:30
        \\  %24: formula = equal(%22, %23) // 5:28
        \\  yield %24
        \\# End Relation AIR: fee
        \\# Begin Relation AIR: costs:
        \\  %25: f64 = arg("fee") // 6:14
        \\  %26: f64 = arg("total") // 6:24
        \\  %27: f64 = constant(2) // 6:44
        \\  %28: formula = equal(%25, %27) // 6:42
        \\  %29: f64 = variable("@sum") // 6:66
        \\  %30: i64 = variable("d") // 6:80
        \\  %31: formula = call(@0, %30) // 6:85
        \\  %32: f64 = constant(1) // 6:72
        \\  %33: formula = reduce(groups=; input=%31; @sum -> %29) // 6:66
        \\  %34: f64 = add(%25, %29) // 6:64
        \\  %35: formula = equal(%26, %34) // 6:58
        \\  %36: formula = logical_and(%33, %35) // 6:66
        \\  %37: formula = exists(%29; %36) // 6:66
        \\  %38: formula = logical_and(%28, %37) // 6:48
        \\  yield %38
        \\# End Relation AIR: costs
        \\# Begin Relation AIR: charged:
        \\  %39: f64 = arg("t") // 7:16
        \\  %40: f64 = variable("$read") // 7:30
        \\  %41: f64 = variable("_") // 7:30
        \\  %42: formula = call(@3, %40) // 7:30
        \\  %43: f64 = constant(1) // 7:36
        \\  %44: f64 = add(%40, %43) // 7:34
        \\  %45: formula = equal(%39, %44) // 7:28
        \\  %46: formula = logical_and(%42, %45) // 7:30
        \\  %47: formula = exists(%40; %46) // 7:30
        \\  yield %47
        \\# End Relation AIR: charged
        \\# Begin Relation AIR: tally:
        \\  %48: i64 = arg("k") // 8:14
        \\  %49: u64 = arg("count") // 8:22
        \\  %50: formula = call(@0, %48) // 8:41
        \\  %51: u64 = variable("@count") // 8:57
        \\  %52: i64 = variable("d") // 8:69
        \\  %53: formula = call(@0, %52) // 8:82
        \\  %54: formula = less_equal(%52, %48) // 8:92
        \\  %55: formula = logical_and(%53, %54) // 8:86
        \\  %56: formula = reduce(groups=%48; input=%55; @count -> %51) // 8:57
        \\  %57: formula = equal(%49, %51) // 8:55
        \\  %58: formula = logical_and(%56, %57) // 8:57
        \\  %59: formula = exists(%51; %58) // 8:57
        \\  %60: formula = logical_and(%50, %59) // 8:45
        \\  yield %60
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
        \\define tally(k: i64, count: u64) { k in day and count = count { for d where d in day and d <= k } }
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
        \\1: invalid_declaration: 1:52: 'routes' is a set; match a row with `in` or declare its value with `->`
        \\
    , diagnosticsFor(&.{"define routes { (1, 2, 1.0) } define cost -> f64 { routes[1, 2] }"}));
}

test "constant dependencies, lexical scope and conditional guards" {
    try snaptest.snapOwned(@src(),
        \\1: invalid_declaration: 1:16: cyclic constant definition
        \\2: invalid_declaration: 1:29: a module let may only reference constants
        \\3: type_mismatch: 1:10: incompatible scalar types: f64 and i64; convert integer data with `as f64` (`n as f64`)
        \\4: duplicate_variable: 1:34: local 'n' cannot shadow another binding
        \\5: invalid_declaration: 1:55: an `if` condition or computed Boolean must depend only on data before solving; use a `require` condition to constrain decisions
        \\6: type_mismatch: 1:19: incompatible scalar types: numeric and string
        \\7: arity_mismatch: 1:73: 'pair' takes exactly 1 key column, but 2 were given; select a result with `.field`
        \\8: invalid_declaration: 1:68: an `if` condition or computed Boolean must depend only on data before solving; use a `require` condition to constrain decisions
        \\
    , diagnosticsFor(&.{
        "let a = b + 1; let b = a;",
        "define values { 1 } let n = values;",
        "define x -> f64 { let n: i64 = 2; n }",
        "define x -> i64 { let n = 2; let n = 3; n }",
        "choose x -> binary; define y -> i64 { let choice = x; if choice = 1 { 2 } else { 3 } } minimize cost { y as f64 }",
        "define y -> i64 { if 1 = 1 { 2 } else { \"bad\" } }",
        "define pair(k: i64) -> (a: i64, b: i64) { (1, 2, 3) } define y -> i64 { pair[1, 2] }",
        "choose x -> binary; define y -> (v:f64) { exists t { t = x and v = if t = 1 { 1 } else { 2 } } } minimize cost { y }",
    }));
}

test "scalar syntax, constant changes and composite heads" {
    try snaptest.snapOwned(@src(),
        \\1: syntax_error: 1:39: brackets require a key; read a scalar by name, e.g. `fee`
        \\2: syntax_error: 1:10: omit the empty key list for a scalar decision, e.g. `choose x -> binary;`
        \\3: change: 1:12: 'x' is a constant; only relations can be changed
        \\4: change: 1:12: 'x' is a constant; only relations can be changed
        \\5: change: 1:12: 'x' is a constant; only relations can be changed
        \\6: syntax_error: 1:59: head parameter 'n' needs a type; write `n: i64`
        \\
    , diagnosticsFor(&.{
        "define x -> i64 { 1 } output o { v: x[] }",
        "choose x() -> binary;",
        "let x = 1; insert x { 2 }",
        "let x = 1; remove x { 1 }",
        "let x = 1; update x { 2 }",
        "entity Op(a:i64,b:i64); define Op { (1,2) } define r(j:Op,n) { j in Op and n = 3 }",
    }));
}

test "a name alone reads a scalar" {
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
        \\    define total -> (t: f64) { t = (fee + base) * fee }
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
        "use std::{count, math::{sqrt as root}};\ndefine r { 1.0; 4.0 }\ndefine t(x: f64, y: f64) { x in r and y = root(x) }\ndefine n(c: u64) { c = count { for v in r } }\n",
        "use std::sum as total;\ndefine r { 1.0; 4.0 }\ndefine t(x: f64) { x = total { v for v in r } }\n",
        "module data { define r { 1.0; 4.0 } }\nmodule plan { use std::math; define t(x: f64, y: f64) { x in data::r and y = math::floor(x) } }\n",
        "module data { define r { 1.0 } define s { 2.0 } }\nmodule plan { use data::{r, s as other}; define t(x: f64) { x in r or x in other } }\n",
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
        &.{ .{ .path = "src/model.mica", .text = "module data;\nmodule plan {\n    use data::item;\n    define both(k: i64) { k in item and k in data::item }\n}\n" }, .{ .path = data.path, .text = "define item { 1; 2 }\ndefine back(k: i64) { k in plan::both }\n", .module = "data" } },
        // A nested file brings in the declarations around it.
        &.{ model, .{ .path = data.path, .text = "module inputs;\ndefine item { 1 }\n", .module = "data" }, .{ .path = "src/data/inputs.mica", .text = "use super::item;\nuse top;\ndefine x(k: i64) { k in item or k in top }\n", .module = "data::inputs" } },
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
    const data: SourceSet.File = .{ .path = "src/data.mica", .text = "module inputs;\nentity Site(name: string);\ndefine item { 1 }\ndefine z(k: i64) { k in inputs::x }\n", .module = "data" };
    const cases = [_][]const SourceSet.File{
        // `super::` steps out one module per segment, a child module is in
        // scope by name, and other paths start at the root.
        &.{ model, data, .{ .path = "src/data/inputs.mica", .text = "define x(k: i64) { k in super::item or k in data::item or k in super::super::top }\n", .module = "data::inputs" } },
        // The modules around are not searched, for relations and entities.
        &.{ model, data, .{ .path = "src/data/inputs.mica", .text = "define x(k: i64) { k in top }\n", .module = "data::inputs" } },
        &.{ model, data, .{ .path = "src/data/inputs.mica", .text = "define x(k: i64) { k = top }\n", .module = "data::inputs" } },
        &.{ model, data, .{ .path = "src/data/inputs.mica", .text = "define x(k: i64) { k = 1 }\ndefine y(s: Site) { s = \"a\" }\n", .module = "data::inputs" } },
        // Nor are those of a file's inline modules; its `use` serves them.
        &.{.{ .path = "src/model.mica", .text = "define top { 5 }\nmodule plan { define t(k: i64) { k in top } }\n" }},
        &.{.{ .path = "src/model.mica", .text = "define top { 5 }\nuse top;\nmodule plan { define t(k: i64) { k in top } }\n" }},
        &.{.{ .path = "src/model.mica", .text = "use std::sum;\nmodule plan { define r { 1.0; 2.0 } define t(x: f64) { x = sum { v for v in r } } }\n" }},
        // `super` leads nowhere past the root, and is no name.
        &.{.{ .path = "src/model.mica", .text = "define top { 5 }\ndefine t(k: i64) { k in super::top }\n" }},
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
    const data: SourceSet.File = .{ .path = "src/data.mica", .module = "data", .text = "define lease { (\"a\", 1.0); (\"b\", 2.0) }\ndefine doubled(d: string, c: f64) { exists x { (d, x) in lease and c = 2.0 * x } }\ndefine edge { (1, 2) }\ndefine reach(a: i64, b: i64) { (a, b) in edge or exists m { (a, m) in reach and (m, b) in edge } }\nchoose buy(d: string) -> (x: continuous) { (d, _) in lease }\nrequire some { exists x { (\"a\", x) in buy and x >= 1.0 } }\n" };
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
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "remove data::lease(d, _) { exists c { (d, c) in data::doubled and c > 3.0 } }\n" } },
        &.{ model, data, .{ .path = "src/what_if.mica", .text = "insert data::reach(a, b) { (b, a) in data::reach }\n" } },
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
        "entity E(id: string); define fine(e: E) { e in E and e = \"a\" }",
        "entity E(id: string); define E(id: string) { id = \"a\" } define ok(e: E) { e in E }",
        "entity E(id: string) { cost: f64 } define E { (\"a\", 1.0) } update E(e, c) { e = \"a\" and exists old { (e, old) in E and c = 2.0 * old } }",
        // The key field of a one-column key is of its stated scalar type, as a composite key's are.
        "entity D(m: u64) { q: f64 } entity F(id: string, m: u64); define ok(f: F, d: D, n: u64) { f in F and d in D and f.m = d.m and n = d.m }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
    try snaptest.snapOwned(@src(),
        \\1: invalid_declaration: 1:61: 'r' has other key columns in another definition
        \\2: change: 1:39: 'r' has no key; update replaces rows by key
        \\3: entity: 1:24: duplicate field 'id' in entity 'E'
        \\4: syntax_error: 1:29: head parameter 'cost' needs a type, e.g. cost: i64
        \\5: type_mismatch: 1:89: incompatible types: E and F
        \\6: type_mismatch: 1:96: incompatible types: string and E
        \\7: invalid_declaration: 1:41: conflicting keys for 'r'
        \\8: invalid_declaration: 1:41: conflicting keys for 'r'
        \\
    , diagnosticsFor(&.{
        "define r(a: i64) -> (b: i64, c: i64) { (1, 2, 3) } define r(a: i64, b: i64) -> i64 { (2, 3, 4) }",
        // Updates need a key, and take theirs from the relation.
        "define r(a: i64, b: f64) { (1, 2.0) } update r(a, b) { a = 1 and b = 3.0 }",
        // Entities: one typed key field; a nominal key type.
        "entity E(id: string) { id: string }",
        "entity E(id: string) { cost }",
        "entity E(id: string); entity F(id: string); define same(e: E) { exists f { f in F and e = f } }",
        "entity E(id: string); define plain(s: string) { s = \"a\" } define mixed(e: E) { e in E and e in plain }",
        // A scalar and a keyed head disagree in either declaration order.
        "define r -> (a: i64, b: i64) { (1, 2) } define r(a: i64) -> (b: i64) { (2, 3) }",
        "define r(a: i64) -> (b: i64) { (1, 2) } define r -> (a: i64, b: i64) { (2, 3) }",
    }));
}

test "field access and casts: diagnostics" {
    for ([_][:0]const u8{
        // The value's entity type picks the entity.
        "entity E(id: string) { cost: f64 } define big(e: E) { (e, _) in E and e.cost > 1.0 }",
        "entity E(id: string) { cost: f64 } define costs(c: f64) { exists e { (e, _) in E and c = e.cost } }",
        // A head's entity types hold before its body is lowered, so a call
        // to a relation declared later types the variables it binds.
        "use std::{sum}; entity E(id: string) { cost: f64 } entity F(id: string) { cost: f64 } define total -> (t: f64) { t = sum { e.cost for e where e in pick } } define pick(e: E) { (e, _) in E }",
        // `as` converts between an entity's keys and their scalar type.
        "entity E(id: string); define raw(s: string) { s = \"a\" } define keys(e: E) { exists s { s in raw and e = s as E } }",
        "entity E(id: string); define ids(s: string) { exists e { e in E and s = e as string } }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
    try snaptest.snapOwned(@src(),
        \\1: entity: 1:82: 'E' has no field 'price'; its fields are cost
        \\2: entity: 1:48: a dot reads a field of an entity's key, but this value is a string; state its entity type, or convert it with `as`
        \\3: entity: 1:210: 'z' is not known to be a key of an entity at this dot; state its entity, e.g. `z: E` in its head or `z in E` before the dot
        \\4: type_mismatch: 1:64: incompatible scalar types: string and i64
        \\5: type_mismatch: 1:90: `as` does not turn a key of E into a key of F; convert through its scalar type: `x as string as F`
        \\6: entity: 1:209: 'n' is not known to be a key of an entity at this dot: the read `x[n, s]` gives a value and binds none of its keys; bind 'n' before the dot, e.g. with `n in N` or `(n, s, _) in x`
        \\
    , diagnosticsFor(&.{
        "entity E(id: string) { cost: f64 } define r(e: E, c: f64) { (e, _) in E and c = e.price }",
        "define r(s: string, c: f64) { s = \"a\" and c = s.cost }",
        "entity E(id: string) { cost: f64 } entity F(id: string) { cost: f64 } define r(c: f64) { exists x { (x, _) in E and c = x.cost } or exists y { (y, _) in F and c = y.cost } } define s(c: f64) { exists z { c = z.cost and (z, _) in E } }",
        "entity E(id: string); define r(n: i64, e: E) { n = 1 and e = n as E }",
        "entity E(id: string); entity F(id: string); define r(f: F) { exists e { e in E and f = e as F } }",
        // A read binds none of its keys: the dot names the variable and a call that binds it.
        "use std::sum; entity N(id: string) { avoid: string } define shift(s: string) { s = \"a\" } choose x(n: N, s: string) -> (on: binary) { s in shift } minimize c { sum { x[n, s] for n, s where s in shift and s = n.avoid } }",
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
        \\2: type_mismatch: 1:115: incompatible types: string and data::C
        \\
    , diagnosticsFor(&.{
        "module data { entity C(n: string); define C { \"a\" } } define p(c: data::D) { c = \"a\" }",
        "module data { entity C(n: string); define C { \"a\" } } define p(c: string) { c = \"a\" } define q(c: data::C) { c in p }",
    }));
}

test "a dot reads only fields an entity declares: diagnostics" {
    // A relation keyed by an entity is read with brackets.
    for ([_][:0]const u8{
        "entity E(id: string) { cap: f64 } define load(e: E) -> (l: f64) { e in E and l = 1.0 } define r(e: E) { e in E and load[e] <= e.cap }",
        "entity E(id: string) { cap: f64 } choose x(e in E) -> (v: continuous) { v >= 0.0 } require fits { forall e in E { x[e] <= e.cap } }",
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
        \\4: entity: 1:93: 'E' has no field 'big' (it has no fields besides its key), and a dot reads only fields; test the relation 'big' with `(...) in big`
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
        op ++ "define next(j: Op) -> (n: Op) { j in Op and n = (j.order, j.step + 1) as Op } define last(j: Op) { j in Op and not (j, _) in next }",
        op ++ "define steps(o: O, s: i64) { (o, s) in Op } define long(j: Op) { exists k in Op { k = j and k.hours > 1.0 } }",
        op ++ "define pair(i: Op, k: Op) { i in Op and k in Op and i < k } define firsts(i: Op) { i in Op and not exists k in Op { (k, i) in pair } }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        for (air.diagnostics) |diagnostic| std.debug.print("{s}\n", .{diagnostic.message});
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
    try snaptest.snapOwned(@src(),
        \\1: type_mismatch: 1:111: 'j' is a key of Op, which has 2 key columns, so it is not one value here; pass it whole to a relation, compare it, or read a field, e.g. `j.order`
        \\2: type_mismatch: 1:101: a key of Op is 2 values and compares only with another key of Op; compare a field, e.g. `x.order`
        \\3: type_mismatch: 1:156: this is a key of P, but 'r' holds keys of Op here
        \\4: type_mismatch: 1:119: 'r' holds keys of Op here, which are 2 values: bind a variable of Op (`x in r`), or one variable per column
        \\5: type_mismatch: 1:103: a key of Op is 2 values; build it from its key values, e.g. `(order, step) as Op`
        \\6: type_mismatch: 1:95: a key of Op is 2 values; build it from its key values, e.g. `(order, step) as Op`
        \\7: invalid_declaration: 1:82: unknown type 'Op'; expected u8, u32, u64, u128, i32, i64, f32, f64, string, or bool
        \\8: type_mismatch: 1:105: `as` does not turn a key of E into a key of F; build it from its key values, e.g. `(a, b) as F`
        \\
    , diagnosticsFor(&.{
        op ++ "define r(j: Op, v: i64) { j in Op and v = j + 1 }",
        op ++ "define r(j: Op) { j in Op and j = \"a\" }",
        op ++ "entity P(order: O, step: i64); define r(j: Op) { j in Op } define s(p: P) { p in P and p in r }",
        op ++ "define r(j: Op) { j in Op } define s(x: string) { x in r }",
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
        fm ++ "minimize cost { sum { c * production[m, f] for m, f, c where (f, m, c) in FM } }",
        fm ++ "define p(f: FM, y: f64) { (f, _) in FM and y = 1.0 } expect e { forall m, f, y where (f, m, _) in FM and (m, f, y) in p { y > 0.0 } }",
        fm ++ "expect e { forall m, f where (f, m, _) in FM { FM[m, f] > 0.0 } }",
        // One key column where the key takes two.
        fm ++ "minimize cost { sum { c * production[f] for m, f, c where (f, m, c) in FM } }",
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
        "define d { 1; 2 } choose x(k: i64) -> (v: continuous) { k in d } require r { forall k where k in d { exists v { (k, v) in x and v >= 1.0 } } }",
        "define d { 1; 2 } expect c { forall k in d { k > 0 } }",
        "define d { 1; 2 } choose x(k: i64) -> (v: continuous) { k in d } expect c { forall k in d { exists v { (k, v) in x and v >= 1.0 } } }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    }
    try snaptest.snapOwned(@src(),
        \\1: stage: 1:19: requirement 'r' reads no decision, so the solver has nothing to choose: it is data, and holds or not before solving
        \\
    , diagnosticsFor(&.{
        "define d { 1; 2 } require r { forall k where k in d { k > 0 } }",
    }));
}

test "expectations that read a decision or the solution hold after solving" {
    const gpa = std.testing.allocator;
    var air = try analyzeSource(gpa,
        \\define d { 1; 2 }
        \\choose x(k: i64) -> (v: continuous) { k in d }
        \\define total -> (t: f64) { t = std::sum { v for k, v where (k, v) in x } }
        \\require r { forall k in d { x[k] >= 1.0 } }
        \\expect data { forall k in d { k > 0 } }
        \\expect values { forall k in d { x[k] * x[k] <= 4.0 } }
        \\expect keys { forall k where (k, _) in x { k > 1 } }
        \\expect selected { forall k where x[k] > 1.5 { k = 2 } }
        \\expect derived { total <= 3.0 }
        \\expect parts { forall k in d { k > 0 } and forall k in d { x[k] < 5.0 } }
        \\use solution;
        \\expect solved { "optimal" in solution::status }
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
        if (relation.metadata.role != .expectation and relation.metadata.role != .instances) continue;
        if (air.definitionCount(@intCast(id)) != 0) try out.writer.print(" {s}", .{relation.name});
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
        "module plan { module solution { define mine(x: i64) { x = 1 } } define r(x: i64) { x in solution::mine } }",
        "define r(solution: i64) { solution = 1 }",
    }));
}

test "help for a function of std used without `use`" {
    const gpa = std.testing.allocator;
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    for ([_][:0]const u8{
        "define r(x: f64) { x = std::math::sqrt(2.0) } define s(x: f64) { x = sqrt(2.0) }",
        "define r(x: f64) { x = abs(-2.0) }",
        "define r(x: f64) { x = pi }",
        "define r(x: i64) { x = length(\"ab\") }",
    }) |source| {
        var air = try analyzeSource(gpa, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
        try renderDiagnostic(air.diagnostics[0], &out.writer);
        try out.writer.print("\n  help: {s}\n", .{air.diagnostics[0].help.?});
    }
    try snaptest.snap(@src(),
        \\1:70: unknown relation 'sqrt'
        \\  help: Add `use std::math::sqrt;` to this file, or write std::math::sqrt.
        \\1:24: unknown relation 'abs'
        \\  help: Add `use std::math::abs;` to this file, or write std::math::abs.
        \\1:24: variable 'pi' is not declared; use a head parameter or quantifier
        \\  help: Add `use std::math::pi;` to this file, or write std::math::pi.
        \\1:24: unknown relation 'length'
        \\  help: Add `use std::string::length;` to this file, or write std::string::length.
        \\
    ).diff(out.written());
}

test "a model reads the run's results through `use solution`" {
    const gpa = std.testing.allocator;
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    for ([_][:0]const u8{
        "expect solved { \"optimal\" in solution::status }",
        "module data { use solution; } expect solved { solution::status = \"optimal\" }",
        "module data { use solution; define s(t: string) { t in solution::status } } define state(s: string) { s in solution::status }",
        // Between solves a model reads a few results only.
        "use solution; choose x -> (v: continuous); require r { x >= 1.0 } define tight(s: string) { s in solution::r::status }",
        "use solution::metric; define nodes(n: f64) { (\"mip_nodes\", n) in metric }",
    }) |source| {
        var air = try analyzeSource(gpa, source);
        defer air.deinit();
        try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
        try renderDiagnostic(air.diagnostics[0], &out.writer);
        try out.writer.print("\n  help: {s}\n", .{air.diagnostics[0].help.?});
    }
    try snaptest.snap(@src(),
        \\1:30: unknown relation 'solution::status'
        \\  help: The run's results are no part of the model; add `use solution;` to this file.
        \\1:47: unknown relation 'solution::status'
        \\  help: The run's results are no part of the model; add `use solution;` to this file.
        \\1:108: unknown relation 'solution::status'
        \\  help: The run's results are no part of the model; add `use solution;` to this file.
        \\1:98: unknown relation 'solution::r::status'
        \\  help: Between solves a `define` or a `require` reads `solution::<decision>::value`, `solution::round`, `solution::objective` and `solution::status`; the run's other results exist after the last solve, where an `output` or an `expect` reads them.
        \\1:66: unknown relation 'metric'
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
        \\choose x(k: i64) -> (v: continuous) { k in d and v >= 0.0 and v <= 9.0 }
        \\define high(k: i64) { solution::x::value[k] > 1.5 }
        \\define later(k: i64) { k in high and round > 1 }
        \\define state(s: string) { s in solution::status and solution::objective > 0.0 }
        \\require floor { forall k in d { x[k] >= 1.0 } }
        \\require cap { forall k in later { x[k] <= 1.0 } }
        \\expect low { not _ in high }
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
    for (air.relations) |relation| if (relation.metadata.role == .results) {
        try out.writer.print(" {s}/{d}", .{ relation.name, relation.columns.len });
    };
    try out.writer.writeAll("\nreads results:");
    for (air.relations) |relation| if (relation.metadata.properties.reads_results and relation.metadata.role != .results) try out.writer.print(" {s}", .{relation.name});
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
        \\1: stage: 1:175: the keys of a decision are known before the first solve, but this reads 'high', which is computed from the run's results
        \\2: stage: 1:82: the keys of a decision are known before the first solve, but this reads 'solution::round', a result of the run
        \\3: stage: 1:125: an objective is stated before the first solve, but this reads 'last', which is computed from the run's results
        \\4: stage: 1:104: a change applies before the first solve, but this reads 'solution::x::value', a result of the run
        \\5: ok
        \\
    , outcomesFor(&.{
        // Through a definition.
        "use solution; define d { 1; 2 } choose x(k: i64) -> (v: continuous) { k in d } define high(k: i64) { solution::x::value[k] > 1.5 } choose y(k: i64) -> (v: continuous) { k in high }",
        // Directly.
        "use solution; define d { 1; 2 } choose x(k: i64) -> (v: continuous) { k in d and solution::round > 1 }",
        "use solution; choose x -> (v: continuous) { v >= 0.0 } define last -> (o: f64) { o = solution::objective } minimize t { x + last }",
        "use solution; define d { 1; 2 } choose x(k: i64) -> (v: continuous) { k in d } insert d(k) { (k, _) in solution::x::value }",
        // A requirement's body reads them as data, like its selecting part.
        "use solution; define d { 1; 2 } choose x(k: i64) -> (v: continuous) { k in d } require r { forall k in d { x[k] >= solution::x::value[k] orelse 0.0 } }",
    }));
}

test "a change applies after the fixed point of the relation it changes" {
    // `reach` reads itself unchanged; `twice` reads it changed. The removed
    // pair (1, 3) still extends to (1, 4) inside the recursion, and the
    // inserted (9, 1) does not extend to (9, 2).
    var air = try analyzeSource(std.testing.allocator,
        \\define edge { (1, 2); (2, 3); (3, 4) }
        \\define reach(a: i64, b: i64) { (a, b) in edge or exists m { (a, m) in reach and (m, b) in edge } }
        \\remove reach(a, b) { a = 1 and b = 3 }
        \\insert reach { (9, 1) }
        \\define twice(a: i64, b: i64) { exists m { (a, m) in reach and (m, b) in reach } }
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
        \\  %14: formula = call(@0, %12, %13) // 2:42
        \\  %15: i64 = variable("m") // 2:57
        \\  %16: formula = call(@5, %12, %15) // 2:71
        \\  %17: formula = call(@0, %15, %13) // 2:91
        \\  %18: formula = logical_and(%16, %17) // 2:77
        \\  %19: formula = exists(%15; %18) // 2:50
        \\  %20: formula = logical_or(%14, %19) // 2:47
        \\  yield %20
        \\# End Relation AIR: reach$base
        \\# Begin Relation AIR: twice:
        \\  %21: i64 = arg("a") // 5:14
        \\  %22: i64 = arg("b") // 5:22
        \\  %23: i64 = variable("m") // 5:39
        \\  %24: formula = call(@1, %21, %23) // 5:53
        \\  %25: formula = call(@1, %23, %22) // 5:73
        \\  %26: formula = logical_and(%24, %25) // 5:59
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
            var air = try analyzeSource(gpa, "use std::{sum}; module app {define p(x: i64) { x = 1 or x =  2 } define total(s: i64) { s = sum { x for x where x in p } } } use app::{total}; define out(s: i64) { s in total }");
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
                    \\    function adjust(x: i64) -> i64 { x + 1 }
                    \\    define total(value: i64) {
                    \\        value = sum { adjusted for id, cost, adjusted where
                    \\            (id, cost) in pricedItem and adjusted = adjust(cost) }
                    \\    }
                    \\}
                    \\define out(value: i64) { value in app::total }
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
        \\7: invalid_declaration: 1:78: 'cost' is a requirement or objective, not a relation
        \\
    , diagnosticsFor(&.{
        "choose x -> (v: continuous); minimize cost(t: f64) { t in x }",
        "choose x -> (v: continuous); minimize cost { }",
        "choose x -> (v: continuous); minimize cost { v for v }",
        "choose x -> (v: continuous); minimize cost { v }",
        "choose x -> (v: continuous); minimize cost { v where v in x }",
        "define name -> string { \"a\" } minimize cost { name }",
        "choose x -> (v: continuous); minimize cost { x } define twice(t: f64) { t in cost }",
    }));
}

test "a group defined from the reducer's own result is not bound outside it" {
    try snaptest.snapOwned(@src(),
        \\1: invalid_aggregate: 1:78: sum reads 'g', but nothing outside it binds 'g'; range 'g' over its domain outside the aggregate, e.g. a head parameter `g in Entity` or `forall g in relation`
        \\2: invalid_aggregate: 1:113: sum reads 'g', but nothing outside it binds 'g'; range 'g' over its domain outside the aggregate, e.g. a head parameter `g in Entity` or `forall g in relation`
        \\
    , diagnosticsFor(&.{
        "use std::{sum}; define r { (5, 2); (3, 2) } define out(g: i64, t: i64) { t = sum { x for x where (g, x) in r } and g = t + 1 }",
        "use std::{sum}; define r { (5, 2); (3, 2) } define out(g: i64, t: i64) { exists u { g = u and u = t + 1 and t = sum { x for x where (g, x) in r } } }",
    }));
}

test "comprehensions must range their own variables before membership" {
    try snaptest.snapOwned(@src(),
        \\1: unbound_variable: 1:37: nothing ranges 'p': give it a domain (`for p in relation`) or a formula (`for p where ...`), or read a relation with it in the value
        \\2: unbound_variable: 1:41: nothing ranges 'p': give it a domain (`for p in relation`) or a formula (`for p where ...`), or read a relation with it in the value
        \\3: unsafe_variable: 1:92: variable 'p' has no finite range in this branch
        \\4: unsafe_variable: 1:37: variable 'p' has no finite range in this branch
        \\
    , diagnosticsFor(&.{
        "define x -> bool { let xs = { p for p }; 1 in xs }",
        "define x -> bool { let xs = { p + 1 for p }; 1 in xs }",
        "define price(p: i64) -> i64 { (1, 5) } define x -> bool { let xs = { price[p] orelse 0 for p }; 1 in xs }",
        "define x -> bool { let xs = { p for p where true }; 1 in xs }",
    }));
}

test "local Boolean types, scope and invalid local calls" {
    try snaptest.snapOwned(@src(),
        \\1: type_mismatch: 1:26: incompatible scalar types: bool and i64
        \\2: type_mismatch: 1:31: 'ok' is a formula; use its name without parentheses
        \\3: type_mismatch: 1:34: 'days' is a local domain, not a function; use `in`
        \\4: unbound_variable: 1:28: variable 'm' is not declared; use a head parameter or quantifier
        \\
    , diagnosticsFor(&.{
        "define x -> bool {let ok:i64=1=2; ok}",
        "define x -> bool {let ok=1=2; ok()}",
        "define x -> bool {let days=1..4; days(1)}",
        "define x -> bool {let ok = m > 0; exists m in 1..3 {ok}}",
    }));
}

test "rejects invalid builtin aggregates" {
    try snaptest.snapOwned(@src(),
        \\1: invalid_aggregate: 1:26: 'mode' is not an aggregate; the aggregates in std are sum, count, min, max, avg, argmin, argmax, median, quantile, stddev, stringAgg
        \\2: invalid_aggregate: 1:42: sum needs a value: sum { value for x where ... }
        \\3: invalid_aggregate: 1:52: count takes no value; it counts the assignments: count { for x where ... }
        \\4: type_mismatch: 1:42: incompatible scalar types: string and numeric
        \\5: duplicate_variable: 1:57: duplicate variable 'x'
        \\6: type_mismatch: 1:81: incompatible scalar types: string and integer
        \\7: unbound_variable: 1:107: variable 'x' is not declared; use a head parameter or quantifier
        \\8: uninferred_type: 1:56: cannot infer scalar type; add a type to the head, literal rows, or a constraining literal
        \\9: unsafe_variable: 1:28: variable 's' has no finite range in this branch
        \\10: arity_mismatch: 1:74: expected 1 columns, found 2
        \\11: type_mismatch: 1:59: 'r' is a domain; use it after `in`
        \\12: invalid_aggregate: 1:95: sum reads 'k', but nothing outside it binds 'k'; range 'k' over its domain outside the aggregate, e.g. a head parameter `k in Entity` or `forall k in relation`
        \\13: invalid_aggregate: 1:111: 'k' takes its values from a match that leaves a key column open (`_` or a variable it hides), so sum has groups only for the values the data happens to have; range 'k' over its domain: an entity (`k in Entity`), a relation's keys (`k in relation`), or a match on every column
        \\14: invalid_aggregate: 1:42: max of a group without contributions has no value: give it one with `orelse`
        \\15: invalid_aggregate: 1:74: sum of a group without contributions is 0, so it takes no `orelse`
        \\16: recursion: 1:92: 'p' reads itself under a negation or aggregate: such a recursion has no well-defined result; break the cycle
        \\17: recursion: 1:92: 'q' reads 'p' under a negation or aggregate, and 'p' depends on 'q' again: such a recursion has no well-defined result; break the cycle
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
        "use std::{sum}; define p(x: i64) { x = 1 } define out(s: i64) { (s = sum { x for x where x in p } and s > x) }",
        "use std::{count}; define out(s: u64) { s = count { for x where x = x } }",
        "use std::{sum}; define out(s: i64) { not s = sum { x for x where x in 1..3 } }",
        "define f -> i64 { let r = { x for x in 1..3 }; std::sum { a for (a,b) in r } }",
        "define f -> i64 { let r = { x for x in 1..3 }; std::sum { r for a in 1..3 } }",
        "use std::{sum}; define e(k: i64, v: i64) { k = 1 and v = 2 } define out(k: i64, s: i64) { s = sum { v for v where (k, v) in e } }",
        "use std::{sum}; define e(k: i64, v: i64) { k = 1 and v = 2 } define out(k: i64, s: i64) { (k, _) in e and s = sum { v for v where (k, v) in e } }",
        "use std::{max}; define out(s: i64) { s = max { x for x where x in 1..3 } }",
        "use std::{sum}; define out(s: i64) { s = sum { x for x where x in 1..3 } orelse 0 }",
        "use std::{sum}; define p(x: i64) { x = 1 } define p(s: i64) { s = sum { x for x where x in p } }",
        "use std::{sum}; define p(x: i64) { x = 1 } define q(s: i64) { s = sum { x for x where x in p } } define p(x: i64) { x in q }",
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
        "define p(x: i64) { x = 1 } define out(x: i64) { x+1 in p }",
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
        "define out(y: i64) { y = std::math::sin(0,1) }",
        "define out(y: i64) { y = std::math::sin(\"text\") }",
        "define out(y: i64) { y = std::math::sqrt(true) }",
        "define out(y: i64) { y = 1 as i64 and y = std::math::sin(0) }",
        "define out(y: f64) { exists x { y = std::math::sin(x) } }",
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

test "functions take values, relations must enumerate their own inputs" {
    for ([_][:0]const u8{
        "define sq(x: i64) -> i64 { x*x } define result -> i64 { sq[2] }",
        "define sq(x: i64) -> i64 { x*x }",
        "define price(i: i64) -> i64 { (1, 5) } function f(i: i64) -> i64 { price[i] } define out(i: i64) -> i64 { f(i) }",
    }) |source| {
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(1, air.diagnostics.len);
        try std.testing.expectEqual(Diagnostic.Tag.unsafe_variable, air.diagnostics[0].tag);
        try std.testing.expect(std.mem.indexOf(u8, air.diagnostics[0].help.?, "function") != null);
    }
    const f = "function sq(x: i64) -> i64 { x*x } ";
    for ([_][:0]const u8{
        f ++ "define r -> i64 { sq[2] }",
        f ++ "define r(v: i64) { sq(2, v) }",
        f ++ "define r(v: i64) { v in sq }",
        f ++ "define sq { (1, 1) }",
        "define r(i: i64) -> i64 { (1, 2) } define s -> i64 { 1 in r }",
        "define r -> f64 { std::math::sqrt[4.0] }",
        "define r(x: f64) { std::math::sqrt(4.0, x) }",
        "function bad(x: i64) -> (a: i64, b: i64) { a=x and b=x }",
        "function bad(x: i64) -> (v: i64) { v=1 or v=2 }",
        "function bad(x: i64) -> (v: i64) { v in 1..4 and v=v }",
        "function a(x: i64) -> i64 { b(x) } function b(x: i64) -> i64 { a(x) }",
    }) |source| {
        errdefer std.debug.print("expected rejection: {s}\n", .{source});
        var air = try analyzeSource(std.testing.allocator, source);
        defer air.deinit();
        try std.testing.expectEqual(1, air.diagnostics.len);
    }
}

test "unbound relation heads are invalid even with bound callers" {
    for ([_][:0]const u8{
        "define addOne(x: i64,y: i64) { y=x+1 } define out(x: i64,y: i64) { (x,y) in addOne }",
        "define addOne(x: i64,y: i64) { y=x+1 } define out(x: i64) { (x,2) in addOne }",
        "define positive(x: i64) { x>0 } define out(x: i64) { forall y in positive { x=y } }",
        "define nextValue(x: i64,y: i64) { y=x+1 } define nextValue(x: i64,y: i64) { (x,y) in nextValue } define out(y: i64) { (1,y) in nextValue }",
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
        "choose x -> (v: integer); require bound { exists v { v in x and v/2>=1 } }",
        "choose x -> (v: binary); require bound { exists v { v in x and v>=-1 } }",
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
        \\  %5: formula = call(@0, %3) // 3:57
        \\  yield %5
        \\# End Relation AIR: assigned
        \\# Begin Relation AIR: schedule:
        \\  %6: string = arg("w") // 4:17
        \\  %7: f64 = arg("start") // 4:32
        \\  %8: f64 = arg("end") // 4:51
        \\  %9: formula = call(@0, %6) // 4:75
        \\  yield %9
        \\# End Relation AIR: schedule
        \\# Begin Relation AIR: limit:
        \\  %10: f64 = arg("value") // 5:18
        \\  %11: relation = unit() // 5:1
        \\  yield %11
        \\# End Relation AIR: limit
        \\# Begin Relation AIR: capacity$domain:
        \\  %12: string = arg("w") // 6:27
        \\  %13: formula = call(@0, %12) // 7:10
        \\  yield %13
        \\# End Relation AIR: capacity$domain
        \\# Begin Relation AIR: capacity:
        \\  %14: string = arg("w") // 6:27
        \\  %15: formula = call(@5, %14) // 6:1
        \\  %16: f64 = variable("selected") // 7:26
        \\  %17: f64 = variable("value") // 7:36
        \\  %18: formula = call(@1, %14, %16) // 8:26
        \\  %19: formula = call(@3, %17) // 8:48
        \\  %20: formula = logical_and(%18, %19) // 8:35
        \\  %21: formula = less_equal(%16, %17) // 8:67
        \\  %22: formula = logical_and(%20, %21) // 8:54
        \\  %23: formula = exists(%16, %17; %22) // 7:19
        \\  %24: formula = logical_and(%15, %23) // 6:1
        \\  yield %24
        \\# End Relation AIR: capacity
        \\# Begin Relation AIR: cost:
        \\  %25: f64 = arg("value") // 11:1
        \\  %26: string = variable("w") // 11:36
        \\  %27: f64 = variable("selected") // 11:39
        \\  %28: formula = call(@1, %26, %27) // 11:71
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
        \\choose assigned(w: string) -> (selected: binary) { w in worker }
        \\choose schedule(w: string) -> (start: continuous, end: continuous) { w in worker }
        \\choose limit -> (value: integer);
        \\require capacity { forall w where
        \\    w in worker { exists selected, value {
        \\        (w, selected) in assigned and value in limit and selected <= value
        \\    }
        \\} }
        \\minimize cost { sum { selected for w, selected where (w, selected) in assigned } }
        \\maximize budget { limit }
    ));
}

test "declaration bounds must be conjunctive comparisons with data" {
    for ([_][:0]const u8{
        "choose x -> (v: continuous) { v > 1 }",
        "choose x -> (v: continuous) { v <= 1 or v >= 3 }",
        "choose x -> (v: continuous) { not v = 0 }",
        "choose x -> (v: continuous, w: continuous) { v <= w }",
        "choose x -> (v: continuous, w: continuous) { v <= w+1 }",
        "define data { 1 } choose x -> (v: continuous) { v in data }",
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
        \\11: stage: 1:65: the keys of 'y' must be data (known before solving), but this reads 'x', a decision
        \\12: stage: 1:97: the keys of 'y' must be data (known before solving), but this reads 'alias', which is decision-dependent
        \\13: type_mismatch: 1:17: incompatible scalar types: f64 and string
        \\14: invalid_declaration: 1:40: 'r' is a requirement or objective, not a relation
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
        "choose x -> (a: binary); choose y(i: f64) -> (b: binary) { i in x }",
        "choose x -> (a: binary); define alias(i: f64) { i in x } choose y(i: f64) -> (b: binary) { i in alias }",
        "maximize cost { \"bad\" }",
        "require r { 1 = 1 } define p -> bool { r }",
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
        "choose x(k: i64) -> (v: continuous) { k = 1 } define c(k: i64, s: f64) { exists v { (k, v) in x and s = 2.0 * v } }",
        "choose x -> (v: continuous); define c(s: f64) { s in x } define c(s: f64) { s = 1.0 }",
        "choose x(k: i64) -> (v: continuous) { k = 1 } define c(k: i64, s: i64) { exists v { (k, v) in x and s = 2 * v } }",
        "choose x -> (v: integer); define c(s: i64) { s in x }",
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
        \\3: type_mismatch: 1:103: incompatible scalar types: i64 and f64; a decision value is an f64, and so is a column computed from one: declare that column f64, and convert integer data with `as f64` (`n as f64`)
        \\4: type_mismatch: 1:51: incompatible scalar types: f64 and i64; a decision value is an f64, and so is a column computed from one: declare that column f64, and convert integer data with `as f64` (`n as f64`)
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
        \\choose x(k: i64) -> (v: continuous) { k in item and v >= 1.0 }
        \\define doubled(k: i64, t: f64) { exists v { (k, v) in x and t = 2.0 * v } }
        \\minimize total { sum { t for k, t where (k, t) in doubled } }
    );
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    try std.testing.expectEqualSlices(bool, &.{ false, true }, air.relations[2].metadata.properties.symbolic);
    var tested = try analyzeSource(std.testing.allocator,
        \\use std::{sum};
        \\define item { 1; 2 }
        \\choose x(k: i64) -> (v: continuous) { k in item and v >= 1.0 }
        \\define large(k: i64, t: f64) { (k, t) in x and t >= 2.0 }
        \\minimize total { sum { t for k, t where (k, t) in large } }
    );
    defer tested.deinit();
    try std.testing.expectEqual(@as(usize, 1), tested.diagnostics.len);
    try std.testing.expectEqualStrings("the filter of this sum decides which contributions it has, so it must be data (known before solving), but it is decision-dependent", tested.diagnostics[0].message);
}

test "a group ranges over a domain, not over a projection of data" {
    try snaptest.snapOwned(@src(),
        \\1: ok
        \\2: invalid_aggregate: 1:103: 'k' takes its values from a match that leaves a key column open (`_` or a variable it hides), so sum has groups only for the values the data happens to have; range 'k' over its domain: an entity (`k in Entity`), a relation's keys (`k in relation`), or a match on every column
        \\3: invalid_aggregate: 1:126: 'k' takes its values from a match that leaves a key column open (`_` or a variable it hides), so sum has groups only for the values the data happens to have; range 'k' over its domain: an entity (`k in Entity`), a relation's keys (`k in relation`), or a match on every column
        \\4: ok
        \\5: ok
        \\6: invalid_aggregate: 1:149: 'k' takes its values from a match that leaves a key column open (`_` or a variable it hides), so sum has groups only for the values the data happens to have; range 'k' over its domain: an entity (`k in Entity`), a relation's keys (`k in relation`), or a match on every column
        \\7: invalid_aggregate: 1:157: 'k' takes its values from a match that leaves a key column open (`_` or a variable it hides), so sum has groups only for the values the data happens to have; range 'k' over its domain: an entity (`k in Entity`), a relation's keys (`k in relation`), or a match on every column
        \\8: ok
        \\9: ok
        \\
    , outcomesFor(&.{
        "use std::{sum}; define e { (1, 2); (1, 3); (2, 4) } define keys(k: i64) { k = 1 or k = 2 or k = 3 } define every(k: i64, s: i64) { k in keys and s = sum { v for v where (k, v) in e } }",
        "use std::{sum}; define e { (1, 2); (1, 3); (2, 4) } define some(k: i64, s: i64) { (k, _) in e and s = sum { v for v where (k, v) in e } }",
        "use std::{sum}; define e { (1, 2); (1, 3); (2, 4) } define some(k: i64, s: i64) { exists v { (k, v) in e and v > 2 } and s = sum { v for v where (k, v) in e } }",
        "use std::{sum}; define e { (1, 2); (1, 3); (2, 4) } define p(k: i64) -> (v: i64) { (1, 2); (2, 3) } define keyed(k: i64, s: i64) { (k, _) in p and s = sum { v for v where (k, v) in e } }",
        "use std::{sum}; define e { (1, 2); (1, 3); (2, 4) } define p(k: i64) -> (v: i64) { (1, 2); (2, 3) } define derived(j: i64, s: i64) { exists k { (k, _) in p and j = k + 1 and s = sum { v for v where (j, v) in e } } }",
        "use std::{sum}; entity Item(id: i64); define Item { 1; 2 } define e(k: Item, v: i64) { (1, 2) } define typed(k: Item, s: i64) { (k, _) in e and s = sum { v for v where (k, v) in e } }",
        "use std::{sum}; define e { (1, 2); (2, 3) } define keys { 1; 2 } choose x(k: i64) -> (v: continuous) { k in keys } require r { forall k where (k, _) in e { sum { x[j] for j where (j, k) in e } <= 1.0 } }",
        "use std::{sum}; define e { (1, 2); (2, 3) } define keys { 1; 2 } choose x(k: i64) -> (v: continuous) { k in keys } require r { forall k in keys where (k, _) in e { sum { x[j] for j where (j, k) in e } <= 1.0 } }",
        // An expectation checked after solving keeps the domains of the
        // definitions it reaches (`optimize.retain`).
        "use std::{sum}; entity Item(id: i64); define Item { 1; 2 } define e(k: Item, v: i64) { (1, 2) } define typed(k in Item) -> (s: i64) { s = sum { v for v where (k, v) in e } } choose x(k: Item, s: i64) -> (on: binary) { (k, s) in typed } expect known { forall (k, s) in x { (k, s) in typed } }",
    }));
}

test "a decision-valued reducer variable must be used in the value" {
    // `v` depends on a decision: it identifies nothing, so rows of `x` that
    // differ only in `v` would merge unless the value reads it.
    for ([_]struct { source: [:0]const u8, ok: bool }{
        .{ .source = "use std::{sum}; define item { 1; 2 } choose x(k: i64) -> (v: continuous) { k in item } minimize t { sum { v for k, v where (k, v) in x } }", .ok = true },
        .{ .source = "use std::{count}; define item { 1; 2 } choose x(k: i64) -> (v: continuous) { k in item } minimize t { count { for k where (k, _) in x } as f64 }", .ok = true },
        .{ .source = "use std::{count}; define item { 1; 2 } choose x(k: i64) -> (v: continuous) { k in item } minimize t { count { for k, v where (k, v) in x } as f64 }", .ok = false },
        .{ .source = "use std::{sum}; define item { 1; 2 } choose x(k: i64) -> (v: continuous) { k in item } minimize t { sum { k for k, v where (k, v) in x } as f64 }", .ok = false },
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
        \\require cap { forall i where i in k { exists t, d { (i, t) in total and t = sum { x for x where (i, x) in u } and d = double(t) and d <= 8.0 } } }
        \\define total(i: i64, t: f64) { exists s { (i, s) in alias and t = 2.0 * s } }
        \\define total(i: i64, t: f64) { i in k and i > 5 and t = 0.0 }
        \\define alias(i: i64, s: f64) { exists x { (i, x) in u and s = x + 1.0 } }
        \\function double(a: f64) -> f64 { 2.0 * a }
        \\choose u(i: i64) -> (x: continuous) { i in k }
    );
    defer air.deinit();
    var writer: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer writer.deinit();
    for (air.diagnostics) |diagnostic| {
        try renderDiagnostic(diagnostic, &writer.writer);
        try writer.writer.writeByte('\n');
    }
    for (air.relations) |relation| {
        if (relation.metadata.properties.symbolic.len == 0) continue;
        try writer.writer.print("{s}:", .{relation.name});
        for (relation.metadata.properties.symbolic) |symbolic| try writer.writer.print(" {s}", .{if (symbolic) "symbolic" else "data"});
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
        \\define spend(k: i64, s: f64) { exists v, w { (k, v) in x and (k, w) in weight and s = w * v } }
        \\define spend(k: i64, s: f64) { k = 2 and s = 0.0 }
        \\function double(a: f64) -> f64 { 2.0 * a }
        \\define doubled(k: i64, d: f64) { exists w { (k, w) in weight and d = double(w) } }
        \\require cap { forall k where (k, _) in x { exists s, d { (k, s) in spend and d = double(s) and d <= 1.0 } } }
        \\minimize constant { 1.0 }
    );
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var writer: std.Io.Writer.Allocating = .init(gpa);
    defer writer.deinit();
    for (air.relations) |relation| {
        if (relation.metadata.properties.symbolic.len == 0) continue;
        try writer.writer.print("{s}:", .{relation.name});
        for (relation.metadata.properties.symbolic) |symbolic| try writer.writer.print(" {s}", .{if (symbolic) "symbolic" else "data"});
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
    var air = try analyzeSource(std.testing.allocator, "choose x -> (v: continuous) { v >= 0 } module report { output shown { for v where v in x { v } } }");
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    try std.testing.expectEqual(@as(usize, 1), air.output_count);
    try std.testing.expectEqual(@as(usize, 0), air.outputs.len);
    try std.testing.expect(for (air.relations) |relation| {
        if (std.mem.eql(u8, relation.name, "report::shown")) break false;
    } else true);
    try snaptest.snapOwned(@src(),
        \\1: stage: 1:94: 'shown' is an output: it is solved (evaluated after solving), so no declaration can read it; move the shared part into a definition
        \\2: name: 1:70: duplicate declaration 'shown'
        \\3: name: 1:32: duplicate declaration 'shown'
        \\4: name: 1:42: duplicate declaration 'shown'
        \\
    , diagnosticsFor(&.{
        "define p(x: i64) { x = 1 } output shown { for x where x in p { x } } define q(x: i64) { x in shown }",
        "define p(x: i64) { x = 1 } output shown { for x where x in p { x } } define shown(x: i64) { x in p }",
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
                    \\        exists name { (id, name) in source }
                    \\    }
                    \\    choose scalar -> (value: continuous);
                    \\    function offset(x: f64) -> f64 { x + 1 }
                    \\    require capacity { forall id where
                    \\        (id, _) in source { exists selected, amount, adjusted {
                    \\            (id, selected, amount) in assigned and adjusted = offset(amount) and adjusted >= selected
                    \\        }
                    \\    } }
                    \\    minimize cost { scalar }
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
        .requirement => requirements += @intFromBool(signature.metadata.role != .expectation),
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

test "a qualified Boolean scalar can be used through a local name" {
    var air = try analyzeSource(std.testing.allocator,
        \\module data { define item { 1 } define ready -> bool { _ in item } }
        \\define waiting -> bool { let ok = data::ready; not ok }
        \\expect check { data::ready and not waiting }
    );
    defer air.deinit();
    try std.testing.expectEqual(0, air.diagnostics.len);
}

test "negative edges between components are legal but closing a cycle is not" {
    const gpa = std.testing.allocator;
    for ([_]bool{ false, true }) |cycle| {
        var source: std.Io.Writer.Allocating = .init(gpa);
        defer source.deinit();
        try source.writer.writeAll("define p0(x: i64) { x=1 and not x in p1 } ");
        // A long positive SCC is legal when the negative edge only enters it.
        // Redirecting its final edge to p0 puts that negative edge inside an SCC.
        for (1..1024) |i| try source.writer.print("define p{d}(x: i64) {{ x in p{d} }} ", .{ i, i + 1 });
        try source.writer.print("define p1024(x: i64) {{ x in p{d} }}", .{@as(usize, if (cycle) 0 else 1)});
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
        "use data::{item}; define result(x: i64) { x in item and x > 1 }");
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
        \\6: type_mismatch: 1:240: incompatible types: i64 and E
        \\7: syntax_error: 1:270: a reducer's default follows its braces: `min { ... } orelse 0.0`
        \\8: invalid_aggregate: 1:295: sum of a group without contributions is 0, so it takes no `orelse`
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
        prefix ++ "define p(i: i64) { (i, _) in one and i + 1 in E }",
        // One default, inside the braces or after them; a sum takes none.
        prefix ++ "use std::{min}; define p(t: f64) { t = min { w for i, w where (i, w) in one orelse 0.0 } orelse 0.0 }",
        prefix ++ "use std::{sum}; define p(i: i64, t: f64) { (i, _) in one and t = sum { w for w where (i, w) in one } orelse 0.0 }",
    }));
}

test "reads, key iteration and bounding reducers: diagnostics" {
    const prefix = "define item(i: i64) -> (w: f64, t: f64) { (1, 2.0, 3.0) } define pair { (1, 2) } define set(i: i64) { i = 1 } choose x(i: i64) -> (v: continuous) { i in item } choose peak -> (v: continuous); ";
    try snaptest.snapOwned(@src(),
        \\1: arity_mismatch: 1:216: 'pair' has 2 columns, and 2 are given in the brackets, which leaves no value to read; test membership with `(...) in pair`
        \\2: arity_mismatch: 1:216: 'set' has 1 column, and 1 is given in the brackets, which leaves no value to read; test membership with `(...) in set`
        \\3: arity_mismatch: 1:216: 'x' has 1 key column, but 2 are given in the brackets; the columns after its keys are decisions, which select no row
        \\4: arity_mismatch: 1:216: 'item' has 1 key column: read its value with `item[...]`; a name alone reads a relation without keys
        \\5: unbound_variable: 1:221: '_' (any value) cannot select the row of a read, which has at most one value; match a row of 'pair', e.g. `(..., _, ...) in pair`
        \\6: invalid_declaration: 1:216: 'item' has several value columns (w, t), and brackets read one value; bind them with `(i, w, t) in item`
        \\7: invalid_declaration: 1:217: 'std::string::contains' is a test, not a value: write it as a formula, std::string::contains(text, fragment)
        \\8: invalid_declaration: 1:244: 'std::math::sqrt' is a function and has a value for every input; `orelse` gives a default to a relation's missing row
        \\9: arity_mismatch: 1:216: 'std::math::sqrt' takes 1 input, found 2
        \\10: arity_mismatch: 1:217: 'pair' has 2 columns and declares no keys, but 1 variable is bound with `in`; bind every column or declare keys with `->`
        \\11: arity_mismatch: 1:230: 'item' has 3 columns, 1 of them keys, but 2 variables are bound with `in`; bind its keys or every column
        \\12: syntax_error: 1:219: `in` binds one variable, or several in parentheses: forall (a, b) in relation { ... }; `forall a, b where ...` takes a filter
        \\13: syntax_error: 1:202: a requirement or expectation has no head: `forall` states its instances, e.g. require cap { forall m in machine { load[m] <= machine[m] } }, or forall m, h where machine(m, h) { ... }
        \\14: stage: 1:256: 'v' holds a value of decision 'x', but the `for` variables of a max that bounds a requirement name its constraints, one per element, so they must be data
        \\15: nonlinear: 1:229: a max of decision-dependent values is linear only as a requirement's whole constraint, bounded from above: `require r { forall ... { x >= max { ... } } }`, one constraint per element
        \\16: nonlinear: 1:236: a max of decision-dependent values is linear only as a requirement's whole constraint, bounded from above: `require r { forall ... { x >= max { ... } } }`, one constraint per element
        \\17: nonlinear: 1:212: the absolute value of a decision-dependent value is linear only as a lower bound's other side: write `x >= std::math::abs(...)`
        \\18: nonlinear: 1:213: the larger of decision-dependent values is linear only as a lower bound's other side: write `x >= std::math::max(a, b)`
        \\19: unbound_variable: 1:246: nothing ranges 'i': give it a domain (`for i in relation`) or a formula (`for i where ...`), or read a relation with it in the value
        \\20: unbound_variable: 1:246: nothing ranges 'i': give it a domain (`for i in relation`) or a formula (`for i where ...`), or read a relation with it in the value
        \\21: unbound_variable: 1:243: nothing ranges 'i': give it a domain (`for i in relation`) or a formula (`for i where ...`), or read a relation with it in the value
        \\
    , diagnosticsFor(&.{
        // No value left, the wrong number of keys, `_`, several values.
        prefix ++ "define p(v: i64) { v = pair[1, 2] }",
        prefix ++ "define p(v: i64) { v = set[1] and v = 1 }",
        prefix ++ "define p(v: f64) { v = x[1, 2] }",
        prefix ++ "define p(v: f64) { v = item }",
        prefix ++ "define p(v: i64) { v = pair[_] }",
        prefix ++ "define p(v: f64) { v = item[1] }",
        // Functions: a test is no value, and a function needs no default.
        prefix ++ "define p(v: bool) { v = std::string::contains[\"a\", \"b\"] }",
        prefix ++ "define p(v: f64) { v = std::math::sqrt(4.0) orelse 0.0 }",
        prefix ++ "define p(v: f64) { v = std::math::sqrt(4.0, 2.0) }",
        // `in` binds the keys or every column.
        prefix ++ "define p(a: i64) { a in pair }",
        prefix ++ "define p(a: i64, b: i64) { (a, b) in item }",
        prefix ++ "expect c { forall a, b in pair { a < b } }",
        prefix ++ "require r(i: i64) { x[i] >= 0.0 }",
        // A bounding reducer's elements are named by data.
        prefix ++ "use std::{max}; require r { peak >= max { v for i, v where (i, v) in x } }",
        // The other direction, an equation, and part of a constraint are not linear.
        prefix ++ "use std::{max}; require r { peak <= max { x[i] for i where i in item } orelse 0.0 }",
        prefix ++ "use std::{max}; require r { exists m { m = max { x[i] for i where i in item } orelse 0.0 and peak >= m } }",
        prefix ++ "require r { peak = std::math::abs(x[1]) }",
        prefix ++ "require r { peak <= std::math::max(x[1], 2.0) }",
        // Without `where` or `in`, the reads of the value range the `for` variables.
        prefix ++ "use std::{sum}; define p(t: f64) { t = sum { 1.0 for i } }",
        prefix ++ "use std::{count}; define p(n: u64) { n = count { for i } }",
        prefix ++ "use std::{max}; require r { peak >= max { 1.0 for i } }",
    }));
}

test "a typed head parameter the body does not bind explains how to supply a range" {
    var air = try analyzeSource(std.testing.allocator, "entity Job(id: string); define Job { \"a\" } choose x(j: Job) -> (v: continuous) { v >= 0 }");
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 1), air.diagnostics.len);
    var out: std.Io.Writer.Allocating = .init(std.testing.allocator);
    defer out.deinit();
    try out.writer.print("{s}: ", .{@tagName(air.diagnostics[0].tag)});
    try renderDiagnostic(air.diagnostics[0], &out.writer);
    try out.writer.print("\nhelp: {s}\n", .{air.diagnostics[0].help.?});
    try snaptest.snap(@src(),
        \\unsafe_variable: 1:53: variable 'j' has no finite range in this branch
        \\help: Bind 'j' to a finite domain, e.g. `j in r` in the body or `j in domain` in a keyed head. If the caller supplies it, declare a `function` returning one value.
        \\
    ).diff(out.written());
}
