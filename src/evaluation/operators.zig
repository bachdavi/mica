//! Pull-based physical operator graph. Every leaf is a Scan; ranges and literal
//! facts are virtual scan sources. next() yields at most batch_size rows, valid
//! until the next call on that cursor. EOF is null; empty batches are skipped.
//!
//! Nonblocking operators retain only batch-sized scratch. Joins own a right-side
//! build index (borrowing stored relations where possible) and stream their probe input. Streams may contain duplicate
//! tuples: set normalization happens at relation/recursive commit boundaries.
//! Each cursor advertises a global lexicographic ordering prefix independently
//! of uniqueness. Reduce opens ordered scalar projections, inserting a blocking
//! Sort adapter only when the upstream prefix does not satisfy its keys.
const std = @import("std");
const assert = std.debug.assert;
const Plan = @import("../planning/Plan.zig");
const Database = @import("Database.zig");
const Relation = @import("../storage/Relation.zig");
const kernels = @import("kernels.zig");
const Aggregates = @import("aggregates.zig");
const Arithmetic = @import("arithmetic.zig");
const Math = @import("math.zig");
const Strings = @import("strings.zig");
const builtins = @import("builtins.zig");
const conversion = @import("conversion.zig");
const affine = @import("affine.zig");
const Grounding = @import("Grounding.zig");
const Affine = @import("../planning/affine.zig");
const Properties = @import("../planning/Properties.zig");
const profile = @import("../diagnostics/profile.zig");
const progress = @import("../diagnostics/progress.zig");
const Air = @import("../language/Air.zig");
const Ast = @import("../language/Ast.zig");
const Evaluator = @import("evaluator.zig");
const snaptest = @import("../testing/snaptest.zig");
const join_order = @import("join_order.zig");
const types = @import("../types.zig");
const Allocator = std.mem.Allocator;
const Batch = Relation.Batch;
const Buffer = kernels.Buffer;
pub const Reduce = @import("Reduce.zig");
const Sort = @import("Sort.zig");
pub const Leapfrog = @import("Leapfrog.zig");
pub const Error = Relation.DiskIterator.ReadError || Aggregates.Error || Arithmetic.Error || conversion.Error || affine.Error || error{ InvalidMorsel, UnattachedExternalSource, MissingGrounding, AmbiguousDecisionBounds, TooManyAlternatives };

/// Variable of the trailing guard-set column that guarded operators carry
/// after their logical columns. Decision-valued (symbolic) columns hold
/// `Grounding.FormId`s; both are physically `u64`.
pub const guard_variable: Plan.VariableId = std.math.maxInt(Plan.VariableId);

/// Physical layout of an operator's rows. Borrows `op.columns` when no column
/// is decision-valued and the operator is unguarded.
pub fn physicalColumns(a: Allocator, columns: []const Plan.Column, guarded: bool) Allocator.Error![]const Plan.Column {
    var symbolic = false;
    for (columns) |column| symbolic = symbolic or column.symbolic;
    if (!symbolic and !guarded) return columns;
    const result = try a.alloc(Plan.Column, columns.len + @intFromBool(guarded));
    for (columns, result[0..columns.len]) |column, *dest| {
        dest.* = column;
        if (column.symbolic) dest.type = .u64;
    }
    if (guarded) result[columns.len] = .{ .variable = guard_variable, .type = .u64 };
    return result;
}

pub const InputSize = struct {
    operator: Plan.OpId,
    source: []const u8,
    relation: ?[]const u8,
    rows: u64,
};

pub const Options = struct {
    /// When tracing a rule, record the sizes of the scans actually opened.
    inputs: ?*std.ArrayList(InputSize) = null,
    batch_size: usize,
    disk_buffer: Relation.DiskIterator.BufferOptions = .{},
    delta_scan: ?Plan.OpId = null,
    delta_relation: ?*const Relation = null,
    /// Restrict one leaf to a half-open interval of source row offsets. A driver
    /// can open independent cursors for disjoint morsels; no scheduler is hidden
    /// in next(). Apply this only to the pipeline's partitioned/probe source.
    morsel: ?struct { scan: Plan.OpId, start: u64, end: u64 } = null,
    /// Affine recipes for decision-valued operators. Required, with
    /// `grounding`, when the graph contains any.
    program: ?*const Plan = null,
    grounding: ?*Grounding = null,
    /// Per operator (indexed by `Plan.OpId`): rows reaching a partial operation
    /// without a result (decision 1: they have no tuple), and not guarded by
    /// a false conjunct. Caller-owned.
    undefined_rows: ?[]u64 = null,
    /// The decision keys of the `choose` rule being evaluated (its instance
    /// domain, sorted and distinct), when computable: a key without a body row
    /// still gets its decisions, with bounds no value satisfies. Caller-owned.
    decision_domain: ?*const Relation = null,
};

pub const Graph = struct {
    gpa: Allocator,
    arena: std.heap.ArenaAllocator,
    plan: Plan.Graph,
    state: *const Database,
    options: Options,
    root: *Operator,
    joins: std.ArrayList(*Join) = .empty,
    traced_leapfrogs: std.ArrayList(*Leapfrog) = .empty,
    reductions: std.ArrayList(*Reduce) = .empty,
    /// The sorts that make projections distinct (`Project.distinct`).
    sorts: std.ArrayList(*Sort) = .empty,
    /// Per operator: how many operators of the rule read it (`countUses`).
    /// The plan is a DAG; an operator read more than once is evaluated once
    /// into `shared` and scanned by each reader (`openShared`).
    uses: []const u32 = &.{},
    shared: []?*Relation = &.{},
    disks: std.ArrayList(*Relation.DiskIterator) = .empty,
    /// Relations that buffer a stream for a leapfrog join (`Leapfrog.Input.buffer`).
    buffers: std.ArrayList(*Relation) = .empty,
    decisions: std.ArrayList(*Decisions) = .empty,
    /// Per-operator scratch arenas for batch-local affine coefficients.
    scratches: std.ArrayList(*std.heap.ArenaAllocator) = .empty,
    /// Operator ranges whose undefined rows wait for their join
    /// (`Plan.Operator.Join.provisional`), and those rows, per operator. Both
    /// live in the arena; `pending` is allocated with the first range.
    provisional: std.ArrayList(Plan.OpRange) = .empty,
    pending: []u64 = &.{},

    pub fn init(gpa: Allocator, plan: Plan.Graph, state: *const Database, root: Plan.OpId, options: Options) Error!Graph {
        if (options.batch_size == 0) return error.InvalidBatchSize;
        if (options.morsel) |morsel| {
            if (morsel.scan >= plan.operators.len or morsel.start > morsel.end) return error.InvalidMorsel;
            switch (plan.get(morsel.scan).data) {
                .scan => {},
                else => return error.InvalidMorsel,
            }
        }
        var graph: Graph = .{ .gpa = gpa, .arena = .init(gpa), .plan = plan, .state = state, .options = options, .root = undefined };
        errdefer graph.deinit();
        try graph.countUses(root);
        graph.root = try graph.open(root);
        return graph;
    }

    pub fn deinit(graph: *Graph) void {
        for (graph.traced_leapfrogs.items) |join| join.endSpan();
        for (graph.disks.items) |disk| disk.deinit();
        for (graph.buffers.items) |relation| relation.deinit(graph.gpa);
        for (graph.decisions.items) |decisions| if (decisions.rows) |*rows| rows.deinit(graph.gpa);
        for (graph.scratches.items) |scratch| scratch.deinit();
        for (graph.reductions.items) |reduce| reduce.deinit(graph.gpa);
        for (graph.sorts.items) |sort| sort.deinit(graph.gpa);
        for (graph.joins.items) |join| {
            join.endSpan();
            if (join.index) |*index| index.deinit(graph.gpa);
            if (join.build) |*relation| relation.deinit(graph.gpa);
        }
        graph.arena.deinit();
        graph.* = undefined;
    }

    pub fn next(graph: *Graph) Error!?Batch {
        return graph.root.next(graph);
    }

    /// Count `rows` without a result at operator `op`: final, or pending its
    /// join when `op` computes a provisional aggregate.
    pub fn countUndefined(graph: *Graph, op: Plan.OpId, rows: u64) void {
        const counts = graph.options.undefined_rows orelse return;
        if (rows == 0) return;
        if (graph.isProvisional(op)) graph.pending[op] += rows else counts[op] += rows;
    }

    fn isProvisional(graph: *const Graph, op: Plan.OpId) bool {
        for (graph.provisional.items) |range| if (op >= range.start and op < range.end) return true;
        return false;
    }

    fn hasPending(graph: *const Graph, range: Plan.OpRange) bool {
        if (graph.options.undefined_rows == null) return false;
        for (graph.pending[range.start..range.end]) |rows| if (rows != 0) return true;
        return false;
    }

    /// Join `join` decided whether the rows pending in `range` are reached:
    /// count them (`reached`) or drop them. A join that is itself provisional
    /// leaves reached rows pending for the join enclosing it.
    fn settle(graph: *Graph, join: Plan.OpId, range: Plan.OpRange, reached_rows: bool) void {
        const counts = graph.options.undefined_rows orelse return;
        if (reached_rows and graph.isProvisional(join)) return;
        for (graph.pending[range.start..range.end], counts[range.start..range.end]) |*pending, *count| {
            if (reached_rows) count.* += pending.*;
            pending.* = 0;
        }
    }

    fn schema(graph: *Graph, columns: []const Plan.Column) Allocator.Error![]Relation.Type {
        const result = try graph.arena.allocator().alloc(Relation.Type, columns.len);
        for (columns, result) |col, *ty| ty.* = col.type;
        return result;
    }

    fn buffer(graph: *Graph, columns: []const Plan.Column) Allocator.Error!Buffer {
        return Buffer.init(graph.arena.allocator(), try graph.schema(columns), graph.options.batch_size);
    }

    /// Whether a filter compares decision values (it then acts as a guard).
    /// Synthetic operators appended after the plan's never do.
    fn recipeGuard(graph: *const Graph, id: Plan.OpId) bool {
        const program = graph.options.program orelse return false;
        return id < program.affine.guards.len and program.affine.guards[id] != null;
    }

    /// Grounding and plan for decision-valued operators.
    fn symbolic(graph: *Graph) Error!struct { program: *const Plan, grounding: *Grounding } {
        return .{ .program = graph.options.program orelse return error.MissingGrounding, .grounding = graph.options.grounding orelse return error.MissingGrounding };
    }

    /// `uses` of the operators reachable from `root`. A reduce reads its
    /// input once per aggregate.
    fn countUses(graph: *Graph, root: Plan.OpId) Error!void {
        const a = graph.arena.allocator();
        const uses = try a.alloc(u32, graph.plan.operators.len);
        @memset(uses, 0);
        graph.shared = try a.alloc(?*Relation, graph.plan.operators.len);
        @memset(graph.shared, null);
        var stack: std.ArrayList(Plan.OpId) = .empty;
        try stack.append(a, root);
        uses[root] = 1;
        while (stack.pop()) |id| {
            var inputs: [3]Plan.OpId = undefined;
            var count: usize = 0;
            var repeat: u32 = 1;
            switch (graph.plan.get(id).data) {
                .scan => {},
                .join => |j| {
                    inputs[0] = j.left;
                    inputs[1] = j.right;
                    count = 2;
                },
                .anti_join => |j| {
                    inputs[0] = j.left;
                    inputs[1] = j.right;
                    count = 2;
                },
                .union_set => |u| {
                    inputs[0] = u.left;
                    inputs[1] = u.right;
                    count = 2;
                },
                .filter, .guard => |f| {
                    inputs[0] = f.input;
                    count = 1;
                },
                .select => |f| {
                    inputs[0] = f.input;
                    count = 1;
                },
                .decisions => |d| {
                    inputs[0] = d.input;
                    count = 1;
                },
                .extend => |e| {
                    inputs[0] = e.input;
                    count = 1;
                },
                .project => |p| {
                    inputs[0] = p.input;
                    count = 1;
                },
                .reduce => |r| {
                    inputs[0] = r.input;
                    count = 1;
                    repeat = if (graph.hashedReduce(id)) 1 else @intCast(@max(r.aggregates.len, 1));
                    if (r.domain) |domain| {
                        inputs[count] = domain;
                        count += 1;
                    }
                },
            }
            for (inputs[0..count], 0..) |input, i| {
                if (uses[input] == 0) try stack.append(a, input);
                uses[input] += if (i == 0) repeat else 1;
            }
        }
        graph.uses = uses;
    }

    /// Reserve the cleanup slot before acquiring the relation's GPA storage.
    fn bufferedRelation(graph: *Graph, columns: []const Plan.Column) Relation.Error!*Relation {
        const a = graph.arena.allocator();
        try graph.buffers.ensureUnusedCapacity(a, 1);
        const rows = try a.create(Relation);
        rows.* = try Relation.init(graph.gpa, try graph.schema(columns));
        graph.buffers.appendAssumeCapacity(rows);
        return rows;
    }

    /// Join reordering must stop at a shared input. Flattening through it
    /// would rebuild its subtree for each reader of a correlated aggregate.
    fn shares(graph: *const Graph, id: Plan.OpId) bool {
        if (graph.options.morsel != null or graph.uses.len == 0 or graph.uses[id] < 2) return false;
        const op = graph.plan.get(id);
        return op.data != .scan and !op.guarded;
    }

    /// Each reader scans the same physical rows with its own cursor. Symbolic
    /// columns store interned form IDs, whose Grounding outlives this graph.
    fn openShared(graph: *Graph, id: Plan.OpId, physical: []const Plan.Column) Error!?*Operator {
        if (!graph.shares(id)) return null;
        const a = graph.arena.allocator();
        const relation = graph.shared[id] orelse built: {
            const rows = try graph.bufferedRelation(physical);
            const source = try graph.openFresh(id, physical);
            while (try source.next(graph)) |batch| try rows.appendBatch(graph.gpa, batch);
            graph.shared[id] = rows;
            break :built rows;
        };
        const arguments = try a.alloc(Plan.Scalar, physical.len);
        for (arguments, 0..) |*argument, col| argument.* = .{ .column = @intCast(col) };
        const node = try a.create(Operator);
        node.* = .{ .columns = physical, .data = .{ .scan = .{
            .source = .{ .relation = .{ .relation = relation, .arguments = arguments } },
            .output = try graph.buffer(physical),
            .mask = try a.alloc(bool, graph.options.batch_size),
            .selected = try a.alloc(usize, graph.options.batch_size),
            .descriptors = try a.alloc(Relation.ColumnSlice, physical.len),
            .mapping = try a.alloc(usize, physical.len),
        } } };
        const scan = &node.data.scan;
        for (scan.mapping, 0..) |*m, col| m.* = col;
        scan.identity = true;
        scan.end = scan.sourceRows();
        return node;
    }

    fn open(graph: *Graph, id: Plan.OpId) Error!*Operator {
        const a = graph.arena.allocator();
        const logical = graph.plan.get(id);
        const physical = try physicalColumns(a, logical.columns, logical.guarded);
        if (try graph.openShared(id, physical)) |node| return node;
        return graph.openFresh(id, physical);
    }

    fn openFresh(graph: *Graph, id: Plan.OpId, physical: []const Plan.Column) Error!*Operator {
        const a = graph.arena.allocator();
        const logical = graph.plan.get(id);
        if (graph.ordersJoins() and graph.regionMember(id)) if (try graph.openRegion(id, physical)) |region| return region;
        const node = try a.create(Operator);
        node.* = .{ .columns = physical, .data = undefined };
        switch (logical.data) {
            .guard => |data| node.data = .{ .guard = try graph.openGuard(id, data) },
            .decisions => |data| node.data = .{ .decisions = try graph.openDecisions(data, physical) },
            .reduce => |definition| {
                const reduce = try a.create(Reduce);
                // Guarded contributions are rejected by the affine gate
                // (`affine.wholeModel`, reduce).
                assert(!graph.plan.get(definition.input).guarded);
                const inputs = try a.alloc(*Operator, if (graph.hashedReduce(id)) 1 else definition.aggregates.len);
                for (inputs) |*input| input.* = try graph.open(definition.input);
                const statistic = for (definition.aggregates) |agg| {
                    if (agg.kind.dataOnly()) break true;
                } else false;
                const strings: ?Allocator = if (statistic) (try graph.stringArena()).allocator() else null;
                const facts: Properties.Facts = if (graph.options.program) |program| program.properties.operators[definition.input] else .{};
                reduce.* = try Reduce.init(a, inputs, definition, physical, logical.columns, graph.options.batch_size, try graph.reduceDomain(definition), graph.options.grounding, strings, facts);
                reduce.id = id;
                try graph.reductions.append(a, reduce);
                node.data = .{ .reduce = reduce };
            },
            .scan => |definition| {
                const source: Scan.Source = switch (definition.source) {
                    .unit => .unit,
                    .empty => .empty,
                    .range => |range| .{ .range = range },
                    .literals => |rows| .{ .literals = rows },
                    .external => if (graph.state.externalRelation(id)) |relation| Scan.Source{ .relation = .{ .relation = relation, .arguments = definition.arguments } } else blk: {
                        const disk = graph.state.externalSource(id) orelse return error.UnattachedExternalSource;
                        const cursor = try a.create(Relation.DiskIterator);
                        cursor.* = try disk.scan(graph.gpa, graph.options.batch_size, graph.options.disk_buffer);
                        errdefer cursor.deinit();
                        try graph.disks.append(a, cursor);
                        break :blk .{ .disk = .{ .cursor = cursor, .arguments = definition.arguments } };
                    },
                    .relation => |id_relation| .{ .relation = .{
                        .relation = if (graph.options.delta_scan == id) graph.options.delta_relation.? else &graph.state.relations[id_relation],
                        .arguments = definition.arguments,
                    } },
                };
                node.data = .{ .scan = .{
                    .source = source,
                    .output = try graph.buffer(physical),
                    .mask = try a.alloc(bool, graph.options.batch_size),
                    .selected = try a.alloc(usize, graph.options.batch_size),
                    .descriptors = try a.alloc(Relation.ColumnSlice, if (source == .relation) source.relation.relation.schema.len else 0),
                    .mapping = try a.alloc(usize, physical.len),
                } };
                node.data.scan.end = node.data.scan.sourceRows();
                if (graph.options.morsel) |morsel| if (morsel.scan == id) {
                    if (morsel.end > node.data.scan.end) return error.InvalidMorsel;
                    node.data.scan.position = morsel.start;
                    node.data.scan.end = morsel.end;
                };
                if (graph.options.inputs) |inputs| try inputs.append(graph.gpa, .{
                    .operator = id,
                    .source = @tagName(definition.source),
                    .relation = if (definition.source == .relation and graph.options.program != null)
                        graph.options.program.?.relations[definition.source.relation].name
                    else
                        null,
                    .rows = node.data.scan.end - node.data.scan.position,
                });
                if (source == .relation or source == .disk) {
                    const scan = &node.data.scan;
                    @memset(scan.mapping, std.math.maxInt(usize));
                    scan.identity = definition.arguments.len == logical.columns.len;
                    const source_symbolic: []const bool = if (definition.source == .relation and graph.options.program != null) graph.options.program.?.relations[definition.source.relation].symbolic else &.{};
                    for (definition.arguments, 0..) |arg, col| {
                        // Matching a constant or a repeated variable against a
                        // decision value would be a constraint, not a filter;
                        // the affine gate (`affine.wholeModel`, calls) rejects it.
                        const decision_valued = col < source_symbolic.len and source_symbolic[col];
                        if (arg == .column) {
                            if (scan.mapping[arg.column] == std.math.maxInt(usize)) {
                                scan.mapping[arg.column] = col;
                            } else {
                                const first = scan.mapping[arg.column];
                                assert(!decision_valued and !(first < source_symbolic.len and source_symbolic[first]));
                            }
                            if (arg.column != col) scan.identity = false;
                        } else {
                            assert(!decision_valued);
                            scan.identity = false;
                        }
                    }
                    // The guard set passes through after the source's columns.
                    if (logical.guarded) scan.mapping[logical.columns.len] = definition.arguments.len;
                }
            },
            .filter => |data| {
                if (graph.recipeGuard(id)) {
                    node.data = .{ .guard = try graph.openGuard(id, data) };
                } else if (graph.fusesFilters()) {
                    return graph.openFilters(id, physical);
                } else node.data = .{ .filter = .{
                    .input = try graph.open(data.input),
                    .predicates = try a.dupe(Plan.Operator.Filter, &.{data}),
                    .output = try graph.buffer(physical),
                    .mask = try a.alloc(bool, graph.options.batch_size),
                    .selected = try a.alloc(usize, graph.options.batch_size),
                } };
            },
            .select => |data| {
                const masks = try a.alloc([]bool, data.formula.len);
                for (masks) |*mask| mask.* = try a.alloc(bool, graph.options.batch_size);
                node.data = .{ .select = .{
                    .input = try graph.open(data.input),
                    .formula = data.formula,
                    .masks = masks,
                    .output = try graph.buffer(physical),
                    .selected = try a.alloc(usize, graph.options.batch_size),
                } };
            },
            .extend => |data| node.data = .{ .extend = .{
                .id = id,
                .input = try graph.open(data.input),
                .definition = data,
                .output = try graph.buffer(physical[logical.columns.len - 1 .. logical.columns.len]),
                .views = try a.alloc(Relation.ColumnSlice, physical.len),
                .width = logical.columns.len - 1,
                .form = if (logical.columns[logical.columns.len - 1].symbolic) try graph.extendForm(id) else null,
                .partial = if (Extend.isPartial(data.operation) or logical.columns[logical.columns.len - 1].symbolic) .{
                    .defined = try a.alloc(bool, graph.options.batch_size),
                    .selected = try a.alloc(usize, graph.options.batch_size),
                    .compact = try graph.buffer(physical),
                } else null,
                .builtin = if (data.operation == .builtin) .{
                    .operands = try a.alloc(kernels.Operand, data.operation.builtin.rest.len + 1),
                    .scratch = try builtins.Scratch.init(a, data.operation.builtin.rest.len + 1, graph.options.batch_size),
                    .strings = try graph.stringArena(),
                } else null,
                .strings = if (data.operation == .convert and data.operation.convert == .to_string) try graph.stringArena() else null,
            } },
            .project => |data| node.data = .{ .project = try graph.openProject(data, logical.columns, physical) },
            .union_set => |data| node.data = .{
                .union_set = .{
                    .left = try graph.open(data.left),
                    .right = try graph.open(data.right),
                    // An unguarded side of a guarded union holds unconditionally.
                    .pad_left = logical.guarded and !graph.plan.get(data.left).guarded,
                    .pad_right = logical.guarded and !graph.plan.get(data.right).guarded,
                    .views = try a.alloc(Relation.ColumnSlice, physical.len),
                    .trues = if (logical.guarded) blk: {
                        const zeros = try a.alloc(u64, graph.options.batch_size);
                        @memset(zeros, Grounding.true_set);
                        break :blk zeros;
                    } else &.{},
                },
            },
            .join => |data| {
                if (data.provisional) |range| {
                    // Register before opening the inputs, which count into it.
                    try graph.provisional.append(a, range);
                    if (graph.pending.len == 0 and graph.options.undefined_rows != null) {
                        graph.pending = try a.alloc(u64, graph.plan.operators.len);
                        @memset(graph.pending, 0);
                    }
                } else if (!logical.guarded) if (try graph.openJoinChain(id, physical)) |chain| return chain;
                const left = try graph.open(data.left);
                const right = try graph.open(data.right);
                if (data.provisional == null and !data.partial_keys) if (try graph.openLeapfrog(left, right, data.keys, physical)) |leapfrog| {
                    node.data = .{ .leapfrog = leapfrog };
                    node.ordering = try graph.ordering(node);
                    return node;
                };
                const join = try graph.joinOperators(left, right, data.keys, physical, .{ .keep_sides = data.provisional != null });
                join.id = id;
                join.provisional = data.provisional;
                join.drain = data.partial_keys;
                node.data = .{ .join = join };
            },
            .anti_join => |data| {
                // Witnesses that add a guard to the left row: their negation
                // is a disjunction (`Negation`). A guard a witness only
                // inherits from the left row holds for that row anyway.
                if (Affine.addsGuard(graph.plan, data.right, data.left, 64)) {
                    node.data = .{ .negation = try graph.openNegation(data, physical) };
                    node.ordering = try graph.ordering(node);
                    return node;
                }
                if (graph.uncorrelated(data)) |direct| {
                    node.data = .{ .anti_join = .{ .join = try graph.openJoin(data.left, direct.relation, direct.keys, &.{}, physical, .{ .anti = true }) } };
                } else node.data = .{ .anti_join = .{ .join = try graph.openJoin(data.left, data.right, data.keys, &.{}, physical, .{ .anti = true }) } };
            },
        }
        node.ordering = try graph.ordering(node);
        return node;
    }

    fn openNegation(graph: *Graph, definition: Plan.Operator.AntiJoin, columns: []const Plan.Column) Error!*Negation {
        const a = graph.arena.allocator();
        const ctx = try graph.symbolic();
        const left = try graph.open(definition.left);
        const right = try graph.open(definition.right);
        const negation = try a.create(Negation);
        negation.* = .{
            .left = left,
            .right = right,
            .keys = definition.keys,
            .left_keys = try a.alloc(u32, definition.keys.len),
            .right_keys = try a.alloc(u32, definition.keys.len),
            .left_guard = guardIndex(left.columns),
            .right_guard = guardIndex(right.columns).?,
            .width = columns.len - 1,
            .grounding = ctx.grounding,
            .output = try graph.buffer(columns),
            .build = try Relation.init(a, try graph.schema(right.columns)),
            .descriptors = try a.alloc(Relation.ColumnSlice, right.columns.len),
            .hashes = try a.alloc(u64, graph.options.batch_size),
            .rows = try a.alloc(usize, graph.options.batch_size),
            .sets = try a.alloc(u64, graph.options.batch_size),
            .scratch = .init(graph.gpa),
        };
        for (definition.keys, negation.left_keys, negation.right_keys) |key, *l, *r| {
            l.* = key.left;
            r.* = key.right;
        }
        assert(columns[columns.len - 1].variable == guard_variable);
        try graph.scratches.append(a, &negation.scratch);
        return negation;
    }

    /// A guard conjoins each row's guard set with one comparison: an affine
    /// constraint when the planner has a recipe, else a concrete test.
    fn openGuard(graph: *Graph, id: Plan.OpId, definition: Plan.Operator.Filter) Error!*Guard {
        const a = graph.arena.allocator();
        const ctx = try graph.symbolic();
        const input_columns = graph.plan.get(definition.input).columns;
        const constraint = ctx.program.affine.guards[id];
        // The affine gate gives every comparison of decision values a recipe.
        if (constraint == null) {
            for ([_]Plan.Scalar{ definition.lhs, definition.rhs }) |side| assert(side == .constant or !input_columns[side.column].symbolic);
        }
        const guard = try a.create(Guard);
        guard.* = .{
            .id = id,
            .input = try graph.open(definition.input),
            .definition = definition,
            .constraint = constraint,
            .width = input_columns.len,
            .input_guarded = graph.plan.get(definition.input).guarded,
            .views = try a.alloc(Relation.ColumnSlice, input_columns.len + 1),
            .sets = try a.alloc(u64, graph.options.batch_size),
            .mask = try a.alloc(bool, graph.options.batch_size),
            .scratch = .init(graph.gpa),
            .grounding = ctx.grounding,
        };
        try graph.scratches.append(a, &guard.scratch);
        return guard;
    }

    fn openDecisions(graph: *Graph, definition: Plan.Operator.Decisions, columns: []const Plan.Column) Error!*Decisions {
        const a = graph.arena.allocator();
        const ctx = try graph.symbolic();
        const input = graph.plan.get(definition.input);
        // The planner rejects decision keys behind a comparison of decision
        // values (`Plan` ConditionalDecisionDomain).
        assert(!input.guarded);
        const decisions = try a.create(Decisions);
        decisions.* = .{
            .input = try graph.open(definition.input),
            .definition = definition,
            .relation = ctx.program.relations[definition.relation],
            .output = try graph.schema(columns),
            .descriptors = try a.alloc(Relation.ColumnSlice, columns.len),
            .grounding = ctx.grounding,
        };
        try graph.decisions.append(a, decisions);
        return decisions;
    }

    /// A new arena, freed with the graph.
    fn stringArena(graph: *Graph) Error!*std.heap.ArenaAllocator {
        const a = graph.arena.allocator();
        const arena = try a.create(std.heap.ArenaAllocator);
        arena.* = .init(graph.gpa);
        try graph.scratches.append(a, arena);
        return arena;
    }

    /// The recipe of a decision-valued extend; covered extends that have none
    /// are never read and get no forms.
    fn extendForm(graph: *Graph, id: Plan.OpId) Error!Extend.Symbolic {
        const ctx = try graph.symbolic();
        const a = graph.arena.allocator();
        if (ctx.program.affine.values[id]) |form| {
            const scratch = try a.create(std.heap.ArenaAllocator);
            scratch.* = .init(graph.gpa);
            try graph.scratches.append(a, scratch);
            return .{ .form = form, .grounding = ctx.grounding, .scratch = scratch };
        }
        // The affine gate gives every decision-valued extend a recipe.
        assert(ctx.program.affine.covered[id]);
        return .{ .form = null, .grounding = ctx.grounding, .scratch = undefined };
    }

    fn openProject(graph: *Graph, definition: Plan.Operator.Project, logical: []const Plan.Column, physical: []const Plan.Column) Error!Project {
        const a = graph.arena.allocator();
        const input = graph.plan.get(definition.input).columns;
        const indices = try a.alloc(u32, physical.len);
        @memcpy(indices[0..definition.indices.len], definition.indices);
        if (physical.len > logical.len) indices[logical.len] = @intCast(input.len);
        var lifts: std.ArrayList(Project.Lift) = .empty;
        for (definition.indices, logical, 0..) |index, column, i| {
            if (!column.symbolic or input[index].symbolic) continue;
            try lifts.append(a, .{ .output = @intCast(i), .forms = try a.alloc(u64, graph.options.batch_size) });
        }
        const input_op = try graph.open(definition.input);
        const facts: Properties.Facts = if (graph.options.program) |program| program.properties.operators[definition.input] else .{};
        const distinct: ?*Sort = if (definition.distinct and lifts.items.len == 0 and physical.len == logical.len and !Properties.distinctOn(facts, definition.indices)) sorted: {
            const keys = try a.alloc(Plan.Scalar, indices.len);
            for (keys, indices) |*key, index| key.* = .{ .column = index };
            const sort = try a.create(Sort);
            sort.* = try Sort.init(a, input_op, keys, graph.options.batch_size, true, keys.len);
            try graph.sorts.append(a, sort);
            break :sorted sort;
        } else null;
        return .{
            .input = input_op,
            .indices = indices,
            .views = try a.alloc(Relation.ColumnSlice, physical.len),
            .lifts = lifts.items,
            .grounding = if (lifts.items.len == 0) null else (try graph.symbolic()).grounding,
            .distinct = distinct,
        };
    }

    /// Whether reduction `id` reads its input once, folding it by hash
    /// (`Reduce.hashable`), rather than once per aggregate.
    fn hashedReduce(graph: *const Graph, id: Plan.OpId) bool {
        const program = graph.options.program orelse return false;
        const logical = graph.plan.get(id);
        const definition = logical.data.reduce;
        return Reduce.hashable(definition, logical.columns, program.properties.operators[definition.input]);
    }

    /// The domain anchoring empty groups, which binds every group variable
    /// (the planner sets it only then).
    fn reduceDomain(graph: *Graph, definition: Plan.Operator.Reduce) Error!?Reduce.Domain {
        if (definition.groups.len == 0) return null;
        const id = definition.domain orelse return null;
        const columns = (try graph.domainColumns(definition, id)).?;
        return .{ .input = try graph.open(id), .columns = columns };
    }

    /// The column of operator `id` holding each group, if it binds them all.
    fn domainColumns(graph: *Graph, definition: Plan.Operator.Reduce, id: Plan.OpId) Error!?[]const u32 {
        const input = graph.plan.get(definition.input).columns;
        const domain = graph.plan.get(id).columns;
        const columns = try graph.arena.allocator().alloc(u32, definition.groups.len);
        for (definition.groups, columns) |group, *column| {
            column.* = for (domain, 0..) |candidate, j| {
                if (candidate.variable == input[group].variable) break @intCast(j);
            } else return null;
        }
        return columns;
    }

    fn guardIndex(columns: []const Plan.Column) ?u32 {
        if (columns.len == 0 or columns[columns.len - 1].variable != guard_variable) return null;
        return @intCast(columns.len - 1);
    }

    fn ordering(graph: *Graph, node: *Operator) Allocator.Error![]const u32 {
        const a = graph.arena.allocator();
        var keys: std.ArrayList(u32) = .empty;
        switch (node.data) {
            .scan => |scan| switch (scan.source) {
                .relation => |source| {
                    if (!source.relation.sorted_unique) return &.{};
                    for (source.arguments) |arg| if (arg == .column and std.mem.indexOfScalar(u32, keys.items, arg.column) == null) {
                        try keys.append(a, arg.column);
                    };
                },
                .disk => |source| {
                    for (source.arguments) |arg| if (arg == .column and std.mem.indexOfScalar(u32, keys.items, arg.column) == null) {
                        try keys.append(a, arg.column);
                    };
                },
                .range, .unit, .empty => for (0..node.columns.len) |i| {
                    try keys.append(a, @intCast(i));
                },
                .literals => {},
            },
            .filter => |f| return f.input.ordering,
            .select => |f| return f.input.ordering,
            .guard => |g| return g.input.ordering,
            .decisions => |d| for (0..d.definition.key_count) |i| {
                try keys.append(a, @intCast(i));
            },
            .extend => |e| return e.input.ordering,
            .anti_join => |j| return j.join.left.ordering,
            .negation => |n| return n.left.ordering,
            .join => |j| {
                // A dropped column ends the ordered prefix.
                for (j.left.ordering) |key| {
                    if (j.probe_output[key] == std.math.maxInt(u32)) break;
                    try keys.append(a, j.probe_output[key]);
                }
            },
            .leapfrog => |join| return join.ordering,
            .project => |p| {
                // A deduplicating sort orders its rows by every column, in
                // output order, whatever order its input had.
                if (p.distinct != null) {
                    for (0..node.columns.len) |i| try keys.append(a, @intCast(i));
                    return keys.items;
                }
                for (p.input.ordering) |key| {
                    const dest = std.mem.indexOfScalar(u32, p.indices, key) orelse break;
                    try keys.append(a, @intCast(dest));
                }
            },
            .reduce => |r| for (0..r.definition.groups.len) |i| {
                try keys.append(a, @intCast(i));
            },
            .union_set => {},
        }
        return keys.items;
    }

    const JoinOptions = struct {
        anti: bool = false,
        /// Probe the left side, build the right one, whatever their sizes.
        keep_sides: bool = false,
    };

    /// `not r(...)` plans as `anti_join(L, join(L, scan r))`, correlated
    /// with its left side `L`. Opened as planned, `L` is opened twice, so a
    /// conjunction of n negations opens 2^n operators. When the join only
    /// tests for a matching row of a scan (it keeps no column of the scan,
    /// and the anti-join compares every column of `L`), `anti_join(L, scan
    /// r)` on the join's keys means the same and opens `L` once. A scan
    /// reaches no partial operation, so evaluating it uncorrelated changes
    /// no undefined report.
    fn uncorrelated(graph: *const Graph, anti: Plan.Operator.AntiJoin) ?struct { relation: Plan.OpId, keys: []const Plan.Key } {
        const right = graph.plan.get(anti.right);
        if (right.guarded or right.data != .join) return null;
        const join = right.data.join;
        if (join.left != anti.left or join.right_columns.len != 0 or join.provisional != null or join.partial_keys) return null;
        const scan = graph.plan.get(join.right);
        if (scan.guarded or scan.data != .scan) return null;
        const width = graph.plan.get(anti.left).columns.len;
        if (anti.keys.len != width) return null;
        for (anti.keys, 0..) |key, i| if (key.left != i or key.right != i) return null;
        return .{ .relation = join.right, .keys = join.keys };
    }

    fn openJoin(graph: *Graph, left: Plan.OpId, right: Plan.OpId, keys: []const Plan.Key, right_columns: []const u32, columns: []const Plan.Column, options: JoinOptions) Error!*Join {
        _ = right_columns;
        return graph.joinOperators(try graph.open(left), try graph.open(right), keys, columns, options);
    }

    /// Leaves of a chain of unguarded inner joins rooted at `id`.
    fn joinLeaves(graph: *Graph, root: Plan.OpId, id: Plan.OpId, leaves: *std.ArrayList(Plan.OpId)) Allocator.Error!void {
        const op = graph.plan.get(id);
        // A provisional join decides on its own left side, so it stays whole.
        if (op.data == .join and !op.guarded and op.data.join.provisional == null and !op.data.join.partial_keys and (id == root or !graph.shares(id))) {
            try graph.joinLeaves(root, op.data.join.left, leaves);
            try graph.joinLeaves(root, op.data.join.right, leaves);
        } else try leaves.append(graph.arena.allocator(), id);
    }

    /// A chain of natural inner joins in a greedy order: the smallest input
    /// first, then repeatedly the smallest input sharing a variable with what
    /// is joined so far, so no Cartesian product is formed unless the chain
    /// has one. The planner's order (as written) can multiply unrelated
    /// inputs first; joins of shared variables are associative and
    /// commutative, and a final projection restores the column order.
    fn openJoinChain(graph: *Graph, id: Plan.OpId, columns: []const Plan.Column) Error!?*Operator {
        const a = graph.arena.allocator();
        var leaf_ids: std.ArrayList(Plan.OpId) = .empty;
        try graph.joinLeaves(id, id, &leaf_ids);
        if (leaf_ids.items.len < 3) return null;
        const leaves = try a.alloc(*Operator, leaf_ids.items.len);
        for (leaves, leaf_ids.items) |*leaf, leaf_id| {
            leaf.* = try graph.open(leaf_id);
            if (graph.plan.get(leaf_id).guarded) return null;
        }
        const used = try a.alloc(bool, leaves.len);
        @memset(used, false);
        const bound = struct {
            fn bound(op: *const Operator) u64 {
                return op.rowBound() orelse std.math.maxInt(u64);
            }
        }.bound;
        var start: usize = 0;
        for (leaves, 0..) |leaf, i| if (bound(leaf) < bound(leaves[start])) {
            start = i;
        };
        used[start] = true;
        var current = leaves[start];
        for (1..leaves.len) |_| {
            var pick: ?usize = null;
            var connected_pick = false;
            for (leaves, used, 0..) |leaf, taken, i| {
                if (taken) continue;
                const connected = sharesVariable(current.columns, leaf.columns);
                const better = if (pick) |p| (connected and !connected_pick) or (connected == connected_pick and bound(leaf) < bound(leaves[p])) else true;
                if (better) {
                    pick = i;
                    connected_pick = connected;
                }
            }
            const chosen = leaves[pick.?];
            used[pick.?] = true;
            var keys: std.ArrayList(Plan.Key) = .empty;
            var joined: std.ArrayList(Plan.Column) = .empty;
            try joined.appendSlice(a, current.columns);
            for (chosen.columns, 0..) |column, i| {
                if (position(current.columns, column.variable)) |left| {
                    try keys.append(a, .{ .left = left, .right = @intCast(i) });
                } else try joined.append(a, column);
            }
            const node = try a.create(Operator);
            node.* = .{ .columns = joined.items, .data = try graph.innerJoin(current, chosen, keys.items, joined.items) };
            node.ordering = try graph.ordering(node);
            current = node;
        }
        const indices = try a.alloc(u32, columns.len);
        for (indices, columns) |*index, column| index.* = position(current.columns, column.variable) orelse unreachable;
        const node = try a.create(Operator);
        node.* = .{ .columns = columns, .data = .{ .project = .{ .input = current, .indices = indices, .views = try a.alloc(Relation.ColumnSlice, columns.len), .lifts = &.{}, .grounding = null } } };
        node.ordering = try graph.ordering(node);
        return node;
    }

    fn sharesVariable(left: []const Plan.Column, right: []const Plan.Column) bool {
        for (right) |column| if (position(left, column.variable) != null) return true;
        return false;
    }

    fn position(columns: []const Plan.Column, variable: Plan.VariableId) ?u32 {
        for (columns, 0..) |column, i| if (column.variable == variable) return @intCast(i);
        return null;
    }

    fn fusesFilters(graph: *const Graph) bool {
        const program = graph.options.program orelse return false;
        return program.optimized;
    }

    /// A chain of concrete filters (`id` and the filters below it) as one
    /// operator: one mask and one gather per batch. Over a scan of a stored
    /// relation or a disk table, the predicates join the scan's own matching,
    /// so its rows are gathered once.
    fn openFilters(graph: *Graph, id: Plan.OpId, physical: []const Plan.Column) Error!*Operator {
        const a = graph.arena.allocator();
        var predicates: std.ArrayList(Plan.Operator.Filter) = .empty;
        var bottom = id;
        while (true) {
            const op = graph.plan.get(bottom);
            if (op.data != .filter or graph.recipeGuard(bottom) or (bottom != id and graph.shares(bottom))) break;
            // Filters keep their input's columns, so positions agree.
            assert(op.columns.len == physical.len - @intFromBool(op.guarded));
            try predicates.append(a, op.data.filter);
            bottom = op.data.filter.input;
        }
        assert(bottom != id);
        return graph.withPredicates(try graph.open(bottom), predicates.items);
    }

    /// `input` restricted by `predicates` (on its columns): fused into a scan
    /// of stored rows, else one filter operator.
    fn withPredicates(graph: *Graph, input: *Operator, predicates: []const Plan.Operator.Filter) Error!*Operator {
        const a = graph.arena.allocator();
        if (predicates.len == 0) return input;
        if (graph.fusesFilters() and input.data == .scan and (input.data.scan.source == .relation or input.data.scan.source == .disk)) {
            const scan = &input.data.scan;
            const fused = try a.alloc(Plan.Operator.Filter, scan.predicates.len + predicates.len);
            @memcpy(fused[0..scan.predicates.len], scan.predicates);
            for (fused[scan.predicates.len..], predicates) |*dest, predicate| {
                dest.* = predicate;
                // Predicates read source columns.
                for ([_]*Plan.Scalar{ &dest.lhs, &dest.rhs }) |side| if (side.* == .column) {
                    side.* = .{ .column = @intCast(scan.mapping[side.column]) };
                };
            }
            scan.predicates = fused;
            return input;
        }
        const node = try a.create(Operator);
        node.* = .{ .columns = input.columns, .ordering = input.ordering, .data = .{ .filter = .{
            .input = input,
            .predicates = predicates,
            .output = try graph.buffer(input.columns),
            .mask = try a.alloc(bool, graph.options.batch_size),
            .selected = try a.alloc(usize, graph.options.batch_size),
        } } };
        return node;
    }

    fn ordersJoins(graph: *const Graph) bool {
        const program = graph.options.program orelse return false;
        return program.optimized;
    }

    /// Whether operator `id` belongs to a join region (`openRegion`): an
    /// unguarded inner join (not provisional), concrete filter, or projection
    /// that only selects columns.
    fn regionMember(graph: *const Graph, id: Plan.OpId) bool {
        const op = graph.plan.get(id);
        if (op.guarded) return false;
        return switch (op.data) {
            .join => |join| join.provisional == null and !join.partial_keys,
            .filter => !graph.recipeGuard(id),
            .project => |project| blk: {
                // A distinct projection removes repeated rows, which readers
                // above it rely on (`Properties.Facts.distinct`); a region
                // reordered through it would repeat each row once per
                // dropped binding.
                if (project.unguard) break :blk false;
                if (project.distinct) {
                    // Dropping an existential witness that is functionally
                    // determined by the remaining columns removes no rows.
                    // Keep both sides in the region so a later selective
                    // scan can connect otherwise independent inputs.
                    const program = graph.options.program orelse break :blk false;
                    if (!Properties.distinctOn(program.properties.operators[project.input], project.indices)) break :blk false;
                }
                const input = graph.plan.get(project.input).columns;
                for (project.indices, op.columns) |index, column| {
                    if (column.symbolic != input[index].symbolic) break :blk false;
                }
                break :blk true;
            },
            else => false,
        };
    }

    /// A filter of a region, on variables rather than column positions.
    const Term = union(enum) { variable: Plan.VariableId, constant: types.Value };
    const RegionFilter = struct {
        op: Plan.Comparison,
        lhs: Term,
        rhs: Term,
        applied: bool = false,

        fn variables(filter: *const RegionFilter, out: *[2]Plan.VariableId) []const Plan.VariableId {
            var count: usize = 0;
            for ([_]Term{ filter.lhs, filter.rhs }) |term| if (term == .variable) {
                if (count == 1 and out[0] == term.variable) continue;
                out[count] = term.variable;
                count += 1;
            };
            return out[0..count];
        }
    };
    /// The members of a region found below its root, all scratch-owned.
    const Region = struct {
        root: Plan.OpId,
        leaves: std.ArrayList(Plan.OpId) = .empty,
        filters: std.ArrayList(RegionFilter) = .empty,
        /// Variables a projection drops, with the leaves below it.
        drops: std.ArrayList(struct { variables: []const Plan.VariableId, start: usize, end: usize }) = .empty,
        valid: bool = true,
    };

    fn collect(graph: *Graph, a: Allocator, id: Plan.OpId, region: *Region) Allocator.Error!void {
        if (!graph.regionMember(id) or (id != region.root and graph.shares(id))) return region.leaves.append(a, id);
        const op = graph.plan.get(id);
        switch (op.data) {
            .join => |join| {
                // Plans join naturally: a key pairs one variable's columns.
                const left = graph.plan.get(join.left).columns;
                const right = graph.plan.get(join.right).columns;
                for (join.keys) |key| if (left[key.left].variable != right[key.right].variable) {
                    region.valid = false;
                };
                try graph.collect(a, join.left, region);
                try graph.collect(a, join.right, region);
            },
            .filter => |filter| {
                try graph.collect(a, filter.input, region);
                const input = graph.plan.get(filter.input).columns;
                const term = struct {
                    fn term(columns: []const Plan.Column, scalar: Plan.Scalar) Term {
                        return switch (scalar) {
                            .column => |index| .{ .variable = columns[index].variable },
                            .constant => |value| .{ .constant = value },
                        };
                    }
                }.term;
                try region.filters.append(a, .{ .op = filter.op, .lhs = term(input, filter.lhs), .rhs = term(input, filter.rhs) });
            },
            .project => |project| {
                const start = region.leaves.items.len;
                try graph.collect(a, project.input, region);
                var dropped: std.ArrayList(Plan.VariableId) = .empty;
                for (graph.plan.get(project.input).columns) |column| {
                    if (position(op.columns, column.variable) == null) try dropped.append(a, column.variable);
                }
                try region.drops.append(a, .{ .variables = dropped.items, .start = start, .end = region.leaves.items.len });
            },
            else => unreachable,
        }
    }

    /// Opens the join region rooted at `id` (its operators per
    /// `regionMember`; the first non-member below each is a leaf) in a
    /// cost-based order (`join_order`), when it has two leaves or more.
    /// Filters run where their variables are first bound, `x = y` across
    /// two leaves becomes a join key, joins keep only the columns read later,
    /// and a final projection restores the root's columns. Null (open
    /// normally) when the region has one leaf or a projection drops a
    /// variable another leaf binds, which reordering would join.
    ///
    /// Reordering preserves the rows: natural inner joins and concrete
    /// filters commute; streams are bags whose sinks deduplicate. Partial
    /// operations are never members, so rows reaching one are unchanged.
    fn openRegion(graph: *Graph, id: Plan.OpId, physical: []const Plan.Column) Error!?*Operator {
        const a = graph.arena.allocator();
        var scratch_state = std.heap.ArenaAllocator.init(graph.gpa);
        defer scratch_state.deinit();
        const scratch = scratch_state.allocator();
        var region: Region = .{ .root = id };
        try graph.collect(scratch, id, &region);
        if (!region.valid or region.leaves.items.len < 2) return null;
        for (region.drops.items) |drop| for (region.leaves.items, 0..) |leaf, i| {
            if (i >= drop.start and i < drop.end) continue;
            for (graph.plan.get(leaf).columns) |column| {
                if (std.mem.indexOfScalar(Plan.VariableId, drop.variables, column.variable) != null) return null;
            }
        };
        const opened = try a.alloc(*Operator, region.leaves.items.len);
        for (opened, region.leaves.items) |*leaf, leaf_id| leaf.* = try graph.open(leaf_id);
        const stats = try scratch.alloc(join_order.Leaf, opened.len);
        for (stats, opened, region.leaves.items) |*stat, leaf, leaf_id| stat.* = try graph.leafStats(scratch, leaf, leaf_id);
        const predicates = try scratch.alloc(join_order.Predicate, region.filters.items.len);
        for (predicates, region.filters.items) |*predicate, *filter| {
            const pair = try scratch.create([2]Plan.VariableId);
            const variables = filter.variables(pair);
            predicate.* = .{ .variables = variables, .selectivity = selectivity(filter, stats), .equates = filter.op == .equal and variables.len == 2 };
        }
        const order = try join_order.order(scratch, stats, predicates);
        const filters = region.filters.items;

        var current = try graph.filtered(opened[order[0]], filters);
        for (order[1..], 1..) |leaf_index, step| {
            const leaf = try graph.filtered(opened[leaf_index], filters);
            var keys: std.ArrayList(Plan.Key) = .empty;
            for (leaf.columns, 0..) |column, i| {
                if (position(current.columns, column.variable)) |left| try keys.append(a, .{ .left = left, .right = @intCast(i) });
            }
            // `x = y` with one side on each input: a join key.
            for (filters) |*filter| {
                if (filter.applied or filter.op != .equal or filter.lhs != .variable or filter.rhs != .variable) continue;
                for ([_][2]Plan.VariableId{ .{ filter.lhs.variable, filter.rhs.variable }, .{ filter.rhs.variable, filter.lhs.variable } }) |pair| {
                    const left = position(current.columns, pair[0]) orelse continue;
                    const right = position(leaf.columns, pair[1]) orelse continue;
                    if (!keyable(current.columns[left], leaf.columns[right])) continue;
                    try keys.append(a, .{ .left = left, .right = right });
                    filter.applied = true;
                    break;
                }
            }
            const later = order[step + 1 ..];
            var joined: std.ArrayList(Plan.Column) = .empty;
            for (current.columns) |column| {
                if (needed(column.variable, physical, filters, opened, later)) try joined.append(a, column);
            }
            for (leaf.columns) |column| {
                if (position(current.columns, column.variable) != null) continue;
                if (needed(column.variable, physical, filters, opened, later)) try joined.append(a, column);
            }
            const node = try a.create(Operator);
            node.* = .{ .columns = joined.items, .data = try graph.innerJoin(current, leaf, keys.items, joined.items) };
            node.ordering = try graph.ordering(node);
            current = try graph.filtered(node, filters);
        }
        for (filters) |filter| assert(filter.applied);
        const indices = try a.alloc(u32, physical.len);
        for (indices, physical) |*index, column| index.* = position(current.columns, column.variable) orelse unreachable;
        const node = try a.create(Operator);
        node.* = .{ .columns = physical, .data = .{ .project = .{ .input = current, .indices = indices, .views = try a.alloc(Relation.ColumnSlice, physical.len), .lifts = &.{}, .grounding = null } } };
        node.ordering = try graph.ordering(node);
        return node;
    }

    /// Whether variable `variable` is read after a join step: by the root,
    /// a pending filter, or a leaf joined later.
    fn needed(variable: Plan.VariableId, root: []const Plan.Column, filters: []const RegionFilter, leaves: []const *Operator, later: []const u32) bool {
        if (position(root, variable) != null) return true;
        for (filters) |*filter| {
            if (filter.applied) continue;
            var pair: [2]Plan.VariableId = undefined;
            if (std.mem.indexOfScalar(Plan.VariableId, filter.variables(&pair), variable) != null) return true;
        }
        for (later) |leaf| if (position(leaves[leaf].columns, variable) != null) return true;
        return false;
    }

    /// Whether equal values of two columns hash alike: the same physical
    /// type, concrete, and not a float (zero and negative zero are equal).
    fn keyable(left: Plan.Column, right: Plan.Column) bool {
        return left.type == right.type and !left.type.isFloat() and !left.symbolic and !right.symbolic;
    }

    /// `input` with every pending filter whose variables it binds.
    fn filtered(graph: *Graph, input: *Operator, filters: []RegionFilter) Error!*Operator {
        const a = graph.arena.allocator();
        var predicates: std.ArrayList(Plan.Operator.Filter) = .empty;
        for (filters) |*filter| {
            if (filter.applied) continue;
            const scalar = struct {
                fn scalar(columns: []const Plan.Column, term: Term) ?Plan.Scalar {
                    return switch (term) {
                        .variable => |variable| .{ .column = position(columns, variable) orelse return null },
                        .constant => |value| .{ .constant = value },
                    };
                }
            }.scalar;
            const lhs = scalar(input.columns, filter.lhs) orelse continue;
            const rhs = scalar(input.columns, filter.rhs) orelse continue;
            filter.applied = true;
            try predicates.append(a, .{ .input = 0, .op = filter.op, .lhs = lhs, .rhs = rhs });
        }
        if (graph.fusesFilters()) return graph.withPredicates(input, predicates.items);
        var current = input;
        for (predicates.items) |predicate| current = try graph.withPredicates(current, try a.dupe(Plan.Operator.Filter, &.{predicate}));
        return current;
    }

    /// Trace a data column through a derived leaf to its stored domain.
    /// In a defaulted lookup the two arms usually carry the same keys;
    /// using the row count as the distinct count for e.g. period would
    /// make a many-to-many join look like a point lookup. Bound the walk
    /// because the input graph can share subexpressions.
    fn domainDistinct(graph: *Graph, scratch: Allocator, id: Plan.OpId, col: usize, budget: *usize) Allocator.Error!?f64 {
        if (budget.* == 0) return null;
        budget.* -= 1;
        switch (graph.plan.get(id).data) {
            .scan => |scan| {
                if (scan.source != .relation) return null;
                for (scan.arguments, 0..) |arg, i| {
                    if (arg == .column and arg.column == col)
                        return try join_order.sampleDistinct(scratch, &graph.state.relations[scan.source.relation], i);
                }
                return null;
            },
            .project => |p| return graph.domainDistinct(scratch, p.input, p.indices[col], budget),
            inline .filter, .select, .extend => |op| {
                if (col >= graph.plan.get(op.input).columns.len) return null;
                return graph.domainDistinct(scratch, op.input, col, budget);
            },
            .anti_join => |j| return graph.domainDistinct(scratch, j.left, col, budget),
            .join => |j| {
                const width = graph.plan.get(j.left).columns.len;
                if (col < width) return graph.domainDistinct(scratch, j.left, col, budget);
                return graph.domainDistinct(scratch, j.right, j.right_columns[col - width], budget);
            },
            .union_set => |u| {
                const left = try graph.domainDistinct(scratch, u.left, col, budget) orelse return null;
                const right = try graph.domainDistinct(scratch, u.right, col, budget) orelse return null;
                return @max(left, right);
            },
            .reduce => |r| {
                if (col >= r.groups.len) return null;
                return graph.domainDistinct(scratch, r.input, r.groups[col], budget);
            },
            else => return null,
        }
    }

    /// Estimated rows of an opened leaf and distinct values per variable:
    /// sampled from a stored relation it scans, else its row bound (capped
    /// by the planner's value bounds).
    fn leafStats(graph: *Graph, scratch: Allocator, leaf: *const Operator, id: Plan.OpId) Allocator.Error!join_order.Leaf {
        const variables = try scratch.alloc(Plan.VariableId, leaf.columns.len);
        const distinct = try scratch.alloc(f64, leaf.columns.len);
        for (variables, leaf.columns) |*variable, column| variable.* = column.variable;
        if (leaf.data == .scan and leaf.data.scan.source == .relation) {
            const scan = &leaf.data.scan;
            const relation = scan.source.relation.relation;
            var rows: f64 = @floatFromInt(scan.end - scan.position);
            for (scan.source.relation.arguments, 0..) |argument, col| switch (argument) {
                .constant => rows /= @max(try join_order.sampleDistinct(scratch, relation, col), 1),
                .column => |out| if (scan.mapping[out] != col) {
                    rows /= @max(try join_order.sampleDistinct(scratch, relation, col), 1);
                },
            };
            for (distinct, 0..) |*d, out| d.* = @min(rows, try join_order.sampleDistinct(scratch, relation, scan.mapping[out]));
            return .{ .rows = rows, .variables = variables, .distinct = distinct };
        }
        const rows: f64 = if (leaf.rowBound()) |bound| @floatFromInt(bound) else 10_000;
        const facts: []const ?Properties.Bounds = if (graph.options.program) |program| program.properties.operators[id].bounds else &.{};
        for (distinct, 0..) |*d, col| {
            var budget: usize = 32;
            d.* = @min(rows, try graph.domainDistinct(scratch, id, col, &budget) orelse rows);
            if (col >= facts.len) continue;
            const range = facts[col] orelse continue;
            const integral = range.min.ty().isInteger() and range.max.ty() == range.min.ty();
            const width: ?f64 = if (integral) range.max.toF64().? - range.min.toF64().? + 1 else null;
            if (width) |w| d.* = @min(d.*, @max(w, 1));
        }
        return .{ .rows = rows, .variables = variables, .distinct = distinct };
    }

    /// Estimated fraction of rows a filter keeps.
    fn selectivity(filter: *const RegionFilter, stats: []const join_order.Leaf) f64 {
        return switch (filter.op) {
            .equal => blk: {
                var distinct: f64 = 10;
                for ([_]Term{ filter.lhs, filter.rhs }) |term| if (term == .variable) for (stats) |stat| {
                    const i = std.mem.indexOfScalar(Plan.VariableId, stat.variables, term.variable) orelse continue;
                    distinct = @max(distinct, stat.distinct[i]);
                };
                break :blk 1 / distinct;
            },
            .not_equal => 0.9,
            else => 1.0 / 3.0,
        };
    }

    fn seeksJoins(graph: *const Graph) bool {
        const program = graph.options.program orelse return false;
        return program.optimized;
    }

    /// An inner join of two opened operators on `keys`: a leapfrog join when
    /// both sides are stored in key order, else a hash join.
    fn innerJoin(graph: *Graph, left: *Operator, right: *Operator, keys: []const Plan.Key, columns: []const Plan.Column) Error!@FieldType(Operator, "data") {
        if (try graph.openLeapfrog(left, right, keys, columns)) |leapfrog| return .{ .leapfrog = leapfrog };
        return .{ .join = try graph.joinOperators(left, right, keys, columns, .{}) };
    }

    /// The rows of a stored relation an operator passes on unchanged but for
    /// the choice and order of columns: `source[i]` is the relation's column
    /// behind the operator's column `i`.
    const Seekable = struct { relation: *const Relation, start: usize, end: usize, source: []const u32 };

    /// `op` as a `Seekable`: a scan of a sorted stored relation without
    /// constants, repeated variables, predicates or a guard, or a projection
    /// of one. `source` lives in the arena.
    fn seekable(graph: *Graph, op: *const Operator) Allocator.Error!?Seekable {
        const a = graph.arena.allocator();
        if (guardIndex(op.columns) != null) return null;
        switch (op.data) {
            .scan => |*scan| {
                if (scan.source != .relation or scan.predicates.len != 0) return null;
                const stored = scan.source.relation;
                if (!stored.relation.sorted_unique or stored.arguments.len != stored.relation.schema.len) return null;
                for (stored.arguments, 0..) |argument, column| {
                    if (argument != .column or scan.mapping[argument.column] != column) return null;
                }
                const source = try a.alloc(u32, op.columns.len);
                for (source, scan.mapping) |*dest, column| {
                    if (column >= stored.arguments.len) return null;
                    dest.* = @intCast(column);
                }
                return .{ .relation = stored.relation, .start = @intCast(scan.position), .end = @intCast(scan.end), .source = source };
            },
            .project => |project| {
                // Seeking the stored rows directly would bypass the sort
                // that removes repeats of the projected columns.
                if (project.distinct != null or project.lifts.len != 0) return null;
                const input = (try graph.seekable(project.input)) orelse return null;
                const source = try a.alloc(u32, op.columns.len);
                for (source, project.indices) |*dest, index| dest.* = input.source[index];
                return .{ .relation = input.relation, .start = input.start, .end = input.end, .source = source };
            },
            else => return null,
        }
    }

    /// The leapfrog join of `left` and `right` on `keys` producing `columns`,
    /// when it applies (`leapfrog_joins`); null for a hash join.
    ///
    /// Each side must be ordered by the keys, and the keys must have the
    /// same rank (position in that order) on both. A side is
    /// - a stored relation in key order (`seekable`) whose leading columns
    ///   are exactly the keys: an input the join seeks;
    /// - a leapfrog join on the same key ranks: its inputs join this one,
    ///   which replaces that operator (it must not be read otherwise);
    /// - any other operator whose stream is ordered by the keys
    ///   (`Operator.ordering`): the join's driver, or, when the join already
    ///   has one, an input buffered on first use. Of two streams, the one
    ///   with the larger row bound drives.
    fn openLeapfrog(graph: *Graph, left: *Operator, right: *Operator, keys: []const Plan.Key, columns: []const Plan.Column) Error!?*Leapfrog {
        if (!graph.seeksJoins() or keys.len == 0 or guardIndex(columns) != null) return null;
        if (guardIndex(left.columns) != null or guardIndex(right.columns) != null) return null;
        if (left.data == .leapfrog and right.data == .leapfrog) return null;
        const a = graph.arena.allocator();
        const width: u32 = @intCast(keys.len);
        const sides = [2]*Operator{ left, right };
        const stored = [2]?Seekable{ try graph.seekable(left), try graph.seekable(right) };

        // Rank of every key, the same on both sides; together 0..width.
        const ranks = try a.alloc(u32, keys.len);
        const seen = try a.alloc(bool, keys.len);
        @memset(seen, false);
        for (keys, ranks) |key, *rank| {
            const positions = [2]u32{ key.left, key.right };
            var both: [2]u32 = undefined;
            for (sides, stored, positions, &both) |side, rows, column, *dest| {
                dest.* = if (side.data == .leapfrog)
                    side.data.leapfrog.keyRank(side.columns[column].variable) orelse return null
                else if (rows) |relation|
                    relation.source[column]
                else
                    @intCast(std.mem.indexOfScalar(u32, side.ordering[0..@min(width, side.ordering.len)], column) orelse return null);
            }
            if (both[0] != both[1] or both[0] >= width or seen[both[0]]) return null;
            rank.* = both[0];
            seen[rank.*] = true;
        }

        // A leapfrog join first, so a stream after it is buffered; of two
        // streams, the larger first, so it drives.
        var first: usize = 0;
        if (right.data == .leapfrog) {
            first = 1;
        } else if (left.data != .leapfrog and stored[0] == null and stored[1] == null) {
            const bounds = [2]u64{ left.rowBound() orelse std.math.maxInt(u64), right.rowBound() orelse std.math.maxInt(u64) };
            if (bounds[1] > bounds[0]) first = 1;
        }
        var inputs: std.ArrayList(Leapfrog.Input) = .empty;
        var driver: ?Leapfrog.Stream = null;
        for ([2]usize{ first, 1 - first }) |index| {
            const side = sides[index];
            const side_columns = try a.alloc(u32, width);
            for (keys, ranks) |key, rank| side_columns[rank] = if (index == 0) key.left else key.right;
            if (side.data == .leapfrog) {
                const base = side.data.leapfrog;
                if (base.key_width != width) return null;
                try inputs.ensureUnusedCapacity(a, base.cursors.len + 1);
                for (base.cursors) |cursor| inputs.appendAssumeCapacity(cursor.input);
                if (base.driver) |stream| driver = .{ .operator = stream.operator, .ranks = stream.ranks, .ordering = &.{} };
                continue;
            }
            try inputs.ensureUnusedCapacity(a, 1);
            const variables = try a.alloc(?Plan.VariableId, if (stored[index]) |rows| rows.relation.schema.len else side.columns.len);
            @memset(variables, null);
            if (stored[index]) |rows| {
                for (rows.source, side.columns) |source, column| variables[source] = column.variable;
                const identity = try a.alloc(u32, width);
                for (identity, 0..) |*column, rank| column.* = @intCast(rank);
                inputs.appendAssumeCapacity(.{ .relation = rows.relation, .start = rows.start, .end = rows.end, .ranks = identity, .variables = variables });
            } else if (driver == null) {
                driver = .{ .operator = side, .ranks = side_columns, .ordering = &.{} };
            } else {
                for (variables, side.columns) |*variable, column| variable.* = column.variable;
                const relation = try graph.bufferedRelation(side.columns);
                inputs.appendAssumeCapacity(.{ .relation = relation, .start = 0, .end = 0, .ranks = side_columns, .variables = variables, .buffer = .{ .operator = side, .relation = relation } });
            }
        }
        assert(inputs.items.len >= 1);
        // Key types agree across the inputs and the driver.
        const anchor = inputs.items[0];
        for (inputs.items[1..]) |input| for (input.ranks, anchor.ranks) |column, reference| {
            if (input.relation.schema[column] != anchor.relation.schema[reference]) return null;
        };
        if (driver) |stream| for (stream.ranks, anchor.ranks) |column, reference| {
            if (stream.operator.columns[column].type != anchor.relation.schema[reference]) return null;
        };

        const outputs = try a.alloc(Leapfrog.Output, columns.len);
        for (columns, outputs) |column, *dest| {
            dest.* = found: {
                for (inputs.items, 0..) |input, cursor| {
                    const source = std.mem.indexOfScalar(?Plan.VariableId, input.variables, column.variable) orelse continue;
                    if (input.relation.schema[source] != column.type) return null;
                    break :found .{ .cursor = @intCast(cursor), .column = @intCast(source) };
                }
                const stream = driver orelse return null;
                const source = position(stream.operator.columns, column.variable) orelse return null;
                if (stream.operator.columns[source].type != column.type) return null;
                break :found .{ .cursor = Leapfrog.from_driver, .column = source };
            };
        }
        // The driver's order after the key, as far as the output keeps it.
        if (driver) |*stream| {
            var order: std.ArrayList(u32) = try .initCapacity(a, stream.operator.ordering.len);
            for (stream.operator.ordering[width..]) |column| {
                const index = for (outputs, 0..) |output, i| {
                    if (output.cursor == Leapfrog.from_driver and output.column == column) break i;
                } else break;
                order.appendAssumeCapacity(@intCast(index));
            }
            stream.ordering = order.items;
        }
        const join = try a.create(Leapfrog);
        join.* = try .init(a, inputs.items, driver, width, outputs, try graph.schema(columns), graph.options.batch_size);
        return join;
    }

    /// The join of two opened operators on `keys` (left/right positions).
    fn joinOperators(graph: *Graph, logical_left: *Operator, logical_right: *Operator, keys: []const Plan.Key, columns: []const Plan.Column, options: JoinOptions) Error!*Join {
        const a = graph.arena.allocator();
        const anti = options.anti;
        // Bounds are sufficient to recognize a small filtered input versus a
        // large stored relation.
        const swap = !anti and !options.keep_sides and logical_left.rowBound() != null and logical_right.rowBound() != null and
            logical_left.rowBound().? < logical_right.rowBound().?;
        const probe = if (swap) logical_right else logical_left;
        const build = if (swap) logical_left else logical_right;
        const physical_keys = try a.alloc(Plan.Key, keys.len);
        for (keys, physical_keys) |key, *dest| dest.* = if (swap) .{ .left = key.right, .right = key.left } else key;
        // The affine gate rejects joins on decision values; a correlated
        // anti-join matches the left row's own forms (`Affine.passesThrough`).
        for (physical_keys) |key| assert(anti or (!probe.columns[key.left].symbolic and !build.columns[key.right].symbolic));
        const output_columns = try a.alloc(Join.OutputColumn, columns.len);
        const probe_output = try a.alloc(u32, probe.columns.len);
        @memset(probe_output, std.math.maxInt(u32));
        for (columns, output_columns, 0..) |col, *dest, out| {
            // An inner join conjoins both sides' guards (anti joins keep left's).
            if (col.variable == guard_variable and !anti) {
                dest.* = .{ .guard = .{ .probe = guardIndex(probe.columns), .build = guardIndex(build.columns) } };
                continue;
            }
            const found = for (probe.columns, 0..) |p, i| {
                if (p.variable == col.variable) {
                    dest.* = .{ .probe = @intCast(i) };
                    probe_output[i] = @intCast(out);
                    break true;
                }
            } else false;
            if (!found) for (build.columns, 0..) |b, i| {
                if (b.variable == col.variable) {
                    dest.* = .{ .build = @intCast(i) };
                    break;
                }
            } else unreachable;
        }
        const join = try a.create(Join);
        join.* = .{
            .grounding = if (columns.len != 0 and columns[columns.len - 1].variable == guard_variable and !anti) (try graph.symbolic()).grounding else null,
            .left = probe,
            .right = build,
            .keys = physical_keys,
            .output_columns = output_columns,
            .probe_output = probe_output,
            .anti = anti,
            .output = try graph.buffer(columns),
            .right_schema = try graph.schema(build.columns),
            .descriptors = try a.alloc(Relation.ColumnSlice, build.columns.len),
            .left_keys = try a.alloc(u32, keys.len),
            .right_keys = try a.alloc(u32, keys.len),
            .hashes = try a.alloc(u64, graph.options.batch_size),
            .lrows = try a.alloc(usize, graph.options.batch_size),
            .rrows = try a.alloc(usize, graph.options.batch_size),
            .verified = try a.alloc(bool, graph.options.batch_size),
            .candidate_left = try a.alloc(usize, graph.options.batch_size),
            .candidate_right = try a.alloc(usize, graph.options.batch_size),
            .unmatched = try a.alloc(bool, graph.options.batch_size),
        };
        for (physical_keys, join.left_keys, join.right_keys) |key, *l, *r| {
            l.* = key.left;
            r.* = key.right;
        }
        try graph.joins.append(a, join);
        return join;
    }
};

/// Key columns a skip hint is passed down with (`Operator.skipBelow`).
const max_skip_keys = 8;

pub const Operator = struct {
    columns: []const Plan.Column,
    /// Ascending lexicographic prefix across the ENTIRE stream, including batch
    /// boundaries. This says nothing about uniqueness. Empty means unknown.
    ordering: []const u32 = &.{},
    data: union(enum) { scan: Scan, filter: Filter, select: Select, guard: *Guard, decisions: *Decisions, extend: Extend, project: Project, union_set: Union, join: *Join, leapfrog: *Leapfrog, anti_join: AntiJoin, negation: *Negation, reduce: *Reduce },

    pub fn sortedUnique(op: *const Operator) bool {
        return switch (op.data) {
            .reduce, .decisions => true,
            .scan => |scan| switch (scan.source) {
                .range, .unit, .empty => true,
                .relation => |source| scan.identity and source.relation.sorted_unique,
                .disk => scan.identity,
                .literals => |rows| rows.row_count <= 1,
            },
            .filter => |filter| filter.input.sortedUnique(),
            .select => |select| select.input.sortedUnique(),
            .extend => |extend| extend.input.sortedUnique(),
            else => false,
        };
    }

    pub fn exactRows(op: *const Operator) ?u64 {
        return switch (op.data) {
            .scan => |scan| switch (scan.source) {
                .range, .unit, .empty, .literals => scan.end - scan.position,
                .relation, .disk => if (scan.plain()) scan.end - scan.position else null,
            },
            .extend => |extend| extend.input.exactRows(),
            .project => |project| if (project.distinct != null) null else project.input.exactRows(),
            .guard => |guard| guard.input.exactRows(),
            else => null,
        };
    }

    /// Conservative cardinality bound used only for physical build selection.
    pub fn rowBound(op: *const Operator) ?u64 {
        if (op.exactRows()) |rows| return rows;
        return switch (op.data) {
            .scan => |s| s.end - s.position,
            .filter => |f| f.input.rowBound(),
            .select => |f| f.input.rowBound(),
            .project => |p| p.input.rowBound(),
            .extend => |e| e.input.rowBound(),
            .guard => |g| g.input.rowBound(),
            .anti_join => |j| j.join.left.rowBound(),
            .union_set => |u| if (u.left.rowBound()) |left| if (u.right.rowBound()) |right| left +| right else null else null,
            else => null,
        };
    }

    /// A hint from a consumer that ignores every row whose key is below key
    /// `row` of `target` (key columns by rank), where this stream is ordered
    /// by its columns `columns` (by rank): rows below it may be skipped, and
    /// are when a scan of a stored relation in key order is reached through
    /// filters and projections only. Operators that compute (and so may
    /// reach a partial operation) or hold rows end the hint, so they see
    /// every row as without it.
    pub fn skipBelow(op: *Operator, columns: []const u32, target: []const Relation.ColumnSlice, row: usize) void {
        assert(columns.len == target.len);
        switch (op.data) {
            .scan => |*scan| scan.skipBelow(columns, target, row),
            .filter => |filter| filter.input.skipBelow(columns, target, row),
            .select => |select| select.input.skipBelow(columns, target, row),
            .project => |project| {
                var mapped: [max_skip_keys]u32 = undefined;
                if (project.distinct != null or project.lifts.len != 0 or columns.len > mapped.len) return;
                for (mapped[0..columns.len], columns) |*dest, column| dest.* = project.indices[column];
                project.input.skipBelow(mapped[0..columns.len], target, row);
            },
            else => {},
        }
    }

    pub fn next(op: *Operator, graph: *Graph) Error!?Batch {
        if (progress.evaluation) |timer| timer.check(false);
        const status = progress.startTransient(@tagName(op.data), 0);
        defer status.end();
        switch (op.data) {
            inline else => |*data, tag| {
                const block = profile.beginBlock("eval.op." ++ @tagName(tag));
                defer profile.endBlock(block);
                return if (tag == .join or tag == .leapfrog or tag == .reduce or tag == .guard or tag == .decisions or tag == .negation) data.*.next(graph) else data.next(graph);
            },
        }
    }
};

pub const Scan = struct {
    pub const Source = union(enum) {
        unit,
        empty,
        range: Plan.Operator.Range,
        literals: Plan.Operator.Literals,
        relation: struct { relation: *const Relation, arguments: []const Plan.Scalar },
        disk: struct { cursor: *Relation.DiskIterator, arguments: []const Plan.Scalar },
    };
    source: Source,
    output: Buffer,
    mask: []bool,
    selected: []usize,
    descriptors: []Relation.ColumnSlice,
    mapping: []usize,
    position: u64 = 0,
    end: u64 = 0,
    identity: bool = false,
    /// Fused filters (`Graph.openFilters`), on source columns.
    predicates: []const Plan.Operator.Filter = &.{},

    /// `Operator.skipBelow`: when the key is the leading columns of a
    /// sorted stored relation, move to its first unread row not below the
    /// target. Constants and predicates on other columns filter as before.
    fn skipBelow(scan: *Scan, columns: []const u32, target: []const Relation.ColumnSlice, row: usize) void {
        if (scan.source != .relation or columns.len > max_skip_keys) return;
        const relation = scan.source.relation.relation;
        if (!relation.sorted_unique or relation.schema.len < columns.len) return;
        var keys: [max_skip_keys]Relation.ColumnSlice = undefined;
        for (columns, 0..) |column, rank| {
            if (scan.mapping[column] != rank) return;
            keys[rank] = relation.column(rank);
        }
        scan.position = Leapfrog.seekKeys(keys[0..columns.len], @intCast(scan.position), @intCast(scan.end), target, row);
    }

    /// Whether the scan passes its source's rows through unchanged.
    pub fn plain(scan: *const Scan) bool {
        return scan.identity and scan.predicates.len == 0;
    }

    fn sourceRows(scan: *const Scan) u64 {
        return switch (scan.source) {
            .empty => 0,
            .unit => 1,
            .literals => |rows| rows.row_count,
            .relation => |source| source.relation.row_count,
            .disk => |source| source.cursor.rows,
            .range => |range| switch (range.start) {
                inline .u8, .u32, .u64, .u128, .i32, .i64 => |start, tag| blk: {
                    const end = @field(range.end, @tagName(tag));
                    if (end <= start) break :blk 0;
                    // The difference of two values of a type fits its unsigned twin.
                    const Unsigned = @Int(.unsigned, @bitSizeOf(@TypeOf(start)));
                    break :blk @intCast(@as(Unsigned, @bitCast(end -% start)));
                },
                else => unreachable,
            },
        };
    }

    pub fn next(scan: *Scan, graph: *Graph) Error!?Batch {
        if (scan.position == scan.end) return null;
        switch (scan.source) {
            .empty => return null,
            .unit => {
                if (scan.position != 0) return null;
                scan.position = 1;
                return scan.output.batch(1);
            },
            .range => |range| {
                switch (range.start) {
                    inline .u8, .u32, .u64, .u128, .i32, .i64 => |start, tag| {
                        const remaining = scan.end - scan.position;
                        const count: usize = @intCast(@min(remaining, graph.options.batch_size));
                        const values = @constCast(@field(scan.output.columns[0], @tagName(tag)));
                        // Every produced value lies in [start, end), so the wrapping add is exact.
                        const T = @TypeOf(start);
                        const Unsigned = @Int(.unsigned, @bitSizeOf(T));
                        for (values[0..count], 0..) |*value, i| value.* = @bitCast(@as(Unsigned, @bitCast(start)) +% @as(Unsigned, @intCast(scan.position + i)));
                        scan.position += count;
                        return scan.output.batch(count);
                    },
                    else => unreachable,
                }
            },
            .literals => |rows| {
                const count = @min(scan.end - scan.position, graph.options.batch_size);
                for (scan.output.columns, 0..) |column, col| switch (column) {
                    .string_ids => unreachable,
                    inline else => |values| {
                        const T = @typeInfo(@TypeOf(values)).pointer.child;
                        for (@constCast(values[0..count]), 0..) |*value, row| value.* = kernels.constant(T, rows.values[@intCast((scan.position + row) * scan.output.columns.len + col)]);
                    },
                };
                scan.position += count;
                return scan.output.batch(count);
            },
            .relation, .disk => {
                const arguments = switch (scan.source) {
                    .relation => |s| s.arguments,
                    .disk => |s| s.arguments,
                    else => unreachable,
                };
                while (scan.position < scan.end) {
                    const end = scan.position + @min(scan.end - scan.position, graph.options.batch_size);
                    const batch = switch (scan.source) {
                        .relation => |s| s.relation.view(@intCast(scan.position), @intCast(end), scan.descriptors),
                        .disk => |s| blk: {
                            s.cursor.position = @intCast(scan.position);
                            s.cursor.batch_size = @intCast(end - scan.position);
                            break :blk (try s.cursor.next()).?;
                        },
                        else => unreachable,
                    };
                    scan.position += batch.row_count;
                    if (scan.plain()) return batch;
                    @memset(scan.mask[0..batch.row_count], true);
                    applyPredicates(scan.predicates, batch, scan.mask[0..batch.row_count]);
                    for (arguments, 0..) |arg, col| switch (arg) {
                        .constant => |value| kernels.applyComparison(.equal, .{ .column = batch.columns[col] }, .{ .constant = value }, scan.mask[0..batch.row_count]),
                        .column => |dest| if (scan.mapping[dest] != col) {
                            kernels.applyComparison(.equal, .{ .column = batch.columns[col] }, .{ .column = batch.columns[scan.mapping[dest]] }, scan.mask[0..batch.row_count]);
                        },
                    };
                    const count = kernels.selection(scan.mask[0..batch.row_count], scan.selected);
                    if (count == 0) continue;
                    for (scan.mapping, 0..) |col, dest| scan.output.gather(dest, batch.columns[col], scan.selected[0..count]);
                    return scan.output.batch(count);
                }
                return null;
            },
        }
    }
};

pub const Filter = struct {
    input: *Operator,
    /// Conjoined comparisons on the input's columns (`input` unused).
    predicates: []const Plan.Operator.Filter,
    output: Buffer,
    mask: []bool,
    selected: []usize,

    pub fn next(filter: *Filter, graph: *Graph) Error!?Batch {
        while (try filter.input.next(graph)) |batch| {
            @memset(filter.mask[0..batch.row_count], true);
            applyPredicates(filter.predicates, batch, filter.mask[0..batch.row_count]);
            const count = kernels.selection(filter.mask[0..batch.row_count], filter.selected);
            if (count == 0) continue;
            for (batch.columns, 0..) |column, i| filter.output.gather(i, column, filter.selected[0..count]);
            return filter.output.batch(count);
        }
        return null;
    }
};

/// Clears `mask` where a predicate fails on `batch`.
fn applyPredicates(predicates: []const Plan.Operator.Filter, batch: Batch, mask: []bool) void {
    for (predicates) |predicate| switch (predicate.op) {
        inline else => |cmp| kernels.applyComparison(cmp, kernels.operand(batch, predicate.lhs), kernels.operand(batch, predicate.rhs), mask),
    };
}

/// Keeps the rows passing a formula of comparisons (`Plan.Operator.Select`),
/// evaluated a batch at a time: each comparison into a mask of its own,
/// `all` and `any` combining the last masks, as a stack.
pub const Select = struct {
    input: *Operator,
    formula: []const Plan.Operator.Test,
    /// One per formula item: at most that many are live at once.
    masks: [][]bool,
    output: Buffer,
    selected: []usize,

    pub fn next(select: *Select, graph: *Graph) Error!?Batch {
        while (try select.input.next(graph)) |batch| {
            const rows = batch.row_count;
            var depth: usize = 0;
            for (select.formula) |item| switch (item) {
                .compare => |c| {
                    const mask = select.masks[depth][0..rows];
                    @memset(mask, true);
                    switch (c.op) {
                        inline else => |cmp| kernels.applyComparison(cmp, kernels.operand(batch, c.lhs), kernels.operand(batch, c.rhs), mask),
                    }
                    depth += 1;
                },
                inline .all, .any => |n, tag| {
                    assert(n >= 1 and n <= depth);
                    const into = select.masks[depth - n][0..rows];
                    for (select.masks[depth - n + 1 .. depth]) |other| for (into, other[0..rows]) |*keep, value| {
                        keep.* = if (tag == .all) keep.* and value else keep.* or value;
                    };
                    depth -= n - 1;
                },
            };
            assert(depth == 1);
            const count = kernels.selection(select.masks[0][0..rows], select.selected);
            if (count == 0) continue;
            for (batch.columns, 0..) |column, i| select.output.gather(i, column, select.selected[0..count]);
            return select.output.batch(count);
        }
        return null;
    }
};

pub const Extend = struct {
    /// Buffers of an operation that may have no result for a row.
    pub const Partial = struct {
        defined: []bool,
        selected: []usize,
        /// The batch without its undefined rows, when there are any.
        compact: Buffer,
    };
    /// Batch evaluation of a `std::` function (`builtins.zig`).
    pub const Builtin = struct {
        /// One batch's operands, and their normalized values.
        operands: []kernels.Operand,
        scratch: builtins.Scratch,
        /// Computed strings. Never reset: a batch's strings may be kept by
        /// any consumer (a join's build side) until the graph is freed.
        strings: *std.heap.ArenaAllocator,
    };
    pub const Symbolic = struct {
        /// Null for a covered extend whose value no consumer reads.
        form: ?Affine.Form,
        grounding: *Grounding,
        scratch: *std.heap.ArenaAllocator,
    };
    id: Plan.OpId,
    input: *Operator,
    definition: Plan.Operator.Extend,
    output: Buffer,
    views: []Relation.ColumnSlice,
    /// Logical input columns; a guard column follows the new one.
    width: usize,
    form: ?Symbolic,
    partial: ?Partial,
    builtin: ?Builtin,
    /// The text `as string` writes; as `Builtin.strings`, never reset.
    strings: ?*std.heap.ArenaAllocator,

    pub fn isPartial(operation: @FieldType(Plan.Operator.Extend, "operation")) bool {
        return switch (operation) {
            .arithmetic, .math, .convert, .builtin => true,
            .identity, .string_match => false,
        };
    }

    pub fn next(extend: *Extend, graph: *Graph) Error!?Batch {
        while (try extend.input.next(graph)) |batch| {
            if (try extend.compute(graph, batch)) |result| return result;
        }
        return null;
    }

    /// The extended batch without the rows `defined` clears, counted for
    /// this operator; null when no row remains. A row whose guard set is
    /// already false (a failed assertion in a requirement) is not counted: a
    /// false conjunct guards the operation (`Mica.Reach`).
    fn drop(extend: *Extend, graph: *Graph, defined: []const bool, undefined_rows: usize) ?Batch {
        const partial = &extend.partial.?;
        graph.countUndefined(extend.id, if (extend.views.len > extend.width + 1)
            reached(defined, extend.views[extend.width + 1].u64)
        else
            undefined_rows);
        const count = kernels.selection(defined, partial.selected);
        if (count == 0) return null;
        for (extend.views, 0..) |column, i| partial.compact.gather(i, column, partial.selected[0..count]);
        return partial.compact.batch(count);
    }

    /// Evaluate the builtin over the batch into the output column. A row
    /// without a value clears `defined[row]` and stores a zero. Returns
    /// their number.
    fn computeBuiltin(extend: *Extend, function: types.Builtin, rest: []const Plan.Scalar, batch: Batch, defined: []bool) Error!usize {
        const state = &extend.builtin.?;
        assert(state.operands.len == rest.len + 1);
        state.operands[0] = kernels.operand(batch, extend.definition.value);
        for (state.operands[1..], rest) |*operand, scalar| operand.* = kernels.operand(batch, scalar);
        return builtins.apply(function, state.operands, extend.output.batch(batch.row_count).columns[0], defined, state.scratch, state.strings.allocator());
    }

    /// The input batch extended by the new column, without rows whose value
    /// is undefined; null when no row remains.
    fn compute(extend: *Extend, graph: *Graph, batch: Batch) Error!?Batch {
        const width = extend.width;
        @memcpy(extend.views[0..width], batch.columns[0..width]);
        if (extend.views.len > width + 1) extend.views[width + 1] = batch.columns[width];
        extend.views[width] = extend.output.batch(batch.row_count).columns[0];
        if (extend.form) |symbolic| {
            const output = @constCast(extend.output.columns[0].u64[0..batch.row_count]);
            const form = symbolic.form orelse {
                @memset(output, std.math.maxInt(u64));
                return .{ .columns = extend.views, .row_count = batch.row_count };
            };
            if (affine.identityColumn(form)) |col| {
                extend.views[width] = batch.columns[col];
            } else {
                defer _ = symbolic.scratch.reset(.retain_capacity);
                const defined = extend.partial.?.defined[0..batch.row_count];
                @memset(defined, true);
                const undefined_rows = try affine.evaluate(symbolic.grounding, symbolic.scratch.allocator(), form, batch, output, defined);
                if (undefined_rows != 0) return extend.drop(graph, defined, undefined_rows);
            }
            return .{ .columns = extend.views, .row_count = batch.row_count };
        }
        switch (extend.definition.operation) {
            .string_match => |s| {
                const output = @constCast(extend.output.columns[0].bool[0..batch.row_count]);
                // The function and both operands' shapes are dispatched once;
                // each loop is specialized for them.
                switch (s.function) {
                    inline else => |function| switch (kernels.Text.of(kernels.operand(batch, extend.definition.value))) {
                        inline else => |text, text_shape| switch (kernels.Text.of(kernels.operand(batch, s.rhs))) {
                            inline else => |pattern, pattern_shape| for (output, 0..) |*result, row| {
                                result.* = Strings.match(function, kernels.textAt(text_shape, text, row), kernels.textAt(pattern_shape, pattern, row));
                            },
                        },
                    },
                }
            },
            inline .convert, .math, .arithmetic => |operation, tag| {
                const partial = &extend.partial.?;
                const defined = partial.defined[0..batch.row_count];
                @memset(defined, true);
                const value = kernels.operand(batch, extend.definition.value);
                const undefined_rows = switch (tag) {
                    .convert => try conversion.apply(operation, value, extend.output.columns[0], batch.row_count, defined, if (extend.strings) |arena| arena.allocator() else null),
                    .math => Math.apply(operation, value, @constCast(extend.output.columns[0].f64[0..batch.row_count]), defined),
                    .arithmetic => Arithmetic.apply(operation.op, value, kernels.operand(batch, operation.rhs), extend.output.columns[0], batch.row_count, defined),
                    else => comptime unreachable,
                };
                if (undefined_rows != 0) return extend.drop(graph, defined, undefined_rows);
            },
            .builtin => |function| {
                const partial = &extend.partial.?;
                const defined = partial.defined[0..batch.row_count];
                @memset(defined, true);
                const undefined_rows = try extend.computeBuiltin(function.function, function.rest, batch, defined);
                if (undefined_rows != 0) return extend.drop(graph, defined, undefined_rows);
            },
            .identity => {
                switch (extend.definition.value) {
                    .column => |i| extend.views[width] = batch.columns[i],
                    .constant => |value| {
                        extend.output.fill(0, value, batch.row_count);
                    },
                }
            },
        }
        return .{ .columns = extend.views, .row_count = batch.row_count };
    }
};

pub const Project = struct {
    /// A concrete input column exposed as a decision-valued output column.
    pub const Lift = struct { output: u32, forms: []u64 };
    input: *Operator,
    /// Physical input column of each physical output column.
    indices: []const u32,
    views: []Relation.ColumnSlice,
    lifts: []const Lift,
    grounding: ?*Grounding,
    /// The projected rows sorted and deduplicated (`Plan.Operator.Project.distinct`).
    distinct: ?*Sort = null,

    pub fn next(project: *Project, graph: *Graph) Error!?Batch {
        if (project.distinct) |sort| return sort.next(graph);
        const batch = (try project.input.next(graph)) orelse return null;
        for (project.views, project.indices) |*view, index| view.* = batch.columns[index];
        for (project.lifts) |lift| {
            const forms = lift.forms[0..batch.row_count];
            try affine.lift(project.grounding.?, project.views[lift.output], forms);
            project.views[lift.output] = .{ .u64 = forms };
        }
        return .{ .columns = project.views, .row_count = batch.row_count };
    }
};

pub const Union = struct {
    left: *Operator,
    right: *Operator,
    left_done: bool = false,
    pad_left: bool,
    pad_right: bool,
    views: []Relation.ColumnSlice,
    /// The true guard set, for padding an unguarded side.
    trues: []const u64,

    pub fn next(union_op: *Union, graph: *Graph) Error!?Batch {
        if (!union_op.left_done) {
            if (try union_op.left.next(graph)) |batch| return union_op.pad(batch, union_op.pad_left);
            union_op.left_done = true;
        }
        const batch = (try union_op.right.next(graph)) orelse return null;
        return union_op.pad(batch, union_op.pad_right);
    }

    fn pad(union_op: *Union, batch: Batch, needed: bool) Batch {
        if (!needed) return batch;
        @memcpy(union_op.views[0..batch.columns.len], batch.columns);
        union_op.views[batch.columns.len] = .{ .u64 = union_op.trues[0..batch.row_count] };
        return .{ .columns = union_op.views, .row_count = batch.row_count };
    }
};

/// Rows without a value (`defined` cleared) whose guard set is not already
/// false.
fn reached(defined: []const bool, sets: []const u64) usize {
    var count: usize = 0;
    for (defined, sets[0..defined.len]) |value, set| count += @intFromBool(!value and set != Grounding.false_set);
    return count;
}

/// Conjoin each row's guard set with one comparison. Rows are never removed:
/// a row whose comparison fails carries the false set.
pub const Guard = struct {
    id: Plan.OpId,
    input: *Operator,
    definition: Plan.Operator.Filter,
    constraint: ?Affine.Constraint,
    /// Logical input columns; the input's guard column (if any) follows.
    width: usize,
    input_guarded: bool,
    views: []Relation.ColumnSlice,
    sets: []u64,
    mask: []bool,
    scratch: std.heap.ArenaAllocator,
    grounding: *Grounding,

    pub fn next(guard: *Guard, graph: *Graph) Error!?Batch {
        const batch = (try guard.input.next(graph)) orelse return null;
        const rows = batch.row_count;
        const sets = guard.sets[0..rows];
        const inputs: ?[]const u64 = if (guard.input_guarded) batch.columns[guard.width].u64 else null;
        if (guard.constraint) |constraint| {
            defer _ = guard.scratch.reset(.retain_capacity);
            const defined = guard.mask[0..rows];
            @memset(defined, true);
            const undefined_rows = try affine.evaluateConstraints(guard.grounding, guard.scratch.allocator(), constraint, batch, sets, defined);
            if (undefined_rows != 0) graph.countUndefined(guard.id, if (inputs) |previous| reached(defined, previous[0..rows]) else undefined_rows);
        } else {
            const mask = guard.mask[0..rows];
            @memset(mask, true);
            const def = guard.definition;
            switch (def.op) {
                inline else => |cmp| kernels.applyComparison(cmp, kernels.operand(batch, def.lhs), kernels.operand(batch, def.rhs), mask),
            }
            for (sets, mask) |*set, holds| set.* = Grounding.fromBool(holds);
        }
        if (inputs) |previous| for (sets, previous[0..rows]) |*set, before| {
            set.* = try guard.grounding.conjoin(before, set.*);
        };
        @memcpy(guard.views[0..guard.width], batch.columns[0..guard.width]);
        guard.views[guard.width] = .{ .u64 = sets };
        return .{ .columns = guard.views, .row_count = rows };
    }
};

/// Enumerate distinct keys, create one variable per decision column, and emit
/// keys followed by the variables' leaf forms. Variables are numbered in key
/// order. Bound endpoints follow the keys in the input, one row per key
/// (several witnesses with different endpoints fail with
/// `AmbiguousDecisionBounds`); the bounds of one row intersect (the max of
/// lower, the min of upper bounds), and with binary [0, 1].
pub const Decisions = struct {
    input: *Operator,
    definition: Plan.Operator.Decisions,
    relation: Plan.Relation,
    output: []const Relation.Type,
    descriptors: []Relation.ColumnSlice,
    grounding: *Grounding,
    rows: ?Relation = null,
    position: usize = 0,

    pub fn next(decisions: *Decisions, graph: *Graph) Error!?Batch {
        if (decisions.rows == null) try decisions.materialize(graph);
        const rows = &decisions.rows.?;
        if (decisions.position == rows.row_count) return null;
        const end = @min(rows.row_count, decisions.position + graph.options.batch_size);
        const batch = rows.view(decisions.position, end, decisions.descriptors);
        decisions.position = end;
        return batch;
    }

    fn materialize(decisions: *Decisions, graph: *Graph) Error!void {
        const gpa = graph.gpa;
        const d = decisions.definition;
        const columns = decisions.input.columns;
        const schema = try graph.arena.allocator().alloc(Relation.Type, columns.len);
        for (schema, columns) |*ty, column| ty.* = column.type;
        var input = try Relation.init(gpa, schema);
        defer input.deinit(gpa);
        {
            const span = profile.beginBlock("decisions.input");
            defer profile.endBlock(span);
            while (try decisions.input.next(graph)) |batch| try input.appendBatch(gpa, batch);
            try input.sortAndDeduplicate(gpa);
        }
        const kinds = decisions.relation.kind.variable.decisions;
        const arena = graph.arena.allocator();
        const values = try arena.alloc(Relation.Value, d.key_count);
        const lower = try arena.alloc(f64, kinds.len);
        const upper = try arena.alloc(f64, kinds.len);
        // Where each key starts in the sorted input: one typed pass per key
        // column, not a comparison of cells per row.
        const starts = try gpa.alloc(bool, input.row_count + 1);
        defer gpa.free(starts);
        @memset(starts, false);
        if (input.row_count != 0) starts[0] = true;
        starts[input.row_count] = true;
        for (0..d.key_count) |col| kernels.markAdjacentChanges(input.column(col), starts[0..input.row_count]);
        // The bound columns, as f64 once.
        const bound_values = try arena.alloc([]f64, d.bounds.len);
        for (bound_values, d.key_count..) |*column, col| column.* = try toF64Column(arena, input.column(col));
        // Keys come from the domain when known (a key whose body rows were all
        // removed, by a failed assertion or an undefined bound, keeps its
        // decisions with bounds no value satisfies), else from the body rows.
        const domain = graph.options.decision_domain;
        if (domain) |keys| assert(keys.schema.len == d.key_count and keys.sorted_unique);
        // Keys come from either source. Variables are consecutive in
        // (row, decision column) order, so no leaf buffer is needed.
        const Source = struct { domain: bool, row: usize };
        // The two sorted sets normally overlap. Retain checked appends
        // for a key present only on one side of the merge.
        const expected = if (domain) |keys| keys.row_count else input.row_count;
        try decisions.grounding.reserveDecisions(expected, d.key_count, kinds.len);
        var sources: std.ArrayList(Source) = try .initCapacity(gpa, expected);
        defer sources.deinit(gpa);
        const first_variable = decisions.grounding.variables.items.len;
        var start: usize = 0;
        var key: usize = 0;
        {
            const span = profile.beginBlock("decisions.enumerate");
            defer profile.endBlock(span);
            while (start < input.row_count or (domain != null and key < domain.?.row_count)) {
                const order: std.math.Order = if (domain) |keys| order: {
                    if (key == keys.row_count) break :order .gt;
                    if (start == input.row_count) break :order .lt;
                    break :order compareKeys(keys, key, &input, start, d.key_count);
                } else .gt;
                if (order == .lt) {
                    // A domain key without body rows.
                    for (lower, upper) |*lo, *hi| {
                        lo.* = std.math.inf(f64);
                        hi.* = -std.math.inf(f64);
                    }
                    for (values, 0..) |*value, col| value.* = domain.?.value(key, col);
                    try sources.append(gpa, .{ .domain = true, .row = key });
                    key += 1;
                } else {
                    if (order == .eq) key += 1;
                    const end = start + 1 + std.mem.indexOfScalar(bool, starts[start + 1 ..], true).?;
                    // The body rows of a key are its bound witnesses, distinct
                    // after deduplication. `exists c { cap(k, c) and v <= c }`
                    // with two rows of `cap` says `v` is below one of them, which
                    // no variable bound states; taking the tighter would silently
                    // decide which. As for requirements, the witness must be one.
                    if (end - start > 1 and d.bounds.len != 0) return error.AmbiguousDecisionBounds;
                    for (kinds, lower, upper) |kind, *lo, *hi| {
                        lo.* = if (kind == .binary) 0 else -std.math.inf(f64);
                        hi.* = if (kind == .binary) 1 else std.math.inf(f64);
                    }
                    var present = true;
                    for (d.bounds, bound_values) |bound, column| for (column[start..end]) |value| {
                        if (!bound.lower and !bound.upper) {
                            present = value != 0;
                            continue;
                        }
                        if (!present) {
                            present = true;
                            continue;
                        }
                        if (bound.lower) lower[bound.decision] = @max(lower[bound.decision], value);
                        if (bound.upper) upper[bound.decision] = @min(upper[bound.decision], value);
                    };
                    for (values, 0..) |*value, col| value.* = input.value(start, col);
                    try sources.append(gpa, .{ .domain = false, .row = start });
                    start = end;
                }
                // One copy of the key for all its decision columns.
                const owned = try decisions.grounding.ownKeys(values);
                for (kinds, lower, upper, 0..) |kind, lo, hi, col| {
                    _ = try decisions.grounding.addVariableOwned(.{
                        .declaration = d.relation,
                        .column = @intCast(col),
                        .kind = kind,
                        .lower = lo,
                        .upper = hi,
                        .keys = owned,
                    });
                }
            }
        }
        assert(decisions.grounding.variables.items.len == first_variable + sources.items.len * kinds.len);
        const emit_span = profile.beginBlock("decisions.emit");
        defer profile.endBlock(emit_span);
        // The rows, in key order and one per key: built a batch at a time,
        // key columns gathered from their source, then the leaves.
        var rows = try Relation.init(gpa, decisions.output);
        errdefer rows.deinit(gpa);
        try rows.ensureTotalCapacityPrecise(gpa, sources.items.len);
        var buffer = try kernels.Buffer.init(arena, decisions.output, graph.options.batch_size);
        var first: usize = 0;
        while (first < sources.items.len) {
            const last = @min(sources.items.len, first + graph.options.batch_size);
            const chunk = sources.items[first..last];
            for (0..d.key_count) |col| gatherKey(buffer.columns[col], chunk, &input, domain, col);
            for (kinds, d.key_count..) |_, col| {
                const output = @constCast(buffer.columns[col].u64);
                const base = first_variable + (col - d.key_count);
                for (output[0..chunk.len], first..) |*leaf, row| leaf.* = Grounding.variableForm(@intCast(base + row * kinds.len));
            }
            try rows.appendBatch(gpa, buffer.batch(chunk.len));
            first = last;
        }
        if (std.debug.runtime_safety) for (1..@max(rows.row_count, 1)) |row| assert(compareKeys(&rows, row - 1, &rows, row, d.key_count) == .lt);
        rows.sorted_unique = true;
        decisions.rows = rows;
    }

    /// Key column `col` of the rows `chunk` names (of the domain or the
    /// input) into `dest`: a loop per column, typed once.
    fn gatherKey(dest: Relation.ColumnSlice, chunk: anytype, input: *const Relation, domain: ?*const Relation, col: usize) void {
        const from_input = input.column(col);
        const from_domain: ?Relation.ColumnSlice = if (domain) |keys| keys.column(col) else null;
        switch (dest) {
            // Stored relations hold dictionary ids: decoded by their table.
            .string => |items| {
                const own = from_input.string_ids;
                const other = if (from_domain) |column| column.string_ids else own;
                for (@constCast(items[0..chunk.len]), chunk) |*item, source| {
                    item.* = .{ .text = if (source.domain) other.table.get(other.ids[source.row]) else own.table.get(own.ids[source.row]) };
                }
            },
            .string_ids => unreachable,
            inline else => |items, tag| {
                const own = @field(from_input, @tagName(tag));
                const other = if (from_domain) |column| @field(column, @tagName(tag)) else own;
                for (@constCast(items[0..chunk.len]), chunk) |*item, source| item.* = if (source.domain) other[source.row] else own[source.row];
            },
        }
    }

    /// A numeric column as f64, converted once.
    fn toF64Column(a: Allocator, column: Relation.ColumnSlice) Allocator.Error![]f64 {
        const result = try a.alloc(f64, column.len());
        switch (column) {
            inline .u8, .u32, .u64, .u128, .i32, .i64 => |items| for (items, result) |item, *out| {
                out.* = @floatFromInt(item);
            },
            inline .f32, .f64 => |items| for (items, result) |item, *out| {
                out.* = item;
            },
            else => unreachable,
        }
        return result;
    }

    fn compareKeys(left: *const Relation, a: usize, right: *const Relation, b: usize, count: usize) std.math.Order {
        for (0..count) |col| switch (kernels.compareCells(left.column(col), a, right.column(col), b)) {
            .eq => {},
            else => |order| return order,
        };
        return .eq;
    }
};

/// `anti_join(L, R)` whose witnesses in `R` add a guard to the left row
/// (`not` over decision values): a left row holds under its guard `G` when
/// no matching witness does. A witness holds under `G` and its own rows `H`
/// (its guard set less `G`'s rows), so the row holds under `G` and, per
/// witness, the complement of some row of its `H` (`Grounding.complement`):
/// one output row per choice of those complements, the alternatives of the
/// negation. A witness with no rows of its own (`H` empty) makes the row
/// false, and without witnesses it holds as it is. The left row's columns
/// are output with the alternative's guard set.
pub const Negation = struct {
    left: *Operator,
    right: *Operator,
    keys: []const Plan.Key,
    left_keys: []u32,
    right_keys: []u32,
    left_guard: ?u32,
    right_guard: u32,
    /// Logical left columns, output before the guard set.
    width: usize,
    grounding: *Grounding,
    output: Buffer,
    /// The right side, materialized and indexed on the first call; in the
    /// graph arena.
    build: Relation,
    index: ?kernels.HashIndex = null,
    descriptors: []Relation.ColumnSlice,
    hashes: []u64,
    left_batch: ?Batch = null,
    left_row: usize = 0,
    /// Output rows of the batch being filled: left row and guard set.
    rows: []usize,
    sets: []u64,
    /// The current left row's alternatives (in `scratch`, reset per row),
    /// and how many are output.
    alternatives: []const u64 = &.{},
    /// The left row's own guard as its only alternative, without scratch.
    only: [1]u64 = undefined,
    emitted: usize = 0,
    computed: bool = false,
    scratch: std.heap.ArenaAllocator,

    pub fn next(negation: *Negation, graph: *Graph) Error!?Batch {
        const a = graph.arena.allocator();
        if (negation.index == null) {
            while (try negation.right.next(graph)) |batch| try negation.build.appendBatch(a, batch);
            negation.index = try kernels.HashIndex.init(a, negation.build.view(0, negation.build.row_count, negation.descriptors), negation.right_keys);
        }
        const right = negation.build.view(0, negation.build.row_count, negation.descriptors);
        while (true) {
            if (negation.left_batch == null) {
                negation.left_batch = (try negation.left.next(graph)) orelse return null;
                negation.left_row = 0;
                kernels.hashColumns(negation.left_batch.?, negation.left_keys, negation.hashes[0..negation.left_batch.?.row_count]);
            }
            const left = negation.left_batch.?;
            var count: usize = 0;
            while (negation.left_row < left.row_count and count < graph.options.batch_size) {
                if (!negation.computed) {
                    try negation.compute(left, right);
                    negation.computed = true;
                    negation.emitted = 0;
                }
                if (negation.emitted < negation.alternatives.len) {
                    negation.rows[count] = negation.left_row;
                    negation.sets[count] = negation.alternatives[negation.emitted];
                    negation.emitted += 1;
                    count += 1;
                    continue;
                }
                negation.computed = false;
                negation.left_row += 1;
            }
            if (negation.left_row == left.row_count) negation.left_batch = null;
            if (count == 0) continue;
            for (0..negation.width) |col| negation.output.gather(col, left.columns[col], negation.rows[0..count]);
            @memcpy(@constCast(negation.output.columns[negation.width].u64[0..count]), negation.sets[0..count]);
            return negation.output.batch(count);
        }
    }

    /// The alternatives of the current left row (struct comment).
    fn compute(negation: *Negation, left: Batch, right: Batch) Error!void {
        const grounding = negation.grounding;
        const row = negation.left_row;
        const guard = if (negation.left_guard) |col| left.columns[col].u64[row] else Grounding.true_set;
        // Most left rows meet no witness: their own guard is the one
        // alternative, found without allocating.
        const first = first: {
            var candidate = negation.index.?.heads.get(negation.hashes[row]) orelse kernels.HashIndex.none;
            while (candidate != kernels.HashIndex.none) : (candidate = negation.index.?.nextRow(candidate)) {
                if (!kernels.keysEqual(left, row, right, candidate, negation.keys)) continue;
                if (right.columns[negation.right_guard].u64[candidate] == Grounding.false_set) continue;
                break :first candidate;
            }
            break :first kernels.HashIndex.none;
        };
        if (first == kernels.HashIndex.none or guard == Grounding.false_set) {
            negation.only[0] = guard;
            negation.alternatives = if (guard == Grounding.false_set) &.{} else &negation.only;
            return;
        }
        _ = negation.scratch.reset(.retain_capacity);
        const a = negation.scratch.allocator();
        // Interning below may move the grounding's member storage.
        const own_rows = try a.dupe(Grounding.RowId, grounding.members(guard));
        var current: std.ArrayList(u64) = .empty;
        var next_sets: std.ArrayList(u64) = .empty;
        var own: std.ArrayList(Grounding.RowId) = .empty;
        try current.append(a, guard);
        var match = first;
        while (match != kernels.HashIndex.none and current.items.len != 0) : (match = negation.index.?.nextRow(match)) {
            if (!kernels.keysEqual(left, row, right, match, negation.keys)) continue;
            const witness = right.columns[negation.right_guard].u64[match];
            if (witness == Grounding.false_set) continue;
            own.clearRetainingCapacity();
            for (grounding.members(witness)) |member| {
                if (std.mem.indexOfScalar(Grounding.RowId, own_rows, member) == null) try own.append(a, member);
            }
            if (own.items.len == 0) {
                current.clearRetainingCapacity();
                break;
            }
            next_sets.clearRetainingCapacity();
            for (current.items) |set| for (own.items) |member| {
                const complement = try grounding.complement(member);
                if (complement == Grounding.false_set) continue;
                const conjoined = try grounding.conjoin(set, complement);
                if (conjoined == Grounding.false_set) continue;
                try next_sets.append(a, conjoined);
            };
            std.mem.sort(u64, next_sets.items, {}, std.sort.asc(u64));
            var unique: usize = 0;
            for (next_sets.items) |set| {
                if (unique != 0 and next_sets.items[unique - 1] == set) continue;
                next_sets.items[unique] = set;
                unique += 1;
            }
            next_sets.items.len = unique;
            if (unique > Grounding.max_alternatives) return error.TooManyAlternatives;
            std.mem.swap(std.ArrayList(u64), &current, &next_sets);
        }
        negation.alternatives = current.items;
    }
};

pub const AntiJoin = struct {
    join: *Join,
    pub fn next(anti: *AntiJoin, graph: *Graph) Error!?Batch {
        return anti.join.next(graph);
    }
};

pub const Join = struct {
    const OutputColumn = union(enum) { probe: u32, build: u32, guard: struct { probe: ?u32, build: ?u32 } };
    /// The planned join; unset (0) for synthetic joins of a chain.
    id: Plan.OpId = 0,
    /// The right side's operators whose undefined rows wait for this join:
    /// reached when the left side has a row (`Plan.Operator.Join.provisional`).
    provisional: ?Plan.OpRange = null,
    /// Left rows seen, to settle `provisional`.
    probe_rows: u64 = 0,
    span: ?progress.Stream = null,
    output_rows: u64 = 0,
    batches: usize = 0,
    /// Read the probe side even when the build side is empty: a key reads a
    /// value computed with a partial operation, so the empty side does not
    /// guard it (`Plan.Operator.Join.partial_keys`).
    drain: bool = false,
    grounding: ?*Grounding,
    left: *Operator,
    right: *Operator,
    keys: []const Plan.Key,
    output_columns: []const OutputColumn,
    probe_output: []const u32,
    anti: bool,
    output: Buffer,
    right_schema: []const Relation.Type,
    descriptors: []Relation.ColumnSlice,
    left_keys: []u32,
    right_keys: []u32,
    hashes: []u64,
    lrows: []usize,
    rrows: []usize,
    /// Whether each candidate pair's keys are equal (`kernels.keysMatch`).
    verified: []bool,
    /// An anti join's candidate pairs, for whole left rows, and whether
    /// each of those left rows (from the first) met no equal key.
    candidate_left: []usize,
    candidate_right: []usize,
    unmatched: []bool,
    build: ?Relation = null,
    borrowed: ?Batch = null,
    index: ?kernels.HashIndex = null,
    left_batch: ?Batch = null,
    left_row: usize = 0,
    match: usize = kernels.HashIndex.none,
    probing: bool = false,
    done: bool = false,

    /// An anti join's next left rows without an equal key into `lrows`,
    /// from `left_row`: the candidates of whole left rows first, then each
    /// key column compared over all of them, typed once. A left row whose
    /// candidates alone exceed a batch is checked by itself. Returns the
    /// number of rows.
    fn probeAnti(join: *Join, left: Batch, right: Batch, batch_size: usize) usize {
        const first = join.left_row;
        var end = first;
        var candidates: usize = 0;
        var long_chain = false;
        while (end < left.row_count and end - first < batch_size) {
            const mark = candidates;
            var match = join.index.?.heads.get(join.hashes[end]) orelse kernels.HashIndex.none;
            while (match != kernels.HashIndex.none) : (match = join.index.?.nextRow(match)) {
                if (candidates == batch_size) break;
                join.candidate_left[candidates] = end;
                join.candidate_right[candidates] = match;
                candidates += 1;
            }
            if (match != kernels.HashIndex.none) {
                // This row's candidates do not fit: stop before it.
                candidates = mark;
                long_chain = end == first;
                break;
            }
            end += 1;
        }
        if (long_chain) {
            // A chain longer than a batch: the row alone, pair by pair.
            var match = join.index.?.heads.get(join.hashes[first]) orelse kernels.HashIndex.none;
            const matched = while (match != kernels.HashIndex.none) : (match = join.index.?.nextRow(match)) {
                if (kernels.keysEqual(left, first, right, match, join.keys)) break true;
            } else false;
            join.left_row = first + 1;
            if (matched) return 0;
            join.lrows[0] = first;
            return 1;
        }
        const verified = join.verified[0..candidates];
        @memset(verified, true);
        for (join.keys) |key| kernels.keysMatch(left.columns[key.left], right.columns[key.right], join.candidate_left[0..candidates], join.candidate_right[0..candidates], verified);
        const unmatched = join.unmatched[0 .. end - first];
        @memset(unmatched, true);
        for (verified, join.candidate_left[0..candidates]) |ok, row| if (ok) {
            unmatched[row - first] = false;
        };
        var count: usize = 0;
        for (unmatched, first..) |none, row| if (none) {
            join.lrows[count] = row;
            count += 1;
        };
        join.left_row = end;
        return count;
    }

    fn endSpan(join: *Join) void {
        const span = join.span orelse return;
        span.end(.{
            .probe_rows = join.probe_rows,
            .build_rows = if (join.borrowed) |batch| batch.row_count else if (join.build) |build| build.row_count else 0,
            .output_rows = join.output_rows,
            .batches = join.batches,
            .complete = join.done,
        });
        join.span = null;
    }

    pub fn next(join: *Join, graph: *Graph) Error!?Batch {
        if (join.done) return null;
        defer if (join.done) join.endSpan();
        if (join.index == null) {
            const cross = !join.anti and join.keys.len == 0;
            join.span = progress.Stream.start(if (join.anti) "Anti join" else if (cross) "Cross product" else "Hash join", .{
                .stage = if (progress.evaluation) |timer| timer.name else null,
                .keys = join.keys.len,
                .probe_bound = join.left.rowBound(),
                .build_bound = join.right.rowBound(),
                .probe_columns = join.left.columns.len,
                .build_columns = join.right.columns.len,
            });
            if (cross) if (progress.evaluation) |timer| timer.crossProduct(join.left.rowBound(), join.right.rowBound());
            const block = profile.beginBlock("eval.join_build");
            defer profile.endBlock(block);
            if (join.right.data == .scan) {
                const scan = &join.right.data.scan;
                if (scan.plain() and scan.source == .relation) {
                    join.borrowed = scan.source.relation.relation.view(@intCast(scan.position), @intCast(scan.end), join.descriptors);
                }
            }
            if (join.borrowed == null) {
                join.build = try Relation.init(graph.gpa, join.right_schema);
                if (join.right.exactRows()) |rows| try join.build.?.ensureTotalCapacityPrecise(graph.gpa, std.math.cast(usize, rows) orelse return error.TooManyRows);
                while (try join.right.next(graph)) |batch| try join.build.?.appendBatch(graph.gpa, batch);
            }
            const batch = join.borrowed orelse join.build.?.view(0, join.build.?.row_count, join.descriptors);
            join.index = try kernels.HashIndex.init(graph.gpa, batch, join.right_keys);
            if (!join.anti and batch.row_count == 0) {
                join.done = true;
                var probed = false;
                if (join.drain) while (try join.left.next(graph)) |batch_left| {
                    join.probe_rows += batch_left.row_count;
                    probed = true;
                };
                // Every group of the aggregate may lack a value; its rows
                // without a result are reached if the left side has a row.
                if (join.provisional) |range| graph.settle(join.id, range, graph.hasPending(range) and
                    (probed or (!join.drain and try join.left.next(graph) != null)));
                return null;
            }
        }
        const block = profile.beginBlock("eval.hash_probe");
        defer profile.endBlock(block);
        const right = join.borrowed orelse join.build.?.view(0, join.build.?.row_count, join.descriptors);
        while (true) {
            if (join.left_batch == null) {
                join.left_batch = (try join.left.next(graph)) orelse {
                    join.done = true;
                    if (join.provisional) |range| graph.settle(join.id, range, join.probe_rows != 0);
                    return null;
                };
                join.probe_rows += join.left_batch.?.row_count;
                join.left_row = 0;
                kernels.hashColumns(join.left_batch.?, join.left_keys, join.hashes[0..join.left_batch.?.row_count]);
            }
            const left = join.left_batch.?;
            var count: usize = 0;
            if (!join.anti) {
                // Two phases: the hash chains give candidate pairs, then each
                // key column is compared over all of them, typed once.
                while (join.left_row < left.row_count and count < graph.options.batch_size) {
                    if (!join.probing) {
                        join.match = join.index.?.heads.get(join.hashes[join.left_row]) orelse kernels.HashIndex.none;
                        join.probing = true;
                    }
                    while (join.match != kernels.HashIndex.none and count < graph.options.batch_size) {
                        join.lrows[count] = join.left_row;
                        join.rrows[count] = join.match;
                        join.match = join.index.?.nextRow(join.match);
                        count += 1;
                    }
                    if (join.match == kernels.HashIndex.none) {
                        join.left_row += 1;
                        join.probing = false;
                    }
                }
                const verified = join.verified[0..count];
                @memset(verified, true);
                for (join.keys) |key| kernels.keysMatch(left.columns[key.left], right.columns[key.right], join.lrows[0..count], join.rrows[0..count], verified);
                var kept: usize = 0;
                for (verified, 0..) |ok, i| if (ok) {
                    join.lrows[kept] = join.lrows[i];
                    join.rrows[kept] = join.rrows[i];
                    kept += 1;
                };
                count = kept;
            } else count = join.probeAnti(left, right, graph.options.batch_size);
            if (join.left_row == left.row_count) join.left_batch = null;
            if (count == 0) continue;
            for (join.output_columns, 0..) |column, i| switch (column) {
                .probe => |col| join.output.gather(i, left.columns[col], join.lrows[0..count]),
                .build => |col| join.output.gather(i, right.columns[col], join.rrows[0..count]),
                .guard => |sides| {
                    const sets = @constCast(join.output.columns[i].u64[0..count]);
                    for (sets, join.lrows[0..count], join.rrows[0..count]) |*set, l, r| {
                        const lhs = if (sides.probe) |col| left.columns[col].u64[l] else Grounding.true_set;
                        const rhs = if (sides.build) |col| right.columns[col].u64[r] else Grounding.true_set;
                        set.* = try join.grounding.?.conjoin(lhs, rhs);
                    }
                },
            };
            join.output_rows += count;
            if (progress.evaluation) |timer| timer.joined(join.output_rows);
            join.batches += 1;
            return join.output.batch(count);
        }
    }
};

fn copyColumn(dest: Relation.ColumnSlice, source: Relation.ColumnSlice, count: usize) void {
    kernels.copyColumn(dest, source, count);
}

test "pipeline consumes range morsels with fixed memory and reusable batches" {
    const x = [_]Plan.Column{.{ .variable = 0, .type = .i64 }};
    const xy = x ++ [_]Plan.Column{.{ .variable = 1, .type = .i64 }};
    const loc: Air.Location = .{ .line = 0, .column = 0, .start = 0, .end = 0 };
    const nodes = [_]Plan.Operator{
        .{ .columns = &x, .location = loc, .data = .{ .scan = .{ .source = .{ .range = .{ .start = .{ .i64 = 0 }, .end = .{ .i64 = 10_000_000 } } } } } },
        .{ .columns = &xy, .location = loc, .data = .{ .extend = .{ .input = 0, .value = .{ .constant = .{ .i64 = 7 } } } } },
        .{ .columns = &xy, .location = loc, .data = .{ .filter = .{ .input = 1, .op = .greater_equal, .lhs = .{ .column = 0 }, .rhs = .{ .constant = .{ .i64 = 0 } } } } },
        .{ .columns = &x, .location = loc, .data = .{ .project = .{ .input = 2, .indices = &.{0} } } },
    };
    const state: Database = .{ .relations = &.{}, .externals = &.{} };
    for ([_]u64{ 0, 9_999_900 }) |start| {
        var memory: [64 * 1024]u8 = undefined;
        var fixed: std.heap.FixedBufferAllocator = .init(&memory);
        var graph = try Graph.init(fixed.allocator(), .{ .operators = &nodes }, &state, 3, .{
            .batch_size = 7,
            .morsel = .{ .scan = 0, .start = start, .end = start + 100 },
        });
        defer graph.deinit();
        const allocated = fixed.end_index;
        var count: u64 = 0;
        var pointer: ?[*]const i64 = null;
        while (try graph.next()) |batch| {
            try std.testing.expect(batch.row_count > 0 and batch.row_count <= 7);
            if (pointer) |p| try std.testing.expect(p == batch.columns[0].i64.ptr);
            pointer = batch.columns[0].i64.ptr;
            for (batch.columns[0].i64) |value| {
                try std.testing.expectEqual(@as(i64, @intCast(start + count)), value);
                count += 1;
            }
            try std.testing.expectEqual(allocated, fixed.end_index);
        }
        try std.testing.expectEqual(@as(u64, 100), count);
        try std.testing.expectEqual(@as(?Batch, null), try graph.next());
        try std.testing.expectEqual(@as(usize, 0), state.relations.len);
    }
}

test "shared graph leaves have independent cursors and support early close" {
    const cols = [_]Plan.Column{.{ .variable = 0, .type = .i64 }};
    const loc: Air.Location = .{ .line = 0, .column = 0, .start = 0, .end = 0 };
    const nodes = [_]Plan.Operator{
        .{ .columns = &cols, .location = loc, .data = .{ .scan = .{ .source = .{ .range = .{ .start = .{ .i64 = 1 }, .end = .{ .i64 = 4 } } } } } },
        .{ .columns = &cols, .location = loc, .data = .{ .union_set = .{ .left = 0, .right = 0 } } },
    };
    const state: Database = .{ .relations = &.{}, .externals = &.{} };
    var graph = try Graph.init(std.testing.allocator, .{ .operators = &nodes }, &state, 1, .{ .batch_size = 2 });
    defer graph.deinit();
    try std.testing.expectEqual(@as(usize, 0), graph.root.ordering.len);
    var count: usize = 0;
    while (try graph.next()) |batch| for (batch.columns[0].i64) |value| {
        try std.testing.expectEqual(@as(i64, @intCast(count % 3 + 1)), value);
        count += 1;
    };
    try std.testing.expectEqual(@as(usize, 6), count);
    var early = try Graph.init(std.testing.allocator, .{ .operators = &nodes }, &state, 0, .{ .batch_size = 1 });
    defer early.deinit();
    try std.testing.expectEqual(@as(i64, 1), (try early.next()).?.columns[0].i64[0]);
}

test "ordered Reduce folds across batches without allocating contribution storage" {
    const x = [_]Plan.Column{.{ .variable = 0, .type = .i64 }};
    const result = [_]Plan.Column{ .{ .variable = 1, .type = .u64 }, .{ .variable = 2, .type = .i64 } };
    const loc: Air.Location = .{ .line = 0, .column = 0, .start = 0, .end = 0 };
    const nodes = [_]Plan.Operator{
        .{ .columns = &x, .location = loc, .data = .{ .scan = .{ .source = .{ .range = .{ .start = .{ .i64 = 1 }, .end = .{ .i64 = 10001 } } } } } },
        .{ .columns = &result, .location = loc, .data = .{ .reduce = .{ .input = 0, .groups = &.{}, .aggregates = &.{
            .{ .kind = .count, .arguments = &.{.{ .column = 0 }}, .type = .u64 },
            .{ .kind = .sum, .arguments = &.{.{ .column = 0 }}, .type = .i64 },
        } } } },
    };
    const state: Database = .{ .relations = &.{}, .externals = &.{} };
    var memory: [64 * 1024]u8 = undefined;
    var fixed: std.heap.FixedBufferAllocator = .init(&memory);
    var graph = try Graph.init(fixed.allocator(), .{ .operators = &nodes }, &state, 1, .{ .batch_size = 7 });
    defer graph.deinit();
    const allocated = fixed.end_index;
    const batch = (try graph.next()).?;
    try std.testing.expectEqual(@as(u64, 10000), batch.columns[0].u64[0]);
    try std.testing.expectEqual(@as(i64, 50005000), batch.columns[1].i64[0]);
    try std.testing.expectEqual(allocated, fixed.end_index);
    for (graph.root.data.reduce.streams) |stream| try std.testing.expect(stream.sort.rows == null);
    try std.testing.expect((try graph.next()) == null);
}

test "Reduce sorts concatenated sorted streams rather than trusting batch order" {
    const x = [_]Plan.Column{.{ .variable = 0, .type = .i64 }};
    const result = [_]Plan.Column{.{ .variable = 1, .type = .u64 }};
    const loc: Air.Location = .{ .line = 0, .column = 0, .start = 0, .end = 0 };
    const nodes = [_]Plan.Operator{
        .{ .columns = &x, .location = loc, .data = .{ .scan = .{ .source = .{ .range = .{ .start = .{ .i64 = 1 }, .end = .{ .i64 = 6 } } } } } },
        .{ .columns = &x, .location = loc, .data = .{ .union_set = .{ .left = 0, .right = 0 } } },
        .{ .columns = &result, .location = loc, .data = .{ .reduce = .{ .input = 1, .groups = &.{}, .aggregates = &.{
            .{ .kind = .count, .arguments = &.{.{ .column = 0 }}, .type = .u64 },
        } } } },
    };
    const state: Database = .{ .relations = &.{}, .externals = &.{} };
    var graph = try Graph.init(std.testing.allocator, .{ .operators = &nodes }, &state, 2, .{ .batch_size = 2 });
    defer graph.deinit();
    try std.testing.expect(!graph.root.data.reduce.streams[0].sort.ordered);
    try std.testing.expectEqual(@as(u64, 5), (try graph.next()).?.columns[0].u64[0]);
    try std.testing.expect((try graph.next()) == null);
}

test "hash join swaps to smaller borrowed build and remaps output ordering" {
    const gpa = std.testing.allocator;
    var relations = [_]Relation{ try Relation.init(gpa, &.{ .i64, .string }), try Relation.init(gpa, &.{ .string, .i64 }) };
    defer for (&relations) |*relation| relation.deinit(gpa);
    try relations[0].appendRow(gpa, &.{ .{ .i64 = 2 }, .{ .string = "left" } });
    try relations[1].appendRow(gpa, &.{ .{ .string = "a" }, .{ .i64 = 2 } });
    try relations[1].appendRow(gpa, &.{ .{ .string = "b" }, .{ .i64 = 1 } });
    try relations[1].appendRow(gpa, &.{ .{ .string = "c" }, .{ .i64 = 2 } });
    try relations[1].sortAndDeduplicate(gpa);
    const left = [_]Plan.Column{ .{ .variable = 0, .type = .i64 }, .{ .variable = 1, .type = .string } };
    const right = [_]Plan.Column{ .{ .variable = 2, .type = .string }, left[0] };
    const output = left ++ [_]Plan.Column{right[0]};
    const loc: Air.Location = .{ .line = 0, .column = 0, .start = 0, .end = 0 };
    const nodes = [_]Plan.Operator{
        .{ .columns = &left, .location = loc, .data = .{ .scan = .{ .source = .{ .relation = 0 }, .arguments = &.{ .{ .column = 0 }, .{ .column = 1 } } } } },
        .{ .columns = &right, .location = loc, .data = .{ .scan = .{ .source = .{ .relation = 1 }, .arguments = &.{ .{ .column = 0 }, .{ .column = 1 } } } } },
        .{ .columns = &output, .location = loc, .data = .{ .join = .{ .left = 0, .right = 1, .keys = &.{.{ .left = 0, .right = 1 }}, .right_columns = &.{0} } } },
    };
    const state: Database = .{ .relations = &relations, .externals = &.{} };
    var graph = try Graph.init(gpa, .{ .operators = &nodes }, &state, 2, .{ .batch_size = 1 });
    defer graph.deinit();
    try std.testing.expectEqualSlices(u32, &.{ 2, 0 }, graph.root.ordering);
    for ([_][]const u8{ "a", "c" }) |expected| {
        const batch = (try graph.next()).?;
        try std.testing.expectEqual(@as(i64, 2), batch.columns[0].i64[0]);
        try std.testing.expectEqualStrings("left", batch.columns[1].stringAt(0));
        try std.testing.expectEqualStrings(expected, batch.columns[2].stringAt(0));
    }
    try std.testing.expect((try graph.next()) == null);
    const join = graph.root.data.join;
    try std.testing.expect(join.borrowed != null);
    try std.testing.expect(join.build == null);
    try std.testing.expectEqual(@as(usize, 0), join.index.?.next.len);
    try std.testing.expect(join.borrowed.?.columns[0].i64.ptr == relations[0].column(0).i64.ptr);
}

/// The joins opened for the rule of relation `name` in `source`, compiled
/// and evaluated with the optimized evaluation strategies (join order,
/// leapfrog joins, fused filters) or without: one line per join operator
/// (inputs of a leapfrog join, or `hash`), then the rule's rows.
fn renderJoins(source: [:0]const u8, name: []const u8, optimize: bool) ![]u8 {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    for (air.diagnostics) |diagnostic| std.debug.print("{s}\n", .{diagnostic.message});
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    // Only evaluation optimizes: AIR rewrites would inline or drop the rule.
    plan.optimized = optimize;
    var state = try Database.init(gpa, &plan);
    defer state.deinit(gpa);
    try Evaluator.execute(gpa, &plan, &state, .{});
    const rule = for (plan.rules) |rule| {
        if (std.mem.eql(u8, plan.relations[rule.target].name, name)) break rule;
    } else return error.MissingRule;
    var graph = try Graph.init(gpa, plan.graph, &state, rule.root, .{ .batch_size = 1024, .program = &plan });
    defer graph.deinit();
    var text: std.Io.Writer.Allocating = .init(gpa);
    errdefer text.deinit();
    try renderJoinOperators(&text.writer, graph.root);
    while (try graph.next()) |batch| for (0..batch.row_count) |row| {
        for (batch.columns, 0..) |column, i| switch (kernels.cellValue(column, row)) {
            .string => |value| try text.writer.print("{s}{s}", .{ if (i == 0) "" else " ", value }),
            inline else => |value| try text.writer.print("{s}{}", .{ if (i == 0) "" else " ", value }),
        };
        try text.writer.print("\n", .{});
    };
    return text.toOwnedSlice();
}

fn renderJoinOperators(w: *std.Io.Writer, op: *const Operator) !void {
    switch (op.data) {
        .leapfrog => |join| {
            var buffered: usize = 0;
            for (join.cursors) |cursor| buffered += @intFromBool(cursor.input.buffer != null);
            try w.print("leapfrog on {d} key column(s): {d} stored, {d} buffered, {s}\n", .{ join.key_width, join.cursors.len - buffered, buffered, if (join.driver != null) "driver" else "no driver" });
            if (join.driver) |driver| try renderJoinOperators(w, driver.operator);
            for (join.cursors) |cursor| if (cursor.input.buffer) |buffer| try renderJoinOperators(w, buffer.operator);
        },
        .join => |join| {
            try w.print("hash\n", .{});
            try renderJoinOperators(w, join.left);
            try renderJoinOperators(w, join.right);
        },
        .project => |project| try renderJoinOperators(w, project.input),
        .filter => |filter| try renderJoinOperators(w, filter.input),
        .extend => |extend| try renderJoinOperators(w, extend.input),
        else => {},
    }
}

test "a distinct projection of rows stored in its order removes their repeats" {
    // `offer` is stored ordered by `g`, so projecting it on `g` passes its
    // rows through in order: the repeats of "a" must still go, or the
    // count of each offer would multiply by its group's size.
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa,
        \\use std::count;
        \\define offer(g: string, s: i64) { ("a", 1); ("a", 2); ("a", 3); ("b", 1) }
        \\define grp(g: string) { exists s { (g, s) in offer } }
        \\define n(g: string) -> (k: u64) { g in grp and k = count { for s where (g, s) in offer } }
    );
    defer tree.deinit(gpa);
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = true });
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    var state = try Database.init(gpa, &plan);
    defer state.deinit(gpa);
    try Evaluator.execute(gpa, &plan, &state, .{});
    const n = for (plan.relations, 0..) |relation, id| {
        if (std.mem.eql(u8, relation.name, "n")) break &state.relations[id];
    } else return error.MissingRelation;
    var text: std.Io.Writer.Allocating = .init(gpa);
    defer text.deinit();
    for (0..n.row_count) |row| try text.writer.print("{s} {d}\n", .{ n.value(row, 0).string, n.value(row, 1).u64 });
    try std.testing.expectEqualStrings("a 3\nb 1\n", text.written());
}

test "a distinct projection that sorts is ordered by its own columns" {
    // The rows of each month pair it with every factory, ordered by
    // factory; the distinct projection on (m, f, month) sorts them by `m`
    // first. A leapfrog join on (f, month) that took the input's order
    // for theirs would seek past the later months' rows.
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa,
        \\use std::sum;
        \\entity FM(id: string, month: u64) { cap: f64 }
        \\define FM(f, m, c) { ("A", 1, 1.0); ("A", 2, 10.0); ("A", 3, 100.0); ("B", 1, 1000.0); ("B", 2, 10000.0); ("B", 3, 100000.0) }
        \\entity MD(month: u64);
        \\define MD { 1; 2; 3 }
        \\define capr(f: FM) -> (c: f64) { f in FM and c = f.cap }
        \\define total(m: MD) -> (t: f64) { m in MD and t = sum { capr[f] for f in FM where f.month as MD = m } }
    );
    defer tree.deinit(gpa);
    var air = try Air.analyzeWithOptions(gpa, &tree, .{ .optimize = true });
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    var state = try Database.init(gpa, &plan);
    defer state.deinit(gpa);
    try Evaluator.execute(gpa, &plan, &state, .{});
    const total = for (plan.relations, 0..) |relation, id| {
        if (std.mem.eql(u8, relation.name, "total")) break &state.relations[id];
    } else return error.MissingRelation;
    var text: std.Io.Writer.Allocating = .init(gpa);
    defer text.deinit();
    for (0..total.row_count) |row| try text.writer.print("{d} {d}\n", .{ total.value(row, 0).u64, total.value(row, 1).f64 });
    try std.testing.expectEqualStrings("1 1001\n2 10010\n3 100100\n", text.written());
}

test "joins of relations stored in key order leapfrog; others hash" {
    const source =
        \\define item(i: i64) -> (weight: i64) { (1, 10); (2, 20); (3, 30); (5, 50) }
        \\define stock(i: i64, bin: string, amount: i64) { (1, "x", 5); (3, "x", 7); (3, "y", 8); (4, "z", 1) }
        \\define price(i: i64) -> (cents: i64) { (2, 99); (3, 250); (5, 10) }
        \\define named(name: string, i: i64) { ("a", 1); ("b", 3) }
        \\define lot(i: i64, bin: string) -> (grade: i64) { (3, "y", 1); (3, "z", 2); (4, "z", 3) }
        \\define two(i: i64, w: i64, b: string, a: i64) { (i, w) in item and (i, b, a) in stock }
        \\define three(i: i64, w: i64, a: i64, c: i64) { exists b { (i, w) in item and (i, b, a) in stock and (i, c) in price } }
        \\define pair(i: i64, b: string, a: i64, g: i64) { (i, b, a) in stock and (i, b, g) in lot }
        \\define unordered(n: string, w: i64) { exists i { (n, i) in named and (i, w) in item } }
        \\define constant(i: i64, c: i64) { (i, 30) in item and (i, c) in price }
        \\define filtered(i: i64, w: i64, a: i64) { exists b { (i, w) in item and (i, b, a) in stock and a > 5 } }
        \\define streams(i: i64, w: i64, c: i64) { (i, w) in item and w > 10 and (i, c) in price and c > 10 }
        \\define sparse(i: i64, a: i64, c: i64) { exists b { (i, b, a) in stock and a >= 7 and (i, c) in price } }
    ;
    try expectJoins(source, "two", snaptest.snap(@src(),
        \\optimized:
        \\leapfrog on 1 key column(s): 2 stored, 0 buffered, no driver
        \\1 10 x 5
        \\3 30 x 7
        \\3 30 y 8
        \\unoptimized:
        \\hash
        \\1 10 x 5
        \\3 30 y 8
        \\3 30 x 7
        \\
    ));
    try expectJoins(source, "three", snaptest.snap(@src(),
        \\optimized:
        \\leapfrog on 1 key column(s): 3 stored, 0 buffered, no driver
        \\3 30 7 250
        \\3 30 8 250
        \\unoptimized:
        \\hash
        \\hash
        \\3 30 7 250
        \\3 30 8 250
        \\
    ));
    try expectJoins(source, "pair", snaptest.snap(@src(),
        \\optimized:
        \\leapfrog on 2 key column(s): 2 stored, 0 buffered, no driver
        \\3 y 8 1
        \\4 z 1 3
        \\unoptimized:
        \\hash
        \\3 y 8 1
        \\4 z 1 3
        \\
    ));
    try expectJoins(source, "unordered", snaptest.snap(@src(),
        \\optimized:
        \\hash
        \\a 10
        \\b 30
        \\unoptimized:
        \\hash
        \\a 10
        \\b 30
        \\
    ));
    try expectJoins(source, "constant", snaptest.snap(@src(),
        \\optimized:
        \\leapfrog on 1 key column(s): 1 stored, 0 buffered, driver
        \\3 250
        \\unoptimized:
        \\hash
        \\3 250
        \\
    ));
    try expectJoins(source, "filtered", snaptest.snap(@src(),
        \\optimized:
        \\leapfrog on 1 key column(s): 1 stored, 0 buffered, driver
        \\3 30 7
        \\3 30 8
        \\unoptimized:
        \\hash
        \\3 30 7
        \\3 30 8
        \\
    ));
    try expectJoins(source, "streams", snaptest.snap(@src(),
        \\optimized:
        \\leapfrog on 1 key column(s): 0 stored, 1 buffered, driver
        \\2 20 99
        \\3 30 250
        \\unoptimized:
        \\hash
        \\2 20 99
        \\3 30 250
        \\
    ));
    try expectJoins(source, "sparse", snaptest.snap(@src(),
        \\optimized:
        \\leapfrog on 1 key column(s): 1 stored, 0 buffered, driver
        \\3 7 250
        \\3 8 250
        \\unoptimized:
        \\hash
        \\3 7 250
        \\3 8 250
        \\
    ));
}

/// `renderJoins` of rule `name` is `expected`, optimized and as planned.
fn expectJoins(source: [:0]const u8, name: []const u8, expected: anytype) !void {
    const gpa = std.testing.allocator;
    var text: std.Io.Writer.Allocating = .init(gpa);
    defer text.deinit();
    for ([_]bool{ true, false }) |optimize| {
        const rendered = try renderJoins(source, name, optimize);
        defer gpa.free(rendered);
        try text.writer.print("{s}:\n{s}", .{ if (optimize) "optimized" else "unoptimized", rendered });
    }
    try expected.diff(text.written());
}
