//! Streaming reduction over globally ordered (group, contribution) tuples.
//! Each aggregate owns an independent ordered cursor. Sort establishes missing
//! ordering; the fold retains just one tuple and one accumulator per aggregate.
//!
//! Where every contribution is a distinct row of the input and every
//! aggregate an exact sum, count, minimum, maximum or mean (`hashable`), the
//! input is instead read once and each row folded into its group's
//! accumulator as it arrives (`Hashed`): nothing is materialized or sorted
//! but the groups. Exact totals do not depend on the order of the rows.
//!
//! Empty groups (`mica.md`): sum and count are zero, an aggregate with a
//! `default` (`else`) has it, the others have no value, and a row without a
//! value is not emitted. A group whose contributions are all undefined is
//! empty too: their rows never reach the reduction. Without groups there is
//! exactly one candidate row. With a `domain`, every distinct group of the
//! domain (projected onto the group variables) is a candidate too, merged in
//! group order with the input's groups; the domain is materialized once.
//!
//! A total out of range (integer overflow, a non-finite float) has no value
//! (decision 1): its group emits no row, not even the domain's zero, and the
//! group is counted (`operators.Graph.countUndefined`).
const std = @import("std");
const assert = std.debug.assert;
const Reduce = @This();
const Plan = @import("../planning/Plan.zig");
const Properties = @import("../planning/Properties.zig");
const Relation = @import("../storage/Relation.zig");
const operators = @import("operators.zig");
const kernels = @import("kernels.zig");
const Sort = @import("Sort.zig");
const Aggregates = @import("aggregates.zig");
const Grounding = @import("Grounding.zig");
const exact = @import("exact.zig");
const Statistics = @import("statistics.zig");
const Groups = @import("Groups.zig");
const profile = @import("../diagnostics/profile.zig");
const Air = @import("../language/Air.zig");
const Allocator = std.mem.Allocator;

definition: Plan.Operator.Reduce,
output: kernels.Buffer,
/// One per aggregate; empty when the input is folded by hash (`hashed`).
streams: []Stream,
hashed: ?Hashed = null,
/// Per aggregate, the status of each group of the batch being filled.
status: [][]Status,
/// Reduced groups awaiting a merge with the domain: rows
/// `pending_row..pending_count` of `pending`.
pending: kernels.Buffer,
pending_count: usize = 0,
pending_row: usize = 0,
input_done: bool = false,
/// The rows of the output batch a merge with the domain chose, and each
/// aggregate's value for a domain group without contributions.
picks: []Pick = &.{},
zeros: []Relation.Value = &.{},
domain: ?Domain = null,
/// Empty groups have a value for every aggregate (each is a sum, a count,
/// or has a default).
zeroable: bool,
/// This operator, for counting groups whose total has no value
/// (`operators.Options.undefined_rows`).
id: Plan.OpId = 0,

/// Distinct group keys of the anchoring domain, sorted like the reduction.
pub const Domain = struct {
    input: *operators.Operator,
    /// Domain column of each group column.
    columns: []const u32,
    keys: ?Relation = null,
    /// The key columns of `keys`, once loaded.
    views: []Relation.ColumnSlice = &.{},
    position: usize = 0,
};

/// A reduction folding each input row into its group's accumulators
/// (`hashable`). The groups get IDs as they appear (`Groups`); once the
/// input is consumed, they are emitted in key order (`order`), as the sorted
/// streams emit them.
const Hashed = struct {
    input: *operators.Operator,
    /// The group ID of each row of the batch being folded.
    ids: []u32,
    /// Built from the whole input on the first `fill`.
    groups: ?Groups = null,
    accumulators: []Accumulator,
    /// The group IDs in key order, owned by the graph's allocator, and the
    /// next one to emit.
    order: []u32 = &.{},
    position: usize = 0,
};

/// One aggregate's state per group: a `Reducer(M)` per group ID, stored as
/// bytes; `M` follows from the aggregate's kind and `input_type`
/// (`withMonoid`).
const Accumulator = struct {
    bytes: std.array_list.Aligned(u8, .fromByteUnits(state_alignment)) = .empty,
    /// The input column holding the value; null for a count.
    value: ?u32,
    input_type: Relation.Type,
};

const state_alignment = 16;

/// Whether a reduction with input `facts` folds its input by hash: every
/// aggregate's contributions are distinct rows of the input (so each row
/// contributes once, without deduplication) and its value a column, and
/// every aggregate is a data sum, count, minimum, maximum or mean. `logical`
/// is the reduction's output, which marks decision-valued aggregates.
pub fn hashable(definition: Plan.Operator.Reduce, logical: []const Plan.Column, facts: Properties.Facts) bool {
    var identifying: [64]u32 = undefined;
    for (definition.aggregates, logical[definition.groups.len..]) |agg, output| {
        if (output.symbolic) return false;
        switch (agg.kind) {
            .sum, .count, .min, .max, .avg => {},
            else => return false,
        }
        if (definition.groups.len + agg.arguments.len > identifying.len) return false;
        @memcpy(identifying[0..definition.groups.len], definition.groups);
        for (agg.arguments, identifying[definition.groups.len..][0..agg.arguments.len]) |argument, *column| {
            if (argument != .column) return false;
            column.* = argument.column;
        }
        if (agg.kind != .count and agg.arguments.len == 0) return false;
        if (!Properties.distinctOn(facts, identifying[0 .. definition.groups.len + agg.arguments.len])) return false;
    }
    return true;
}

/// Calls `context.run(M)` with the monoid of an aggregate of `kind` over
/// values of `input_type` (`aggregates.zig`), one of those `hashable` admits.
fn withMonoid(kind: Air.Aggregate.Kind, input_type: Relation.Type, context: anytype) operators.Error!void {
    if (kind == .count) return context.run(Aggregates.Count);
    switch (input_type) {
        inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |tag| {
            const T = @FieldType(Relation.Value, @tagName(tag));
            return switch (kind) {
                .sum => context.run(Aggregates.Sum(T)),
                .min => context.run(Aggregates.Min(T)),
                .max => context.run(Aggregates.Max(T)),
                .avg => context.run(Aggregates.Avg(T)),
                else => unreachable,
            };
        },
        else => unreachable,
    }
}

fn states(comptime M: type, accumulator: *Accumulator) []Reducer(M) {
    comptime assert(@alignOf(Reducer(M)) <= state_alignment);
    return @alignCast(std.mem.bytesAsSlice(Reducer(M), accumulator.bytes.items));
}

/// Adds the empty state of every group up to `count`.
const Grow = struct {
    accumulator: *Accumulator,
    gpa: Allocator,
    count: usize,

    fn run(grow: Grow, comptime M: type) operators.Error!void {
        const R = Reducer(M);
        const have = grow.accumulator.bytes.items.len / @sizeOf(R);
        if (have == grow.count) return;
        try grow.accumulator.bytes.ensureTotalCapacity(grow.gpa, grow.count * @sizeOf(R));
        for (have..grow.count) |_| {
            const empty: R = .{ .state = M.identity(null) };
            grow.accumulator.bytes.appendSliceAssumeCapacity(std.mem.asBytes(&empty));
        }
    }
};

/// Folds every row of `batch` into the state of its group (`ids`).
/// `storage` holds the slow path of exact float sums.
const Fold = struct {
    accumulator: *Accumulator,
    batch: Relation.Batch,
    ids: []const u32,
    storage: Allocator,

    fn run(fold: Fold, comptime M: type) operators.Error!void {
        const all = states(M, fold.accumulator);
        // The monoid reads the value from the last column of a batch.
        var value = [1]Relation.ColumnSlice{if (fold.accumulator.value) |column| fold.batch.columns[column] else undefined};
        const input = Reducer(M).bind(if (fold.accumulator.value != null) .{ .columns = &value, .row_count = fold.batch.row_count } else fold.batch);
        for (fold.ids, 0..) |id, row| try all[id].add(input, row, fold.storage);
    }
};

/// The totals of the groups `ids`, in this order, into rows `0..` of
/// `column`, and their status into `status`.
const Finish = struct {
    accumulator: *Accumulator,
    ids: []const u32,
    column: Relation.ColumnSlice,
    status: []Status,
    gpa: Allocator,

    fn run(finish: Finish, comptime M: type) operators.Error!void {
        const all = states(M, finish.accumulator);
        for (finish.ids, finish.status, 0..) |id, *status, row| status.* = switch (try all[id].finish(finish.gpa)) {
            .value => |value| blk: {
                setCell(finish.column, row, value);
                break :blk .value;
            },
            .absent => .absent,
            .undefined => .undefined,
        };
    }
};

/// An output row of a merge with the domain: a reduced group (row of
/// `pending`) or a domain group without contributions (row of the domain).
const Pick = struct { pending: bool, row: usize };

/// A reduced group: a total, none (min, max or mean of no contribution),
/// or one out of range (counted, no row).
const Status = enum(u8) { value, absent, undefined };

/// A statically bound aggregate monoid (`aggregates.zig`) folding one group.
pub fn Reducer(comptime M: type) type {
    return struct {
        const Self = @This();

        state: M.State,
        /// A contribution had no numeric value: the group has none.
        undefined: bool = false,

        pub const bind = M.bind;

        pub inline fn add(self: *Self, input: M.Input, row: usize, gpa: Allocator) !void {
            if (self.undefined) return;
            @call(.always_inline, M.add, .{ &self.state, input, row, gpa }) catch |err| switch (err) {
                error.NonFiniteAggregate => self.undefined = true,
                else => |e| return e,
            };
        }

        /// Rows `start..end` at once, where the monoid has `addRange`.
        pub inline fn addRange(self: *Self, input: M.Input, start: usize, end: usize, gpa: Allocator) !void {
            if (self.undefined) return;
            M.addRange(&self.state, input, start, end, gpa) catch |err| switch (err) {
                error.NonFiniteAggregate => self.undefined = true,
                else => |e| return e,
            };
        }

        pub fn finish(self: *Self, gpa: Allocator) !Cell {
            if (self.undefined) return .undefined;
            return switch (try M.finish(&self.state, gpa)) {
                .value => |value| .{ .value = value },
                .empty => .absent,
                .undefined => .undefined,
            };
        }
    };
}

const Stream = struct {
    sort: Sort,
    previous: kernels.Buffer,
    group_starts: []bool,
    distinct: []bool,
    batch: ?Relation.Batch = null,
    position: usize = 0,
    started: bool = false,
    empty_emitted: bool = false,
    /// Set for a decision-valued aggregate: contributions are form IDs.
    grounding: ?*Grounding = null,
    /// A decision-valued group's distinct contributions.
    members: std.ArrayList(u64) = .empty,
    /// Slow-path storage of an exact float total, reused by every group.
    digits: *exact.Digits,
    /// A statistic's contributions (`statistics.zig`) and its strings,
    /// which live as long as the graph; null for other aggregates.
    arena: ?Allocator,
    numbers: std.ArrayList(f64) = .empty,
    texts: std.ArrayList([]const u8) = .empty,
    /// The input repeats no contribution (`Properties.distinctOn`): the
    /// sort keeps groups and the value only, and every row contributes.
    distinct_contributions: bool = false,

    fn peek(s: *Stream, graph: *operators.Graph, groups: usize) operators.Error!bool {
        if (s.batch) |batch| if (s.position < batch.row_count) return true;
        while (true) {
            s.batch = try s.sort.next(graph);
            s.position = 0;
            const batch = s.batch orelse return false;
            if (batch.row_count == 0) continue;
            s.prepareMasks(batch, groups);
            return true;
        }
    }

    fn prepareMasks(s: *Stream, batch: Relation.Batch, groups: usize) void {
        const group_starts = s.group_starts[0..batch.row_count];
        const distinct = s.distinct[0..batch.row_count];
        @memset(group_starts, false);
        group_starts[0] = !s.started;
        for (batch.columns[0..groups], 0..) |column, col| {
            if (s.started and kernels.compareCells(s.previous.columns[col], 0, column, 0) != .eq)
                group_starts[0] = true;
            kernels.markAdjacentChanges(column, group_starts);
        }
        if (s.distinct_contributions) {
            @memset(distinct, true);
            return;
        }
        @memcpy(distinct, group_starts);
        for (batch.columns[groups..], groups..) |column, col| {
            if (s.started and kernels.compareCells(s.previous.columns[col], 0, column, 0) != .eq)
                distinct[0] = true;
            kernels.markAdjacentChanges(column, distinct);
        }
    }

    fn remember(s: *Stream, row: usize) void {
        for (s.previous.columns, s.batch.?.columns) |dest, source| switch (dest) {
            .string => |items| @constCast(items)[0] = .{ .text = source.stringAt(row) },
            .string_ids => unreachable,
            inline else => |items, tag| @constCast(items)[0] = @field(source, @tagName(tag))[row],
        };
    }

    /// Up to `limit` next groups: their totals into rows `0..` of
    /// `column`, their status into `status`, and with `keys` their group
    /// keys. The aggregate is dispatched once per call and the loop over
    /// groups is compiled for it (`fillWith`). Returns the number of groups,
    /// 0 at the end of input.
    fn fill(s: *Stream, graph: *operators.Graph, groups: usize, agg: Plan.Operator.Reduce.Aggregate, column: Relation.ColumnSlice, status: []Status, keys: ?[]const Relation.ColumnSlice, limit: usize) operators.Error!usize {
        if (s.grounding) |grounding| {
            const state: Aggregates.FormSum(false).State = .{ .grounding = grounding, .members = &s.members };
            return switch (agg.kind) {
                .sum => s.fillWith(Aggregates.FormSum(false), graph, groups, state, column, status, keys, limit),
                .avg => s.fillWith(Aggregates.FormSum(true), graph, groups, state, column, status, keys, limit),
                else => unreachable, // The planner admits only sum and avg.
            };
        }
        if (agg.kind == .count) return s.fillWith(Aggregates.Count, graph, groups, Aggregates.Count.identity(null), column, status, keys, limit);
        if (agg.kind.dataOnly()) {
            const shared: Statistics.Shared = .{ .parameter = agg.parameter, .arena = s.arena.?, .numbers = &s.numbers, .texts = &s.texts };
            const last = s.sort.schema[s.sort.schema.len - 1];
            switch (agg.kind) {
                .stringAgg => return s.fillWith(Statistics.Strings, graph, groups, shared, column, status, keys, limit),
                inline .median, .quantile, .stddev => |kind| switch (last) {
                    inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |tag| {
                        const M = Statistics.Numbers(kind, @FieldType(Relation.Value, @tagName(tag)));
                        return s.fillWith(M, graph, groups, shared, column, status, keys, limit);
                    },
                    else => unreachable,
                },
                // The criterion is the last column, the result before it.
                inline .argmin, .argmax => |kind| switch (last) {
                    .unknown => unreachable,
                    inline else => |tag| {
                        const B = if (tag == .string) Relation.String else @FieldType(Relation.Value, @tagName(tag));
                        const M = Statistics.Arg(if (kind == .argmin) .lt else .gt, B);
                        return s.fillWith(M, graph, groups, .{ .shared = shared }, column, status, keys, limit);
                    },
                },
                else => unreachable,
            }
        }
        // Input and result types differ for avg. Bind from the projected schema.
        const input_type = s.sort.schema[s.sort.schema.len - 1];
        switch (input_type) {
            inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |tag| {
                const T = @FieldType(Relation.Value, @tagName(tag));
                return switch (agg.kind) {
                    inline .sum, .min, .max, .avg => |kind| {
                        const M = switch (kind) {
                            .sum => Aggregates.Sum(T),
                            .min => Aggregates.Min(T),
                            .max => Aggregates.Max(T),
                            .avg => Aggregates.Avg(T),
                            else => comptime unreachable,
                        };
                        return s.fillWith(M, graph, groups, M.identity(s.digits), column, status, keys, limit);
                    },
                    .count, .argmin, .argmax, .median, .quantile, .stddev, .stringAgg => unreachable,
                };
            },
            else => unreachable,
        }
    }

    fn fillWith(s: *Stream, comptime M: type, graph: *operators.Graph, groups: usize, initial: M.State, column: Relation.ColumnSlice, status: []Status, keys: ?[]const Relation.ColumnSlice, limit: usize) operators.Error!usize {
        // A typed result column, where the monoid's result type is fixed.
        const output = if (@hasDecl(M, "Output")) @constCast(@field(column, @typeName(M.Output))) else {};
        var count: usize = 0;
        while (count < limit) : (count += 1) {
            // Per-group lists start empty (a statistic's, a form sum's).
            s.numbers.clearRetainingCapacity();
            s.texts.clearRetainingCapacity();
            s.members.clearRetainingCapacity();
            const cell = (try s.fold(M, graph, groups, initial)) orelse break;
            if (keys) |columns| for (columns, s.previous.columns[0..groups]) |dest, source| copyCell(dest, count, source, 0);
            status[count] = switch (cell) {
                .value => |value| blk: {
                    if (@hasDecl(M, "Output")) output[count] = @field(value, @typeName(M.Output)) else setCell(column, count, value);
                    break :blk .value;
                },
                .absent => .absent,
                .undefined => .undefined,
            };
        }
        return count;
    }

    fn fold(s: *Stream, comptime M: type, graph: *operators.Graph, groups: usize, initial: M.State) operators.Error!?Cell {
        var reducer: Reducer(M) = .{ .state = initial };
        if (!try s.peek(graph, groups)) {
            if (groups == 0 and !s.started and !s.empty_emitted) {
                s.empty_emitted = true;
                return try reducer.finish(graph.gpa);
            }
            return null;
        }
        s.started = true;
        var first = true;
        while (try s.peek(graph, groups)) {
            const batch = s.batch.?;
            const start = s.position;
            const input = Reducer(M).bind(batch);
            var row = start;

            // A new group always consumes its first row. A continuing group uses
            // the cross-batch comparison already recorded in the masks.
            if (!first and s.group_starts[row]) break;
            if (first or s.distinct[row])
                try reducer.add(input, row, graph.gpa);
            first = false;
            row += 1;

            // Hot loop: group boundary, distinctness, then statically bound add.
            if (s.distinct_contributions and @hasDecl(M, "addRange")) {
                // The group's rows of this batch, folded as one range.
                const end = if (std.mem.indexOfScalar(bool, s.group_starts[row..batch.row_count], true)) |offset| row + offset else batch.row_count;
                try reducer.addRange(input, row, end, graph.gpa);
                row = end;
            } else if (s.distinct_contributions) {
                while (row < batch.row_count) : (row += 1) {
                    if (s.group_starts[row]) break;
                    try reducer.add(input, row, graph.gpa);
                }
            } else while (row < batch.row_count) : (row += 1) {
                if (s.group_starts[row]) break;
                if (!s.distinct[row]) continue;
                try reducer.add(input, row, graph.gpa);
            }
            // Sort reuses its output buffer. Preserve the last tuple before refill,
            // and leave a new group's first row unconsumed.
            s.remember(row - 1);
            s.position = row;
            if (row < batch.row_count) break;
        }
        return try reducer.finish(graph.gpa);
    }
};

const Cell = union(enum) { value: Relation.Value, absent, undefined };

/// `columns` is the physical output layout; `logical` marks decision-valued
/// aggregates, which need `grounding`. `inputs` holds one cursor over the
/// input per aggregate, or a single one where `hashable` holds. `strings`, needed by a
/// statistic, must outlive the reduction's output. `input` describes the
/// input's rows: a sum, count, min, max or mean over contributions it proves
/// distinct needs no deduplication, so it sorts groups and the value only.
pub fn init(a: Allocator, inputs: []const *operators.Operator, definition: Plan.Operator.Reduce, columns: []const Plan.Column, logical: []const Plan.Column, batch_size: usize, domain: ?Domain, grounding: ?*Grounding, strings: ?Allocator, input: Properties.Facts) error{ OutOfMemory, MissingGrounding }!Reduce {
    assert(domain == null or (definition.groups.len > 0 and domain.?.columns.len == definition.groups.len));
    const hashed = hashable(definition, logical, input);
    assert(inputs.len == if (hashed) 1 else definition.aggregates.len);
    const schema = try a.alloc(Relation.Type, columns.len);
    for (columns, schema) |col, *ty| ty.* = col.type;
    const streams = try a.alloc(Stream, if (hashed) 0 else inputs.len);
    if (!hashed) for (definition.aggregates, inputs, streams, logical[definition.groups.len..]) |agg, source, *stream, output| {
        var identifying: std.ArrayList(u32) = .empty;
        try identifying.appendSlice(a, definition.groups);
        for (agg.arguments) |argument| if (argument == .column) try identifying.append(a, argument.column);
        const distinct = Properties.distinctOn(input, identifying.items);
        // Distinct contributions keep the value (the last argument) only;
        // the others just tell contributions apart. A statistic reads them
        // (argmin's result, a quantile's criterion), so it keeps them all.
        const arguments = if (distinct and !agg.kind.dataOnly() and agg.arguments.len > 1) agg.arguments[agg.arguments.len - 1 ..] else agg.arguments;
        const keys = try a.alloc(Plan.Scalar, definition.groups.len + arguments.len);
        for (definition.groups, keys[0..definition.groups.len]) |col, *key| key.* = .{ .column = col };
        @memcpy(keys[definition.groups.len..], arguments);
        // Distinct contributions need their groups together, in any order
        // within a group (sum, count, min, max and mean are exact).
        const sort = try Sort.init(a, source, keys, batch_size, !distinct, if (distinct) definition.groups.len else keys.len);
        stream.* = .{
            .sort = sort,
            .previous = try kernels.Buffer.init(a, sort.schema, 1),
            .group_starts = try a.alloc(bool, batch_size),
            .distinct = try a.alloc(bool, batch_size),
            .digits = try a.create(exact.Digits),
            .arena = strings,
            .grounding = if (output.symbolic) grounding orelse return error.MissingGrounding else null,
            .distinct_contributions = distinct,
        };
    };
    var zeroable = true;
    for (definition.aggregates) |agg| zeroable = zeroable and (agg.kind == .sum or agg.kind == .count or agg.default != null);
    const folded: ?Hashed = if (hashed) blk: {
        const accumulators = try a.alloc(Accumulator, definition.aggregates.len);
        for (accumulators, definition.aggregates) |*accumulator, agg| {
            const value: ?u32 = if (agg.kind == .count) null else agg.arguments[agg.arguments.len - 1].column;
            accumulator.* = .{ .value = value, .input_type = if (value) |column| inputs[0].columns[column].type else .u64 };
        }
        break :blk .{ .input = inputs[0], .ids = try a.alloc(u32, batch_size), .accumulators = accumulators };
    } else null;
    const status = try a.alloc([]Status, definition.aggregates.len);
    for (status) |*column| column.* = try a.alloc(Status, batch_size);
    return .{
        .definition = definition,
        .streams = streams,
        .status = status,
        .output = try kernels.Buffer.init(a, schema, batch_size),
        .pending = try kernels.Buffer.init(a, schema, if (domain != null) batch_size else 1),
        .picks = if (domain != null) try a.alloc(Pick, batch_size) else &.{},
        .zeros = if (domain != null) try a.alloc(Relation.Value, definition.aggregates.len) else &.{},
        .domain = domain,
        .zeroable = zeroable,
        .hashed = folded,
    };
}

pub fn deinit(reduce: *Reduce, gpa: Allocator) void {
    for (reduce.streams) |*stream| {
        stream.sort.deinit(gpa);
        stream.members.deinit(gpa);
    }
    if (reduce.hashed) |*hashed| {
        if (hashed.groups) |*groups| groups.deinit(gpa);
        for (hashed.accumulators) |*accumulator| accumulator.bytes.deinit(gpa);
        gpa.free(hashed.order);
    }
    if (reduce.domain) |*domain| if (domain.keys) |*keys| keys.deinit(gpa);
}

pub fn next(reduce: *Reduce, graph: *operators.Graph) operators.Error!?Relation.Batch {
    if (reduce.domain) |*domain| {
        if (domain.keys == null) try reduce.loadDomain(graph, domain);
        while (true) {
            const count = try reduce.merge(graph);
            if (count != 0) return reduce.output.batch(count);
            if (reduce.input_done and domain.position == domain.keys.?.row_count) return null;
        }
    }
    while (true) {
        const count = try reduce.fill(graph, &reduce.output, graph.options.batch_size);
        if (count == 0) return null;
        const kept = reduce.compact(graph, count);
        if (kept != 0) return reduce.output.batch(kept);
    }
}

/// Reduce up to `limit` next groups into rows `0..` of `buffer`, every
/// aggregate a batch at a time (`Stream.fill`); the statuses go to
/// `status`. Every stream sorts the same input by the same groups, so they
/// produce the same groups. Returns their number, 0 at the end.
fn fill(reduce: *Reduce, graph: *operators.Graph, buffer: *kernels.Buffer, limit: usize) operators.Error!usize {
    const groups = reduce.definition.groups.len;
    if (reduce.hashed) |*hashed| {
        const produced = try reduce.fillHashed(graph, hashed, buffer, limit);
        for (reduce.definition.aggregates, reduce.status, 0..) |agg, status, i| if (agg.default) |default| {
            for (status[0..produced], 0..) |*s, row| if (s.* == .absent) {
                setCell(buffer.columns[groups + i], row, default);
                s.* = .value;
            };
        };
        return produced;
    }
    var count: ?usize = null;
    for (reduce.streams, reduce.definition.aggregates, reduce.status, 0..) |*stream, agg, status, i| {
        const keys: ?[]const Relation.ColumnSlice = if (i == 0) buffer.columns[0..groups] else null;
        const produced = try stream.fill(graph, groups, agg, buffer.columns[groups + i], status, keys, limit);
        if (count) |c| assert(c == produced) else count = produced;
        // A group without a value takes the default (`else`): without
        // groups, the one row of an empty input.
        if (agg.default) |default| for (status[0..produced], 0..) |*s, row| if (s.* == .absent) {
            setCell(buffer.columns[groups + i], row, try emptyValue(agg, stream.grounding, default));
            s.* = .value;
        };
    }
    return count orelse 0;
}

/// `fill` for a hashed reduction: folds the whole input on the first call
/// (`build`), then emits the next groups in key order.
fn fillHashed(reduce: *Reduce, graph: *operators.Graph, hashed: *Hashed, buffer: *kernels.Buffer, limit: usize) operators.Error!usize {
    if (hashed.groups == null) try reduce.build(graph, hashed);
    const groups = &hashed.groups.?;
    const width = reduce.definition.groups.len;
    const end = @min(hashed.order.len, hashed.position + limit);
    const ids = hashed.order[hashed.position..end];
    for (buffer.columns[0..width], 0..) |dest, c| {
        const source = groups.column(c);
        for (ids, 0..) |id, row| copyCell(dest, row, source, id);
    }
    for (hashed.accumulators, reduce.definition.aggregates, reduce.status, buffer.columns[width..]) |*accumulator, agg, status, column| {
        try withMonoid(agg.kind, accumulator.input_type, Finish{ .accumulator = accumulator, .ids = ids, .column = column, .status = status[0..ids.len], .gpa = graph.gpa });
    }
    hashed.position = end;
    return ids.len;
}

/// Reads the whole input, folding each row into the accumulators of its
/// group, and orders the groups. Without groups there is one, even for an
/// empty input.
fn build(reduce: *Reduce, graph: *operators.Graph, hashed: *Hashed) operators.Error!void {
    const block = profile.beginBlock("eval.reduce_hash");
    defer profile.endBlock(block);
    const keys = reduce.definition.groups;
    const schema = try graph.arena.allocator().alloc(Relation.Type, keys.len);
    for (schema, keys) |*ty, key| ty.* = hashed.input.columns[key].type;
    hashed.groups = try Groups.init(graph.gpa, schema, graph.options.batch_size);
    const groups = &hashed.groups.?;
    const storage = graph.arena.allocator();
    while (try hashed.input.next(graph)) |batch| {
        if (batch.row_count == 0) continue;
        const ids = hashed.ids[0..batch.row_count];
        try groups.assign(graph.gpa, batch, keys, ids);
        for (hashed.accumulators, reduce.definition.aggregates) |*accumulator, agg| {
            try withMonoid(agg.kind, accumulator.input_type, Grow{ .accumulator = accumulator, .gpa = graph.gpa, .count = groups.count() });
            try withMonoid(agg.kind, accumulator.input_type, Fold{ .accumulator = accumulator, .batch = batch, .ids = ids, .storage = storage });
        }
    }
    if (keys.len == 0 and groups.count() == 0) {
        try groups.addEmptyKey(graph.gpa);
        for (hashed.accumulators, reduce.definition.aggregates) |*accumulator, agg| {
            try withMonoid(agg.kind, accumulator.input_type, Grow{ .accumulator = accumulator, .gpa = graph.gpa, .count = 1 });
        }
    }
    hashed.order = try groups.sorted(graph.gpa);
}

/// The status of group `row` of the filled batch: undefined when any
/// aggregate is, absent when any has no value.
fn rowStatus(reduce: *const Reduce, row: usize) Status {
    var result: Status = .value;
    for (reduce.status) |status| switch (status[row]) {
        .undefined => return .undefined,
        .absent => result = .absent,
        .value => {},
    };
    return result;
}

/// Drops the filled groups of `output` without a value, counting those
/// out of range; the number kept.
fn compact(reduce: *Reduce, graph: *operators.Graph, count: usize) usize {
    var kept: usize = 0;
    var undefined_groups: usize = 0;
    for (0..count) |row| switch (reduce.rowStatus(row)) {
        .value => {
            if (kept != row) for (reduce.output.columns) |column| copyCell(column, kept, column, row);
            kept += 1;
        },
        .absent => {},
        .undefined => undefined_groups += 1,
    };
    if (undefined_groups != 0) graph.countUndefined(reduce.id, undefined_groups);
    return kept;
}

/// The next output batch of the merge of reduced groups and domain groups:
/// first which rows (`picks`), then each column gathered, typed once.
/// Returns the number of rows; 0 when both are exhausted, or when the
/// reduced groups were refilled and none was picked yet.
fn merge(reduce: *Reduce, graph: *operators.Graph) operators.Error!usize {
    const domain = &reduce.domain.?;
    const keys = &domain.keys.?;
    const groups = reduce.definition.groups.len;
    var count: usize = 0;
    while (count < graph.options.batch_size) {
        if (reduce.pending_row == reduce.pending_count and !reduce.input_done) {
            // Picks name rows of `pending`: emit them before it is refilled.
            if (count != 0) break;
            reduce.pending_count = try reduce.fill(graph, &reduce.pending, graph.options.batch_size);
            reduce.pending_row = 0;
            reduce.input_done = reduce.pending_count == 0;
        }
        const have_pending = reduce.pending_row < reduce.pending_count;
        const pending = reduce.pending_row;
        const domain_left = domain.position < keys.row_count;
        if (!have_pending and !domain_left) break;
        const order: std.math.Order = if (!have_pending) .gt else if (!domain_left) .lt else blk: {
            for (reduce.pending.columns[0..groups], domain.views) |column, view| {
                const result = kernels.compareCells(column, pending, view, domain.position);
                if (result != .eq) break :blk result;
            }
            break :blk .eq;
        };
        switch (order) {
            .lt, .eq => {
                reduce.pending_row += 1;
                if (order == .eq) domain.position += 1;
                switch (reduce.rowStatus(pending)) {
                    .value => {},
                    // The group exists but has no value: it suppresses the
                    // domain's zero.
                    .undefined => {
                        graph.countUndefined(reduce.id, 1);
                        continue;
                    },
                    .absent => unreachable, // Groups from the input have members.
                }
                reduce.picks[count] = .{ .pending = true, .row = pending };
                count += 1;
            },
            .gt => {
                const position = domain.position;
                domain.position += 1;
                if (!reduce.zeroable) continue;
                reduce.picks[count] = .{ .pending = false, .row = position };
                count += 1;
            },
        }
    }
    const picks = reduce.picks[0..count];
    for (reduce.output.columns[0..groups], reduce.pending.columns[0..groups], domain.views) |dest, source, view| gatherGroup(dest, source, view, picks);
    for (reduce.output.columns[groups..], reduce.pending.columns[groups..], reduce.zeros) |dest, source, zero| gatherValue(dest, source, zero, picks);
    return count;
}

/// A group column of the merged rows: a reduced group's from `source`
/// (a buffer), a domain group's from `view` (a stored relation).
fn gatherGroup(dest: Relation.ColumnSlice, source: Relation.ColumnSlice, view: Relation.ColumnSlice, picks: []const Pick) void {
    switch (dest) {
        .string => |items| {
            const reduced = source.string;
            const stored = view.string_ids;
            for (@constCast(items[0..picks.len]), picks) |*item, pick| {
                item.* = if (pick.pending) reduced[pick.row] else .{ .text = stored.table.get(stored.ids[pick.row]) };
            }
        },
        .string_ids => unreachable,
        inline else => |items, tag| {
            const reduced = @field(source, @tagName(tag));
            const stored = @field(view, @tagName(tag));
            for (@constCast(items[0..picks.len]), picks) |*item, pick| item.* = if (pick.pending) reduced[pick.row] else stored[pick.row];
        },
    }
}

/// A value column of the merged rows: a reduced group's from `source`, a
/// domain group's `zero`.
fn gatherValue(dest: Relation.ColumnSlice, source: Relation.ColumnSlice, zero: Relation.Value, picks: []const Pick) void {
    switch (dest) {
        .string_ids => unreachable,
        inline else => |items, tag| {
            const T = @typeInfo(@TypeOf(items)).pointer.child;
            const reduced = @field(source, @tagName(tag));
            const output = @constCast(items[0..picks.len]);
            // Domain rows are picked only when every aggregate has a value
            // for them (`zeroable`), of the column's type.
            const domain_rows = for (picks) |pick| {
                if (!pick.pending) break true;
            } else false;
            if (!domain_rows) {
                for (output, picks) |*item, pick| item.* = reduced[pick.row];
                return;
            }
            const empty = kernels.constant(T, zero);
            for (output, picks) |*item, pick| item.* = if (pick.pending) reduced[pick.row] else empty;
        },
    }
}

/// Materialize the domain's distinct group keys, sorted.
fn loadDomain(reduce: *Reduce, graph: *operators.Graph, domain: *Domain) operators.Error!void {
    const groups = reduce.definition.groups.len;
    const schema = try graph.arena.allocator().alloc(Relation.Type, groups);
    for (schema, reduce.output.columns[0..groups]) |*ty, column| ty.* = column.columnType();
    var keys = try Relation.init(graph.gpa, schema);
    errdefer keys.deinit(graph.gpa);
    const views = try graph.arena.allocator().alloc(Relation.ColumnSlice, groups);
    while (try domain.input.next(graph)) |batch| {
        for (views, domain.columns) |*view, col| view.* = batch.columns[col];
        try keys.appendBatch(graph.gpa, .{ .columns = views, .row_count = batch.row_count });
    }
    try keys.sortAndDeduplicate(graph.gpa);
    domain.keys = keys;
    domain.views = try graph.arena.allocator().alloc(Relation.ColumnSlice, groups);
    for (domain.views, 0..) |*view, col| view.* = domain.keys.?.column(col);
    // The value of each aggregate for a group without contributions: sum
    // and count have one, the others their default if any (`zeroable`).
    for (reduce.zeros, reduce.definition.aggregates, 0..) |*zero, agg, i| {
        // A hashed reduction has no decision-valued aggregate.
        const grounding = if (reduce.streams.len != 0) reduce.streams[i].grounding else null;
        zero.* = switch (agg.kind) {
            .count => .{ .u64 = 0 },
            .sum => if (grounding) |g| .{ .u64 = try g.constant(0) } else switch (agg.type) {
                inline .u8, .u32, .u64, .u128, .i32, .i64, .f32, .f64 => |tag| @unionInit(Relation.Value, @tagName(tag), 0),
                else => unreachable,
            },
            else => if (agg.default) |default| try emptyValue(agg, grounding, default) else .{ .u64 = 0 },
        };
    }
}

/// The cell of a default for an empty group: the value, or for a
/// decision-dependent aggregate (an average) the form of that constant.
fn emptyValue(agg: Plan.Operator.Reduce.Aggregate, decisions: ?*Grounding, default: Relation.Value) operators.Error!Relation.Value {
    const grounding = decisions orelse return default;
    const number: f64 = switch (default) {
        inline .u8, .u32, .u64, .u128, .i32, .i64 => |v| @floatFromInt(v),
        inline .f32, .f64 => |v| @floatCast(v),
        else => unreachable,
    };
    assert(agg.kind == .avg);
    return .{ .u64 = try grounding.constant(number) };
}

fn copyCell(dest: Relation.ColumnSlice, row: usize, source: Relation.ColumnSlice, from: usize) void {
    switch (dest) {
        .string => |items| @constCast(items)[row] = .{ .text = source.stringAt(from) },
        .string_ids => unreachable,
        inline else => |items, tag| @constCast(items)[row] = @field(source, @tagName(tag))[from],
    }
}

fn setCell(column: Relation.ColumnSlice, row: usize, value: Relation.Value) void {
    switch (column) {
        .string_ids => unreachable,
        inline else => |items| @constCast(items)[row] = kernels.constant(@typeInfo(@TypeOf(items)).pointer.child, value),
    }
}
