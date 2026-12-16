//! Leapfrog join of stored relations on a shared key prefix, without a build
//! phase: the single-variable step of leapfrog triejoin, generalized from one
//! key column to a prefix of `key_width` columns compared as a tuple.
//!
//! Every input is a stored relation in sorted, distinct row order
//! (`Relation.sorted_unique`) whose first `key_width` columns are the join
//! key, so each input is ordered by the key. One cursor per input walks its
//! rows forward only. The cursors leapfrog: each seeks to the first row whose
//! key is not below the largest current key, until all agree on a key. Then
//! every cursor's run of rows with that key is known, the product of the
//! runs is emitted, and all cursors move past their runs.
//!
//! A seek gallops from the cursor's row (1, 2, 4, ... rows ahead, then a
//! binary search of the last interval), so it costs the logarithm of the
//! distance skipped: dense keys behave like a merge join, sparse ones skip.
//!
//! Besides the stored inputs, one input may be a `Driver`: any operator
//! whose stream is ordered by the key (`Operator.ordering`). A stream cannot
//! seek backwards or be read twice, so the driver is walked row by row: for
//! each of its rows the stored cursors seek to its key, and when a stored
//! key is ahead the driver skips forward, galloping within its current
//! batch, and past it by asking its operator to skip (`Operator.skipBelow`:
//! a scan under filters and projections seeks its relation). The stored
//! cursors stay at the start of their runs, since the driver's next row may
//! repeat the key. Nothing of the stream is buffered: a batch of output
//! ends where a batch of the driver ends.
//!
//! A second stream ordered by the key cannot drive as well: rows of a key
//! must be read again for every matching row of the driver. Such an input
//! is buffered (`Input.buffer`): on the first `next` its whole stream is
//! copied, in its order, into a relation the cursor then seeks like a
//! stored one. That costs the copy a hash join's build side costs, but no
//! hash table.
//!
//! Output rows are ordered by the key, then by the remaining columns of
//! input 0, of input 1, and so on (`orderingOf`); with a driver, by the
//! key and then the driver's own order. Rows of an input that differ only
//! in columns the output leaves out yield duplicates, as a hash join of the
//! projected inputs would: streams are bags.
//!
//! The driver is read to its end even after a stored input is exhausted, as
//! a hash join reads all of its probe side, so partial operations below it
//! see the same rows. When a stored input is empty, nothing is read.
//!
//! Lifetimes: the operator borrows the relations, which must outlive it and
//! stay unchanged. Its own memory (cursors, selections, the output buffer)
//! is allocated once in the arena passed to `init`. A batch returned by
//! `next` is valid until the next call; string cells borrow the relations
//! and the driver's current batch.
//!
//! The cursor is the interface a multi-variable triejoin extends: `seek` and
//! the run `[row, run_end)` are its `seek` and `next`; opening a level means
//! leapfrogging the next key column within the current runs.
const std = @import("std");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Leapfrog = @This();
const Relation = @import("../storage/Relation.zig");
const Plan = @import("../planning/Plan.zig");
const kernels = @import("kernels.zig");
const operators = @import("operators.zig");
const progress = @import("../diagnostics/progress.zig");
const snaptest = @import("../testing/snaptest.zig");

cursors: []Cursor,
driver: ?Driver,
key_width: u32,
outputs: []const Output,
output: kernels.Buffer,
/// Ascending lexicographic prefix of the output (`Operator.ordering`).
ordering: []const u32,
/// Whether the cursors stand on a key whose runs are being emitted.
in_run: bool = false,
/// Whether the buffered inputs hold their streams.
loaded: bool = false,
/// A stored input has no rows left: nothing more matches.
exhausted: bool = false,
done: bool = false,
span: ?progress.Stream = null,
driver_rows: u64 = 0,
output_rows: u64 = 0,
batches: usize = 0,

/// The rows `[start, end)` of a relation ordered by the key, whose rank `r`
/// is its column `ranks[r]`, and the variable each of its columns binds in
/// the join (null: not read), for whoever plans with the operator; the join
/// itself reads only `outputs` and the key columns.
pub const Input = struct {
    relation: *const Relation,
    start: usize,
    end: usize,
    ranks: []const u32,
    variables: []const ?Plan.VariableId,
    /// The stream `relation` is filled from on the first `next` (`start`
    /// and `end` are then unused). The relation is empty until then, has
    /// the stream's columns, and is owned by the caller, as is its memory.
    buffer: ?struct { operator: *operators.Operator, relation: *Relation } = null,
};

/// An output column: column `column` of stored input `cursor`, or of the
/// driver's stream when `cursor` is `from_driver`.
pub const Output = struct { cursor: u32, column: u32 };
pub const from_driver = std.math.maxInt(u32);

/// An input read as a stream ordered by the key: `ranks[r]` is its column
/// holding key rank `r`, and its ordering starts with those columns.
pub const Driver = struct {
    operator: *operators.Operator,
    ranks: []const u32,
    /// The current batch and the row in it; null before the first batch.
    batch: ?Relation.Batch = null,
    row: usize = 0,
    /// The key columns of the current batch, by rank.
    keys: []Relation.ColumnSlice,
    /// Row of the current batch per output row of the batch being filled.
    selected: []usize,
};

pub const Cursor = struct {
    input: Input,
    /// Every column of the relation, all of its rows.
    columns: []Relation.ColumnSlice,
    /// The key columns among them, by rank.
    key_columns: []Relation.ColumnSlice,
    /// The current row; `end` when exhausted.
    row: usize,
    end: usize,
    /// On a match: the end of the rows sharing the matched key.
    run_end: usize = 0,
    /// The row of the run in the product being emitted.
    at: usize = 0,
    /// Source row per output row of the batch being filled.
    selected: []usize,

    fn keys(cursor: *const Cursor, key_width: u32) []const Relation.ColumnSlice {
        assert(cursor.key_columns.len == key_width);
        return cursor.key_columns;
    }

    /// View rows `[start, end)` of the relation, which must not change after.
    fn open(cursor: *Cursor, start: usize, end: usize) void {
        const relation = cursor.input.relation;
        assert(start <= end and end <= relation.row_count);
        _ = relation.view(0, relation.row_count, cursor.columns);
        for (cursor.key_columns, cursor.input.ranks) |*key, column| key.* = cursor.columns[column];
        cursor.row = start;
        cursor.end = end;
    }
};

/// Order of key `row` of `keys` and key `other_row` of `other`, each the key
/// columns by rank.
fn compareKeys(keys: []const Relation.ColumnSlice, row: usize, other: []const Relation.ColumnSlice, other_row: usize) std.math.Order {
    for (keys, other) |mine, theirs| {
        const result = kernels.compareCells(mine, row, theirs, other_row);
        if (result != .eq) return result;
    }
    return .eq;
}

/// The first row in `[from, end)` of `keys` whose key is not below key
/// `target_row` of `target`; `end` when there is none.
pub fn seekKeys(keys: []const Relation.ColumnSlice, from: usize, end: usize, target: []const Relation.ColumnSlice, target_row: usize) usize {
    if (keys.len == 1) switch (keys[0]) {
        // Text compares through the string tables, and `bool` has no `<`.
        .string, .string_ids, .bool => {},
        inline else => |values, tag| {
            const Below = struct {
                values: @TypeOf(values),
                target: @typeInfo(@TypeOf(values)).pointer.child,
                fn below(context: @This(), row: usize) bool {
                    return context.values[row] < context.target;
                }
            };
            return lowerBound(Below{ .values = values, .target = @field(target[0], @tagName(tag))[target_row] }, from, end);
        },
    };
    const Below = struct {
        keys: []const Relation.ColumnSlice,
        target: []const Relation.ColumnSlice,
        target_row: usize,
        fn below(context: @This(), row: usize) bool {
            return compareKeys(context.keys, row, context.target, context.target_row) == .lt;
        }
    };
    return lowerBound(Below{ .keys = keys, .target = target, .target_row = target_row }, from, end);
}

/// The first row in `[from, end)` that is not `context.below`, which holds
/// for a prefix of the rows; `end` when all are below. Gallops from `from`.
fn lowerBound(context: anytype, from: usize, end: usize) usize {
    assert(from <= end);
    if (from == end or !context.below(from)) return from;
    var low = from;
    var step: usize = 1;
    while (low + step < end and context.below(low + step)) {
        low += step;
        step *= 2;
    }
    // `low` is below; `high` is not, or is `end`.
    var high = @min(low + step, end);
    while (high - low > 1) {
        const middle = low + (high - low) / 2;
        if (context.below(middle)) low = middle else high = middle;
    }
    return high;
}

/// What `init` needs of a driver: its operator, its column per key rank,
/// and the leading columns of its ordering after the key that the output
/// keeps, as output positions.
pub const Stream = struct { operator: *operators.Operator, ranks: []const u32, ordering: []const u32 };

/// A join of `inputs` and, if any, the stream `driver` (two or more in all)
/// on the first `key_width` columns of each input, producing `outputs` with
/// the column types `schema`. Everything is allocated in `arena`; `inputs`,
/// `outputs` and the driver's slices must live as long.
pub fn init(arena: Allocator, inputs: []const Input, driver: ?Stream, key_width: u32, outputs: []const Output, schema: []const Relation.Type, batch_size: usize) Allocator.Error!Leapfrog {
    assert(inputs.len >= 1 and inputs.len + @intFromBool(driver != null) >= 2);
    assert(key_width >= 1 and batch_size >= 1 and outputs.len == schema.len);
    const cursors = try arena.alloc(Cursor, inputs.len);
    for (cursors, inputs) |*cursor, input| {
        const relation = input.relation;
        assert(input.ranks.len == key_width and input.variables.len == relation.schema.len);
        // The key columns of all inputs have the same types.
        for (input.ranks, inputs[0].ranks) |column, first| assert(relation.schema[column] == inputs[0].relation.schema[first]);
        cursor.* = .{
            .input = input,
            .columns = try arena.alloc(Relation.ColumnSlice, relation.schema.len),
            .key_columns = try arena.alloc(Relation.ColumnSlice, key_width),
            .row = 0,
            .end = 0,
            .selected = try arena.alloc(usize, batch_size),
        };
        if (input.buffer) |buffer| {
            assert(buffer.relation == relation and relation.row_count == 0);
        } else {
            // Sorted by all columns, so by the key when it leads them.
            assert(relation.sorted_unique);
            for (input.ranks, 0..) |column, rank| assert(column == rank);
            cursor.open(input.start, input.end);
        }
    }
    for (outputs, schema) |column, ty| {
        if (column.cursor == from_driver) assert(driver.?.operator.columns[column.column].type == ty) else assert(inputs[column.cursor].relation.schema[column.column] == ty);
    }
    if (driver) |stream| {
        assert(stream.ranks.len == key_width and stream.operator.ordering.len >= key_width);
        for (stream.ranks, stream.operator.ordering[0..key_width], inputs[0].ranks) |column, ordered, first| {
            assert(column == ordered and stream.operator.columns[column].type == inputs[0].relation.schema[first]);
        }
    }
    return .{
        .cursors = cursors,
        .driver = if (driver) |stream| .{
            .operator = stream.operator,
            .ranks = stream.ranks,
            .keys = try arena.alloc(Relation.ColumnSlice, key_width),
            .selected = try arena.alloc(usize, batch_size),
        } else null,
        .key_width = key_width,
        .outputs = outputs,
        .output = try .init(arena, schema, batch_size),
        .ordering = try orderingOf(arena, inputs, driver, key_width, outputs),
    };
}

/// The ordered prefix of the output: the key columns by rank, then every
/// other column of input 0 in its order, then of input 1, and so on, up to
/// the first column the output leaves out. With a driver, its rows come in
/// its own order instead: the key, then the rest of its ordering.
fn orderingOf(arena: Allocator, inputs: []const Input, driver: ?Stream, key_width: u32, outputs: []const Output) Allocator.Error![]const u32 {
    var ordering: std.ArrayList(u32) = try .initCapacity(arena, outputs.len);
    for (0..key_width) |rank| {
        // Every input holds the same value at a key rank.
        const index = for (outputs, 0..) |column, i| {
            const ranks = if (column.cursor == from_driver) driver.?.ranks else inputs[column.cursor].ranks;
            if (column.column == ranks[rank]) break i;
        } else return ordering.items;
        ordering.appendAssumeCapacity(@intCast(index));
    }
    if (driver) |stream| {
        for (stream.ordering) |index| if (std.mem.indexOfScalar(u32, ordering.items, index) == null) ordering.appendAssumeCapacity(index);
        return ordering.items;
    }
    for (inputs, 0..) |input, cursor| for (key_width..input.relation.schema.len) |source| {
        // A buffered stream is in its own order, not that of its columns.
        if (input.buffer != null) return ordering.items;
        const index = for (outputs, 0..) |column, i| {
            if (column.cursor == cursor and column.column == source) break i;
        } else return ordering.items;
        ordering.appendAssumeCapacity(@intCast(index));
    };
    return ordering.items;
}

/// The key rank at which an input binds `variable`, if any.
pub fn keyRank(join: *const Leapfrog, variable: Plan.VariableId) ?u32 {
    for (join.cursors) |cursor| for (cursor.input.ranks, 0..) |column, rank| {
        if (cursor.input.variables[column] == variable) return @intCast(rank);
    };
    if (join.driver) |driver| for (driver.ranks, 0..) |column, rank| {
        if (driver.operator.columns[column].variable == variable) return @intCast(rank);
    };
    return null;
}

pub fn endSpan(join: *Leapfrog) void {
    const span = join.span orelse return;
    var stored_rows: u64 = 0;
    for (join.cursors) |cursor| {
        stored_rows += if (cursor.input.buffer) |buffer| buffer.relation.row_count else cursor.input.end - cursor.input.start;
    }
    span.end(.{
        .stored_rows = stored_rows,
        .driver_rows = join.driver_rows,
        .output_rows = join.output_rows,
        .batches = join.batches,
        .complete = join.done,
    });
    join.span = null;
}

pub fn next(join: *Leapfrog, graph: *operators.Graph) operators.Error!?Relation.Batch {
    if (!join.loaded) {
        if (progress.spans != null) {
            try graph.traced_leapfrogs.append(graph.arena.allocator(), join);
            join.span = progress.Stream.start("Leapfrog join", .{
                .stage = if (progress.evaluation) |timer| timer.name else null,
                .keys = join.key_width,
                .stored_inputs = join.cursors.len,
                .driven = join.driver != null,
            });
        }
        join.loaded = true;
        for (join.cursors) |*cursor| if (cursor.input.buffer) |buffer| {
            if (buffer.operator.exactRows()) |rows| try buffer.relation.ensureTotalCapacityPrecise(graph.gpa, std.math.cast(usize, rows) orelse return error.TooManyRows);
            while (try buffer.operator.next(graph)) |batch| try buffer.relation.appendBatch(graph.gpa, batch);
            cursor.open(0, buffer.relation.row_count);
        };
    }
    const result = if (join.driver != null) try join.nextDriven(graph) else join.nextStored();
    if (result) |batch| {
        join.output_rows += batch.row_count;
        if (progress.evaluation) |timer| timer.joined(join.output_rows);
        join.batches += 1;
    }
    if (join.done) join.endSpan();
    return result;
}

fn nextStored(join: *Leapfrog) ?Relation.Batch {
    if (join.done) return null;
    const capacity = join.cursors[0].selected.len;
    var count: usize = 0;
    while (count < capacity) {
        if (!join.in_run and !join.match()) {
            join.done = true;
            break;
        }
        while (count < capacity) {
            for (join.cursors) |*cursor| cursor.selected[count] = cursor.at;
            count += 1;
            if (!join.advance()) break;
        }
    }
    return join.gather(count);
}

fn nextDriven(join: *Leapfrog, graph: *operators.Graph) operators.Error!?Relation.Batch {
    if (join.done) return null;
    const driver = &join.driver.?;
    if (driver.batch == null) for (join.cursors) |cursor| if (cursor.row == cursor.end) {
        join.done = true;
        return null;
    };
    const capacity = driver.selected.len;
    var count: usize = 0;
    while (count < capacity) {
        if (driver.batch == null or driver.row == driver.batch.?.row_count) {
            // Selected rows read the current batch: emit them first.
            if (count != 0) break;
            const batch = (try driver.operator.next(graph)) orelse {
                join.done = true;
                break;
            };
            driver.batch = batch;
            join.driver_rows += batch.row_count;
            driver.row = 0;
            for (driver.keys, driver.ranks) |*key, column| key.* = batch.columns[column];
        }
        if (join.exhausted) {
            driver.row = driver.batch.?.row_count;
            continue;
        }
        if (!join.in_run and !join.matchDriver()) continue;
        while (count < capacity) {
            driver.selected[count] = driver.row;
            for (join.cursors) |*cursor| cursor.selected[count] = cursor.at;
            count += 1;
            if (join.advanceRuns()) continue;
            // The stored cursors keep their rows: the next driver row may
            // hold the same key.
            join.in_run = false;
            driver.row += 1;
            break;
        }
    }
    return join.gather(count);
}

fn gather(join: *Leapfrog, count: usize) ?Relation.Batch {
    if (count == 0) return null;
    for (join.outputs, 0..) |column, dest| {
        if (column.cursor == from_driver) {
            const driver = &join.driver.?;
            join.output.gather(dest, driver.batch.?.columns[column.column], driver.selected[0..count]);
        } else {
            const cursor = &join.cursors[column.cursor];
            join.output.gather(dest, cursor.columns[column.column], cursor.selected[0..count]);
        }
    }
    return join.output.batch(count);
}

/// Leapfrog the cursors to the next key all of them hold and set their
/// runs; false when an input is exhausted first.
fn match(join: *Leapfrog) bool {
    assert(!join.in_run);
    const cursors = join.cursors;
    const width = join.key_width;
    for (cursors) |cursor| if (cursor.row == cursor.end) return false;
    // `agree` cursors, those before `i` cyclically back to `highest`, stand
    // on the largest current key.
    var highest: usize = 0;
    var agree: usize = 1;
    var i: usize = 1;
    while (agree < cursors.len) : (i = (i + 1) % cursors.len) {
        const cursor = &cursors[i];
        const target = &cursors[highest];
        cursor.row = seekKeys(cursor.keys(width), cursor.row, cursor.end, target.keys(width), target.row);
        if (cursor.row == cursor.end) return false;
        if (compareKeys(cursor.keys(width), cursor.row, target.keys(width), target.row) == .eq) {
            agree += 1;
        } else {
            highest = i;
            agree = 1;
        }
    }
    join.setRuns();
    return true;
}

/// Move the stored cursors to the key of the driver's current row, or the
/// driver forward within its batch to the first key all stored inputs hold,
/// and set the runs. False when the driver's batch has no such row left
/// (its row is then past the batch) or a stored input is `exhausted`.
fn matchDriver(join: *Leapfrog) bool {
    assert(!join.in_run and !join.exhausted);
    const driver = &join.driver.?;
    const rows = driver.batch.?.row_count;
    const width = join.key_width;
    var agree: usize = 0;
    var i: usize = 0;
    while (agree < join.cursors.len) : (i = (i + 1) % join.cursors.len) {
        const cursor = &join.cursors[i];
        cursor.row = seekKeys(cursor.keys(width), cursor.row, cursor.end, driver.keys, driver.row);
        if (cursor.row == cursor.end) {
            join.exhausted = true;
            return false;
        }
        if (compareKeys(cursor.keys(width), cursor.row, driver.keys, driver.row) == .eq) {
            agree += 1;
            continue;
        }
        // The stored key is ahead: the driver skips to it, and every
        // stored cursor is checked against its new row.
        driver.row = seekKeys(driver.keys, driver.row, rows, cursor.keys(width), cursor.row);
        if (driver.row == rows) {
            // The rest of the batch is below the stored key, and so may be
            // much of the stream: let its source skip ahead.
            driver.operator.skipBelow(driver.ranks, cursor.keys(width), cursor.row);
            return false;
        }
        agree = 0;
    }
    join.setRuns();
    return true;
}

/// With all stored cursors on one key: their runs of rows with that key.
fn setRuns(join: *Leapfrog) void {
    const width = join.key_width;
    for (join.cursors) |*cursor| {
        var run_end = cursor.row + 1;
        while (run_end < cursor.end and compareKeys(cursor.keys(width), run_end, cursor.keys(width), cursor.row) == .eq) run_end += 1;
        cursor.run_end = run_end;
        cursor.at = cursor.row;
    }
    join.in_run = true;
}

/// Step to the next row of the product of the stored runs, the last input
/// fastest; false when the product is complete (every `at` is back at the
/// start of its run).
fn advanceRuns(join: *Leapfrog) bool {
    assert(join.in_run);
    var i = join.cursors.len;
    while (i != 0) {
        i -= 1;
        const cursor = &join.cursors[i];
        cursor.at += 1;
        if (cursor.at < cursor.run_end) return true;
        cursor.at = cursor.row;
    }
    return false;
}

/// `advanceRuns`, and when the product is complete the cursors move past
/// their runs.
fn advance(join: *Leapfrog) bool {
    if (join.advanceRuns()) return true;
    for (join.cursors) |*cursor| cursor.row = cursor.run_end;
    join.in_run = false;
    return false;
}

/// Renders the rows of a join of `relations` on `key_width` columns that
/// outputs `outputs`, in batches of `batch_size`.
fn renderJoin(relations: []const *const Relation, key_width: u32, outputs: []const Output, batch_size: usize) ![]u8 {
    const gpa = std.testing.allocator;
    var arena_state = std.heap.ArenaAllocator.init(gpa);
    defer arena_state.deinit();
    const arena = arena_state.allocator();
    const inputs = try arena.alloc(Input, relations.len);
    for (inputs, relations) |*input, relation| {
        const variables = try arena.alloc(?Plan.VariableId, relation.schema.len);
        @memset(variables, null);
        const ranks = try arena.alloc(u32, key_width);
        for (ranks, 0..) |*column, rank| column.* = @intCast(rank);
        input.* = .{ .relation = relation, .start = 0, .end = relation.row_count, .ranks = ranks, .variables = variables };
    }
    const schema = try arena.alloc(Relation.Type, outputs.len);
    for (schema, outputs) |*ty, column| ty.* = relations[column.cursor].schema[column.column];
    var join = try Leapfrog.init(arena, inputs, null, key_width, outputs, schema, batch_size);
    var text: std.Io.Writer.Allocating = .init(gpa);
    errdefer text.deinit();
    try text.writer.print("ordering:", .{});
    for (join.ordering) |column| try text.writer.print(" c{d}", .{column});
    try text.writer.print("\n", .{});
    while (join.nextStored()) |batch| {
        try std.testing.expect(batch.row_count >= 1 and batch.row_count <= batch_size);
        for (0..batch.row_count) |row| {
            for (batch.columns, 0..) |column, i| {
                if (i != 0) try text.writer.print(" ", .{});
                switch (kernels.cellValue(column, row)) {
                    .string => |value| try text.writer.print("{s}", .{value}),
                    inline else => |value| try text.writer.print("{}", .{value}),
                }
            }
            try text.writer.print("\n", .{});
        }
    }
    try std.testing.expectEqual(@as(?Relation.Batch, null), join.nextStored());
    return text.toOwnedSlice();
}

fn relationOf(schema: []const Relation.Type, rows: []const []const Relation.Value) !Relation {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, schema);
    errdefer relation.deinit(gpa);
    for (rows) |row| try relation.appendRow(gpa, row);
    try relation.sortAndDeduplicate(gpa);
    return relation;
}

test "two inputs: a unique key against runs, with gaps on both sides" {
    const gpa = std.testing.allocator;
    var entity = try relationOf(&.{ .i64, .string }, &.{
        &.{ .{ .i64 = 1 }, .{ .string = "one" } },
        &.{ .{ .i64 = 3 }, .{ .string = "three" } },
        &.{ .{ .i64 = 4 }, .{ .string = "four" } },
        &.{ .{ .i64 = 9 }, .{ .string = "nine" } },
    });
    defer entity.deinit(gpa);
    var facts = try relationOf(&.{ .i64, .i64 }, &.{
        &.{ .{ .i64 = 0 }, .{ .i64 = 100 } },
        &.{ .{ .i64 = 3 }, .{ .i64 = 30 } },
        &.{ .{ .i64 = 3 }, .{ .i64 = 31 } },
        &.{ .{ .i64 = 5 }, .{ .i64 = 50 } },
        &.{ .{ .i64 = 9 }, .{ .i64 = 90 } },
        &.{ .{ .i64 = 9 }, .{ .i64 = 91 } },
        &.{ .{ .i64 = 9 }, .{ .i64 = 92 } },
    });
    defer facts.deinit(gpa);
    // Batches smaller than a run split it across calls.
    for ([_]usize{ 2, 1024 }) |batch_size| {
        const rendered = try renderJoin(&.{ &entity, &facts }, 1, &.{ .{ .cursor = 0, .column = 0 }, .{ .cursor = 0, .column = 1 }, .{ .cursor = 1, .column = 1 } }, batch_size);
        defer gpa.free(rendered);
        try snaptest.snap(@src(),
            \\ordering: c0 c1 c2
            \\3 three 30
            \\3 three 31
            \\9 nine 90
            \\9 nine 91
            \\9 nine 92
            \\
        ).diff(rendered);
    }
}

test "runs on both sides multiply, and a dropped column ends the ordering" {
    const gpa = std.testing.allocator;
    var left = try relationOf(&.{ .string, .i64 }, &.{
        &.{ .{ .string = "a" }, .{ .i64 = 1 } },
        &.{ .{ .string = "a" }, .{ .i64 = 2 } },
        &.{ .{ .string = "b" }, .{ .i64 = 3 } },
        &.{ .{ .string = "d" }, .{ .i64 = 4 } },
    });
    defer left.deinit(gpa);
    var right = try relationOf(&.{ .string, .i64, .i64 }, &.{
        &.{ .{ .string = "a" }, .{ .i64 = 10 }, .{ .i64 = 7 } },
        &.{ .{ .string = "a" }, .{ .i64 = 20 }, .{ .i64 = 7 } },
        &.{ .{ .string = "c" }, .{ .i64 = 30 }, .{ .i64 = 7 } },
        &.{ .{ .string = "d" }, .{ .i64 = 40 }, .{ .i64 = 7 } },
    });
    defer right.deinit(gpa);
    const rendered = try renderJoin(&.{ &left, &right }, 1, &.{ .{ .cursor = 1, .column = 1 }, .{ .cursor = 1, .column = 0 }, .{ .cursor = 0, .column = 1 } }, 3);
    defer gpa.free(rendered);
    try snaptest.snap(@src(),
        \\ordering: c1 c2 c0
        \\10 a 1
        \\20 a 1
        \\10 a 2
        \\20 a 2
        \\40 d 4
        \\
    ).diff(rendered);
}

test "three inputs on a two-column key" {
    const gpa = std.testing.allocator;
    var a = try relationOf(&.{ .i64, .i64, .i64 }, &.{
        &.{ .{ .i64 = 1 }, .{ .i64 = 1 }, .{ .i64 = 11 } },
        &.{ .{ .i64 = 1 }, .{ .i64 = 2 }, .{ .i64 = 12 } },
        &.{ .{ .i64 = 2 }, .{ .i64 = 1 }, .{ .i64 = 21 } },
        &.{ .{ .i64 = 3 }, .{ .i64 = 3 }, .{ .i64 = 33 } },
    });
    defer a.deinit(gpa);
    var b = try relationOf(&.{ .i64, .i64 }, &.{
        &.{ .{ .i64 = 1 }, .{ .i64 = 2 } },
        &.{ .{ .i64 = 2 }, .{ .i64 = 1 } },
        &.{ .{ .i64 = 2 }, .{ .i64 = 2 } },
        &.{ .{ .i64 = 3 }, .{ .i64 = 3 } },
    });
    defer b.deinit(gpa);
    var c = try relationOf(&.{ .i64, .i64, .bool }, &.{
        &.{ .{ .i64 = 1 }, .{ .i64 = 1 }, .{ .bool = true } },
        &.{ .{ .i64 = 2 }, .{ .i64 = 1 }, .{ .bool = false } },
        &.{ .{ .i64 = 2 }, .{ .i64 = 1 }, .{ .bool = true } },
        &.{ .{ .i64 = 3 }, .{ .i64 = 3 }, .{ .bool = true } },
        &.{ .{ .i64 = 4 }, .{ .i64 = 0 }, .{ .bool = true } },
    });
    defer c.deinit(gpa);
    const rendered = try renderJoin(&.{ &a, &b, &c }, 2, &.{ .{ .cursor = 0, .column = 0 }, .{ .cursor = 1, .column = 1 }, .{ .cursor = 0, .column = 2 }, .{ .cursor = 2, .column = 2 } }, 1024);
    defer gpa.free(rendered);
    try snaptest.snap(@src(),
        \\ordering: c0 c1 c2 c3
        \\2 1 21 false
        \\2 1 21 true
        \\3 3 33 true
        \\
    ).diff(rendered);
}

test "an empty or exhausted input ends the join" {
    const gpa = std.testing.allocator;
    var full = try relationOf(&.{.i64}, &.{ &.{.{ .i64 = 1 }}, &.{.{ .i64 = 2 }} });
    defer full.deinit(gpa);
    var empty = try relationOf(&.{.i64}, &.{});
    defer empty.deinit(gpa);
    var above = try relationOf(&.{.i64}, &.{&.{.{ .i64 = 7 }}});
    defer above.deinit(gpa);
    for ([_]*const Relation{ &empty, &above }) |other| {
        const rendered = try renderJoin(&.{ &full, other }, 1, &.{.{ .cursor = 0, .column = 0 }}, 4);
        defer gpa.free(rendered);
        try snaptest.snap(@src(),
            \\ordering: c0
            \\
        ).diff(rendered);
    }
}
