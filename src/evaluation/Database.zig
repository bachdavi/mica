//! Program-local relation storage for the evaluator. Initialization
//! copies Plan schemas but never executes definitions. External scans read
//! read-only disk sources from an input snapshot (see `connector/external.zig`);
//! the evaluator owns all writes to program-defined relations.
//!
//! Relation IDs are exactly Plan IDs: dense indices for this program, not
//! globally unique identifiers. No relation slots are added or removed.
//!
//! Lifetimes: relations are owned by the Database. `externals` borrows the
//! snapshot's open file; the DatabaseFile must outlive every evaluation.
const std = @import("std");
const assert = std.debug.assert;
const Plan = @import("../planning/Plan.zig");
const Relation = @import("../storage/Relation.zig");
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const external = @import("../connector/external.zig");
const types = @import("../types.zig");
const profile = @import("../diagnostics/profile.zig");
const Ast = @import("../language/Ast.zig");
const Air = @import("../language/Air.zig");
const Database = @This();
const Allocator = std.mem.Allocator;

pub const RelationId = Plan.RelationId;

relations: []Relation,
/// Indexed by Plan.OpId; non-null for external scans read from a file.
externals: []?Relation.DiskSource,
/// Indexed by Plan.OpId; non-null for external scans of borrowed in-memory
/// relations (sorted and unique), which must outlive evaluation.
memory: []?*const Relation = &.{},

/// All relations start empty, including relations defined by literals.
pub fn init(gpa: Allocator, plan: *const Plan) Relation.Error!Database {
    const block = profile.beginBlock("database.init");
    defer profile.endBlock(block);
    const relations = try gpa.alloc(Relation, plan.relations.len);
    var initialized: usize = 0;
    errdefer {
        for (relations[0..initialized]) |*relation| relation.deinit(gpa);
        gpa.free(relations);
    }
    var schema: std.ArrayList(types.Type) = .empty;
    defer schema.deinit(gpa);
    for (plan.relations, relations) |definition, *relation| {
        // Decision-valued columns hold form IDs; a guard-set column follows.
        try schema.resize(gpa, definition.columns.len + @intFromBool(definition.guarded));
        for (schema.items[0..definition.columns.len], definition.columns, definition.symbolic) |*ty, column, symbolic| ty.* = if (symbolic) .u64 else column;
        if (definition.guarded) schema.items[definition.columns.len] = .u64;
        relation.* = try Relation.init(gpa, schema.items);
        initialized += 1;
    }
    const externals = try gpa.alloc(?Relation.DiskSource, plan.graph.operators.len);
    errdefer gpa.free(externals);
    @memset(externals, null);
    const memory = try gpa.alloc(?*const Relation, plan.graph.operators.len);
    @memset(memory, null);
    return .{ .relations = relations, .externals = externals, .memory = memory };
}

pub fn deinit(state: *Database, gpa: Allocator) void {
    for (state.relations) |*relation| relation.deinit(gpa);
    gpa.free(state.relations);
    gpa.free(state.externals);
    gpa.free(state.memory);
    state.* = undefined;
}

pub const AttachError = Allocator.Error || error{ MissingExternalSource, IncompatibleExternalSource };

/// Resolve every external scan of `plan` to its snapshot entry by name.
/// On failure `missing` (if given) names the expected entry; it is owned by `gpa`.
pub fn attach(state: *Database, gpa: Allocator, plan: *const Plan, snapshot: *const DatabaseFile, missing: ?*[]u8) AttachError!void {
    assert(state.externals.len == plan.graph.operators.len);
    var buffer: std.ArrayList(types.Type) = .empty;
    defer buffer.deinit(gpa);
    for (plan.graph.operators, state.externals) |*op, *slot| {
        if (op.data != .scan or op.data.scan.source != .external) continue;
        // The run's results are no inputs: `RoundResults` serves them.
        if (Air.isResultsTable(op.data.scan.source.external.table)) continue;
        try buffer.resize(gpa, op.data.scan.arguments.len);
        const source = external.ofScan(op, buffer.items);
        const name = try external.entryName(gpa, source);
        const entry = snapshot.find(name) orelse {
            if (missing) |out| out.* = name else gpa.free(name);
            return error.MissingExternalSource;
        };
        gpa.free(name);
        if (!std.mem.eql(types.Type, entry.schema, source.types)) return error.IncompatibleExternalSource;
        slot.* = snapshot.diskSource(entry);
    }
}

/// Serve external scan `op` from `relation` (columns in the scan's order).
pub fn attachRelation(state: *Database, op: Plan.OpId, relation: *const Relation) void {
    assert(relation.sorted_unique);
    state.memory[op] = relation;
}

pub fn externalRelation(state: *const Database, op: Plan.OpId) ?*const Relation {
    return if (state.memory.len == 0) null else state.memory[op];
}

/// Plan scans must be attached before evaluation if they read external tables.
pub fn externalSource(state: *const Database, op: Plan.OpId) ?Relation.DiskSource {
    return state.externals[op];
}

test "owns empty typed slots with Plan IDs; evaluator supplies rows" {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa, "define facts { 2; 1 } define copy(x: i64) { x in facts } define facts { 3 }");
    defer tree.deinit(gpa);
    var air = try Air.analyze(gpa, &tree);
    defer air.deinit();
    try std.testing.expectEqual(@as(usize, 0), air.diagnostics.len);
    var plan = try Plan.init(gpa, &air);
    defer plan.deinit();
    var state = try Database.init(gpa, &plan);
    defer state.deinit(gpa);
    try std.testing.expectEqual(plan.relations.len, state.relations.len);
    for (state.relations) |relation| {
        try std.testing.expectEqual(@as(usize, 0), relation.row_count);
        try std.testing.expectEqualSlices(Relation.Type, &.{.i64}, relation.schema);
    }
    for (state.externals) |source| try std.testing.expect(source == null);
}
