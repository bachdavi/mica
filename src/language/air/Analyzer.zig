//! Semantic analysis pipeline and shared AIR storage. Scratch state dies after run; emitted data belongs to the result arena.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const profile = @import("../../diagnostics/profile.zig");
const RefMask = @import("../RefMask.zig");
const progress = @import("../../diagnostics/progress.zig");
const types = @import("../../types.zig");
const constant_fold = @import("../constant_fold.zig");
const optimize = @import("../optimize.zig");
const conversion = @import("../../evaluation/conversion.zig");
const Builder = @import("Builder.zig");
const Declarations = @import("Declarations.zig");
const Lowering = @import("Lowering.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const cast_analysis = @import("casts.zig");
const change_analysis = @import("changes.zig");
const requirements = @import("checks.zig");
const choice_analysis = @import("choices.zig");
const entity_analysis = @import("entities.zig");
const lookups = @import("reads.zig");
const recursion = @import("recursion.zig");
const solution = @import("results.zig");
const safety = @import("safety.zig");
const symbolic_analysis = @import("symbolic.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const TypeVar = Types.TypeVar;
const Mask = Types.Mask;
const all_types = Types.all_types;
const integer_types = Types.integer_types;
const numeric_types = Types.numeric_types;
const Declaration = Names.Declaration;
const solution_reserved = Names.solution_reserved;
const hasStandardSegment = Names.hasStandardSegment;
const hasSegment = Names.hasSegment;
const primitiveSegment = Names.primitiveSegment;
const stringFunction = Names.stringFunction;
const builtinFunction = Names.builtinFunction;
const mathFunction = Names.mathFunction;
const bit = Types.bit;
const Local = Lowering.Local;
const coerceConstant = Types.coerceConstant;
const DecisionType = Air.DecisionType;
const Diagnostic = Air.Diagnostic;
const Inst = Air.Inst;
const Location = Air.Location;
const Ref = Air.Ref;
const Relation = Air.Relation;
const RelationId = Air.RelationId;
const ResultKind = Air.ResultKind;
const Type = Air.Type;
const Value = Air.Value;
const Analyzer = @This();

/// Owns returned instructions, operands, names, schemas, and diagnostics.
gpa: Allocator,
/// Analysis-only storage. Never used for a slice retained by an instruction.
scratch: Allocator,
tree: *const Ast,
options: Air.Options,
mode: solution.Mode,

builder: Builder = .{},
decls: Declarations = .{},
names: Names = .{},
inference: Types = .{},
provisional: symbolic_analysis.Facts = .{},
lowering: Lowering = .{},

entities: entity_analysis.State = .{},
choices: choice_analysis.State = .{},
changes: change_analysis.State = .{},
casts: cast_analysis.State = .{},

/// Indexed by token, then AST node indices sorted by main token.
locations: []Location = &.{},
nodes_by_token: []const Ast.Node.Index = &.{},

pub const Error = Allocator.Error || error{AnalysisFailed};

pub const no_entity = std.math.maxInt(u32);

pub const Edge = Builder.Edge;

pub fn init(owned: Allocator, scratch: Allocator, tree: *const Ast, options: Air.Options) Analyzer {
    if (options.files) |files| {
        assert(files.paths.len == files.starts.len and files.paths.len == files.modules.len);
        assert(files.starts.len != 0 and files.starts[0] <= tree.source.len);
    }
    return .{
        .gpa = owned,
        .scratch = scratch,
        .tree = tree,
        .options = options,
        .mode = if (options.query_start == null) .{ .grounding = .{} } else .{ .query = .{} },
    };
}

/// Transfer result-arena slices even on a diagnostic. No scratch-owned
/// declaration, AST node or inference cell escapes into the returned AIR.
pub fn analyze(a: *Analyzer, result: *Air) Allocator.Error!void {
    {
        const span = profile.beginBlock("air.run");
        defer profile.endBlock(span);
        a.run() catch |err| switch (err) {
            error.AnalysisFailed => {},
            error.OutOfMemory => return error.OutOfMemory,
        };
    }
    {
        const span = profile.beginBlock("air.calls");
        defer profile.endBlock(span);
        try a.builder.publish(result, a.mode.skippedOutputCount());
    }
    try change_analysis.recordChanges(a, result);
}

fn run(a: *Analyzer) Error!void {
    try a.prepareSyntax();
    try Names.collectDeclarations(a);
    // Even declarations skipped in query mode participate in name resolution.
    const all_declarations = try a.scratch.dupe(Declaration, a.decls.entries.items);
    try a.registerSignatures();
    try a.declareRelations();
    try choice_analysis.aliasSavedChoices(a);
    try a.resolveDeclarations();
    try choice_analysis.validateChoices(a);
    try a.shapeRelations();
    try a.resolveBodies(all_declarations);

    try a.prepareHeads();
    try a.lowerDefinitions();
    try a.lowerAuxiliaryRelations();
    try Types.finishTypes(a);
    try a.validateDefinitions();
    try entity_analysis.recordEntities(a);
}

fn prepareSyntax(a: *Analyzer) Error!void {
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
}

fn registerSignatures(a: *Analyzer) Error!void {
    // `use` declarations from `std` first: whether a requirement's aggregate is
    // `max` or `min` shapes its instances (`epigraph`), which the
    // signatures below need.
    try Names.resolveUses(a, .standard);
    {
        const block = profile.beginBlock("air.register_entities");
        defer profile.endBlock(block);
        try entity_analysis.registerEntities(a);
    }
}

fn declareRelations(a: *Analyzer) Error!void {
    // Query mode compacts skipped declarations out of the list in place.
    var kept: usize = 0;
    {
        const block = profile.beginBlock("air.declare");
        defer profile.endBlock(block);
        for (a.decls.entries.items) |entry| {
            const decl = entry.node;
            a.names.scope = entry.scope;
            const def = a.tree.fullDefinition(decl).?;
            if (def.kind == .insert_decl or def.kind == .remove_decl or def.kind == .update_decl) {
                // Declared so that the change is told it cannot read them
                // (`checkResultsReaders`).
                solution.noteRead(a, decl);
                try change_analysis.collectChange(a, entry, def);
                a.decls.entries.items[kept] = entry;
                kept += 1;
                continue;
            }
            const name = try Names.headName(a, def.name);
            const token = a.tree.nodeMainToken(decl);
            const function = a.tree.tokenTag(token) == .keyword_function;
            if (function) {
                const inputs = for (def.parameters, 0..) |param, i| {
                    if (a.tree.nodeTag(param) != .key_binding) break i;
                } else def.parameters.len;
                if (inputs + 1 != def.parameters.len or def.domain_checks[0] != 0 or def.body == null or a.tree.nodeTag(def.body.?) == .rows)
                    return a.fail(.invalid_declaration, token, "a function needs typed inputs and one scalar result, e.g. `function square(x: f64) -> f64 {{ x * x }}`", .{});
            }
            if (try solution.skipDeclaration(a, entry, def, name)) continue;
            a.decls.entries.items[kept] = entry;
            kept += 1;
            try a.names.families.put(a.scratch, name, {});
            if (hasStandardSegment(name)) return a.fail(.name, a.tree.nodeMainToken(decl), "'std' is reserved for the standard library; rename '{s}'", .{name});
            if (Names.declaresResults(a, name, a.tree.nodeMainToken(decl))) return a.fail(.name, a.tree.nodeMainToken(decl), solution_reserved, .{name});
            if (hasSegment(name, "super")) return a.fail(.name, a.tree.nodeMainToken(decl), "'super' names the module around this one; rename '{s}'", .{name});
            if (primitiveSegment(name)) |segment| return a.fail(.name, a.tree.nodeMainToken(def.name), "'{s}' is a type and cannot be a name; rename '{s}'", .{ segment, name });
            // An expectation in an entity belongs to the entity's file, and its
            // entity's scope is no module.
            if (entry.entity == null) {
                try Names.claimDeclaration(a, name, token);
                try Names.registerModulePrefixes(a, name, token);
            }
            if (choice_analysis.entityChoice(a, def)) {
                if (a.names.relations.contains(name)) return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                a.decls.entries.items[kept - 1].choice = try choice_analysis.declareChoice(a, entry, def, name);
                continue;
            }
            const decisions = try a.gpa.alloc(DecisionType, def.decisions.len);
            const kind: Relation.Kind = switch (def.kind) {
                .definition, .output_decl => .relation,
                .choose_decl => .{ .variable = .{ .key_count = def.parameters.len - decisions.len, .decisions = decisions } },
                .require_decl => .requirement,
                .expect_decl => requirements.expectKind(a),
                // Objective values are ordinary relations in a query.
                .minimize_decl => if (a.mode == .query) .relation else .minimize,
                .maximize_decl => if (a.mode == .query) .relation else .maximize,
                else => unreachable,
            };
            if (a.names.relations.get(name)) |id| {
                if (function or a.builder.relations.items[id].metadata.properties.requires_binding or a.tree.tokenTag(token) == .keyword_let or a.decls.constants.contains(id)) return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                if (kind != .relation or a.builder.relations.items[id].kind != .relation or def.kind == .output_decl or Names.isOutput(a, id) or a.builder.relations.items[id].choiceBits() != null)
                    return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                try a.checkArity(a.inference.columns.items[id].len, a.arity(def), a.tree.nodeMainToken(decl));
            } else {
                const id: RelationId = @intCast(a.builder.relations.items.len);
                // An expectation of several conjuncts is one expectation per conjunct:
                // this relation is the first, `{name}${i}` the others.
                const parts = try requirements.checkParts(a, def);
                const cols = try a.scratch.alloc(TypeVar, if (parts) |list| requirements.chainWidth(a, list[0].chain, false) else a.arity(def));
                for (cols) |*col| col.* = try Types.newType(a);
                try a.names.relations.put(a.scratch, name, id);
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
                    try Types.constrain(a, col, bit(.f64), token);
                }
                if (kind == .minimize or kind == .maximize) {
                    try a.checkArity(1, cols.len, token);
                    try Types.constrain(a, cols[0], numeric_types, token);
                }
                // An expectation in an entity is one `forall` over the entity's keys
                // (`Parse.expectEntityExpectation`), so its parts are of the entity
                // too; its scope is named like the entity.
                const entity: ?RelationId = if (entry.entity != null) a.names.relations.get(entry.scope.path).? else null;
                try a.addRelation(cols, .{
                    .name = name,
                    .columns = &.{},
                    .kind = kind,
                    .metadata = .{ .role = if (def.kind == .expect_decl) .{ .expectation = .{ .entity = entity } } else .ordinary },
                });
                if ((def.kind == .expect_decl or def.kind == .require_decl) and def.body != null) {
                    if (requirements.chained(a, if (parts) |list| list[0].chain else def.body.?, def.kind == .require_decl)) try requirements.declareInstances(a, name, cols);
                    if (parts) |list| for (list[1..], 2..) |part, number| try requirements.declarePart(a, try std.fmt.allocPrint(a.gpa, "{s}${d}", .{ name, number }), part.chain, entity);
                }
                if (def.kind == .output_decl) try a.builder.outputs.append(a.gpa, .{ .relation = id, .in_query = Names.inQuery(a, token) });
            }
            const id = a.names.relations.get(name).?;
            if (function) a.builder.relations.items[id].metadata.properties.requires_binding = true;
            if (function and def.parameters.len == 1) a.builder.relations.items[id].key = .{ .prefix = 0 };
            try a.declareKeys(id, decl, def);
            const define = def.kind == .definition and a.tree.tokenTag(token) == .keyword_define;
            if (define or !def.headless) try a.decls.noteHead(a.scratch, id, if (def.headless) &.{} else def.parameters);
            if (define) a.decls.heads.items[id].user_definition = !Names.inPrelude(a, token);
            if (a.tree.tokenTag(token) == .keyword_let) {
                a.builder.relations.items[id].metadata.role = .module_constant;
                try a.decls.constants.put(a.scratch, id, .{ .entry = entry });
            }
        }
    }
    a.decls.entries.shrinkRetainingCapacity(kept);
}

fn resolveDeclarations(a: *Analyzer) Error!void {
    {
        const block = profile.beginBlock("air.check_module_shadowing");
        defer profile.endBlock(block);
        try Names.checkModuleShadowing(a);
    }
    try solution.declareResults(a);
    try Names.resolveUses(a, .declared);
}

fn shapeRelations(a: *Analyzer) Error!void {
    {
        const block = profile.beginBlock("air.expand_composites");
        defer profile.endBlock(block);
        try entity_analysis.expandComposites(a);
    }
    for (a.choices.declarations.items) |choice| try choice_analysis.shapeChoice(a, choice);
    try solution.shapeResults(a);
}

fn resolveBodies(a: *Analyzer, all_declarations: []const Declaration) Error!void {
    {
        const block = profile.beginBlock("air.resolve_term_names");
        defer profile.endBlock(block);
        try Names.resolveTermNames(a, all_declarations);
    }
    {
        const block = profile.beginBlock("air.resolve_deltas");
        defer profile.endBlock(block);
        try change_analysis.resolveDeltas(a);
    }
}

fn prepareHeads(a: *Analyzer) Error!void {
    {
        const block = profile.beginBlock("air.lower_range_domains");
        defer profile.endBlock(block);
        try a.lowerRangeDomains();
    }
    // First, so an entity's field names name its columns.
    {
        const block = profile.beginBlock("air.lower_entities");
        defer profile.endBlock(block);
        try entity_analysis.lowerEntities(a);
    }
    {
        const block = profile.beginBlock("air.declare_entity_keys");
        defer profile.endBlock(block);
        try entity_analysis.declareEntityKeys(a);
    }
    {
        const block = profile.beginBlock("air.mark_symbolic_heads");
        defer profile.endBlock(block);
        try choice_analysis.findSelections(a);
        try symbolic_analysis.markSymbolicHeads(a);
    }
    {
        const block = profile.beginBlock("air.pin_row_types");
        defer profile.endBlock(block);
        try Types.pinRowTypes(a);
    }
    {
        const block = profile.beginBlock("air.annotate_entity_heads");
        defer profile.endBlock(block);
        try entity_analysis.annotateEntityHeads(a);
    }
    {
        const block = profile.beginBlock("air.note_saved_decisions");
        defer profile.endBlock(block);
        try solution.noteSavedDecisions(a);
    }
    // Membership unifies the head columns with their domains before
    // lowering any field access, even across forward references.
    for (a.decls.entries.items) |entry| try requirements.lowerHeadChecks(a, entry);
    for (a.mode.skippedDecisions()) |entry| try requirements.lowerHeadChecks(a, entry);
}

fn lowerDefinitions(a: *Analyzer) Error!void {
    // Changes last, so a type conflict points at the change, not at the
    // data it changes.
    {
        const block = profile.beginBlock("air.lower_definitions");
        defer profile.endBlock(block);
        var constants = a.decls.constants.keyIterator();
        while (constants.next()) |id| _ = try a.constantValue(id.*);
        for ([_]bool{ false, true }) |changes| for (a.decls.entries.items) |entry| {
            a.names.scope = entry.scope;
            if (a.tree.tokenTag(a.tree.nodeMainToken(entry.node)) == .keyword_let) continue;
            if (a.changes.declarations.items.len != 0 and change_analysis.isDeltaRelation(a, try Names.relation(a, a.tree.fullDefinition(entry.node).?.name)) != changes) continue;
            if (a.changes.declarations.items.len == 0 and changes) break;
            if (entry.choice) |i| try choice_analysis.lowerChoice(a, a.choices.declarations.items[i]) else try a.lowerDefinition(entry.node);
        };
    }
    try solution.lowerResults(a);
}

fn lowerAuxiliaryRelations(a: *Analyzer) Error!void {
    {
        const block = profile.beginBlock("air.lower_entity_keys");
        defer profile.endBlock(block);
        try entity_analysis.lowerEntityKeys(a);
    }
    {
        const block = profile.beginBlock("air.lower_deltas");
        defer profile.endBlock(block);
        try change_analysis.lowerDeltas(a);
    }
    {
        const block = profile.beginBlock("air.check_deltas");
        defer profile.endBlock(block);
        try change_analysis.checkDeltas(a);
    }
    try solution.checkResultsReaders(a);
}

fn validateDefinitions(a: *Analyzer) Error!void {
    {
        const block = profile.beginBlock("air.check_casts");
        defer profile.endBlock(block);
        try cast_analysis.checkCasts(a);
    }
    // Check the source definitions independently. Expanding first could
    // let a function's internal joins supply an unbound caller argument.
    const bindings = safety.init(a);
    try bindings.checkSafety(a.builder.definitions.items);
    try recursion.checkRecursion(a);
    {
        const block = profile.beginBlock("air.expand_functions");
        defer profile.endBlock(block);
        try optimize.expandFunctions(a.scratch, a.gpa, a.builder.relations.items, &a.builder.definitions, &a.builder.instructions);
        // Types are finalized; copied instructions carry their own types.
        try a.inference.inst_types.appendNTimes(a.scratch, null, a.builder.instructions.items.len - a.inference.inst_types.items.len);
    }
    const reports = a.builder.definitions.items.len;
    {
        const block = profile.beginBlock("air.build_cast_reports");
        defer profile.endBlock(block);
        try cast_analysis.buildCastReports(a);
    }
    try bindings.checkSafety(a.builder.definitions.items[reports..]);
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

pub fn fail(a: *Analyzer, tag: Diagnostic.Tag, token: Ast.TokenIndex, comptime fmt: []const u8, args: anytype) Error {
    return a.failAt(tag, a.locations[token], fmt, args);
}

pub fn failAt(a: *Analyzer, tag: Diagnostic.Tag, loc: Location, comptime fmt: []const u8, args: anytype) Error {
    try a.builder.diagnostics.append(a.gpa, .{ .tag = tag, .location = loc, .message = try std.fmt.allocPrint(a.gpa, fmt, args) });
    return error.AnalysisFailed;
}

/// `exists v { id(...) }` with `params` at the key columns `keys` and
/// fresh variables `v` elsewhere: whether `id` has a row with that key.
pub fn keyCall(a: *Analyzer, id: RelationId, params: []const Ref, keys: []const u32, negative: bool, token: Ast.TokenIndex) Error!Ref {
    const arguments = try a.gpa.alloc(Ref, params.len);
    var fresh: std.ArrayList(Ref) = .empty;
    for (arguments, params, a.inference.columns.items[id], 0..) |*argument, param, ty, column| {
        if (std.mem.indexOfScalar(u32, keys, @intCast(column)) != null) {
            argument.* = param;
            continue;
        }
        argument.* = try a.emit(token, .{ .variable = "$other" }, ty);
        try fresh.append(a.gpa, argument.*);
    }
    try Lowering.dependency(a, id, negative, token);
    const call = try a.emit(token, .{ .call = .{ .relation = id, .arguments = arguments } }, null);
    if (fresh.items.len == 0) return call;
    return a.emit(token, .{ .exists = .{ .variables = try fresh.toOwnedSlice(a.gpa), .body = call } }, null);
}

pub fn deltaCall(a: *Analyzer, id: RelationId, arguments: []const Ref, negative: bool, token: Ast.TokenIndex) Error!Ref {
    try Lowering.dependency(a, id, negative, token);
    return a.emit(token, .{ .call = .{ .relation = id, .arguments = try a.gpa.dupe(Ref, arguments) } }, null);
}

/// The value of `function` at the lowered `inputs`, of type
/// `result_type`; the inputs' count is checked by the caller.
fn builtinExpression(a: *Analyzer, token: Ast.TokenIndex, function: types.Builtin, inputs: []const Ref, result_type: TypeVar) Error!Ref {
    const ordered = all_types & ~bit(.bool);
    // Each input's accepted types, then the result's.
    const signature: struct { inputs: []const Mask, result: Mask } = switch (function) {
        .abs, .min, .max => blk: {
            // The result has the inputs' type.
            for (inputs[1..]) |input| try Types.unify(a, a.inference.inst_types.items[inputs[0]].?, a.inference.inst_types.items[input].?, token);
            try Types.unify(a, a.inference.inst_types.items[inputs[0]].?, result_type, token);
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
        try Types.constrain(a, a.inference.inst_types.items[input].?, accepted, token);
    }
    try Types.constrain(a, result_type, signature.result, token);
    return a.emit(token, .{ .builtin = .{ .function = function, .inputs = inputs } }, result_type);
}

fn checkInputs(a: *Analyzer, name: []const u8, expected: usize, actual: usize, token: Ast.TokenIndex) Error!void {
    if (expected != actual) return a.fail(.arity_mismatch, token, "'{s}' takes {d} input{s}, found {d}", .{ name, expected, if (expected == 1) "" else "s", actual });
}

/// Lower a scalar standard-library call.
pub fn lowerStandardRead(a: *Analyzer, token: Ast.TokenIndex, name: []const u8, arguments: []const Ast.Node.Index) Error!Ref {
    if (stringFunction(name) != null) return a.fail(.invalid_declaration, token, "'{s}' is a test, not a value: write it as a formula, {s}(text, fragment)", .{ name, name });
    if (std.mem.eql(u8, name, "std::math::pi")) {
        try a.checkInputs(name, 0, arguments.len, token);
        const ty = try Types.newType(a);
        try Types.constrain(a, ty, bit(.f64), token);
        return a.emit(token, .{ .constant = .{ .f64 = std.math.pi } }, ty);
    }
    const inputs = try a.gpa.alloc(Ref, arguments.len);
    for (inputs, arguments) |*input, argument| input.* = try Lowering.lowerTerm(a, argument);
    const result_type = try Types.newType(a);
    if (mathFunction(name)) |function| {
        try a.checkInputs(name, 1, arguments.len, token);
        try Types.constrain(a, a.inference.inst_types.items[inputs[0]].?, numeric_types, token);
        try Types.constrain(a, result_type, bit(.f64), token);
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

pub fn checkArity(a: *Analyzer, expected: usize, actual: usize, token: Ast.TokenIndex) Error!void {
    if (expected != actual) return a.fail(.arity_mismatch, token, "expected {d} columns, found {d}", .{ expected, actual });
}

/// Records the columns before the arrow in a `define` head. Every head that
/// marks keys marks the same columns.
fn declareKeys(a: *Analyzer, id: RelationId, decl: Ast.Node.Index, def: Ast.full.Definition) Error!void {
    const relation = &a.builder.relations.items[id];
    if (a.tree.nodeData(decl).definition.scalar_arrow) {
        if (relation.key == .columns)
            return a.fail(.invalid_declaration, a.tree.nodeMainToken(decl), "conflicting keys for '{s}'", .{relation.name});
        relation.key = .{ .prefix = 0 };
        return;
    }
    var keys: std.ArrayList(u32) = .empty;
    var first: ?Ast.TokenIndex = null;
    for (def.parameters, 0..) |param, column| if (a.tree.nodeTag(param) == .key_binding) {
        if (first == null) first = a.tree.nodeMainToken(param);
        try keys.append(a.scratch, @intCast(column));
    };
    const token = first orelse return;
    if (def.kind != .definition) return a.fail(.invalid_declaration, token, "only 'define' heads and entities mark key columns", .{});
    switch (relation.key) {
        .none => relation.key = .{ .columns = try a.gpa.dupe(u32, keys.items) },
        .prefix => return a.fail(.invalid_declaration, a.tree.nodeMainToken(decl), "conflicting keys for '{s}'", .{relation.name}),
        .columns => |existing| if (!std.mem.eql(u32, existing, keys.items))
            return a.fail(.invalid_declaration, token, "'{s}' has other key columns in another definition", .{relation.name}),
    }
}

/// Before type resolution, every relation has a scratch schema at the same ID.
pub fn addRelation(a: *Analyzer, columns: []const TypeVar, relation: Relation) Allocator.Error!void {
    assert(relation.columns.len == 0);
    assert(a.builder.relations.items.len == a.inference.columns.items.len);
    try a.builder.relations.ensureUnusedCapacity(a.gpa, 1);
    try a.inference.columns.ensureUnusedCapacity(a.scratch, 1);
    a.builder.relations.appendAssumeCapacity(relation);
    a.inference.columns.appendAssumeCapacity(columns);
}

pub fn emit(a: *Analyzer, token: Ast.TokenIndex, data: Inst.Data, ty: ?TypeVar) Allocator.Error!Ref {
    // Scalar kinds are filled in by resolveTypes after inference.
    const result_kind: ResultKind = switch (data) {
        .row => .tuple,
        .facts, .range, .empty, .unit => .relation,
        else => .formula,
    };
    return a.appendInstruction(.{ .result_kind = result_kind, .location = a.locations[token], .data = data }, ty);
}

/// New instructions and copies share the same index space as their type
/// variables. After resolution, copies carry their type and pass null.
pub fn appendInstruction(a: *Analyzer, inst: Inst, ty: ?TypeVar) Allocator.Error!Ref {
    assert(a.builder.instructions.items.len == a.inference.inst_types.items.len);
    const ref: Ref = @intCast(a.builder.instructions.items.len);
    try a.builder.instructions.ensureUnusedCapacity(a.gpa, 1);
    try a.inference.inst_types.ensureUnusedCapacity(a.scratch, 1);
    a.builder.instructions.appendAssumeCapacity(inst);
    a.inference.inst_types.appendAssumeCapacity(ty);
    assert(a.builder.instructions.items.len == a.inference.inst_types.items.len);
    return ref;
}

pub fn rewindInstructions(a: *Analyzer, start: usize) void {
    assert(a.builder.instructions.items.len == a.inference.inst_types.items.len);
    a.builder.instructions.shrinkRetainingCapacity(start);
    a.inference.inst_types.shrinkRetainingCapacity(start);
}

/// Columns a definition declares: its parameters, or for a headless
/// definition the width of its first row (ranges are one column).
pub fn arity(a: *const Analyzer, def: Ast.full.Definition) usize {
    // An expectation's or requirement's columns: its head, then the variables
    // of the `forall`s leading its body.
    if (def.kind == .expect_decl or def.kind == .require_decl) return if (def.body) |body| requirements.chainWidth(a, body, def.kind == .require_decl) else 0;
    // An objective is its one value.
    if (def.kind == .minimize_decl or def.kind == .maximize_decl) return 1;
    if (!def.headless) return def.parameters.len;
    const first = a.tree.listItems(def.body.?).?[0];
    return if (a.tree.nodeTag(first) == .range) 1 else a.tree.listItems(first).?.len;
}

/// The formula for `variables in relation`: a call binding every column
/// (a unary relation, a range, `(a, b) in pairs`), or the keys of an
/// entity, a decision, or a keyed relation, whatever the
/// other columns hold.
pub fn membership(a: *Analyzer, target: Ast.Node.Index, variables: []const Ref, negative: bool) Error!Ref {
    const node = Lowering.domainSource(a, target);
    const token = a.tree.nodeMainToken(node);
    if (a.tree.nodeTag(node) == .comprehension or Lowering.localDomain(a, node) != null) {
        const base = Lowering.enterPending(a);
        defer a.lowering.pending_base = base;
        const binding = Lowering.localDomain(a, node) orelse try Lowering.lowerDomain(a, "", node, negative);
        const domain = binding.domain.?;
        try a.checkArity(binding.parts.len, variables.len, token);
        const shift: Local.Shift = if (binding.local) |local| try local.predicate(a, negative, token) else .{ .start = 0, .offset = 0 };
        var body = try shift.map(binding.ref);
        for (variables, binding.parts) |variable, part| {
            const value = try shift.map(part);
            try Types.unify(a, a.inference.inst_types.items[variable].?, a.inference.inst_types.items[value].?, token);
            const eq = try a.emit(token, .{ .equal = .{ .lhs = variable, .rhs = value } }, null);
            body = try a.emit(token, .{ .logical_and = .{ .lhs = body, .rhs = eq } }, null);
        }
        body = try Lowering.wrapPending(a, a.lowering.pending_base, body);
        const projected = try a.emit(token, .{ .exists = .{ .variables = try optimize.mapRefs(a.gpa, domain.witnesses, shift), .body = body } }, null);
        a.builder.instructions.items[projected].domain_projection = true;
        return projected;
    }
    const named = try Names.referencedRelation(a, node);
    const columns = a.inference.columns.items[named];
    // If the entity has no fields, its full row is its key. Use the
    // same key projection as every other entity domain.
    const entity_id = entity_analysis.entityOf(a, named);
    if (variables.len == columns.len and (entity_id == null or columns.len != a.entities.types.items[entity_id.?].width)) {
        for (variables, 0..) |variable, column| try entity_analysis.unifyColumn(a, named, column, a.inference.inst_types.items[variable].?, token);
        return choice_analysis.rowCall(a, named, try a.gpa.dupe(Ref, variables), negative, token);
    }
    if (entity_id) |entity| {
        const e = a.entities.types.items[entity];
        if (e.composite()) {
            // The key's columns, given by a variable of the entity or
            // one variable per key field.
            if (variables.len != e.width) return a.fail(.arity_mismatch, token, "'{s}' has a key of {d} columns; `in` binds a variable of it, or one variable per key field", .{ a.builder.relations.items[named].name, e.width });
            const row = try a.scratch.alloc(Ref, a.inference.columns.items[named].len);
            @memset(row, variables[0]);
            const keys = a.builder.relations.items[named].key.declared();
            for (keys, variables) |key, variable| {
                try Types.unify(a, a.inference.inst_types.items[variable].?, a.inference.columns.items[named][key], token);
                row[key] = variable;
            }
            return a.keyCall(named, row, keys, negative, token);
        }
        const id = entity_analysis.keysOf(a, named).?;
        if (variables.len != 1) return a.fail(.arity_mismatch, token, "'{s}' is an entity with one key; `in` binds one variable to it", .{a.builder.relations.items[named].name});
        try Types.unify(a, a.inference.inst_types.items[variables[0]].?, a.inference.columns.items[id][0], token);
        return a.deltaCall(id, variables, negative, token);
    }
    const keys = (try lookups.readKeys(a, named)) orelse &[_]u32{};
    if (keys.len != variables.len or keys.len == 0) {
        const name = a.builder.relations.items[named].name;
        const given = if (variables.len == 1) "variable is" else "variables are";
        if (keys.len == 0) return a.fail(.arity_mismatch, token, "'{s}' has {d} columns and declares no keys, but {d} {s} bound with `in`; bind every column or declare keys with `->`", .{ name, columns.len, variables.len, given });
        return a.fail(.arity_mismatch, token, "'{s}' has {d} columns, {d} of them keys, but {d} {s} bound with `in`; bind its keys or every column", .{ name, columns.len, keys.len, variables.len, given });
    }
    const source = choice_analysis.selection(a, named) orelse named;
    const row = try a.scratch.alloc(Ref, a.inference.columns.items[source].len);
    @memset(row, variables[0]);
    for (keys, variables) |key, variable| {
        try Types.unify(a, a.inference.inst_types.items[variable].?, columns[key], token);
        row[key] = variable;
    }
    const result = try a.keyCall(source, row, keys, negative, token);
    if (source != named) a.builder.instructions.items[result].domain_projection = true;
    return result;
}

pub fn beginDefinition(a: *Analyzer, id: RelationId) void {
    a.lowering.begin(id, @intCast(a.builder.instructions.items.len), a.builder.edges.items.len);
}

/// The parameter and domain slices are already result-owned. Copy bounds
/// out of the reusable lowering buffer before starting the next definition.
pub fn finishDefinition(a: *Analyzer, params: []const Ref, domain_columns: []const u32, body: Ref) Error!void {
    const l = &a.lowering;
    assert(l.start <= body and body < a.builder.instructions.items.len);
    assert(params.len == a.inference.columns.items[l.relation].len);
    if (a.lowering.pending.items.len != 0) return a.fail(.invalid_aggregate, a.lowering.pending.items[0].token, "an aggregate is a value: read it in a formula, e.g. `total = sum {{ ... }}`; it cannot stand in a row or range", .{});
    try a.builder.finishDefinition(a.gpa, l, params, domain_columns, body);
}

/// `minimize name { term }`: the relation `name(value)` with body
/// `value = term`. The column is an `f64` named `value`; the name is in
/// no scope.
fn lowerObjective(a: *Analyzer, index: Ast.Node.Index, def: Ast.full.Definition, id: RelationId) Error!void {
    const token = a.tree.nodeMainToken(index);
    const status = progress.start(a.builder.relations.items[id].name, 0);
    defer status.end();
    a.beginDefinition(id);
    const body = def.body.?;
    assert(a.tree.nodeTag(body) == .objective_value);
    a.lowering.body_tokens = .{ a.tree.firstToken(body), a.tree.lastToken(body) };
    const ty = a.inference.columns.items[id][0];
    try Types.constrain(a, ty, bit(.f64), token);
    const params = try a.gpa.alloc(Ref, 1);
    params[0] = try a.emit(token, .{ .arg = "value" }, ty);
    const parts = a.tree.nodeData(body).reducer;
    assert(parts.variables == 0 and parts.body == 0);
    const formula = try Lowering.lowerResult(a, parts.value, params[0]);
    a.lowering.bindings.clearRetainingCapacity();
    try a.finishDefinition(params, &.{}, formula);
}

fn lowerDefinition(a: *Analyzer, index: Ast.Node.Index) Error!void {
    const block = profile.beginBlock("air.lower_definition");
    defer profile.endBlock(block);
    const def = a.tree.fullDefinition(index).?;
    const token = a.tree.nodeMainToken(index);
    const named = try Names.relation(a, def.name);
    if (def.kind == .expect_decl and def.body == null) return a.fail(.invalid_declaration, token, "expectation '{s}' is empty; an expectation is a formula that must hold", .{a.builder.relations.items[named].name});
    if (def.kind == .expect_decl and def.body != null) {
        if (try requirements.checkParts(a, def)) |parts| {
            for (parts, 1..) |part, number| {
                const id = if (number == 1) named else a.names.relations.get(try std.fmt.allocPrint(a.scratch, "{s}${d}", .{ a.builder.relations.items[named].name, number })).?;
                if (requirements.quantified(a, part.chain)) try requirements.lowerCheck(a, index, id, part.chain, part.conjunct) else try requirements.lowerClosedCheck(a, id, part.conjunct);
            }
            return;
        }
        if (requirements.quantified(a, def.body.?)) return requirements.lowerCheck(a, index, named, def.body.?, null);
        return requirements.lowerClosedCheck(a, named, def.body.?);
    }
    // A requirement states its instances like an expectation: one chain of
    // `forall`s and `implies`, then the constraint. Without a chain it
    // has no keys and one instance.
    if (def.kind == .require_decl) if (def.body) |body| {
        if (requirements.chained(a, body, true)) return requirements.lowerCheck(a, index, named, body, null);
        // One chain: the keys of its instances are the columns of the
        // requirement's `solution::` relations.
        var conjuncts: std.ArrayList(Ast.Node.Index) = .empty;
        try requirements.splitConjuncts(a, body, &conjuncts);
        if (conjuncts.items.len > 1) for (conjuncts.items) |part| if (requirements.quantified(a, part)) {
            return a.fail(.invalid_declaration, a.tree.nodeMainToken(part), "requirement '{s}' states instances more than once; a requirement has one `forall` chain, so declare one requirement for each", .{a.builder.relations.items[named].name});
        };
    };
    if (def.kind == .minimize_decl or def.kind == .maximize_decl) return a.lowerObjective(index, def, named);
    // A changed relation's own definitions define its base.
    const id = if (change_analysis.findDelta(a, named)) |delta| delta.base else named;
    try a.lowerBody(def, token, named, id);
}

pub fn lowerHead(a: *Analyzer, def: Ast.full.Definition, token: Ast.TokenIndex, named: RelationId, id: RelationId, params: []Ref, ranged: *std.ArrayList(RangedParam)) Error!void {
    const allow_anything = change_analysis.removing(a, id) != null or change_analysis.updating(a, id) != null;
    if (def.headless) {
        // Rows bind no variables; positional names label the columns.
        for (params, a.inference.columns.items[id], 0..) |*ref, ty, i| ref.* = try a.emit(token, .{ .arg = try std.fmt.allocPrint(a.gpa, "k{d}", .{i}) }, ty);
    } else if (a.entities.layouts.get(id) != null and def.parameters.len <= a.entities.layouts.get(id).?.len) {
        // A head of one parameter per key of an entity with a composite
        // key; a head may also list every column.
        for (def.parameters, a.entities.layouts.get(id).?[0..def.parameters.len]) |marked, param| {
            const inner = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
            const typed = a.tree.nodeTag(inner) == .typed_binding;
            const variable = if (typed) a.tree.nodeData(inner).binding.name else inner;
            const columns = a.inference.columns.items[id][param.column..][0..param.width];
            if (param.entity == no_entity) {
                if (typed) {
                    const ty = a.tree.nodeData(inner).binding.value;
                    try Types.annotate(a, columns[0], ty, entity_analysis.entityKey(a, named, param.column));
                    if (entity_analysis.findEntity(a, entity_analysis.typeText(a, ty))) |entity|
                        try ranged.append(a.scratch, .{ .entity = entity, .column = param.column, .token = a.tree.nodeMainToken(variable) });
                }
                params[param.column] = try Lowering.declare(a, variable, 0, columns[0], true);
                continue;
            }
            if (typed and entity_analysis.compositeType(a, a.tree.nodeData(inner).binding.value) != param.entity)
                return a.fail(.type_mismatch, a.tree.nodeMainToken(a.tree.nodeData(inner).binding.value), "parameter '{s}' of '{s}' holds keys of {s} in its first head", .{ a.tree.tokenSlice(a.tree.nodeMainToken(variable)), a.builder.relations.items[id].name, a.entities.types.items[param.entity].name });
            const parts = try Lowering.declareComposite(a, variable, 0, param.entity, columns, true);
            @memcpy(params[param.column..][0..param.width], parts);
            if (typed) try ranged.append(a.scratch, .{ .entity = param.entity, .column = param.column, .token = a.tree.nodeMainToken(variable) });
        }
    } else for (def.parameters, a.inference.columns.items[id][0..params.len], params, 0..) |marked, ty, *ref, column| {
        const param = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
        const variable = if (a.tree.nodeTag(param) == .typed_binding) blk: {
            const binding = a.tree.nodeData(param).binding;
            try Types.annotate(a, ty, binding.value, entity_analysis.entityKey(a, named, column));
            if (entity_analysis.findEntity(a, entity_analysis.typeText(a, binding.value))) |entity| if (!a.entities.types.items[entity].composite())
                try ranged.append(a.scratch, .{ .entity = entity, .column = @intCast(column), .token = a.tree.nodeMainToken(binding.name) });
            break :blk binding.name;
        } else untyped: {
            if (def.kind == .definition and a.options.require_types and a.tree.nodeData(param) != .binding and !entity_analysis.isEntity(a, named) and a.tree.tokenTag(token) != .keyword_let and a.inference.missing_head_type == null)
                a.inference.missing_head_type = .{ .token = a.tree.nodeMainToken(param), .ty = ty };
            break :untyped param;
        };
        const anything = allow_anything and Lowering.isAnything(a, variable);
        ref.* = if (anything) try a.emit(a.tree.nodeMainToken(variable), .{ .arg = "_" }, ty) else try Lowering.declare(a, variable, 0, ty, true);
    }
}

fn lowerBody(a: *Analyzer, def: Ast.full.Definition, token: Ast.TokenIndex, named: RelationId, id: RelationId) Error!void {
    // `remove` matches rows of the base: its head columns range over
    // them, so `_` and columns its body leaves free are fine. So does
    // `update`, where `_` keeps the base row's value.
    const removes = change_analysis.removing(a, id);
    const updates = change_analysis.updating(a, id);
    const status = progress.start(a.builder.relations.items[id].name, 0);
    defer status.end();
    a.beginDefinition(id);
    const params = try a.gpa.alloc(Ref, a.inference.columns.items[id].len);
    var ranged: std.ArrayList(RangedParam) = .empty;
    try a.lowerHead(def, token, named, id, params, &ranged);
    if (a.builder.relations.items[id].metadata.properties.requires_binding and params.len != a.builder.relations.items[id].key.declared().len + 1)
        return a.fail(.invalid_declaration, token, "a function must return one scalar value", .{});
    if (def.kind == .choose_decl) {
        const keys = a.builder.relations.items[id].kind.variable.key_count;
        a.lowering.decision_params = params[keys..];
        a.lowering.bindings.shrinkRetainingCapacity(def.parameters.len - def.decisions.len);
    }
    defer a.lowering.decision_params = &.{};
    const body = if (def.body) |body| blk: {
        if (a.tree.nodeTag(body) != .rows) {
            a.lowering.body_tokens = .{ a.tree.firstToken(body), a.tree.lastToken(body) };
            const keys = a.builder.relations.items[named].key.declared();
            var formula = formula: {
                if (def.kind == .definition and a.tree.nodeTag(body) == .is_true and params.len > keys.len + 1 and keys.len != 0) {
                    const expr = a.ungrouped(a.tree.nodeData(body).node);
                    if (try Lowering.recordRead(a, expr) != null)
                        break :formula try Lowering.forwardRecord(a, expr, params[keys.len..]);
                }
                break :formula try Lowering.lowerPredicate(a, body, false);
            };
            if (removes == null and updates == null) formula = try a.rangeHeads(def, named, params, ranged.items, formula);
            if (removes) |delta| formula = try a.emit(token, .{ .logical_and = .{ .lhs = try a.deltaCall(delta.base, params, false, token), .rhs = formula } }, null);
            if (updates) |delta| {
                // The base row with the same key: `_` columns take its
                // values, and keys it lacks are not updated.
                var keep: std.ArrayList(u32) = .empty;
                for (params, 0..) |param, column| {
                    const key = std.mem.indexOfScalar(u32, a.builder.relations.items[delta.target].key.declared(), @intCast(column)) != null;
                    if (key or std.mem.eql(u8, a.builder.instructions.items[param].data.arg, "_")) try keep.append(a.scratch, @intCast(column));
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
                const lhs = try Lowering.lowerTerm(a, endpoints[0]);
                const rhs = try Lowering.lowerTerm(a, endpoints[1]);
                const ty = a.inference.columns.items[id][0];
                try Types.constrain(a, ty, integer_types, range_token);
                try Types.unify(a, ty, a.inference.inst_types.items[lhs].?, range_token);
                try Types.unify(a, ty, a.inference.inst_types.items[rhs].?, range_token);
                ref.* = try a.emit(range_token, .{ .range = .{ .lhs = lhs, .rhs = rhs } }, null);
                continue;
            }
            const items = a.tree.listItems(row).?;
            try a.checkArity(params.len, items.len, a.tree.nodeMainToken(row));
            const values = try a.gpa.alloc(Ref, items.len);
            for (items, a.inference.columns.items[id], values) |item, ty, *value| {
                value.* = try a.rowValue(item);
                try Types.unify(a, ty, a.inference.inst_types.items[value.*].?, a.tree.nodeMainToken(item));
            }
            ref.* = try a.emit(a.tree.nodeMainToken(row), .{ .row = values }, null);
        }
        break :blk try a.emit(a.tree.nodeMainToken(body), .{ .facts = refs }, null);
    } else if (def.kind == .choose_decl and def.domain_checks[0] != 0)
        try Lowering.lowerPredicate(a, a.tree.nodeData(def.domain_checks[0]).forall.filter, false)
    else
        try a.emit(token, if (def.kind == .choose_decl) .unit else .empty, null);
    const keys = if (def.domain_checks[0] != 0) a.builder.relations.items[named].key.declared() else &.{};
    try a.finishDefinition(params, keys, body);
}

/// Facts store constants. Entity keys are checked by the table's ordinary
/// integrity check, so a cast here needs no runtime guard.
fn rowValue(a: *Analyzer, item: Ast.Node.Index) Error!Ref {
    if (a.tree.nodeTag(item) != .cast) return Lowering.lowerTerm(a, item);
    const literal, const target = a.tree.nodeData(item).node_and_node;
    const token = a.tree.nodeMainToken(item);
    const ref = try Lowering.lowerTerm(a, literal);
    if (entity_analysis.compositeType(a, target) != null)
        return a.fail(.type_mismatch, token, "supply each part of a composite key in its own column", .{});
    if (cast_analysis.scalarTarget(a, target)) |ty| {
        const value = a.builder.instructions.items[ref].data.constant;
        const converted = conversion.constant(.into(ty), value) orelse
            return a.fail(.invalid_literal, token, "cannot convert this literal to {t} in a row", .{ty});
        a.builder.instructions.items[ref].data.constant = converted;
        a.inference.inst_types.items[ref] = try Types.newType(a);
    }
    try Types.annotate(a, a.inference.inst_types.items[ref].?, target, null);
    return ref;
}

pub const RangedParam = struct { entity: u32, column: u32, token: Ast.TokenIndex };

/// A positive scan of the entity or its key projection already checks
/// membership. Do not put a second scan outside an existential: it can
/// force the outer product before a selective inner join.
fn checksKey(a: *Analyzer, formula: Ref, entity: u32, parts: []const Ref) bool {
    const e = a.entities.types.items[entity];
    return switch (a.builder.instructions.items[formula].data) {
        .logical_and => |pair| a.checksKey(pair.lhs, entity, parts) or a.checksKey(pair.rhs, entity, parts),
        .logical_or => |pair| a.checksKey(pair.lhs, entity, parts) and a.checksKey(pair.rhs, entity, parts),
        .exists => |q| a.checksKey(q.body, entity, parts),
        .call => |call| blk: {
            if (call.relation == e.relation) break :blk std.mem.eql(Ref, call.arguments[e.key..][0..parts.len], parts);
            if (entity_analysis.keysOf(a, e.relation) == call.relation) break :blk std.mem.eql(Ref, call.arguments, parts);
            // A composite parameter of another relation carries the
            // whole key, not just independently matched components.
            if (parts.len > 1) for (entity_analysis.groupsOf(a, call.relation)) |group| {
                if (group.entity == entity and std.mem.eql(Ref, call.arguments[group.column..][0..parts.len], parts)) break :blk true;
            };
            break :blk false;
        },
        else => false,
    };
}

/// Supply explicit domains and entity choice candidates. Typed parameters
/// only check membership of already bound keys: binding the scalar fields
/// of a composite key does not prove that the tuple exists.
pub fn rangeHeads(a: *Analyzer, def: Ast.full.Definition, named: RelationId, params: []const Ref, ranged: []const RangedParam, formula: Ref) Error!Ref {
    const start = a.lowering.start;
    const explicit = def.domain_checks[0] != 0;
    if (ranged.len == 0 and !explicit) return formula;
    switch (def.kind) {
        .definition, .choose_decl, .output_decl => {},
        else => return formula,
    }
    if (entity_analysis.isEntity(a, named)) return formula;
    for (a.builder.instructions.items[start..]) |inst| if (inst.data == .external) return formula;
    const bound = try RefMask.init(a.scratch, start, @intCast(a.builder.instructions.items.len));
    defer bound.deinit(a.scratch);
    // Bound outside aggregates: a parameter only an aggregate's rows
    // bind is a group the aggregate reads, which the conjunct anchors.
    a.lowering.ranging_heads = true;
    defer a.lowering.ranging_heads = false;
    try safety.init(a).saturate(formula, bound);
    var result = formula;
    if (explicit) {
        // A body that produces its own keys must keep unexpected rows:
        // the reverse expectation diagnoses them. Supply a domain only
        // for binders the body cannot range by itself.
        const layout = (try entity_analysis.paramColumns(a, named, def.parameters.len)).?;
        for (def.parameters, layout) |marked, param| {
            const variable = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
            if (a.tree.nodeTag(variable) != .identifier or a.tree.nodeData(variable) != .binding) continue;
            const group = a.tree.nodeData(variable).binding;
            const names = a.tree.listItems(group.name).?;
            if (names[0] != variable) continue;
            var width: usize = 0;
            for (names) |v| width += (try entity_analysis.multipleDomainParam(a, v)).width;
            const parts = params[param.column..][0..width];
            for (parts) |part| if (!bound.get(part)) {
                const member = try a.membership(group.value, parts, false);
                result = try a.emit(a.tree.nodeMainToken(variable), .{ .logical_and = .{ .lhs = member, .rhs = result } }, null);
                break;
            };
        }
    }
    for (ranged) |param| {
        const e = a.entities.types.items[param.entity];
        const parts = params[param.column..][0..e.width];
        const bound_key = for (parts) |part| {
            if (!bound.get(part)) break false;
        } else true;
        const relation = a.builder.relations.items[named];
        const candidate = relation.choiceBits() != null and param.column >= relation.key.declared().len;
        if (!candidate) {
            if (!bound_key) continue;
            // Single-column keys retain their nominal type through
            // calls and checked casts. A projection to the plain key
            // type (`b.id` or `b as string`) can bind it in reverse.
            if (parts.len == 1) {
                const exposed = for (a.builder.instructions.items[start..]) |inst| {
                    if (inst.data != .equal) continue;
                    const eq = inst.data.equal;
                    if (eq.rhs == parts[0] and a.inference.info(a.inference.inst_types.items[eq.lhs].?).entity != param.entity) break true;
                } else false;
                if (!exposed) continue;
            }
            if (a.checksKey(formula, param.entity, parts)) continue;
        }
        const columns = a.inference.columns.items[e.relation];
        const row = try a.scratch.alloc(Ref, columns.len);
        @memset(row, params[param.column]);
        for (row[e.key..][0..e.width], parts, columns[e.key..][0..e.width]) |*slot, variable, ty| {
            try Types.unify(a, a.inference.inst_types.items[variable].?, ty, param.token);
            slot.* = variable;
        }
        const member = try a.keyCall(e.relation, row, a.builder.relations.items[e.relation].key.declared(), false, param.token);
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
        const id: RelationId = @intCast(a.builder.relations.items.len);
        const ty = try Types.newType(a);
        const cols = try a.scratch.dupe(TypeVar, &.{ty});
        const name = try std.fmt.allocPrint(a.gpa, "$range{d}", .{index});
        try a.addRelation(cols, .{ .name = name, .columns = &.{} });
        try a.decls.range_domains.put(a.scratch, @intCast(index), id);
        a.beginDefinition(id);
        const param = try a.emit(token, .{ .arg = "$value" }, ty);
        const lhs = try Lowering.lowerTerm(a, node.data.node_and_node[0]);
        const rhs = try Lowering.lowerTerm(a, node.data.node_and_node[1]);
        try Types.constrain(a, ty, integer_types, token);
        try Types.unify(a, ty, a.inference.inst_types.items[lhs].?, token);
        try Types.unify(a, ty, a.inference.inst_types.items[rhs].?, token);
        const range = try a.emit(token, .{ .range = .{ .lhs = lhs, .rhs = rhs } }, null);
        const body = try a.emit(token, .{ .facts = try a.gpa.dupe(Ref, &.{range}) }, null);
        try a.finishDefinition(try a.gpa.dupe(Ref, &.{param}), &.{}, body);
    }
}

/// Evaluate a module constant with the ordinary scalar type checker. The
/// temporary instructions are not part of any relation's instruction span.
pub fn constantValue(a: *Analyzer, id: RelationId) Error!Value {
    const constant = a.decls.constants.getPtr(id).?;
    if (constant.value) |v| return v;
    const token = a.tree.nodeMainToken(constant.entry.node);
    if (constant.evaluating) return a.fail(.invalid_declaration, token, "cyclic constant definition", .{});
    constant.evaluating = true;
    defer constant.evaluating = false;
    const previous = a.names.scope;
    const evaluating = a.lowering.evaluating_constant;
    a.names.scope = constant.entry.scope;
    a.lowering.evaluating_constant = true;
    defer {
        a.names.scope = previous;
        a.lowering.evaluating_constant = evaluating;
    }
    const start = a.builder.instructions.items.len;
    defer a.rewindInstructions(start);
    const def = a.tree.fullDefinition(constant.entry.node).?;
    const rhs = a.tree.nodeData(def.body.?).node_and_node[1];
    const ref = try Lowering.lowerTerm(a, rhs);
    const ty = a.inference.columns.items[id][0];
    const typed = a.tree.nodeTag(def.parameters[0]) == .typed_binding;
    if (typed) try Types.annotate(a, ty, a.tree.nodeData(def.parameters[0]).binding.value, null);
    try Types.unify(a, ty, a.inference.inst_types.items[ref].?, token);
    if (!typed and Lowering.isLiteral(a, rhs)) {
        // Keep the original magnitude and admissible types for each use.
        constant.literal = true;
        constant.value = a.builder.instructions.items[ref].data.constant;
        return constant.value.?;
    }
    for (start..a.builder.instructions.items.len) |i| {
        const inst = &a.builder.instructions.items[i];
        const cell = a.inference.inst_types.items[i].?;
        const target = try Types.resolvedType(a, cell, inst.location);
        try Types.constrain(a, cell, bit(target), token);
        const value: ?Value = switch (inst.data) {
            .constant => |v| coerceConstant(v, target),
            .convert => |c| conversion.constant(c.function, a.builder.instructions.items[c.input].data.constant),
            .add, .subtract, .multiply, .divide, .remainder => |pair| constant_fold.arithmetic(inst.data, a.builder.instructions.items[pair.lhs].data.constant, a.builder.instructions.items[pair.rhs].data.constant),
            else => null,
        };
        inst.data = .{ .constant = value orelse return a.failAt(.invalid_literal, inst.location, "constant expression is undefined or not representable", .{}) };
    }
    constant.value = a.builder.instructions.items[ref].data.constant;
    return constant.value.?;
}

pub fn decisionOperand(a: *Analyzer, index: Ast.Node.Index) ?usize {
    if (a.lowering.decision_params.len == 0) return null;
    const n = a.tree.node(index);
    if (n.tag == .grouped) return a.decisionOperand(n.data.node);
    if (n.tag != .identifier) return null;
    const name = a.tree.tokenSlice(n.main_token);
    for (a.lowering.decision_params, 0..) |ref, i| {
        if (!std.mem.eql(u8, a.builder.instructions.items[ref].data.arg, name)) continue;
        for (a.lowering.bindings.items) |binding| if (std.mem.eql(u8, binding.name, name)) return null;
        return i;
    }
    return null;
}

pub fn ungrouped(a: *const Analyzer, index: Ast.Node.Index) Ast.Node.Index {
    var current = index;
    while (a.tree.nodeTag(current) == .grouped) current = a.tree.nodeData(current).node;
    return current;
}

/// The innermost variable in scope named `name`.
pub fn lookup(a: *const Analyzer, name: []const u8) ?Ref {
    const binding = Lowering.lookupBinding(a, name) orelse return null;
    return if (binding.local == null and binding.domain_source == null) binding.ref else null;
}
