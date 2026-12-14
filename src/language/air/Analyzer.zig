//! Semantic analysis pipeline and shared AIR storage. Scratch state dies after run; emitted data belongs to the result arena.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const profile = @import("../../diagnostics/profile.zig");
const RefMask = @import("../RefMask.zig");
const progress = @import("../../diagnostics/progress.zig");
const types = @import("../../types.zig");
const constant_fold = @import("../constant_fold.zig");
const Catalog = @import("../Catalog.zig");
const optimize = @import("../optimize.zig");
const conversion = @import("../../evaluation/conversion.zig");
const Lowering = @import("Lowering.zig");
const Names = @import("Names.zig");
const Types = @import("Types.zig");
const reducers = @import("aggregates.zig");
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
const Entity = entity_analysis.Entity;
const DefinitionIndex = safety.DefinitionIndex;
const CastCheck = cast_analysis.CastCheck;
const Param = entity_analysis.Param;
const CastSite = cast_analysis.CastSite;
const Declaration = Names.Declaration;
const Results = solution.Results;
const DeltaDeclaration = change_analysis.DeltaDeclaration;
const Delta = change_analysis.Delta;
const solution_reserved = Names.solution_reserved;
const hasStandardSegment = Names.hasStandardSegment;
const hasSegment = Names.hasSegment;
const primitiveSegment = Names.primitiveSegment;
const stringFunction = Names.stringFunction;
const builtinFunction = Names.builtinFunction;
const mathFunction = Names.mathFunction;
const bit = Types.bit;
const Choice = choice_analysis.Choice;
const Local = Lowering.Local;
const coerceConstant = Types.coerceConstant;
const DecisionType = Air.DecisionType;
const DeclarationKind = Air.DeclarationKind;
const Definition = Air.Definition;
const Diagnostic = Air.Diagnostic;
const EntityLiteral = Air.EntityLiteral;
const Files = Air.Files;
const Inst = Air.Inst;
const IntegrityCheck = Air.IntegrityCheck;
const Location = Air.Location;
const Output = Air.Output;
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
definition_index: DefinitionIndex = .{},
columns: std.ArrayList([]const TypeVar) = .empty,
inst_types: std.ArrayList(?TypeVar) = .empty,
edges: std.ArrayList(Edge) = .empty,
locations: []Location = &.{},
/// Per relation: the parameters of its first head, for `columnName`.
/// Scratch-owned; shorter than `relations` when the last have no head.
head_parameters: std.ArrayList([]const Ast.Node.Index) = .empty,
constants: std.AutoHashMapUnmanaged(RelationId, Constant) = .empty,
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
declarations: std.ArrayList(Declaration) = .empty,
/// With `files`: the file each top-level module, and each declaration
/// outside any module, belongs to.
files: ?Files = null,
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
names: Names = .{},
inference: Types = .{},
lowering: Lowering = .{},

pub const Error = Allocator.Error || error{AnalysisFailed};

pub const no_entity = std.math.maxInt(u32);

pub const Edge = struct { from: RelationId, to: RelationId, negative: bool, token: Ast.TokenIndex };

pub fn init(owned: Allocator, scratch: Allocator, tree: *const Ast, options: Air.Options) Analyzer {
    if (options.files) |files| {
        assert(files.paths.len == files.starts.len and files.paths.len == files.modules.len);
        assert(files.starts.len != 0 and files.starts[0] <= tree.source.len);
    }
    return .{
        .gpa = owned,
        .scratch = scratch,
        .tree = tree,
        .catalog = options.catalog,
        .query_start = options.query_start,
        .prelude_start = options.prelude_start,
        .require_types = options.require_types,
        .after_solve_names = options.after_solve,
        .files = options.files,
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
    result.relations = a.relations.items;
    result.definitions = a.definitions.items;
    result.instructions = a.instructions.items;
    result.diagnostics = a.diagnostics.items;
    try change_analysis.recordChanges(a, result);
    result.outputs = a.outputs.items;
    result.entity_literals = a.entity_literals.items;
    result.integrity_checks = a.integrity_checks.items;
    result.output_count = a.outputs.items.len + a.skipped_outputs.count();
    result.after_solve = a.after_solve.items;
}

fn run(a: *Analyzer) Error!void {
    try a.prepareSyntax();
    try Names.collectDeclarations(a);
    // Even declarations skipped in query mode participate in name resolution.
    const all_declarations = try a.scratch.dupe(Declaration, a.declarations.items);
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
        for (a.declarations.items) |entry| {
            const decl = entry.node;
            a.names.scope = entry.scope;
            const def = a.tree.fullDefinition(decl).?;
            if (def.kind == .insert_decl or def.kind == .remove_decl or def.kind == .update_decl) {
                // Declared so that the change is told it cannot read them
                // (`checkResultsReaders`).
                if (a.query_start == null and a.uses_results and !a.needs_results and solution.readsSolution(a, decl)) a.needs_results = true;
                try change_analysis.collectChange(a, entry, def);
                a.declarations.items[kept] = entry;
                kept += 1;
                continue;
            }
            const name = try Names.headName(a, def.name);
            const token = a.tree.nodeMainToken(decl);
            const offset = a.tree.tokens.items[token].loc.start;
            const in_query = if (a.query_start) |start| offset >= start else false;
            const top = name[0 .. std.mem.indexOf(u8, name, "::") orelse name.len];
            if (in_query and a.names.reserved.contains(top))
                return a.fail(.name, token, "'{s}' belongs to the saved run; expressions may not declare into '{s}'", .{ name, top });
            if (a.query_start != null and !in_query) try a.names.reserved.put(a.scratch, top, {});
            if (in_query) try a.names.query_names.put(a.scratch, name, {});
            if (def.kind == .output_decl and a.query_start == null) {
                try Names.claimDeclaration(a, name, token);
                if (a.names.relations.contains(name) or (try a.skipped_outputs.fetchPut(a.scratch, name, {})) != null)
                    return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                continue;
            }
            // An expectation that reads the solution holds after solving:
            // it is analyzed with the outputs (`query.zig`).
            if (def.kind == .expect_decl and a.query_start == null and solution.readsSolution(a, decl)) {
                if (entry.entity == null) try Names.claimDeclaration(a, name, token);
                if (a.names.relations.contains(name) or a.skipped_outputs.contains(name) or (try a.skipped_expects.fetchPut(a.scratch, name, {})) != null)
                    return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                try a.after_solve.append(a.gpa, name);
                continue;
            }
            if (a.skipped_outputs.contains(name) or a.skipped_expects.contains(name)) return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
            // Any other declaration that names the run's results reads
            // them between solves (`declareResults`).
            if (a.query_start == null and a.uses_results and !a.needs_results and solution.readsSolution(a, decl)) a.needs_results = true;
            const after_solve = def.kind == .expect_decl and !in_query and solution.isAfterSolve(a, name);
            if (a.query_start != null and !after_solve and (def.kind == .choose_decl or def.kind == .require_decl or def.kind == .expect_decl)) {
                if (in_query) return a.fail(.invalid_declaration, token, "expressions may not declare decisions or requirements", .{});
                if (def.kind == .choose_decl) try a.skipped_decisions.append(a.scratch, entry);
                continue;
            }
            a.declarations.items[kept] = entry;
            kept += 1;
            try a.names.families.put(a.scratch, name, {});
            const kind: DeclarationKind = switch (def.kind) {
                .definition, .output_decl => .relation,
                .choose_decl => .variable,
                .require_decl => .requirement,
                .expect_decl => requirements.expectKind(a),
                // Objective values are ordinary relations in a query.
                .minimize_decl => if (a.query_start != null) .relation else .minimize,
                .maximize_decl => if (a.query_start != null) .relation else .maximize,
                else => unreachable,
            };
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
                a.declarations.items[kept - 1].choice = try choice_analysis.declareChoice(a, entry, def, name);
                continue;
            }
            if (a.names.relations.get(name)) |id| {
                if (a.tree.tokenTag(token) == .keyword_let or a.constants.contains(id)) return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                if (kind != .relation or a.relations.items[id].kind != .relation or def.kind == .output_decl or Names.isOutput(a, id) or a.relations.items[id].choice_bits != null)
                    return a.fail(.name, token, "duplicate declaration '{s}'", .{name});
                try a.checkArity(a.columns.items[id].len, a.arity(def), a.tree.nodeMainToken(decl));
            } else {
                const id: RelationId = @intCast(a.relations.items.len);
                // An expectation of several conjuncts is one expectation per conjunct:
                // this relation is the first, `{name}${i}` the others.
                const parts = try requirements.checkParts(a, def);
                const cols = try a.scratch.alloc(TypeVar, if (parts) |list| requirements.chainWidth(a, list[0].chain, false) else a.arity(def));
                for (cols) |*col| col.* = try Types.newType(a);
                try a.names.relations.put(a.scratch, name, id);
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
                try a.relations.append(a.gpa, .{ .name = name, .columns = &.{}, .kind = kind, .key_count = keys, .decisions = decisions, .expect = def.kind == .expect_decl, .entity = entity });
                if ((def.kind == .expect_decl or def.kind == .require_decl) and def.body != null) {
                    if (requirements.chained(a, if (parts) |list| list[0].chain else def.body.?, def.kind == .require_decl)) try requirements.declareInstances(a, name, cols);
                    if (parts) |list| for (list[1..], 2..) |part, number| try requirements.declarePart(a, try std.fmt.allocPrint(a.gpa, "{s}${d}", .{ name, number }), part.chain, entity);
                }
                if (def.kind == .output_decl) try a.outputs.append(a.gpa, .{ .relation = id, .in_query = in_query });
            }
            const id = a.names.relations.get(name).?;
            try a.declareKeys(id, def);
            if (def.kind == .definition and a.tree.tokenTag(token) == .keyword_define)
                a.relations.items[id].user_definition = !Names.inPrelude(a, token);
            if (a.tree.nodeData(decl).definition.scalar_arrow)
                a.relations.items[id].read_prefix = 0;
            if (a.relations.items[id].read_prefix != null and a.relations.items[id].key_columns.len != 0)
                return a.fail(.invalid_declaration, token, "conflicting keys for '{s}'", .{name});
            if (a.tree.tokenTag(token) == .keyword_let) {
                a.relations.items[id].module_constant = true;
                try a.constants.put(a.scratch, id, .{ .entry = entry });
            }
            if (!def.headless) try lookups.noteHead(a, id, def.parameters);
        }
    }
    a.declarations.shrinkRetainingCapacity(kept);
}

fn resolveDeclarations(a: *Analyzer) Error!void {
    {
        const block = profile.beginBlock("air.check_module_shadowing");
        defer profile.endBlock(block);
        try Names.checkModuleShadowing(a);
    }
    if (a.needs_results) try solution.declareResults(a);
    try Names.resolveUses(a, .declared);
}

fn shapeRelations(a: *Analyzer) Error!void {
    {
        const block = profile.beginBlock("air.expand_composites");
        defer profile.endBlock(block);
        try entity_analysis.expandComposites(a);
    }
    for (a.choices.items) |choice| try choice_analysis.shapeChoice(a, choice);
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
    for (a.declarations.items) |entry| try requirements.lowerHeadChecks(a, entry);
    for (a.skipped_decisions.items) |entry| try requirements.lowerHeadChecks(a, entry);
}

fn lowerDefinitions(a: *Analyzer) Error!void {
    // Changes last, so a type conflict points at the change, not at the
    // data it changes.
    {
        const block = profile.beginBlock("air.lower_definitions");
        defer profile.endBlock(block);
        var constants = a.constants.keyIterator();
        while (constants.next()) |id| _ = try a.constantValue(id.*);
        for ([_]bool{ false, true }) |changes| for (a.declarations.items) |entry| {
            a.names.scope = entry.scope;
            if (a.tree.tokenTag(a.tree.nodeMainToken(entry.node)) == .keyword_let) continue;
            if (a.delta_declarations.items.len != 0 and change_analysis.isDeltaRelation(a, try Names.relation(a, a.tree.fullDefinition(entry.node).?.name)) != changes) continue;
            if (a.delta_declarations.items.len == 0 and changes) break;
            if (entry.choice) |i| try choice_analysis.lowerChoice(a, a.choices.items[i]) else try a.lowerDefinition(entry.node);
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
    try safety.inlineBoundRelations(a);
    for (a.deltas.items) |delta| if (a.bound_relations.len != 0 and a.bound_relations[delta.base])
        return a.fail(.change, delta.token, "'{s}' is not a finite relation, so insert, remove and update cannot change it", .{a.relations.items[delta.target].name});
    {
        const block = profile.beginBlock("air.build_cast_reports");
        defer profile.endBlock(block);
        try cast_analysis.buildCastReports(a);
    }
    try safety.checkSafety(a);
    try recursion.checkRecursion(a);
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
    try a.diagnostics.append(a.gpa, .{ .tag = tag, .location = loc, .message = try std.fmt.allocPrint(a.gpa, fmt, args) });
    return error.AnalysisFailed;
}

/// `exists v { id(...) }` with `params` at the key columns `keys` and
/// fresh variables `v` elsewhere: whether `id` has a row with that key.
pub fn keyCall(a: *Analyzer, id: RelationId, params: []const Ref, keys: []const u32, negative: bool, token: Ast.TokenIndex) Error!Ref {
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
    try Lowering.dependency(a, id, negative, token);
    const call = try a.emit(token, .{ .call = .{ .relation = id, .arguments = arguments } }, null);
    if (fresh.items.len == 0) return call;
    return a.emit(token, .{ .exists = .{ .variables = try fresh.toOwnedSlice(a.gpa), .body = call } }, null);
}

pub fn deltaCall(a: *Analyzer, id: RelationId, arguments: []const Ref, negative: bool, token: Ast.TokenIndex) Error!Ref {
    try Lowering.dependency(a, id, negative, token);
    return a.emit(token, .{ .call = .{ .relation = id, .arguments = try a.gpa.dupe(Ref, arguments) } }, null);
}

/// `std::<module>::<function>(inputs..., output)`: the output, a
/// variable, equals the function of the inputs (`types.Builtin`).
pub fn lowerBuiltin(a: *Analyzer, token: Ast.TokenIndex, function: types.Builtin, arguments: []const Ast.Node.Index) Error!Ref {
    if (function.arity()) |count| {
        try a.checkArity(count + 1, arguments.len, token);
    } else if (arguments.len < 3) {
        return a.fail(.arity_mismatch, token, "std::{t}::{s} takes two or more inputs and an output", .{ function.module(), types.stdName(function) });
    }
    const inputs = try a.gpa.alloc(Ref, arguments.len - 1);
    for (inputs, arguments[0..inputs.len]) |*input, argument| input.* = try Lowering.lowerTerm(a, argument);
    const result = try Lowering.lowerTerm(a, arguments[arguments.len - 1]);
    if (!safety.isVariable(a, result)) return a.fail(.invalid_declaration, token, "the output of std::{t}::{t} (its last argument) must be a variable", .{ function.module(), function });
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
            for (inputs[1..]) |input| try Types.unify(a, a.inst_types.items[inputs[0]].?, a.inst_types.items[input].?, token);
            try Types.unify(a, a.inst_types.items[inputs[0]].?, result_type, token);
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
        try Types.constrain(a, a.inst_types.items[input].?, accepted, token);
    }
    try Types.constrain(a, result_type, signature.result, token);
    return a.emit(token, .{ .builtin = .{ .function = function, .inputs = inputs } }, result_type);
}

fn checkInputs(a: *Analyzer, name: []const u8, expected: usize, actual: usize, token: Ast.TokenIndex) Error!void {
    if (expected != actual) return a.fail(.arity_mismatch, token, "'{s}' takes {d} input{s} in its brackets, found {d}", .{ name, expected, if (expected == 1) "" else "s", actual });
}

/// `std::math::sqrt[x]`: a `std` function as a term, its inputs in the
/// brackets. The same functions as the call form, whose last argument
/// is this value.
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
        try Types.constrain(a, a.inst_types.items[inputs[0]].?, numeric_types, token);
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

pub fn emit(a: *Analyzer, token: Ast.TokenIndex, data: Inst.Data, ty: ?TypeVar) Allocator.Error!Ref {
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
            try Types.unify(a, a.inst_types.items[variable].?, a.inst_types.items[value].?, token);
            const eq = try a.emit(token, .{ .equal = .{ .lhs = variable, .rhs = value } }, null);
            body = try a.emit(token, .{ .logical_and = .{ .lhs = body, .rhs = eq } }, null);
        }
        body = try Lowering.wrapPending(a, a.lowering.pending_base, body);
        const projected = try a.emit(token, .{ .exists = .{ .variables = try optimize.mapRefs(a.gpa, domain.witnesses, shift), .body = body } }, null);
        a.instructions.items[projected].domain_projection = true;
        return projected;
    }
    const named = try Names.referencedRelation(a, node);
    if (entity_analysis.entityOf(a, named)) |entity| {
        const e = a.entities.items[entity];
        if (e.composite()) {
            // The key's columns, given by a variable of the entity or
            // one variable per key field.
            if (variables.len != e.width) return a.fail(.arity_mismatch, token, "'{s}' has a key of {d} columns; `in` binds a variable of it, or one variable per key field", .{ a.relations.items[named].name, e.width });
            const row = try a.scratch.alloc(Ref, a.columns.items[named].len);
            @memset(row, variables[0]);
            const keys = a.relations.items[named].key_columns;
            for (keys, variables) |key, variable| {
                try Types.unify(a, a.inst_types.items[variable].?, a.columns.items[named][key], token);
                row[key] = variable;
            }
            return a.keyCall(named, row, keys, negative, token);
        }
        const id = entity_analysis.keysOf(a, named).?;
        if (variables.len != 1) return a.fail(.arity_mismatch, token, "'{s}' is an entity with one key; `in` binds one variable to it", .{a.relations.items[named].name});
        try Types.unify(a, a.inst_types.items[variables[0]].?, a.columns.items[id][0], token);
        return a.deltaCall(id, variables, negative, token);
    }
    const columns = a.columns.items[named];
    if (variables.len == columns.len) {
        for (variables, columns) |variable, column| try Types.unify(a, a.inst_types.items[variable].?, column, token);
        return a.deltaCall(named, variables, negative, token);
    }
    const keys = (try lookups.readKeys(a, named)) orelse &[_]u32{};
    if (keys.len != variables.len or keys.len == 0) {
        const name = a.relations.items[named].name;
        const given = if (variables.len == 1) "variable is" else "variables are";
        if (keys.len == 0) return a.fail(.arity_mismatch, token, "'{s}' has {d} columns and declares no keys, but {d} {s} bound with `in`; bind every column, declare keys with `->`, or use `where {s}(...)`", .{ name, columns.len, variables.len, given, name });
        return a.fail(.arity_mismatch, token, "'{s}' has {d} columns, {d} of them keys, but {d} {s} bound with `in`; bind its keys or every column", .{ name, columns.len, keys.len, variables.len, given });
    }
    const source = choice_analysis.selection(a, named) orelse named;
    const row = try a.scratch.alloc(Ref, a.columns.items[source].len);
    @memset(row, variables[0]);
    for (keys, variables) |key, variable| {
        try Types.unify(a, a.inst_types.items[variable].?, columns[key], token);
        row[key] = variable;
    }
    const result = try a.keyCall(source, row, keys, negative, token);
    if (source != named) a.instructions.items[result].domain_projection = true;
    return result;
}

pub fn beginDefinition(a: *Analyzer, id: RelationId) void {
    a.lowering.begin(id, @intCast(a.instructions.items.len), a.edges.items.len);
}

/// The parameter and domain slices are already result-owned. Copy bounds
/// out of the reusable lowering buffer before starting the next definition.
pub fn finishDefinition(a: *Analyzer, params: []const Ref, domain_columns: []const u32, body: Ref) Error!void {
    const l = &a.lowering;
    assert(l.start <= body and body < a.instructions.items.len);
    assert(params.len == a.columns.items[l.relation].len);
    if (a.lowering.pending.items.len != 0) return a.fail(.invalid_aggregate, a.lowering.pending.items[0].token, "an aggregate is a value: read it in a formula, e.g. `total = sum {{ ... }}`; it cannot stand in a row or range", .{});
    for (a.instructions.items[l.start..]) |inst| if (inst.data == .reduce) {
        for (a.edges.items[l.edges_start..]) |*edge| edge.negative = true;
        break;
    };
    try a.definitions.append(a.gpa, .{
        .relation = l.relation,
        .parameters = params,
        .bounds = try a.gpa.dupe(Definition.Bound, l.decision_bounds.items),
        .start = l.start,
        .end = @intCast(a.instructions.items.len),
        .body = body,
        .domain_columns = domain_columns,
    });
}

/// `minimize name { term }`: the relation `name(value)` with body
/// `value = term`. The column is an `f64` named `value`; the name is in
/// no scope.
fn lowerObjective(a: *Analyzer, index: Ast.Node.Index, def: Ast.full.Definition, id: RelationId) Error!void {
    const token = a.tree.nodeMainToken(index);
    const status = progress.start(a.relations.items[id].name, 0);
    defer status.end();
    a.beginDefinition(id);
    const body = def.body.?;
    assert(a.tree.nodeTag(body) == .objective_value);
    a.lowering.body_tokens = .{ a.tree.firstToken(body), a.tree.lastToken(body) };
    const ty = a.columns.items[id][0];
    try Types.constrain(a, ty, bit(.f64), token);
    const params = try a.gpa.alloc(Ref, 1);
    params[0] = try a.emit(token, .{ .arg = "value" }, ty);
    const parts = a.tree.nodeData(body).reducer;
    assert(parts.variables == 0 and parts.body == 0);
    const mark = a.lowering.pending.items.len;
    const term = a.ungrouped(parts.value);
    const term_token = a.tree.firstToken(parts.value);
    var formula = if (a.tree.nodeTag(term) == .reducer) try reducers.lowerReducer(a, term, params[0], false) else equation: {
        const value = try Lowering.lowerTerm(a, parts.value);
        try Types.unify(a, ty, a.inst_types.items[value].?, term_token);
        break :equation try a.emit(term_token, .{ .equal = .{ .lhs = params[0], .rhs = value } }, null);
    };
    formula = try Lowering.wrapPending(a, mark, formula);
    a.lowering.bindings.clearRetainingCapacity();
    try a.finishDefinition(params, &.{}, formula);
}

fn lowerDefinition(a: *Analyzer, index: Ast.Node.Index) Error!void {
    const block = profile.beginBlock("air.lower_definition");
    defer profile.endBlock(block);
    const def = a.tree.fullDefinition(index).?;
    const token = a.tree.nodeMainToken(index);
    const named = try Names.relation(a, def.name);
    if (def.kind == .expect_decl and def.body == null) return a.fail(.invalid_declaration, token, "expectation '{s}' is empty; an expectation is a formula that must hold", .{a.relations.items[named].name});
    if (def.kind == .expect_decl and def.body != null) {
        if (try requirements.checkParts(a, def)) |parts| {
            for (parts, 1..) |part, number| {
                const id = if (number == 1) named else a.names.relations.get(try std.fmt.allocPrint(a.scratch, "{s}${d}", .{ a.relations.items[named].name, number })).?;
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
            return a.fail(.invalid_declaration, a.tree.nodeMainToken(part), "requirement '{s}' states instances more than once; a requirement has one `forall` chain, so declare one requirement for each", .{a.relations.items[named].name});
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
                    try Types.annotate(a, columns[0], ty, entity_analysis.entityKey(a, named, param.column));
                    if (entity_analysis.findEntity(a, entity_analysis.typeText(a, ty))) |entity|
                        try ranged.append(a.scratch, .{ .entity = entity, .column = param.column, .token = a.tree.nodeMainToken(variable) });
                }
                params[param.column] = try Lowering.declare(a, variable, 0, columns[0], true);
                continue;
            }
            if (typed and entity_analysis.compositeType(a, a.tree.nodeData(inner).binding.value) != param.entity)
                return a.fail(.type_mismatch, a.tree.nodeMainToken(a.tree.nodeData(inner).binding.value), "parameter '{s}' of '{s}' holds keys of {s} in its first head", .{ a.tree.tokenSlice(a.tree.nodeMainToken(variable)), a.relations.items[id].name, a.entities.items[param.entity].name });
            const parts = try Lowering.declareComposite(a, variable, 0, param.entity, columns, true);
            @memcpy(params[param.column..][0..param.width], parts);
            if (typed) try ranged.append(a.scratch, .{ .entity = param.entity, .column = param.column, .token = a.tree.nodeMainToken(variable) });
        }
    } else for (def.parameters, a.columns.items[id][0..params.len], params, 0..) |marked, ty, *ref, column| {
        const param = if (a.tree.nodeTag(marked) == .key_binding) a.tree.nodeData(marked).node else marked;
        const variable = if (a.tree.nodeTag(param) == .typed_binding) blk: {
            const binding = a.tree.nodeData(param).binding;
            try Types.annotate(a, ty, binding.value, entity_analysis.entityKey(a, named, column));
            if (entity_analysis.findEntity(a, entity_analysis.typeText(a, binding.value))) |entity| if (!a.entities.items[entity].composite())
                try ranged.append(a.scratch, .{ .entity = entity, .column = @intCast(column), .token = a.tree.nodeMainToken(binding.name) });
            break :blk binding.name;
        } else untyped: {
            if (def.kind == .definition and a.require_types and a.tree.nodeData(param) != .binding and !entity_analysis.isEntity(a, named) and a.tree.tokenTag(token) != .keyword_let and a.inference.missing_head_type == null)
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
    const status = progress.start(a.relations.items[id].name, 0);
    defer status.end();
    a.beginDefinition(id);
    const params = try a.gpa.alloc(Ref, a.columns.items[id].len);
    var ranged: std.ArrayList(RangedParam) = .empty;
    try a.lowerHead(def, token, named, id, params, &ranged);
    if (def.kind == .choose_decl) {
        const keys = a.relations.items[id].key_count;
        a.lowering.decision_params = params[keys..];
        a.lowering.bindings.shrinkRetainingCapacity(def.parameters.len - def.decisions.len);
    }
    defer a.lowering.decision_params = &.{};
    const body = if (def.body) |body| blk: {
        if (a.tree.nodeTag(body) != .rows) {
            a.lowering.body_tokens = .{ a.tree.firstToken(body), a.tree.lastToken(body) };
            var formula = try Lowering.lowerPredicate(a, body, false);
            if (removes == null and updates == null) formula = try a.rangeHeads(def, named, params, ranged.items, formula);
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
                const lhs = try Lowering.lowerTerm(a, endpoints[0]);
                const rhs = try Lowering.lowerTerm(a, endpoints[1]);
                const ty = a.columns.items[id][0];
                try Types.constrain(a, ty, integer_types, range_token);
                try Types.unify(a, ty, a.inst_types.items[lhs].?, range_token);
                try Types.unify(a, ty, a.inst_types.items[rhs].?, range_token);
                ref.* = try a.emit(range_token, .{ .range = .{ .lhs = lhs, .rhs = rhs } }, null);
                continue;
            }
            const items = a.tree.listItems(row).?;
            try a.checkArity(params.len, items.len, a.tree.nodeMainToken(row));
            const values = try a.gpa.alloc(Ref, items.len);
            for (items, a.columns.items[id], values) |item, ty, *value| {
                value.* = try Lowering.lowerTerm(a, item);
                try Types.unify(a, ty, a.inst_types.items[value.*].?, a.tree.nodeMainToken(item));
            }
            ref.* = try a.emit(a.tree.nodeMainToken(row), .{ .row = values }, null);
        }
        break :blk try a.emit(a.tree.nodeMainToken(body), .{ .facts = refs }, null);
    } else if (def.kind == .choose_decl and def.domain_checks[0] != 0)
        try Lowering.lowerPredicate(a, a.tree.nodeData(def.domain_checks[0]).forall.filter, false)
    else
        try a.emit(token, if (def.kind == .choose_decl) .unit else .empty, null);
    var domain_columns: std.ArrayList(u32) = .empty;
    for (ranged.items) |param| for (0..a.entities.items[param.entity].width) |offset| try domain_columns.append(a.gpa, param.column + @as(u32, @intCast(offset)));
    try a.finishDefinition(params, domain_columns.items, body);
}

pub const RangedParam = struct { entity: u32, column: u32, token: Ast.TokenIndex };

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
pub fn rangeHeads(a: *Analyzer, def: Ast.full.Definition, named: RelationId, params: []const Ref, ranged: []const RangedParam, formula: Ref) Error!Ref {
    const start = a.lowering.start;
    const explicit = def.domain_checks[0] != 0;
    if (ranged.len == 0 and !explicit) return formula;
    switch (def.kind) {
        .definition, .choose_decl, .output_decl => {},
        else => return formula,
    }
    if (entity_analysis.isEntity(a, named)) return formula;
    for (a.instructions.items[start..]) |inst| if (inst.data == .external) return formula;
    const bound = try RefMask.init(a.scratch, start, @intCast(a.instructions.items.len));
    defer bound.deinit(a.scratch);
    // Bound outside aggregates: a parameter only an aggregate's rows
    // bind is a group the aggregate reads, which the conjunct anchors.
    a.lowering.ranging_heads = true;
    defer a.lowering.ranging_heads = false;
    try safety.saturate(a, formula, bound);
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
            try Types.unify(a, a.inst_types.items[variable].?, ty, param.token);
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
        const ty = try Types.newType(a);
        const cols = try a.scratch.dupe(TypeVar, &.{ty});
        try a.columns.append(a.scratch, cols);
        const name = try std.fmt.allocPrint(a.gpa, "$range{d}", .{index});
        try a.relations.append(a.gpa, .{ .name = name, .columns = &.{} });
        try a.range_domains.put(a.scratch, @intCast(index), id);
        a.beginDefinition(id);
        const param = try a.emit(token, .{ .arg = "$value" }, ty);
        const lhs = try Lowering.lowerTerm(a, node.data.node_and_node[0]);
        const rhs = try Lowering.lowerTerm(a, node.data.node_and_node[1]);
        try Types.constrain(a, ty, integer_types, token);
        try Types.unify(a, ty, a.inst_types.items[lhs].?, token);
        try Types.unify(a, ty, a.inst_types.items[rhs].?, token);
        const range = try a.emit(token, .{ .range = .{ .lhs = lhs, .rhs = rhs } }, null);
        const body = try a.emit(token, .{ .facts = try a.gpa.dupe(Ref, &.{range}) }, null);
        try a.finishDefinition(try a.gpa.dupe(Ref, &.{param}), &.{}, body);
    }
}

/// Evaluate a module constant with the ordinary scalar type checker. The
/// temporary instructions are not part of any relation's instruction span.
pub fn constantValue(a: *Analyzer, id: RelationId) Error!Value {
    const constant = a.constants.getPtr(id).?;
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
    const start = a.instructions.items.len;
    defer {
        a.instructions.shrinkRetainingCapacity(start);
        a.inst_types.shrinkRetainingCapacity(start);
    }
    const def = a.tree.fullDefinition(constant.entry.node).?;
    const ref = try Lowering.lowerTerm(a, a.tree.nodeData(def.body.?).node_and_node[1]);
    const ty = a.columns.items[id][0];
    if (a.tree.nodeTag(def.parameters[0]) == .typed_binding) try Types.annotate(a, ty, a.tree.nodeData(def.parameters[0]).binding.value, null);
    try Types.unify(a, ty, a.inst_types.items[ref].?, token);
    for (start..a.instructions.items.len) |i| {
        const inst = &a.instructions.items[i];
        const cell = a.inst_types.items[i].?;
        const target = try Types.resolvedType(a, cell, inst.location);
        try Types.constrain(a, cell, bit(target), token);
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

pub fn decisionOperand(a: *Analyzer, index: Ast.Node.Index) ?usize {
    if (a.lowering.decision_params.len == 0) return null;
    const n = a.tree.node(index);
    if (n.tag == .grouped) return a.decisionOperand(n.data.node);
    if (n.tag != .identifier) return null;
    const name = a.tree.tokenSlice(n.main_token);
    for (a.lowering.decision_params, 0..) |ref, i| {
        if (!std.mem.eql(u8, a.instructions.items[ref].data.arg, name)) continue;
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
