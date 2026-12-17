//! File and module scopes, declaration ownership and lexical name resolution.
const std = @import("std");
const Ast = @import("../Ast.zig");
const Air = @import("../Air.zig");
const profile = @import("../../diagnostics/profile.zig");
const types = @import("../../types.zig");
const stdx = @import("../../stdx.zig");
const Analyzer = @import("Analyzer.zig");
const change_analysis = @import("changes.zig");
const solution = @import("results.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Error = Analyzer.Error;
const results_help = solution.results_help;
const Aggregate = Air.Aggregate;
const DecisionType = Air.DecisionType;
const RelationId = Air.RelationId;

/// Query mode: first `::` segments of names declared before the query.
reserved: std.StringHashMapUnmanaged(void) = .empty,
/// Query mode: names the query declares, which the model and the
/// prelude before it do not see (`visibleName`).
query_names: std.StringHashMapUnmanaged(void) = .empty,
relations: std.StringHashMapUnmanaged(RelationId) = .empty,
families: std.StringHashMapUnmanaged(void) = .empty,
/// Per-AST-name cache; entries reference owned AIR strings. Each name node
/// belongs to one lexical scope, so resolutions remain valid through lowering.
resolved_names: []?[]const u8 = &.{},
/// Per AST node (`resolveTermNames`): the aggregate a `reducer` node
/// names, null for other nodes.
aggregate_kinds: []?Aggregate.Kind = &.{},
/// Semantic view of the syntax tags. A scalar application is a read,
/// whether written as `f(x)`, `price[x]` or `peak`. Keep the original
/// syntax intact for diagnostics, formatting and repeated analyses.
tags: []Ast.Node.Tag = &.{},
/// Identifier occurrences point to the declaring identifier. Zero means
/// no variable (e.g. the field in `key.field`).
variables: []Ast.Node.Index = &.{},
uses: std.ArrayList(Declaration) = .empty,
/// Every module path, with the token that first declared it.
modules: std.StringHashMapUnmanaged(Ast.TokenIndex) = .empty,
/// Per owned module (`ownedModule`): its file, and where it is
/// first declared.
module_files: std.StringHashMapUnmanaged(struct { file: u32, token: Ast.TokenIndex }) = .empty,
root_files: std.StringHashMapUnmanaged(u32) = .empty,
scope: *Scope = undefined,

pub fn collectDeclarations(a: *Analyzer) Error!void {
    // Collect signatures first: forward references and positive recursion
    // see the same column type variables as already-defined relations.
    a.names.resolved_names = try a.scratch.alloc(?[]const u8, a.tree.nodes.len);
    a.names.tags = try a.scratch.dupe(Ast.Node.Tag, a.tree.nodes.items(.tag));
    a.names.variables = try a.scratch.alloc(Ast.Node.Index, a.tree.nodes.len);
    @memset(a.names.variables, 0);
    @memset(a.names.resolved_names, null);
    // One root scope per file, as names are scoped per file: a file
    // brings into scope what it names.
    const file_count = if (a.options.files) |files| files.paths.len else 1;
    const root_scopes = try a.scratch.alloc(*Scope, file_count);
    for (root_scopes) |*scope| {
        scope.* = try a.scratch.create(Scope);
        scope.*.* = .{ .path = "", .parent = null, .root = "" };
    }
    {
        const block = profile.beginBlock("air.collect");
        defer profile.endBlock(block);
        for (a.tree.rootDecls()) |index| {
            const file = fileOf(a, a.tree.nodeMainToken(index)) orelse 0;
            try collect(a, &.{index}, root_scopes[file]);
        }
    }
}

/// The name a `relation_name` node or an identifier spells, its
/// segments joined by `::` without spaces: `a::b::c`.
pub fn qualifiedName(a: *Analyzer, index: Ast.Node.Index) Error![]const u8 {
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
pub const Scope = struct {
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
pub const Declaration = struct { node: Ast.Node.Index, scope: *Scope, entity: ?Ast.Node.Index = null, choice: ?usize = null };

pub fn qualify(a: *Analyzer, prefix: []const u8, name: []const u8) Allocator.Error![]const u8 {
    return if (prefix.len == 0) name else try std.fmt.allocPrint(a.gpa, "{s}::{s}", .{ prefix, name });
}

pub fn registerModulePrefixes(a: *Analyzer, name: []const u8, token: Ast.TokenIndex) Allocator.Error!void {
    var start: usize = 0;
    while (std.mem.indexOfPos(u8, name, start, "::")) |end| {
        const entry = try a.names.modules.getOrPut(a.scratch, name[0..end]);
        if (!entry.found_existing) entry.value_ptr.* = token;
        start = end + 2;
    }
}

/// A nested module named like a top-level one would hide it: inside
/// `plan`, `data::item` would name `plan::data::item`. As for variables,
/// a name means one thing, so this is an error; the first such module
/// in the source is reported. A query nests the model under a module
/// of its own, and the model was checked when it ran.
pub fn checkModuleShadowing(a: *Analyzer) Error!void {
    if (a.mode == .query) return;
    var first: ?struct { path: []const u8, token: Ast.TokenIndex } = null;
    var entries = a.names.modules.iterator();
    while (entries.next()) |entry| {
        const path = entry.key_ptr.*;
        const split = std.mem.lastIndexOf(u8, path, "::") orelse continue;
        if (!a.names.modules.contains(path[split + 2 ..])) continue;
        if (first == null or entry.value_ptr.* < first.?.token) first = .{ .path = path, .token = entry.value_ptr.* };
    }
    const found = first orelse return;
    const split = std.mem.lastIndexOf(u8, found.path, "::").?;
    const outer = found.path[0..split];
    const inner = found.path[split + 2 ..];
    const failure = a.fail(.name, found.token, "this declares the module '{s}', which would hide the module '{s}' inside '{s}'; a name cannot shadow another", .{ found.path, inner, outer });
    if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "To add to '{s}', declare it inside `module {s}` in the file that owns it; otherwise rename one of the two.", .{ inner, inner });
    return failure;
}

/// The file holding `token`; null without `files`.
fn fileOf(a: *Analyzer, token: Ast.TokenIndex) ?u32 {
    const files = a.options.files orelse return null;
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
    const file = fileOf(a, token) orelse return;
    const files = a.options.files.?;
    const own = files.modules[file];
    if (own.len > path.len and std.mem.startsWith(u8, own, path) and std.mem.startsWith(u8, own[path.len..], "::")) return;
    const owned = ownedModule(path, own);
    const entry = try a.names.module_files.getOrPut(a.scratch, owned);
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
        if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "Move these declarations into '{s}', or rename this module.", .{files.paths[module_file]});
        return failure;
    }
    const failure = a.fail(.name, token, "module '{s}' is declared in '{s}'; a module belongs to one file", .{ owned, files.paths[first.file] });
    if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = "Declare these names in a module of this file, or in that file.";
    return failure;
}

pub fn claimDeclaration(a: *Analyzer, name: []const u8, token: Ast.TokenIndex) Error!void {
    const file = fileOf(a, token) orelse return;
    if (std.mem.lastIndexOf(u8, name, "::")) |end| return claimModule(a, name[0..end], token);
    const entry = try a.names.root_files.getOrPut(a.scratch, name);
    if (!entry.found_existing) {
        entry.value_ptr.* = file;
    } else if (entry.value_ptr.* != file) {
        return a.fail(.name, token, "'{s}' is declared in '{s}'; a declaration belongs to one file", .{ name, a.options.files.?.paths[entry.value_ptr.*] });
    }
}

fn collect(a: *Analyzer, nodes: []const Ast.Node.Index, scope: *Scope) Error!void {
    for (nodes) |index| switch (a.tree.nodeTag(index)) {
        .module_decl => {
            const ns = a.tree.node(index).data.module_decl;
            var parts = std.mem.splitSequence(u8, try qualifiedName(a, ns.name), "::");
            var parent = scope;
            while (parts.next()) |part| {
                const path = try qualify(a, parent.path, part);
                if (hasStandardSegment(path)) return a.fail(.name, a.tree.nodeMainToken(index), "'std' is reserved for the standard library; rename '{s}'", .{path});
                if (declaresResults(a, path, a.tree.nodeMainToken(index))) return a.fail(.name, a.tree.nodeMainToken(index), solution_reserved, .{path});
                if (std.mem.eql(u8, part, "super")) return a.fail(.name, a.tree.nodeMainToken(index), "'super' names the module around this one; rename '{s}'", .{path});
                const entry = try a.names.modules.getOrPut(a.scratch, path);
                if (!entry.found_existing) entry.value_ptr.* = a.tree.nodeMainToken(index);
                const child = try a.scratch.create(Scope);
                child.* = .{ .path = path, .parent = parent, .root = if (isSavedModel(a, parent, index)) path else parent.root };
                parent = child;
            }
            try claimModule(a, parent.path, a.tree.nodeMainToken(index));
            try collect(a, a.tree.span(ns.declarations), parent);
        },
        .use_decl => try a.names.uses.append(a.scratch, .{ .node = index, .scope = scope }),
        .entity_decl => {
            try a.entities.declarations.append(a.scratch, .{ .node = index, .scope = scope });
            // Its expectations (`Parse.expectEntityExpectation`) precede it, as a
            // parent follows its children. Their names are in a scope
            // of the entity, so entities may name their checks alike.
            const checks = a.tree.span(a.tree.nodeData(index).definition.decisions);
            if (checks.len != 0) {
                const inner = try a.scratch.create(Scope);
                inner.* = .{ .path = try qualify(a, scope.path, try qualifiedName(a, a.tree.nodeData(index).definition.name)), .parent = scope, .root = scope.root, .entity = true };
                for (checks) |check| try a.decls.entries.append(a.scratch, .{ .node = check, .scope = inner, .entity = index });
            }
        },
        // The file is already part of this source, wrapped in its
        // module (`file_modules.zig`).
        .file_module => {},
        .definition, .choose_decl, .require_decl, .minimize_decl, .maximize_decl, .output_decl, .insert_decl, .remove_decl, .update_decl, .expect_decl => try a.decls.entries.append(a.scratch, .{ .node = index, .scope = scope }),
        else => unreachable,
    };
}

/// Whether the module `node` declares inside `parent` is the `module
/// model { ... }` a query wraps the saved model in: the root its paths
/// start from.
fn isSavedModel(a: *const Analyzer, parent: *const Scope, node: Ast.Node.Index) bool {
    const start = a.options.prelude_start orelse a.options.query_start orelse return false;
    if (parent.parent != null or parent.path.len != 0) return false;
    const token = a.tree.nodeMainToken(node);
    return a.tree.tokens.items[token].loc.start < start;
}

pub fn isStandard(name: []const u8) bool {
    return std.mem.eql(u8, name, "std") or std.mem.startsWith(u8, name, "std::");
}

/// Whether the path `name` starts at `solution`, the module of a run's
/// results (`query.zig`): no part of a model, whose files bring it in
/// with `use solution;`.
fn isSolution(name: []const u8) bool {
    return std.mem.eql(u8, name, "solution") or std.mem.startsWith(u8, name, "solution::");
}

pub const solution_reserved = "'solution' is reserved for the run's results; rename '{s}'";

/// Whether the declaration or module `name` (fully qualified), declared
/// at `token`, is the top-level `solution` or inside it, which only the
/// generated prelude of a query declares (`query.zig`).
pub fn declaresResults(a: *const Analyzer, name: []const u8, token: Ast.TokenIndex) bool {
    return isSolution(name) and !inPrelude(a, token);
}

/// Whether any `::` segment of a declared name is `std`. Names written
/// `std` or `std::...` always resolve to the standard library, so a
/// declaration `std` inside a module could never be called from there.
pub fn hasStandardSegment(name: []const u8) bool {
    return hasSegment(name, "std");
}

pub fn hasSegment(name: []const u8, segment: []const u8) bool {
    var parts = std.mem.splitSequence(u8, name, "::");
    while (parts.next()) |part| if (std.mem.eql(u8, part, segment)) return true;
    return false;
}

/// Whether `name` is a primitive type (`f64`, `string`, `continuous`, ...),
/// which no declaration or variable may take as its name.
pub fn isPrimitive(name: []const u8) bool {
    if (std.meta.stringToEnum(types.Type, name)) |ty| return ty != .unknown;
    return std.meta.stringToEnum(DecisionType, name) != null;
}

/// The first `::` segment of `name` that is a primitive type.
pub fn primitiveSegment(name: []const u8) ?[]const u8 {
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

pub fn stringFunction(name: []const u8) ?types.StringFunction {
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

pub fn builtinFunction(name: []const u8) ?types.Builtin {
    const prefix = "std::";
    if (!std.mem.startsWith(u8, name, prefix)) return null;
    const module_name, const function_name = stdx.cut(name[prefix.len..], "::") orelse return null;
    const module = std.meta.stringToEnum(types.Builtin.Module, module_name) orelse return null;
    const function = types.stdFunction(types.Builtin, function_name) orelse return null;
    return if (function.module() == module) function else null;
}

pub fn mathFunction(name: []const u8) ?types.MathFunction {
    const prefix = "std::math::";
    if (!std.mem.startsWith(u8, name, prefix)) return null;
    return types.stdFunction(types.MathFunction, name[prefix.len..]);
}

pub fn headName(a: *Analyzer, index: Ast.Node.Index) Error![]const u8 {
    const name = try qualify(a, a.names.scope.path, try qualifiedName(a, index));
    a.names.resolved_names[index] = name;
    return name;
}

pub fn resolveName(a: *Analyzer, index: Ast.Node.Index) Error![]const u8 {
    if (a.names.resolved_names[index]) |name| return name;
    const name = try resolveText(a, try qualifiedName(a, index));
    a.names.resolved_names[index] = name;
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
    const module = moduleOf(a.names.scope);
    if (try fromSuper(a, module, text)) |full| return full;
    // `a::b` through a `use` of `a`.
    const first = text[0 .. std.mem.indexOf(u8, text, "::") orelse text.len];
    var current: ?*Scope = a.names.scope;
    while (current) |scope| : (current = fileParent(module, scope)) {
        if (scope == a.names.scope or scope == module) {
            const candidate = try qualify(a, scope.path, text);
            if (a.names.relations.contains(candidate)) return candidate;
        }
        if (scope.aliases.get(text)) |target| return target;
        if (first.len != text.len) if (scope.aliases.get(first)) |target|
            return try std.fmt.allocPrint(a.gpa, "{s}{s}", .{ target, text[first.len..] });
    }
    // The run's results are outside the saved model: its files name
    // them through `use solution;` (the aliases above), not from here.
    if (first.len != text.len) return try qualify(a, module.root, text);
    return try qualify(a, module.path, text);
}

/// The module of `scope`: itself, or the module around an entity's
/// checks.
pub fn moduleOf(scope: *Scope) *Scope {
    const module = if (scope.entity) scope.parent.? else scope;
    assert(!module.entity);
    return module;
}

/// The scope around `scope` in its file, up to the root of `module`;
/// null past it. A `use` serves its whole file, so the names it brings
/// in resolve in the modules inside it too; each file has a scope tree
/// of its own (`analyze`).
pub fn fileParent(module: *const Scope, scope: *Scope) ?*Scope {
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
    return try qualify(a, base, rest);
}

/// What the plain name `name` (no `::`) names in the current scope,
/// besides a variable: a relation or entity the token's file sees, or a
/// function or aggregate brought in from `std`. Null for none.
pub fn visibleName(a: *Analyzer, name: []const u8, token: Ast.TokenIndex) Error!?[]const u8 {
    // The generated prelude names what it means, with brackets.
    if (inPrelude(a, token)) return null;
    const resolved = try resolveText(a, name);
    if (a.options.query_start) |start| if (a.tree.tokens.items[token].loc.start < start and a.names.query_names.contains(resolved)) return null;
    if (isStandard(resolved)) return resolved;
    if (!a.names.relations.contains(resolved)) return null;
    return resolved;
}

/// Resolve applications, aggregates and bare reads ahead of lowering.
/// `declarations` holds every declaration,
/// those query mode skips included, in source order; the nodes of one
/// lie between the node of the one before and its own.
pub fn resolveTermNames(a: *Analyzer, declarations: []const Declaration) Error!void {
    const tags = a.tree.nodes.items(.tag);
    const data = a.tree.nodes.items(.data);
    a.names.aggregate_kinds = try a.scratch.alloc(?Aggregate.Kind, tags.len);
    @memset(a.names.aggregate_kinds, null);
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
        .add, .subtract, .multiply, .divide, .remainder, .equal, .not_equal, .less, .less_equal, .greater, .greater_equal, .reducer_arguments, .field_default => {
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
        a.names.scope = entry.scope;
        binders.clearRetainingCapacity();
        try collectBinders(a, &binders, entry.node, start);
        for (start..entry.node) |i| {
            const index: Ast.Node.Index = @intCast(i);
            switch (tags[index]) {
                .call, .read => {
                    const app = data[index].call;
                    const name = try resolveName(a, app.name);
                    if (tags[index] == .call and isFunction(a, name)) a.names.tags[index] = .read;
                },
                .range_binding, .forall, .exists => if (a.tree.fullMembership(index)) |match| {
                    if (tags[match.name] == .relation_name) _ = try resolveName(a, match.name);
                },
                .reducer => a.names.aggregate_kinds[index] = try aggregateKind(a, index),
                .identifier => if (term[index] and data[index] == .none) {
                    const token = a.tree.nodeMainToken(index);
                    const text = a.tree.tokenSlice(token);
                    if (std.mem.eql(u8, text, "_")) continue;
                    if (bindingAt(binders.items, text, token)) |binding| {
                        a.names.variables[index] = binding;
                        continue;
                    }
                    const resolved = try visibleName(a, text, token) orelse continue;
                    if (aggregateNamed(resolved) != null) return a.fail(.invalid_aggregate, token, "'{s}' names the aggregate '{s}' here, so it is no variable; an aggregate takes braces, {s} {{ value for x where ... }}", .{ text, resolved, text });
                    a.names.tags[index] = .read;
                    a.names.resolved_names[index] = resolved;
                },
                else => {},
            }
        }
        if (a.tree.tokenTag(a.tree.nodeMainToken(entry.node)) == .keyword_function)
            try checkFunctionResult(a, entry.node);
        start = entry.node + 1;
    }
}

/// Unlike a keyed table there is no materialized result to check for
/// duplicates. A guard may filter the inputs, but never bind the result.
fn checkFunctionResult(a: *Analyzer, decl: Ast.Node.Index) Error!void {
    const def = a.tree.fullDefinition(decl).?;
    const result = a.tree.nodeData(def.parameters[def.parameters.len - 1]).binding.name;
    const token = a.tree.nodeMainToken(result);
    if (a.tree.tokenTag(token) == .arrow) return;
    const output = a.tree.tokenSlice(token);
    var last = a.ungrouped(def.body.?);
    if (a.tree.nodeTag(last) == .block) last = a.ungrouped(a.tree.nodeData(last).block.body);
    while (a.tree.nodeTag(last) == .logical_and) last = a.ungrouped(a.tree.nodeData(last).node_and_node[1]);
    const lhs = if (a.tree.nodeTag(last) == .equal) a.ungrouped(a.tree.nodeData(last).node_and_node[0]) else last;
    if (a.tree.nodeTag(last) != .equal or a.names.variables[lhs] != result)
        return a.fail(.invalid_declaration, token, "end the function body with `{s} = expression` to return a single value", .{output});
    for (result + 1..decl) |i| {
        const node: Ast.Node.Index = @intCast(i);
        if (node != lhs and a.names.variables[node] == result)
            return a.fail(.invalid_declaration, a.tree.nodeMainToken(node), "the function result '{s}' can only appear on the left of its final assignment", .{output});
    }
}

const Binder = struct { node: Ast.Node.Index, name: []const u8, first: Ast.TokenIndex, last: Ast.TokenIndex };

/// Whether a variable of `binders` named `name` is in scope at `token`.
fn bindingAt(binders: []const Binder, name: []const u8, token: Ast.TokenIndex) ?Ast.Node.Index {
    for (binders) |binder| {
        if (token >= binder.first and token <= binder.last and std.mem.eql(u8, binder.name, name)) return binder.node;
    }
    return null;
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
        for (def.parameters) |parameter| try addBinder(a, binders, parameter, first, last);
        for (def.decisions) |decision| try addBinder(a, binders, decision, first, last);
    }
    for (start..decl) |i| {
        const index: Ast.Node.Index = @intCast(i);
        const variables = switch (tree.nodeTag(index)) {
            .block => {
                const to = tree.lastToken(index);
                for (tree.span(tree.nodeData(index).block.items)) |item| {
                    const b = tree.nodeData(item).binding;
                    const from = tree.lastToken(b.value) + 1;
                    try addBinder(a, binders, b.name, from, to);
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
                        try addBinder(a, binders, tree.nodeData(item).binding.name, tree.firstToken(r.body), r.end);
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
        // A reducer's fallback is outside the scope of its `for` variables.
        const to = if (tree.nodeTag(index) == .reducer) tree.nodeData(index).reducer.end else tree.lastToken(index);
        for (items) |variable| try addBinder(a, binders, variable, from, to);
    }
}

/// The variable a head parameter, decision column or binder names
/// (`x`, `x: T`, `key x: T`), in scope from `first` to `last`.
fn addBinder(a: *Analyzer, binders: *std.ArrayList(Binder), node: Ast.Node.Index, first: Ast.TokenIndex, last: Ast.TokenIndex) Error!void {
    if (a.tree.nodeTag(node) == .identifier and a.tree.nodeData(node) == .node) return;
    const name_node = switch (a.tree.nodeTag(node)) {
        .variables => {
            for (a.tree.listItems(node).?) |v| try addBinder(a, binders, v, first, last);
            return;
        },
        .identifier => node,
        .typed_binding => a.tree.nodeData(node).binding.name,
        .key_binding => return addBinder(a, binders, a.tree.nodeData(node).node, first, last),
        else => return,
    };
    a.names.variables[name_node] = name_node;
    if (a.tree.nodeData(name_node) == .node) return;
    try binders.append(a.scratch, .{ .node = name_node, .name = a.tree.tokenSlice(a.tree.nodeMainToken(name_node)), .first = first, .last = last });
}

/// The aggregate the `reducer` node `index` names, which must be one of
/// `std` (`std::sum`), in scope by `use` or qualified.
fn aggregateKind(a: *Analyzer, index: Ast.Node.Index) Error!Aggregate.Kind {
    const token = a.tree.nodeMainToken(index);
    const text = try a.tree.aggregateName(a.gpa, index);
    const resolved = try resolveText(a, text);
    if (aggregateNamed(resolved)) |kind| return kind;
    if (std.meta.stringToEnum(Aggregate.Kind, text) != null and !isStandard(resolved) and !a.names.relations.contains(resolved)) {
        const failure = a.fail(.invalid_aggregate, token, "the aggregate '{s}' is not in scope", .{text});
        if (failure == error.AnalysisFailed) a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "Add `use std::{s};` to this file, or write std::{s}.", .{ text, text });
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
pub fn standardAggregate(a: *const Analyzer, index: Ast.Node.Index) ?Aggregate.Kind {
    if (index < a.names.aggregate_kinds.len) if (a.names.aggregate_kinds[index]) |kind| return kind;
    const main = a.tree.nodeMainToken(index);
    const first = a.tree.tokenSlice(main);
    if (a.tree.tokenTag(main + 1) == .brace_open) {
        const module = moduleOf(a.names.scope);
        var current: ?*Scope = a.names.scope;
        while (current) |scope| : (current = fileParent(module, scope)) {
            if (scope.aliases.get(first)) |target| return aggregateNamed(target);
        }
        return null;
    }
    // `std::max`.
    if (!std.mem.eql(u8, first, "std") or a.tree.tokenTag(main + 1) != .double_colon or a.tree.tokenTag(main + 3) != .brace_open) return null;
    return std.meta.stringToEnum(Aggregate.Kind, a.tree.tokenSlice(main + 2));
}

/// Scalar reads have a common interface after resolution.
pub fn readOf(a: *const Analyzer, index: Ast.Node.Index) ?Ast.full.Call {
    if (!isRead(a, index)) return null;
    return switch (a.tree.nodeTag(index)) {
        .identifier => .{ .name = index, .arguments = &.{} },
        .call => a.tree.fullCall(index),
        .read => a.tree.fullRead(index),
        else => unreachable,
    };
}

pub fn isFunction(a: *const Analyzer, name: []const u8) bool {
    if (isStandard(name)) return mathFunction(name) != null or builtinFunction(name) != null or std.mem.eql(u8, name, "std::math::pi");
    const id = a.names.relations.get(name) orelse return false;
    return a.builder.relations.items[id].metadata.properties.requires_binding;
}

pub fn isRead(a: *const Analyzer, index: Ast.Node.Index) bool {
    return a.names.tags[index] == .read;
}

/// Resolves the `use` declarations from `std` (`.standard`), which need no
/// declarations, or the others (`.declared`).
pub fn resolveUses(a: *Analyzer, which: enum { standard, declared }) Error!void {
    const block = profile.beginBlock("air.resolve_uses");
    defer profile.endBlock(block);
    var leaves: std.ArrayList(UseLeaf) = .empty;
    for (a.names.uses.items) |entry| {
        leaves.clearRetainingCapacity();
        try useLeaves(a, a.tree.node(entry.node).data.use_decl.tree, "", &leaves);
        for (leaves.items) |leaf| {
            const standard = isStandard(leaf.path);
            if (which == .standard and isSolution(leaf.path)) {
                try entry.scope.results.put(a.scratch, leaf.local, {});
                if (a.mode == .grounding) a.mode.grounding.usage = .imported;
            }
            if (standard != (which == .standard)) {
                // Resolved before; a local definition of the name is known now.
                if (standard and a.names.families.contains(try qualify(a, entry.scope.path, leaf.local)))
                    return a.fail(.name, leaf.token, "`use` of '{s}' conflicts with a local definition", .{leaf.local});
                continue;
            }
            // `use std;` names what every file reads as `std::`.
            if (std.mem.eql(u8, leaf.path, "std")) continue;
            if (std.mem.eql(u8, leaf.local, "std")) return a.fail(.name, leaf.token, "'std' is reserved for the standard library; `use` cannot bring it in as a name", .{});
            if (std.mem.eql(u8, leaf.local, "super")) return a.fail(.name, leaf.token, "'super' names the module around this one; `use` cannot bring it in as a name", .{});
            if (std.mem.eql(u8, leaf.local, "solution") and !std.mem.eql(u8, leaf.path, "solution"))
                return a.fail(.name, leaf.token, "'solution' is reserved for the run's results; `use` cannot bring in '{s}' as it", .{leaf.path});
            const full = try usePath(a, entry.scope, leaf.path) orelse full: {
                // The run's results are declared for the outputs alone
                // (`query.zig`), whose analysis checks the path.
                if (a.mode == .grounding and isSolution(leaf.path)) break :full try a.gpa.dupe(u8, leaf.path);
                return a.fail(.unknown_relation, leaf.token, "`use` names '{s}', which does not exist", .{leaf.path});
            };
            const local = try qualify(a, entry.scope.path, leaf.local);
            // `use top;` beside `define top` brings it into the inline
            // modules of the file.
            if (!std.mem.eql(u8, full, local) and a.names.families.contains(local)) return a.fail(.name, leaf.token, "`use` of '{s}' conflicts with a local definition", .{leaf.local});
            // `use solution;` beside a module `solution` nested here.
            if (!std.mem.eql(u8, full, local) and isSolution(full) and a.names.modules.contains(local)) return a.fail(.name, leaf.token, "`use` of '{s}' conflicts with the module '{s}'; rename the module", .{ leaf.local, local });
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
    if (isStandard(path) or isSolution(path)) return if (isUsable(a, path)) path else null;
    const module = moduleOf(scope);
    if (try fromSuper(a, module, path)) |full| return if (isUsable(a, full)) full else null;
    const local = try qualify(a, module.path, path);
    if (isUsable(a, local)) return local;
    const rooted = try qualify(a, module.root, path);
    return if (isUsable(a, rooted)) rooted else null;
}

/// Whether `full` names something `use` can bring in: a declaration, a
/// module, or a part of `std`.
fn isUsable(a: *const Analyzer, full: []const u8) bool {
    return mathFunction(full) != null or stringFunction(full) != null or builtinFunction(full) != null or std.mem.eql(u8, full, "std::math::pi") or aggregateNamed(full) != null or a.names.families.contains(full) or standardModule(full) or a.names.modules.contains(full);
}

/// One name a `use` tree `use` declarations: `path` as written, below the group
/// prefixes around it (`std::sum` for `std::{sum}`), and the `local`
/// name it takes, its last segment or the `as` name. Owned by scratch.
const UseLeaf = struct { path: []const u8, local: []const u8, token: Ast.TokenIndex };

fn useLeaves(a: *Analyzer, index: Ast.Node.Index, prefix: []const u8, out: *std.ArrayList(UseLeaf)) Error!void {
    const tree = a.tree.node(index).data.use_tree;
    const written = try qualifiedName(a, tree.path);
    const path = if (prefix.len == 0) written else try std.fmt.allocPrint(a.scratch, "{s}::{s}", .{ prefix, written });
    const items = a.tree.span(tree.items);
    if (items.len != 0) {
        for (items) |item| try useLeaves(a, item, path, out);
        return;
    }
    const last = path[if (std.mem.lastIndexOf(u8, path, "::")) |at| at + 2 else 0..];
    const local = if (tree.alias != 0) a.tree.tokenSlice(a.tree.nodeMainToken(tree.alias)) else last;
    try out.append(a.scratch, .{ .path = path, .local = local, .token = a.tree.nodeMainToken(if (tree.alias != 0) tree.alias else index) });
}

pub fn relation(a: *Analyzer, index: Ast.Node.Index) Error!RelationId {
    const name = try resolveName(a, index);
    if (a.names.relations.get(name)) |id| {
        if (a.builder.relations.items[id].metadata.role == .results) try solution.checkResultsInScope(a, index);
        return id;
    }
    if (a.mode == .grounding and a.mode.grounding.skipped_outputs.contains(name)) return outputCalled(a, index, name);
    const written = try qualifiedName(a, index);
    const failure = a.fail(.unknown_relation, a.tree.nodeMainToken(index), "unknown relation '{s}'", .{written});
    if (failure == error.AnalysisFailed) {
        a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].unresolved_name = try a.gpa.dupe(u8, written);
        try helpUse(a, written);
        helpResults(a, written, name);
        try helpStandard(a, written);
    }
    // Queries see the run's model under a module such as `model::`, and
    // the run's results under `solution::`, beside it.
    if (a.mode == .query) {
        const query = inQuery(a, a.tree.nodeMainToken(index));
        var reserved = a.names.reserved.keyIterator();
        while (reserved.next()) |top| {
            const candidate = try std.fmt.allocPrint(a.scratch, "{s}::{s}", .{ top.*, name });
            // `model::solution::status` written in the query itself.
            const outside = if (query and std.mem.startsWith(u8, name, top.*) and std.mem.startsWith(u8, name[top.len..], "::")) name[top.len + 2 ..] else "";
            const found = if (a.names.relations.contains(candidate)) candidate else if (a.names.relations.contains(outside)) outside else continue;
            a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "did you mean '{s}'?", .{found});
            break;
        }
    }
    return failure;
}

/// Help for the plain name `text`, which names nothing in scope, when a
/// module around the current one declares it: the `use` that brings it
/// in, as the modules around are not searched (`resolveText`).
pub fn helpUse(a: *Analyzer, text: []const u8) Error!void {
    if (std.mem.indexOf(u8, text, "::") != null) return;
    const module = moduleOf(a.names.scope);
    var current = module.parent;
    while (current) |scope| : (current = scope.parent) {
        // Past the saved model's root, a query's own names.
        if (scope.path.len < module.root.len) return;
        const full = try qualify(a, scope.path, text);
        if (!a.names.relations.contains(full)) continue;
        const shown = if (module.root.len == 0) full else full[module.root.len + 2 ..];
        a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = try std.fmt.allocPrint(a.gpa, "'{s}' is declared in a module around this one; add `use {s};` to this file.", .{ text, shown });
        return;
    }
}

/// Help for the plain name `text`, which names nothing in scope, when
/// it is a function of `std` (`std::math::sqrt`): the `use` that brings
/// it in, as for an aggregate (`aggregateKind`).
pub fn helpStandard(a: *Analyzer, text: []const u8) Error!void {
    if (std.mem.indexOf(u8, text, "::") != null) return;
    const last = &a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1];
    if (last.help != null) return;
    for (std.meta.tags(types.Builtin.Module)) |module| {
        const full = try std.fmt.allocPrint(a.scratch, "std::{t}::{s}", .{ module, text });
        if (isUsable(a, full)) {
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
    const help: []const u8 = if (solution.bringsResults(a, first)) help: {
        if (a.mode == .query or !isSolution(name)) return;
        break :help results_help;
    } else help: {
        if (first.len == written.len or !std.mem.eql(u8, first, "solution")) return;
        break :help "The run's results are no part of the model; add `use solution;` to this file.";
    };
    a.builder.diagnostics.items[a.builder.diagnostics.items.len - 1].help = help;
}

pub fn referencedRelation(a: *Analyzer, index: Ast.Node.Index) Error!RelationId {
    const id = try referencedValue(a, index);
    const signature = a.builder.relations.items[id];
    if (signature.metadata.properties.requires_binding)
        return a.fail(.invalid_declaration, a.tree.nodeMainToken(index), "'{s}' is a function, not a relation; call it as `{s}(...)`", .{ signature.name, signature.name });
    return id;
}

pub fn referencedValue(a: *Analyzer, index: Ast.Node.Index) Error!RelationId {
    if (a.decls.range_domains.get(index)) |id| return id;
    const id = try relation(a, index);
    const name = a.builder.relations.items[id].name;
    const kind = a.builder.relations.items[id].kind;
    if (a.builder.relations.items[id].metadata.role == .module_constant)
        return a.fail(.invalid_declaration, a.tree.nodeMainToken(index), "'{s}' is a constant, not a relation", .{name});
    if (kind == .requirement or kind == .minimize or kind == .maximize)
        return a.fail(.invalid_declaration, a.tree.nodeMainToken(index), "'{s}' is a requirement or objective, not a relation", .{name});
    // A query may read the saved model's outputs, which are final.
    if (isOutput(a, id) and !(inQuery(a, a.tree.nodeMainToken(index)) and !isQueryOutput(a, id))) return outputCalled(a, index, name);
    // A changed relation's own definitions read it unchanged: the change
    // applies after its fixed point.
    if (change_analysis.findDelta(a, id)) |delta| if (a.lowering.relation == delta.base) return delta.base;
    // So do the changes to it.
    if (change_analysis.changing(a, a.lowering.relation)) |delta| if (delta.target == id) return delta.base;
    return id;
}

pub fn isOutput(a: *const Analyzer, id: RelationId) bool {
    for (a.builder.outputs.items) |output| if (output.relation == id) return true;
    return false;
}

fn isQueryOutput(a: *const Analyzer, id: RelationId) bool {
    for (a.builder.outputs.items) |output| if (output.relation == id) return output.in_query;
    return false;
}

pub fn inQuery(a: *const Analyzer, token: Ast.TokenIndex) bool {
    const start = a.options.query_start orelse return false;
    return a.tree.tokens.items[token].loc.start >= start;
}

fn outputCalled(a: *Analyzer, index: Ast.Node.Index, name: []const u8) Error {
    return a.fail(.stage, a.tree.nodeMainToken(index), "'{s}' is an output: it is solved (evaluated after solving), so no declaration can read it; move the shared part into a definition", .{name});
}

pub fn inPrelude(a: *const Analyzer, token: Ast.TokenIndex) bool {
    const start = a.options.prelude_start orelse return false;
    const offset = a.tree.tokens.items[token].loc.start;
    return offset >= start and offset < a.options.query_start.?;
}
