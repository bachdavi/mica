//! Elaborate a finite choice into a sparse binary family, an exactly-one
//! requirement and a typed view of the chosen rows. Reuse the normal binder,
//! composite-key and module machinery. The formatter keeps the original AST.
const std = @import("std");
const assert = std.debug.assert;
const Ast = @import("Ast.zig");
const Parse = @import("Parse.zig");
const Tokenizer = @import("Tokenizer.zig");
const Type = @import("../types.zig").Type;
const Allocator = std.mem.Allocator;
const Index = Ast.Node.Index;
const Token = Ast.Token;

pub const Choice = struct {
    bits: Index,
    view: Index,
    one: Index,
};
pub const Expansion = struct {
    tree: Ast,
    choices: []const Choice,
};

/// All additional storage lives in the analyzer's scratch arena.
pub fn expand(arena: Allocator, tree: *const Ast, prelude_start: ?usize) Allocator.Error!?Expansion {
    if (tree.errors.items.len != 0) return null;
    var b: Builder = .{ .arena = arena, .tree = tree };
    var start: u32 = 0;
    var generated: std.ArrayList(u32) = .empty;
    for (tree.nodes.items(.tag), 0..) |tag, i| {
        if (tag != .choose_decl) continue;
        const index: Index = @intCast(i);
        const def = tree.fullDefinition(index).?;
        for (def.decisions) |binding| {
            const ty = tree.nodeData(binding).binding.value;
            const name = tree.tokenSlice(tree.nodeMainToken(ty));
            if (std.mem.eql(u8, name, "integer") or std.mem.eql(u8, name, "binary") or std.mem.eql(u8, name, "continuous") or
                std.meta.stringToEnum(Type, name) != null) break;
        } else {
            // The saved-value prelude must be able to spell the bit family
            // and its parameters. Choose fresh identifiers from the model
            // alone so re-analysis with the prelude uses the same names.
            if (generated.items.len == 0) {
                for (tree.tokens.items, 0..) |token, t| {
                    if (token.loc.start >= (prelude_start orelse tree.source.len)) break;
                    if (token.tag == .identifier) try b.identifiers.put(arena, tree.tokenSlice(@intCast(t)), {});
                }
            }
            const at = tree.nodeMainToken(index);
            try b.copy(start, at);
            try generated.append(arena, @intCast(b.tokens.items.len));
            try b.declaration(index, def);
            start = tree.lastToken(index) + 1;
        }
    }
    if (generated.items.len == 0) return null;
    try b.copy(start, @intCast(tree.tokens.items.len));
    var parser: Parse = .{ .gpa = arena, .source = tree.source, .tokens = b.tokens, .require_parameter_types = false };
    parser.parseRoot() catch |err| switch (err) {
        error.ParseError => {},
        error.OutOfMemory => return error.OutOfMemory,
    };
    var result = parser.toAst();
    result.spellings = b.spellings.items;
    if (result.errors.items.len != 0) return .{ .tree = result, .choices = &.{} };
    const choices = try arena.alloc(Choice, generated.items.len);
    var next: usize = 0;
    var part: usize = 0;
    for (result.nodes.items(.tag), 0..) |tag, i| {
        if (next == choices.len) break;
        const index: Index = @intCast(i);
        if (part == 0) {
            if (tag != .choose_decl or result.nodeMainToken(index) != generated.items[next]) continue;
            choices[next].bits = index;
            part = 1;
        } else if (part == 1 and tag == .definition) {
            choices[next].view = index;
            part = 2;
        } else if (part == 2 and tag == .require_decl) {
            choices[next].one = index;
            next += 1;
            part = 0;
        }
    }
    assert(next == choices.len);
    return .{ .tree = result, .choices = choices };
}

const Builder = struct {
    arena: Allocator,
    tree: *const Ast,
    tokens: Ast.TokenList = .empty,
    spellings: std.ArrayList([]const u8) = .empty,
    anchor: Token.Loc = undefined,
    identifiers: std.StringHashMapUnmanaged(void) = .empty,

    fn fresh(b: *Builder, base: []const u8) ![]const u8 {
        var name = base;
        while (b.identifiers.contains(name)) name = try std.fmt.allocPrint(b.arena, "_{s}", .{name});
        return name;
    }

    fn copy(b: *Builder, start: u32, end: u32) !void {
        try b.tokens.appendSlice(b.arena, b.tree.tokens.items[start..end]);
        for (start..end) |t| try b.spellings.append(b.arena, b.tree.tokenSlice(@intCast(t)));
    }

    fn token(b: *Builder, tag: Token.Tag, spelling: []const u8) !void {
        try b.tokens.append(b.arena, .{ .tag = tag, .loc = b.anchor });
        try b.spellings.append(b.arena, spelling);
    }

    fn syntax(b: *Builder, text: [:0]const u8) !void {
        var lex = Tokenizer.init(text);
        while (true) {
            const t = lex.next();
            if (t.tag == .eof) break;
            try b.token(t.tag, text[t.loc.start..t.loc.end]);
        }
    }

    fn repeat(b: *Builder, start: u32, end: u32) !void {
        for (start..end) |i| {
            const t: u32 = @intCast(i);
            try b.token(b.tree.tokenTag(t), b.tree.tokenSlice(t));
        }
    }

    fn names(b: *Builder, args: []const []const u8) !void {
        for (args, 0..) |name, i| {
            if (i > 0) try b.syntax(",");
            try b.token(.identifier, name);
        }
    }

    fn declaration(b: *Builder, index: Index, def: Ast.full.Definition) !void {
        const tree = b.tree;
        const at = tree.nodeMainToken(index);
        b.anchor = tree.tokens.items[at].loc;
        const name_end = tree.lastToken(def.name) + 1;
        const end = tree.lastToken(index);
        const count = def.parameters.len - def.decisions.len;
        const exact = def.domain_checks[0] != 0;
        const args = try b.arena.alloc([]const u8, def.parameters.len);
        const inner = try b.arena.alloc([]const u8, args.len);
        for (def.parameters, args, inner, 0..) |param, *arg, *local, i| {
            const t = tree.nodeMainToken(param);
            arg.* = if (tree.tokenTag(t) == .arrow) try b.fresh("candidate") else tree.tokenSlice(t);
            local.* = try std.fmt.allocPrint(b.arena, "$row{d}", .{i});
        }
        const last = tree.tokenSlice(name_end - 1);
        const bits = try b.fresh(try std.fmt.allocPrint(b.arena, "__mica_pick_{s}", .{last}));
        const one = try std.fmt.allocPrint(b.arena, "{s}$one", .{last});
        const keys = try std.fmt.allocPrint(b.arena, "{s}$keys", .{last});
        var arrow = name_end;
        while (tree.tokenTag(arrow) != .arrow) arrow += 1;
        const head_end = arrow - @as(u32, @intFromBool(count != 0));
        const close = head_end - @as(u32, @intFromBool(count != 0 and tree.tokenTag(head_end - 1) == .comma));

        // One bit per *tuple* of candidates, never one independent family
        // per result column. Its head domains are ranges, not completeness
        // assertions: the original predicate may remove any combination.
        try b.syntax("choose");
        try b.repeat(at + 1, name_end - 1);
        try b.token(.identifier, bits);
        try b.syntax("(");
        if (count != 0) try b.copy(name_end + 1, close);
        for (def.decisions, count..) |binding, i| {
            if (i != 0) try b.syntax(",");
            try b.token(.identifier, args[i]);
            try b.syntax(if (exact) "in" else ":");
            const ty = tree.nodeData(binding).binding.value;
            try b.copy(tree.firstToken(ty), tree.lastToken(ty) + 1);
        }
        try b.syntax(") -> binary {");
        if (def.body) |_| {
            var open = arrow + 1;
            while (tree.tokenTag(open) != .brace_open) open += 1;
            try b.copy(open + 1, end);
        } else try b.syntax("true");
        b.anchor = tree.tokens.items[at].loc;
        try b.syntax("}");

        // The public relation remains entity-typed, including in saved queries.
        try b.syntax("define");
        try b.repeat(at + 1, name_end);
        if (count != 0) try b.copy(name_end, arrow);
        try b.syntax("-> (");
        for (def.decisions, count..) |binding, i| {
            if (i != count) try b.syntax(",");
            try b.token(.identifier, args[i]);
            try b.syntax(":");
            const ty = tree.nodeData(binding).binding.value;
            try b.copy(tree.firstToken(ty), tree.lastToken(ty) + 1);
        }
        try b.syntax(") {");
        try b.token(.identifier, bits);
        try b.syntax("(");
        try b.names(args);
        try b.syntax(", 1.0) }");

        // Explicit keys come from the head even for an empty candidate
        // group. Inferred keys are the projection of surviving candidates.
        if (!exact and count != 0) {
            try b.syntax("define");
            try b.repeat(at + 1, name_end - 1);
            try b.token(.identifier, keys);
            try b.copy(name_end, arrow);
            try b.syntax("{");
            try b.token(.identifier, bits);
            try b.syntax("(");
            try b.names(args[0..count]);
            for (def.decisions) |_| try b.syntax(", _");
            try b.syntax(", _) }"); // The binary value.
        }
        try b.syntax("require");
        try b.repeat(at + 1, name_end - 1);
        try b.token(.identifier, one);
        try b.syntax("{");
        if (count != 0) {
            try b.syntax("forall");
            if (exact) {
                try b.repeat(name_end + 1, close);
            } else {
                try b.names(args[0..count]);
                try b.syntax("in");
                try b.token(.identifier, keys);
            }
            try b.syntax("{");
        }
        try b.syntax("std::sum {");
        try b.token(.identifier, bits);
        try b.syntax("[");
        try b.names(inner);
        try b.syntax("] for");
        if (inner.len > 1) try b.syntax("(");
        try b.names(inner);
        if (inner.len > 1) try b.syntax(")");
        try b.syntax("in");
        try b.token(.identifier, bits);
        for (0..count) |i| {
            try b.syntax(if (i == 0) "where" else "and");
            try b.token(.identifier, inner[i]);
            try b.syntax("=");
            try b.token(.identifier, args[i]);
        }
        try b.syntax("} = 1.0 }");
        if (count != 0) try b.syntax("}");
    }
};
