//! Represents in-progress parsing, will be converted to an Ast after completion.
//
// Predictive recursive descent: at most three tokens of lookahead (and the
// first row of a body that may be literal rows), no cursor rewinds and no
// alternative is attempted after committing to a production.
// Each token and node is processed a constant number of times: O(n) time/space.
//
// Adapted from Zig's lib/std/zig/Parse.zig (MIT, Zig contributors):
// https://codeberg.org/ziglang/zig/src/branch/master/lib/std/zig/Parse.zig
// In particular: parser state, addNode/listToSpan, scratch stack discipline,
// eat/expect token helpers, fail diagnostics, and precedence climbing.
//
// The MIT License (Expat)
// Copyright (c) Zig contributors
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in
// all copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
// THE SOFTWARE.

const std = @import("std");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Ast = @import("Ast.zig");
const Node = Ast.Node;
const Tokenizer = @import("Tokenizer.zig");
const Token = Tokenizer.Token;
const TokenIndex = Ast.TokenIndex;
const Parse = @This();
const profile = @import("../diagnostics/profile.zig");
const progress = @import("../diagnostics/progress.zig");
const snaptest = @import("../testing/snaptest.zig");

pub const Error = error{ParseError} || Allocator.Error;

gpa: Allocator,
source: [:0]const u8,
tokens: Ast.TokenList = .empty,
tok_i: TokenIndex = 0,
errors: std.ArrayList(Ast.Error) = .empty,
nodes: Ast.NodeList = .empty,
extra_data: std.ArrayList(Node.Index) = .empty,
scratch: std.ArrayList(Node.Index) = .empty,
/// See `Ast.ParseOptions`.
require_parameter_types: bool = true,
/// In a condition followed by a block, `name {` needs a top-level `for`
/// inside the braces to distinguish an aggregate from the block itself.
aggregates: bool = true,

pub fn init(gpa: Allocator, source: [:0]const u8) Allocator.Error!Parse {
    const status = progress.start("Tokenizing", 0);
    defer status.end();
    const block = profile.beginBlockWithBandwidth("parse.tokenize", source.len);
    defer profile.endBlock(block);
    var p: Parse = .{ .gpa = gpa, .source = source };
    errdefer p.deinit();
    var tokenizer = Tokenizer.init(source);
    while (true) {
        const token = tokenizer.next();
        try p.tokens.append(gpa, token);
        if (token.tag == .eof) break;
    }
    return p;
}

pub fn deinit(p: *Parse) void {
    p.tokens.deinit(p.gpa);
    p.errors.deinit(p.gpa);
    p.nodes.deinit(p.gpa);
    p.extra_data.deinit(p.gpa);
    p.scratch.deinit(p.gpa);
    p.* = undefined;
}

/// Transfers owned result buffers. The parser must still be deinitialized.
pub fn toAst(p: *Parse) Ast {
    // Nested productions must have unwound their temporary list scopes.
    assert(p.scratch.items.len == 0);
    assert(p.tokens.items.len > 0);
    assert(p.tokens.items[p.tokens.items.len - 1].tag == .eof);
    const tree: Ast = .{
        .source = p.source,
        .tokens = p.tokens,
        .errors = p.errors,
        .nodes = p.nodes,
        .extra_data = p.extra_data,
    };
    p.tokens = .empty;
    p.errors = .empty;
    p.nodes = .empty;
    p.extra_data = .empty;
    return tree;
}

fn tokenText(p: *const Parse, index: TokenIndex) []const u8 {
    const loc = p.tokens.items[index].loc;
    return p.source[loc.start..loc.end];
}

fn tokenTag(p: *const Parse, index: TokenIndex) Token.Tag {
    // Lookahead beyond the final token is EOF, including truncated tuples.
    return p.tokens.items[@min(index, p.tokens.items.len - 1)].tag;
}

fn nextToken(p: *Parse) TokenIndex {
    const result = p.tok_i;
    if (p.tokenTag(result) != .eof) p.tok_i += 1;
    return result;
}

fn eatToken(p: *Parse, tag: Token.Tag) ?TokenIndex {
    if (p.tokenTag(p.tok_i) != tag) return null;
    return p.nextToken();
}

/// Consumes the `,` after a list element. Returns whether another element
/// follows: false without a comma, or after a trailing comma before `close`.
fn eatListComma(p: *Parse, close: Token.Tag) bool {
    if (p.eatToken(.comma) == null) return false;
    return p.tokenTag(p.tok_i) != close;
}

fn expectToken(p: *Parse, tag: Token.Tag) Error!TokenIndex {
    return p.eatToken(tag) orelse return p.failMsg(.{
        .tag = .expected_token,
        .token = p.tok_i,
        .expected_tag = tag,
    });
}

fn fail(p: *Parse, tag: Ast.Error.Tag) Error {
    return p.failMsg(.{ .tag = tag, .token = p.tok_i });
}

fn failMsg(p: *Parse, msg: Ast.Error) Error {
    @branchHint(.cold);
    var diagnostic = msg;
    if (p.tokenTag(msg.token) == .invalid) diagnostic.tag = .invalid_token;
    try p.errors.append(p.gpa, diagnostic);
    return error.ParseError;
}

fn addNode(p: *Parse, elem: Node) Allocator.Error!Node.Index {
    const result: Node.Index = @intCast(p.nodes.len);
    try p.nodes.append(p.gpa, elem);
    return result;
}

fn listToSpan(p: *Parse, list: []const Node.Index) Allocator.Error!Node.SubRange {
    for (list) |index| assert(index < p.nodes.len);
    try p.extra_data.appendSlice(p.gpa, list);
    return .{
        .start = @intCast(p.extra_data.items.len - list.len),
        .end = @intCast(p.extra_data.items.len),
    };
}

/// Root <- Declaration* eof. Call once after init; syntax errors are fail-fast.
pub fn parseRoot(p: *Parse) Error!void {
    const block = profile.beginBlock("parse.root");
    defer profile.endBlock(block);
    assert(p.nodes.len == 0);
    _ = try p.addNode(.{ .tag = .root, .main_token = 0 });
    const scratch_top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(scratch_top);
    while (p.tokenTag(p.tok_i) != .eof) {
        const top = p.scratch.items.len;
        const start = p.tok_i;
        const decl = try p.expectDeclaration();
        assert(p.scratch.items.len == top);
        assert(p.tok_i > start);
        try p.scratch.append(p.gpa, decl);
    }
    p.nodes.items(.data)[0] = .{ .extra_range = try p.listToSpan(p.scratch.items[scratch_top..]) };
}

/// Definition <- define RelationName '(' Variables ')' '{' Body? '}'
/// FileModule <- module identifier ';'
fn expectDeclaration(p: *Parse) Error!Node.Index {
    const main = p.tok_i;
    if (p.eatToken(.keyword_module) != null) {
        const name = try p.expectQualifiedName();
        // `module data;`: the module is the file `data.mica`.
        if (p.tokenTag(p.tok_i) == .semicolon) {
            const segments = p.nodes.items(.data)[name].extra_range;
            if (segments.end - segments.start != 1) return p.failMsg(.{ .tag = .file_module_qualified, .token = main + 1 });
            _ = p.nextToken();
            return p.addNode(.{ .tag = .file_module, .main_token = main, .data = .{ .node = name } });
        }
        _ = try p.expectToken(.brace_open);
        const top = p.scratch.items.len;
        defer p.scratch.shrinkRetainingCapacity(top);
        while (p.tokenTag(p.tok_i) != .brace_close) try p.scratch.append(p.gpa, try p.expectDeclaration());
        const end = try p.expectToken(.brace_close);
        return p.addNode(.{ .tag = .module_decl, .main_token = main, .data = .{ .module_decl = .{ .name = name, .declarations = try p.listToSpan(p.scratch.items[top..]), .end = end } } });
    }
    if (p.eatToken(.keyword_use) != null) {
        const tree = try p.expectUseTree();
        const end = try p.expectToken(.semicolon);
        return p.addNode(.{ .tag = .use_decl, .main_token = main, .data = .{ .use_decl = .{ .tree = tree, .end = end } } });
    }
    if (p.eatToken(.keyword_let) != null) {
        const name = try p.expectRelationName();
        const result = try p.synthetic(main);
        const param = if (p.eatToken(.colon) != null) try p.typed(result, try p.expectTypeName()) else result;
        const variables = try p.variablesNode(main, &.{param});
        const eq = try p.expectToken(.equal);
        const body = try p.binary(.equal, eq, result, try p.expectTerm());
        const end = try p.expectToken(.semicolon);
        return p.addNode(.{ .tag = .definition, .main_token = main, .data = .{ .definition = .{ .name = name, .variables = variables, .body = body, .end = end } } });
    }
    if (p.eatToken(.keyword_entity) != null) {
        const name = try p.expectQualifiedName();
        _ = try p.expectToken(.paren_open);
        const fields = fields: {
            const keys = try p.expectParameters(.paren_close);
            _ = try p.expectToken(.paren_close);
            try p.markKeys(keys);
            if (p.eatToken(.semicolon)) |end| return p.addNode(.{ .tag = .entity_decl, .main_token = main, .data = .{ .definition = .{ .name = name, .variables = keys, .body = 0, .end = end } } });
            _ = try p.expectToken(.brace_open);
            if (p.tokenTag(p.tok_i) != .brace_close and p.tokenTag(p.tok_i) != .keyword_expect)
                try p.concatVariables(keys, try p.expectEntityFields());
            break :fields keys;
        };
        const top = p.scratch.items.len;
        defer p.scratch.shrinkRetainingCapacity(top);
        while (p.tokenTag(p.tok_i) == .keyword_expect) try p.scratch.append(p.gpa, try p.expectEntityExpectation(name, fields));
        const end = try p.expectToken(.brace_close);
        return p.addNode(.{ .tag = .entity_decl, .main_token = main, .data = .{ .definition = .{ .name = name, .variables = fields, .body = 0, .decisions = try p.listToSpan(p.scratch.items[top..]), .end = end } } });
    }
    return p.expectDefinition();
}

/// EntityFields <- Parameter (',' Parameter)* ','?
/// The fields end at the entity's `}` or at its first `expect`.
fn expectEntityFields(p: *Parse) Error!Node.Index {
    const main = p.tok_i;
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    while (true) {
        try p.scratch.append(p.gpa, try p.expectParameter());
        if (p.eatToken(.comma) == null) break;
        if (p.tokenTag(p.tok_i) == .brace_close or p.tokenTag(p.tok_i) == .keyword_expect) break;
    }
    return p.addNode(.{ .tag = .variables, .main_token = main, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
}

/// EntityExpectation <- 'expect' RelationName '{' Predicate '}'
/// An expectation of every row of the entity, its fields in scope as variables.
/// It is the expectation `forall keys in E { exists others { E(fields) and body } }`
/// (`forall keys in E { body }` without other fields), whose instances are
/// the keys. The quantifiers, the call and their variables are made here,
/// from the entity's tokens: the `forall` and the call are at the entity's
/// name, the `exists` at the expectation's name, and the variables at the fields,
/// in scope from there to the expectation's `}` (`Air.collectBinders`).
fn expectEntityExpectation(p: *Parse, entity: Node.Index, fields: Node.Index) Error!Node.Index {
    const main = try p.expectToken(.keyword_expect);
    const name = try p.expectRelationName();
    if (p.tokenTag(p.tok_i) == .paren_open) return p.fail(.instances_head);
    const variables = try p.addNode(.{ .tag = .variables, .main_token = p.tok_i, .data = .{ .extra_range = try p.listToSpan(&.{}) } });
    const open = try p.expectToken(.brace_open);
    if (p.tokenTag(p.tok_i) == .brace_close) {
        const end = p.nextToken();
        return p.addNode(.{ .tag = .expect_decl, .main_token = main, .data = .{ .definition = .{ .name = name, .variables = variables, .body = 0, .end = end } } });
    }
    const body = try p.blockBody(true);
    const end = try p.expectToken(.brace_close);

    const at = p.nodes.items(.main_token)[entity];
    const segments = p.nodes.items(.data)[entity].extra_range;
    const items = p.extra_data.items[p.nodes.items(.data)[fields].extra_range.start..p.nodes.items(.data)[fields].extra_range.end];
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    // Scratch holds the keys, then the other fields, then every field in
    // order; each a fresh identifier of the field's name.
    for ([_]bool{ true, false }) |keys| for (items) |field| {
        if ((p.nodes.items(.tag)[field] == .key_binding) != keys) continue;
        try p.scratch.append(p.gpa, try p.addNode(.{ .tag = .identifier, .main_token = p.nodes.items(.main_token)[field] }));
    };
    for (items) |field| try p.scratch.append(p.gpa, try p.addNode(.{ .tag = .identifier, .main_token = p.nodes.items(.main_token)[field] }));
    const named = p.scratch.items[top..];
    var key_count: usize = 0;
    for (items) |field| key_count += @intFromBool(p.nodes.items(.tag)[field] == .key_binding);
    const key_vars = try p.addNode(.{ .tag = .variables, .main_token = at, .data = .{ .extra_range = try p.listToSpan(named[0..key_count]) } });
    const domain = try p.addNode(.{ .tag = .relation_name, .main_token = at, .data = .{ .extra_range = segments } });
    const inner = if (key_count == items.len) body else blk: {
        const callee = try p.addNode(.{ .tag = .relation_name, .main_token = at, .data = .{ .extra_range = segments } });
        const call = try p.addNode(.{ .tag = .call, .main_token = at, .data = .{ .call = .{ .name = callee, .arguments = try p.listToSpan(named[items.len..]), .end = open - 1 } } });
        const both = try p.addNode(.{ .tag = .logical_and, .main_token = open, .data = .{ .node_and_node = .{ call, body } } });
        const others = try p.addNode(.{ .tag = .variables, .main_token = at, .data = .{ .extra_range = try p.listToSpan(named[key_count..items.len]) } });
        // At the expectation's name: a failing instance is reported there (a
        // check of keys alone, at its failing condition).
        break :blk try p.addNode(.{ .tag = .exists, .main_token = p.nodes.items(.main_token)[name], .data = .{ .forall = .{ .variables = others, .relation = 0, .filter = 0, .body = both } } });
    };
    const grouped = try p.addNode(.{ .tag = .grouped, .main_token = open, .data = .{ .node = inner } });
    const forall = try p.addNode(.{ .tag = .forall, .main_token = at, .data = .{ .forall = .{ .variables = key_vars, .relation = domain, .filter = 0, .body = grouped } } });
    return p.addNode(.{ .tag = .expect_decl, .main_token = main, .data = .{ .definition = .{ .name = name, .variables = variables, .body = forall, .end = end } } });
}

/// ImportTree <- QualifiedName ('::' '{' ImportTree (',' ImportTree)* ','? '}'
///                               / 'as' identifier)?
/// As in Rust: a path `use` declarations its last segment, `as` renames it, and a group
/// `use` declarations each of its trees under the path before it.
fn expectUseTree(p: *Parse) Error!Node.Index {
    const main = p.tok_i;
    const path = try p.expectQualifiedName();
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    var alias: Node.Index = 0;
    if (p.eatToken(.double_colon) != null) {
        _ = try p.expectToken(.brace_open);
        while (true) {
            try p.scratch.append(p.gpa, try p.expectUseTree());
            if (!p.eatListComma(.brace_close)) break;
        }
        _ = try p.expectToken(.brace_close);
    } else if (p.eatToken(.keyword_as) != null) alias = try p.expectIdentifier();
    return p.addNode(.{ .tag = .use_tree, .main_token = main, .data = .{ .use_tree = .{ .path = path, .items = try p.listToSpan(p.scratch.items[top..]), .alias = alias } } });
}

fn expectQualifiedName(p: *Parse) Error!Node.Index {
    const main = p.tok_i;
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    try p.scratch.append(p.gpa, try p.expectIdentifier());
    while (p.tokenTag(p.tok_i) == .double_colon and p.tokenTag(p.tok_i + 1) == .identifier) {
        _ = p.nextToken();
        try p.scratch.append(p.gpa, try p.expectIdentifier());
    }
    return p.addNode(.{ .tag = .relation_name, .main_token = main, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
}

fn binary(p: *Parse, tag: Node.Tag, token: TokenIndex, lhs: Node.Index, rhs: Node.Index) Error!Node.Index {
    return p.addNode(.{ .tag = tag, .main_token = token, .data = .{ .node_and_node = .{ lhs, rhs } } });
}

/// Generated result slots share the source location, but not the namespace,
/// of their arrow or output label.
fn synthetic(p: *Parse, token: TokenIndex) Error!Node.Index {
    return p.addNode(.{ .tag = .identifier, .main_token = token, .data = .{ .node = 0 } });
}

fn typed(p: *Parse, name: Node.Index, ty: Node.Index) Error!Node.Index {
    return p.addNode(.{ .tag = .typed_binding, .main_token = p.nodes.items(.main_token)[name], .data = .{ .binding = .{ .name = name, .value = ty } } });
}

fn variablesNode(p: *Parse, token: TokenIndex, items: []const Node.Index) Error!Node.Index {
    return p.addNode(.{ .tag = .variables, .main_token = token, .data = .{ .extra_range = try p.listToSpan(items) } });
}

fn markKeys(p: *Parse, variables: Node.Index) Error!void {
    const span = p.nodes.items(.data)[variables].extra_range;
    for (p.extra_data.items[span.start..span.end]) |*item| {
        if (p.nodes.items(.tag)[item.*] == .key_binding) return p.fail(.expected_term);
        item.* = try p.addNode(.{ .tag = .key_binding, .main_token = p.nodes.items(.main_token)[item.*], .data = .{ .node = item.* } });
    }
}

fn concatVariables(p: *Parse, lhs: Node.Index, rhs: Node.Index) Error!void {
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    for ([_]Node.Index{ lhs, rhs }) |list| {
        const span = p.nodes.items(.data)[list].extra_range;
        try p.scratch.appendSlice(p.gpa, p.extra_data.items[span.start..span.end]);
    }
    p.nodes.items(.data)[lhs].extra_range = try p.listToSpan(p.scratch.items[top..]);
}

fn locals(p: *Parse) Error!Node.SubRange {
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    while (p.eatToken(.keyword_let)) |main| {
        const name = if (p.eatToken(.paren_open) != null) tuple: {
            const start = p.scratch.items.len;
            defer p.scratch.shrinkRetainingCapacity(start);
            while (true) {
                try p.scratch.append(p.gpa, try p.expectIdentifier());
                if (!p.eatListComma(.paren_close)) break;
            }
            _ = try p.expectToken(.paren_close);
            break :tuple try p.variablesNode(main + 1, p.scratch.items[start..]);
        } else single: {
            const id = try p.expectIdentifier();
            break :single if (p.eatToken(.colon) != null) try p.typed(id, try p.expectTypeName()) else id;
        };
        _ = try p.expectToken(.equal);
        // Keep a bare term a term; only a use in condition position
        // lifts a boolean or substitutes a named formula.
        const literal = p.tok_i + @as(TokenIndex, @intFromBool(p.tokenTag(p.tok_i) == .minus));
        const value = if (p.tokenTag(p.tok_i) == .brace_open or
            (isLiteral(p.tokenTag(literal)) and p.tokenTag(literal + 1) == .range))
            try p.expectDomain()
        else
            try p.expectExpr(0);
        _ = try p.expectToken(.semicolon);
        try p.scratch.append(p.gpa, try p.addNode(.{ .tag = .local_binding, .main_token = main, .data = .{ .binding = .{ .name = name, .value = value } } }));
    }
    return p.listToSpan(p.scratch.items[top..]);
}

fn wrapBlock(p: *Parse, items: Node.SubRange, body: Node.Index) Error!Node.Index {
    if (items.start == items.end) return body;
    return p.addNode(.{ .tag = .block, .main_token = p.nodes.items(.main_token)[p.extra_data.items[items.start]], .data = .{ .block = .{ .items = items, .body = body } } });
}

fn blockBody(p: *Parse, predicate: bool) Error!Node.Index {
    const items = try p.locals();
    return p.wrapBlock(items, if (predicate) try p.expectPredicate() else try p.expectTerm());
}

fn projection(p: *Parse, main: TokenIndex, name: Node.Index) Error!Node.Index {
    _ = try p.expectToken(.brace_open);
    const iter = p.eatToken(.keyword_for);
    const binder = if (iter != null) try p.expectBinder(true) else null;
    if (binder != null) _ = try p.expectToken(.brace_open);
    const items = try p.locals();
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    var formula: Node.Index = 0;
    while (true) {
        const token = p.tok_i;
        const label = try p.expectIdentifier();
        const value = if (p.eatToken(.colon) != null) try p.expectTerm() else label;
        const slot = try p.synthetic(token);
        p.nodes.items(.data)[slot].node = value;
        try p.scratch.append(p.gpa, slot);
        const eq = try p.binary(.equal, token, slot, value);
        formula = if (formula == 0) eq else try p.binary(.logical_and, token, formula, eq);
        if (!p.eatListComma(.brace_close)) break;
    }
    formula = try p.wrapBlock(items, formula);
    if (binder) |b| {
        _ = try p.expectToken(.brace_close);
        formula = try p.addNode(.{ .tag = .exists, .main_token = iter.?, .data = .{ .forall = .{ .variables = b.variables, .relation = b.relation, .filter = b.filter, .body = formula } } });
    }
    const end = try p.expectToken(.brace_close);
    const variables = try p.variablesNode(main, p.scratch.items[top..]);
    return p.addNode(.{ .tag = .output_decl, .main_token = main, .data = .{ .definition = .{ .name = name, .variables = variables, .body = formula, .end = end } } });
}

fn expectDefinition(p: *Parse) Error!Node.Index {
    const block = profile.beginBlock("parse.definition");
    defer profile.endBlock(block);
    const kind: Node.Tag = switch (p.tokenTag(p.tok_i)) {
        .keyword_define, .keyword_function => .definition,
        .keyword_choose => .choose_decl,
        .keyword_require => .require_decl,
        .keyword_minimize => .minimize_decl,
        .keyword_maximize => .maximize_decl,
        .keyword_output => .output_decl,
        .keyword_expect => .expect_decl,
        .keyword_insert => .insert_decl,
        .keyword_remove => .remove_decl,
        .keyword_update => .update_decl,
        else => return p.failMsg(.{ .tag = .expected_token, .token = p.tok_i, .expected_tag = .keyword_define }),
    };
    const main = p.nextToken();
    const name_start = p.tok_i;
    const name = try p.expectRelationName();
    const status = progress.startTransient(p.source[p.tokens.items[name_start].loc.start..p.tokens.items[p.tok_i - 1].loc.end], 0);
    defer status.end();
    if (kind == .output_decl) return p.projection(main, name);
    const function = p.tokenTag(main) == .keyword_function;
    if (function and p.tokenTag(p.tok_i) != .paren_open) return p.failMsg(.{ .tag = .expected_token, .token = p.tok_i, .expected_tag = .paren_open });
    // `define name { (1, 2); (3, 4) }`: literal rows, no parameters to bind.
    if ((kind == .definition or kind == .insert_decl or kind == .remove_decl or kind == .update_decl) and p.tokenTag(p.tok_i) == .brace_open) {
        _ = p.nextToken();
        if (p.tokenTag(p.tok_i) == .brace_close) return p.fail(.empty_rows);
        const body = try p.expectRows();
        const end = try p.expectToken(.brace_close);
        return p.addNode(.{ .tag = kind, .main_token = main, .data = .{ .definition = .{ .name = name, .variables = 0, .body = body, .end = end } } });
    }
    // `minimize name { value }`: one number, a term, so no head. It reads
    // what it adds up with brackets (`cost[] + penalty[]`).
    if (kind == .minimize_decl or kind == .maximize_decl) {
        if (p.tokenTag(p.tok_i) == .paren_open) return p.fail(.objective_head);
        const variables = try p.addNode(.{ .tag = .variables, .main_token = p.tok_i, .data = .{ .extra_range = try p.listToSpan(&.{}) } });
        _ = try p.expectToken(.brace_open);
        const first = p.tok_i;
        const value = try p.blockBody(false);
        if (p.tokenTag(p.tok_i) == .keyword_for or p.tokenTag(p.tok_i) == .keyword_where) return p.fail(.objective_formula);
        const end = try p.expectToken(.brace_close);
        const body = try p.addNode(.{ .tag = .objective_value, .main_token = first, .data = .{ .reducer = .{ .value = value, .variables = 0, .body = 0, .default = 0, .end = end - 1 } } });
        return p.addNode(.{ .tag = kind, .main_token = main, .data = .{ .definition = .{ .name = name, .variables = variables, .body = body, .end = end } } });
    }
    // `expect name { formula }`, `require name { formula }`: a closed
    // formula, no head. `forall` states the instances.
    const bare = kind == .expect_decl or kind == .require_decl;
    if (bare and p.tokenTag(p.tok_i) == .paren_open) return p.fail(.instances_head);
    const scalar = kind == .definition and p.tokenTag(p.tok_i) == .arrow;
    if (!bare and !scalar and kind != .choose_decl) _ = try p.expectToken(.paren_open);
    // A change takes its types from its target.
    // A `define` of an entity takes its types from the entity, which
    // only analysis knows, so analysis checks `define` heads (Air).
    const require_types = p.require_parameter_types;
    defer p.require_parameter_types = require_types;
    if (kind == .insert_decl or kind == .remove_decl or kind == .update_decl or kind == .definition) p.require_parameter_types = false;
    if (function) p.require_parameter_types = true;
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    var domain_checks = [2]Node.Index{ 0, 0 };
    const variables = if (kind == .choose_decl) blk: {
        // A scalar decision can omit its empty key list.
        const keys = p.tok_i;
        if (p.eatToken(.paren_open) != null) {
            if (p.startsHeadDomain()) {
                const inputs = try p.expectHeadDomain(name, &domain_checks);
                const span = p.nodes.items(.data)[inputs].extra_range;
                try p.scratch.appendSlice(p.gpa, p.extra_data.items[span.start..span.end]);
            } else while (p.tokenTag(p.tok_i) != .paren_close) {
                try p.scratch.append(p.gpa, try p.expectParameter());
                if (!p.eatListComma(.paren_close)) break;
            }
            _ = try p.expectToken(.paren_close);
        }
        const arrow = try p.expectToken(.arrow);
        const named = p.eatToken(.paren_open) != null;
        const decision_top = p.scratch.items.len;
        if (!named) {
            const result = try p.synthetic(arrow);
            try p.scratch.append(p.gpa, try p.typed(result, try p.expectTypeName()));
        } else while (true) {
            const variable = try p.expectIdentifier();
            _ = try p.expectToken(.colon);
            const type_node = try p.expectTypeName();
            const binding = try p.addNode(.{ .tag = .typed_binding, .main_token = p.nodes.items(.main_token)[variable], .data = .{ .binding = .{ .name = variable, .value = type_node } } });
            try p.scratch.append(p.gpa, binding);
            if (!p.eatListComma(.paren_close)) break;
        }
        if (named) _ = try p.expectToken(.paren_close);
        // Retain bindings separately; the parameter list contains identifiers only.
        const decisions = try p.listToSpan(p.scratch.items[decision_top..]);
        for (p.scratch.items[decision_top..]) |*item| item.* = p.nodes.items(.data)[item.*].binding.name;
        const params = try p.addNode(.{ .tag = .variables, .main_token = keys, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
        p.scratch.shrinkRetainingCapacity(top);
        // The binding nodes remain stable in extra_data after scratch restoration.
        try p.scratch.appendSlice(p.gpa, p.extra_data.items[decisions.start..decisions.end]);
        break :blk params;
    } else if (bare or scalar or p.tokenTag(p.tok_i) == .paren_close)
        try p.addNode(.{ .tag = .variables, .main_token = p.tok_i, .data = .{ .extra_range = try p.listToSpan(&.{}) } })
    else if (kind == .definition and p.startsHeadDomain())
        try p.expectHeadDomain(name, &domain_checks)
    else
        try p.expectParameters(.paren_close);
    if (!bare and !scalar and kind != .choose_decl) _ = try p.expectToken(.paren_close);
    if ((function or domain_checks[0] != 0) and kind == .definition and p.tokenTag(p.tok_i) != .arrow) return p.failMsg(.{ .tag = .expected_token, .expected_tag = .arrow, .token = p.tok_i });
    var result: Node.Index = 0;
    if (kind == .definition) if (p.eatToken(.arrow)) |arrow| {
        const span = p.nodes.items(.data)[variables].extra_range;
        if (!scalar and !function and span.start == span.end) return p.fail(.expected_term);
        try p.markKeys(variables);
        p.require_parameter_types = true;
        if (p.eatToken(.paren_open) != null) {
            try p.concatVariables(variables, try p.expectParameters(.paren_close));
            _ = try p.expectToken(.paren_close);
        } else {
            result = try p.synthetic(arrow);
            const param = try p.typed(result, try p.expectTypeName());
            try p.concatVariables(variables, try p.variablesNode(arrow, &.{param}));
        }
    };
    const decisions = try p.listToSpan(p.scratch.items[top..]);
    if (kind == .choose_decl) if (p.eatToken(.semicolon)) |end| {
        return p.addNode(.{ .tag = kind, .main_token = main, .data = .{ .definition = .{ .name = name, .variables = variables, .body = 0, .domain_checks = domain_checks, .decisions = decisions, .end = end } } });
    };
    _ = try p.expectToken(.brace_open);
    // `define route(from: string, to: string) -> (cost: f64) { rows }`: the
    // head names, types, and keys the columns of literal rows.
    // Literal rows are the body of a definition or a change only; others
    // read a predicate, which rows are not.
    // A single scalar literal after an unnamed arrow is an expression.
    const rows = !bare and p.looksLikeRows() and
        (result == 0 or (p.tokenTag(p.tok_i) == .paren_open and p.tokenTag(p.tok_i + 1 + @as(u32, @intFromBool(p.tokenTag(p.tok_i + 1) == .minus)) + 1) == .comma));
    // A single literal in a decision body is a condition (checked for bool).
    if (rows and kind == .choose_decl) {
        var i = p.tok_i;
        if (p.tokenTag(i) == .paren_open) i += 1;
        if (p.tokenTag(i) == .minus) i += 1;
        if (p.tokenTag(i + 1) == .comma or p.tokenTag(i + 1) == .semicolon or p.tokenTag(i + 1) == .range) return p.fail(.rows_need_headless);
    }
    const body: Node.Index = if (rows and kind != .choose_decl) try p.expectRows() else if (result != 0)
        try p.binary(.equal, p.nodes.items(.main_token)[result], result, try p.blockBody(false))
    else if (p.tokenTag(p.tok_i) == .brace_close) 0 else try p.blockBody(true);
    const end = try p.expectToken(.brace_close);
    return p.addNode(.{ .tag = kind, .main_token = main, .data = .{
        .definition = .{ .name = name, .variables = variables, .body = body, .domain_checks = domain_checks, .decisions = decisions, .end = end, .scalar_arrow = scalar },
    } });
}

fn startsHeadDomain(p: *const Parse) bool {
    return p.tokenTag(p.tok_i) == .paren_open or
        (p.tokenTag(p.tok_i) == .identifier and p.tokenTag(p.tok_i + 1) == .keyword_in);
}

/// `f((a, b) in routes, d in days)` introduces three ordinary head
/// parameters and two expectations. Keep the original lists separate from
/// the head: marking keys and appending result columns mutate that list.
fn expectHeadDomain(p: *Parse, name: Node.Index, checks: *[2]Node.Index) Error!Node.Index {
    const main = p.tok_i;
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    var domain: Node.Index = 0;
    while (true) {
        const tuple = p.eatToken(.paren_open) != null;
        const start = p.scratch.items.len;
        const at = p.tok_i;
        while (true) {
            try p.scratch.append(p.gpa, try p.expectIdentifier());
            if (!tuple or !p.eatListComma(.paren_close)) break;
        }
        if (tuple) _ = try p.expectToken(.paren_close);
        const in = try p.expectToken(.keyword_in);
        const relation = try p.expectDomain();
        const variables = try p.variablesNode(at, p.scratch.items[start..]);
        for (p.scratch.items[start..]) |v|
            p.nodes.items(.data)[v] = .{ .binding = .{ .name = variables, .value = relation } };
        const member = try p.binary(.range_binding, in, p.boundBy(variables), relation);
        domain = if (domain == 0) member else try p.binary(.logical_and, in, domain, member);
        if (!p.eatListComma(.paren_close)) break;
    }
    const inputs = p.scratch.items[top..];
    const variables = try p.variablesNode(main, inputs);
    const actual = try p.binary(.range_binding, main, p.boundBy(variables), name);
    for (checks, [_]Node.Index{ domain, actual }, [_]Node.Index{ actual, domain }) |*check, filter, body| {
        check.* = try p.addNode(.{ .tag = .forall, .main_token = main, .data = .{ .forall = .{ .variables = variables, .relation = 0, .filter = filter, .body = body } } });
    }
    return p.variablesNode(main, inputs);
}

/// Rows <- Row (';' Row)* ';'?
fn expectRows(p: *Parse) Error!Node.Index {
    const main = p.tok_i;
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    while (true) {
        const row = try p.expectRow();
        try p.scratch.append(p.gpa, row);
        _ = p.eatToken(.semicolon) orelse break;
        if (p.tokenTag(p.tok_i) == .brace_close) break;
    }
    return p.addNode(.{ .tag = .rows, .main_token = main, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
}

/// Row <- '(' Literal (',' Literal)* ','? ')' / Literal ('..' Literal)?
fn expectRow(p: *Parse) Error!Node.Index {
    if (p.eatToken(.paren_open)) |main| {
        const top = p.scratch.items.len;
        defer p.scratch.shrinkRetainingCapacity(top);
        while (true) {
            const value = try p.expectLiteral();
            try p.scratch.append(p.gpa, value);
            if (!p.eatListComma(.paren_close)) break;
        }
        _ = try p.expectToken(.paren_close);
        return p.addNode(.{ .tag = .row, .main_token = main, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
    }
    const main = p.tok_i;
    const value = try p.expectLiteral();
    if (p.eatToken(.range)) |dots| {
        const rhs = try p.expectLiteral();
        return p.addNode(.{ .tag = .range, .main_token = dots, .data = .{ .node_and_node = .{ value, rhs } } });
    }
    return p.addNode(.{ .tag = .row, .main_token = main, .data = .{ .extra_range = try p.listToSpan(&.{value}) } });
}

/// Literal rows start with `(literal,` (unless the parentheses close
/// before a token that goes on with a predicate: `in`, a tuple's
/// membership, or `as`, a key's cast), `(literal)` ending a row, or a
/// literal followed by `;`, `..` or the closing `}`. None of these starts
/// a predicate: a single literal in a data definition denotes a row.
fn looksLikeRows(p: *const Parse) bool {
    var i = p.tok_i;
    const grouped = p.tokenTag(i) == .paren_open;
    if (grouped) i += 1;
    if (p.tokenTag(i) == .minus) i += 1;
    if (!isLiteral(p.tokenTag(i))) return false;
    const next = p.tokenTag(i + 1);
    if (!grouped) return next == .semicolon or next == .range or next == .brace_close;
    if (next == .comma) return !p.continuesAfterGroup(i + 1);
    if (next != .paren_close) return false;
    const after = p.tokenTag(i + 2);
    return after == .semicolon or after == .brace_close;
}

/// Whether the parentheses open at token `i` close before a token that
/// goes on with a predicate (`(a, 1) in r`, `(o, 2) as Op ...`) rather than
/// one that ends a row (`;`, `}`). Nested blocks can contain local bindings.
fn continuesAfterGroup(p: *const Parse, start: TokenIndex) bool {
    var depth: usize = 1;
    var i = start;
    while (true) : (i += 1) switch (p.tokenTag(i)) {
        .paren_open, .bracket_open, .brace_open => depth += 1,
        .paren_close, .bracket_close => {
            depth -= 1;
            if (depth == 0) return p.tokenTag(i + 1) != .semicolon and p.tokenTag(i + 1) != .brace_close;
        },
        .brace_close => if (depth == 1) return false else {
            depth -= 1;
        },
        .semicolon => if (depth == 1) return false,
        .eof => return false,
        else => {},
    };
}

fn expectIdentifier(p: *Parse) Error!Node.Index {
    return p.addNode(.{ .tag = .identifier, .main_token = try p.expectToken(.identifier) });
}

/// RelationName <- identifier ('::' identifier)*
fn expectRelationName(p: *Parse) Error!Node.Index {
    const main = p.tok_i;
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    try p.scratch.append(p.gpa, try p.expectIdentifier());
    while (p.eatToken(.double_colon) != null) try p.scratch.append(p.gpa, try p.expectIdentifier());
    return p.addNode(.{ .tag = .relation_name, .main_token = main, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
}

/// Parameters <- Parameter (',' Parameter)*
/// A parameter is a typed_binding whose value is the type name (a plain
/// identifier only when `require_parameter_types` is off).
fn expectParameters(p: *Parse, close: Token.Tag) Error!Node.Index {
    const main = p.tok_i;
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    while (true) {
        try p.scratch.append(p.gpa, try p.expectParameter());
        if (!p.eatListComma(close)) break;
    }
    return p.addNode(.{ .tag = .variables, .main_token = main, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
}

/// Parameter <- identifier (':' TypeName)? / '..'
fn expectParameter(p: *Parse) Error!Node.Index {
    const variable = try p.expectIdentifier();
    if (p.eatToken(.colon) == null) {
        // Reported where `:` belongs; the message names the parameter before it.
        if (p.require_parameter_types) return p.fail(.missing_parameter_type);
        return variable;
    }
    const type_node = try p.expectTypeName();
    return p.addNode(.{ .tag = .typed_binding, .main_token = p.nodes.items(.main_token)[variable], .data = .{ .binding = .{ .name = variable, .value = type_node } } });
}

/// TypeName <- identifier ('::' identifier)*
/// A scalar type or an entity, which a path names from another module:
/// an identifier, or a relation_name for a path.
fn expectTypeName(p: *Parse) Error!Node.Index {
    if (p.tokenTag(p.tok_i + 1) == .double_colon) return p.expectRelationName();
    return p.expectIdentifier();
}

/// Variables <- identifier (',' identifier)*
fn expectVariables(p: *Parse) Error!Node.Index {
    const main = p.tok_i;
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    while (true) {
        const variable = try p.expectIdentifier();
        try p.scratch.append(p.gpa, variable);
        _ = p.eatToken(.comma) orelse break;
    }
    return p.addNode(.{ .tag = .variables, .main_token = main, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
}

fn isLiteral(tag: Token.Tag) bool {
    return switch (tag) {
        .integer, .float, .string, .keyword_true, .keyword_false => true,
        else => false,
    };
}

fn expectLiteral(p: *Parse) Error!Node.Index {
    if (p.eatToken(.minus)) |main| {
        if (p.tokenTag(p.tok_i) != .integer and p.tokenTag(p.tok_i) != .float) return p.fail(.expected_literal);
        const value = try p.expectLiteral();
        return p.addNode(.{ .tag = .negate, .main_token = main, .data = .{ .node = value } });
    }
    const tag: Node.Tag = switch (p.tokenTag(p.tok_i)) {
        .integer => .integer,
        .float => .float,
        .string => .string,
        .keyword_true, .keyword_false => .boolean,
        else => return p.fail(.expected_literal),
    };
    // Keep original text; decoding, numeric bounds and types belong to analysis.
    return p.addNode(.{ .tag = tag, .main_token = p.nextToken() });
}

fn expectTerm(p: *Parse) Error!Node.Index {
    return p.expectArithmetic(0);
}

fn expectArithmetic(p: *Parse, min_prec: u8) Error!Node.Index {
    var lhs = try p.expectScalarPrimary();
    while (true) {
        const prec: u8, const tag: Node.Tag = switch (p.tokenTag(p.tok_i)) {
            .plus => .{ 1, .add },
            .minus => .{ 1, .subtract },
            .star => .{ 2, .multiply },
            .slash => .{ 2, .divide },
            .percent => .{ 2, .remainder },
            else => break,
        };
        if (prec < min_prec) break;
        const main = p.nextToken();
        const rhs = try p.expectArithmetic(prec + 1);
        lhs = try p.addNode(.{ .tag = tag, .main_token = main, .data = .{ .node_and_node = .{ lhs, rhs } } });
    }
    return lhs;
}

/// ScalarPrimary <- '-' ScalarPrimary / Primary ('.' identifier / 'as' identifier)* ('orelse' ScalarPrimary)?
fn expectScalarPrimary(p: *Parse) Error!Node.Index {
    if (p.tokenTag(p.tok_i) == .minus) return p.expectPrimary();
    return p.postfix(try p.expectPrimary());
}

fn postfix(p: *Parse, operand: Node.Index) Error!Node.Index {
    var node = operand;
    while (true) {
        if (p.isDefault()) switch (p.nodes.items(.tag)[node]) {
            .identifier, .read, .field => {
                const main = p.nextToken();
                return p.binary(.field_default, main, node, try p.expectDefault());
            },
            else => return node,
        };
        if (p.tokenTag(p.tok_i) == .period) {
            const main = p.nextToken();
            const name = try p.expectIdentifier();
            node = try p.addNode(.{ .tag = .field, .main_token = main, .data = .{ .node_and_node = .{ node, name } } });
        } else if (p.tokenTag(p.tok_i) == .keyword_as) {
            const main = p.nextToken();
            const ty = try p.expectTypeName();
            node = try p.addNode(.{ .tag = .cast, .main_token = main, .data = .{ .node_and_node = .{ node, ty } } });
        } else return node;
    }
}

/// `x orelse y * z` could scale the default or the entire read. Require
/// explicit grouping, including in a call's defaulted argument.
fn expectDefault(p: *Parse) Error!Node.Index {
    const value = try p.expectScalarPrimary();
    switch (p.tokenTag(p.tok_i)) {
        .plus, .minus, .star, .slash, .percent => return p.fail(.default_parentheses),
        else => return value,
    }
}

fn isDefault(p: *const Parse) bool {
    return p.tokenTag(p.tok_i) == .keyword_orelse;
}

fn expectPrimary(p: *Parse) Error!Node.Index {
    if (p.eatToken(.keyword_if)) |main| {
        const aggregates = p.aggregates;
        defer p.aggregates = aggregates;
        p.aggregates = false;
        const guard = try p.expectPredicate();
        p.aggregates = true;
        _ = try p.expectToken(.brace_open);
        const yes = try p.blockBody(false);
        _ = try p.expectToken(.brace_close);
        _ = try p.expectToken(.keyword_else);
        if (p.tokenTag(p.tok_i) == .keyword_if) {
            const no = try p.expectPrimary();
            return p.addNode(.{ .tag = .conditional, .main_token = main, .data = .{ .conditional = .{ .condition = guard, .yes = yes, .no = no, .end = p.tok_i - 1 } } });
        }
        _ = try p.expectToken(.brace_open);
        const no = try p.blockBody(false);
        const end = try p.expectToken(.brace_close);
        return p.addNode(.{ .tag = .conditional, .main_token = main, .data = .{ .conditional = .{ .condition = guard, .yes = yes, .no = no, .end = end } } });
    }
    if (p.eatToken(.minus)) |main| {
        const operand = try p.expectScalarPrimary();
        return p.addNode(.{ .tag = .negate, .main_token = main, .data = .{ .node = operand } });
    }
    if (p.tokenTag(p.tok_i) == .paren_open) {
        const main = p.nextToken();
        const aggregates = p.aggregates;
        defer p.aggregates = aggregates;
        p.aggregates = true;
        const expr = try p.expectTerm();
        if (p.tokenTag(p.tok_i) == .comma) {
            // `(o, s) as Op`: a key of an entity with a composite key, from
            // its key values. A tuple is a term only before `as`.
            const top = p.scratch.items.len;
            defer p.scratch.shrinkRetainingCapacity(top);
            try p.scratch.append(p.gpa, expr);
            while (p.eatListComma(.paren_close)) try p.scratch.append(p.gpa, try p.expectTerm());
            if (p.scratch.items.len == top + 1) return p.fail(.expected_term);
            _ = try p.expectToken(.paren_close);
            const tuple = try p.addNode(.{ .tag = .tuple, .main_token = main, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
            if (p.tokenTag(p.tok_i) != .keyword_as) _ = try p.expectToken(.keyword_as);
            return tuple;
        }
        _ = try p.expectToken(.paren_close);
        return p.addNode(.{ .tag = .grouped, .main_token = main, .data = .{ .node = expr } });
    }
    if (p.tokenTag(p.tok_i) == .identifier) {
        const next = p.tokenTag(p.tok_i + 1);
        if (next == .brace_open and (p.aggregates or p.bracesHoldFor(p.tok_i + 1))) return p.expectAggregate(p.nextToken());
        if (next != .bracket_open and next != .paren_open and next != .double_colon) return p.expectIdentifier();
        const main = p.tok_i;
        return p.expectNamedTerm(main, try p.expectRelationName());
    }
    if (isLiteral(p.tokenTag(p.tok_i))) return p.expectLiteral();
    return p.fail(.expected_term);
}

/// A term after a relation name that is no call: a read `name[k]`, an
/// aggregate `std::sum { ... }`, or a bare qualified name,
/// `plan::total`, a read without keys (`plan::total[]`). A bare name has no
/// brackets, so its `end` is the name's last token.
fn expectNamedTerm(p: *Parse, main: TokenIndex, name: Node.Index) Error!Node.Index {
    switch (p.tokenTag(p.tok_i)) {
        .bracket_open, .paren_open => return p.expectRead(main, name),
        // The name is the tokens from `main` to the `{` (`Ast.aggregateName`).
        .brace_open => if (p.aggregates or p.bracesHoldFor(p.tok_i)) return p.expectAggregate(main),
        else => {},
    }
    return p.addNode(.{ .tag = .read, .main_token = main, .data = .{ .call = .{ .name = name, .arguments = try p.listToSpan(&.{}), .end = p.tok_i - 1 } } });
}

/// Read <- RelationName '[' (Term (',' Term)* ','?)? ']'
/// A term: the value of the relation's row with these keys. The name is
/// parsed; the next token must be `[`.
fn expectRead(p: *Parse, main: TokenIndex, name: Node.Index) Error!Node.Index {
    const close: Token.Tag = if (p.tokenTag(p.nextToken()) == .paren_open) .paren_close else .bracket_close;
    const aggregates = p.aggregates;
    defer p.aggregates = aggregates;
    p.aggregates = true;
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    if (p.tokenTag(p.tok_i) != close) while (true) {
        try p.scratch.append(p.gpa, try p.expectTerm());
        if (!p.eatListComma(close)) break;
    };
    const end = try p.expectToken(close);
    return p.addNode(.{ .tag = .read, .main_token = main, .data = .{ .call = .{ .name = name, .arguments = try p.listToSpan(p.scratch.items[top..]), .end = end } } });
}

/// Aggregate <- QualifiedName '{' (Term (',' Term)?)? 'for' Binder
///              '}' ('orelse' ScalarPrimary)?
/// The default follows the braces, as a read's follows its brackets, so an
/// `orelse` inside them always belongs to the field or read before it.
/// A term: the reduction of `Term` over every assignment of the variables
/// that satisfies the predicate. Any name parses: analysis resolves it to
/// one of `std` (`sum`, `count`, `min`, ...), brought in or
/// qualified, and checks the arguments it takes. `main` is the name's first
/// token, the name already consumed; the node's main token, as
/// `Ast.aggregateName` reads it.
fn expectAggregate(p: *Parse, main: TokenIndex) Error!Node.Index {
    _ = try p.expectToken(.brace_open);
    const aggregates = p.aggregates;
    defer p.aggregates = aggregates;
    p.aggregates = true;
    const items = try p.locals();
    var value: Node.Index = if (p.tokenTag(p.tok_i) == .keyword_for) 0 else try p.expectTerm();
    if (value != 0) if (p.eatToken(.comma)) |comma| {
        const second = try p.expectTerm();
        value = try p.addNode(.{ .tag = .reducer_arguments, .main_token = comma, .data = .{ .node_and_node = .{ value, second } } });
    };
    if (value == 0 and items.start != items.end) return p.fail(.expected_term);
    value = try p.wrapBlock(items, value);
    if (p.tokenTag(p.tok_i) != .keyword_for) return p.failMsg(.{ .tag = .reducer_for, .token = p.tok_i, .reducer = main });
    _ = p.nextToken();
    const range = try p.projectionRange();
    if (p.isDefault()) return p.fail(.reducer_default_inside);
    const end = try p.expectToken(.brace_close);
    p.aggregates = aggregates;
    const default: Node.Index = if (p.isDefault()) blk: {
        _ = p.nextToken();
        break :blk try p.expectDefault();
    } else 0;
    return p.addNode(.{ .tag = .reducer, .main_token = main, .data = .{ .reducer = .{ .value = value, .variables = range.variables, .body = range.body, .default = default, .end = end } } });
}

fn expectComprehension(p: *Parse) Error!Node.Index {
    const main = try p.expectToken(.brace_open);
    const aggregates = p.aggregates;
    defer p.aggregates = aggregates;
    p.aggregates = true;
    const items = try p.locals();
    const first = p.tok_i;
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    while (true) {
        try p.scratch.append(p.gpa, try p.expectTerm());
        if (p.eatToken(.comma) == null) break;
    }
    const tuple = try p.addNode(.{ .tag = .tuple, .main_token = first, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
    const value = try p.wrapBlock(items, tuple);
    _ = try p.expectToken(.keyword_for);
    const range = try p.projectionRange();
    const end = try p.expectToken(.brace_close);
    return p.addNode(.{ .tag = .comprehension, .main_token = main, .data = .{ .reducer = .{ .value = value, .variables = range.variables, .body = range.body, .default = 0, .end = end } } });
}

fn projectionRange(p: *Parse) Error!struct { variables: Node.Index, body: Node.Index } {
    const binder = try p.expectBinder(false);
    const variables = binder.variables;
    // `for x in r where f` ranges like `for x where x in r and f`. Without
    // either, the body is 0: the reads of the value give the range (Air).
    var body = binder.filter;
    if (binder.relation != 0) {
        const membership = try p.addNode(.{ .tag = .range_binding, .main_token = binder.in, .data = .{ .node_and_node = .{ p.boundBy(variables), binder.relation } } });
        body = if (body == 0) membership else try p.addNode(.{ .tag = .logical_and, .main_token = binder.in, .data = .{ .node_and_node = .{ membership, body } } });
    }
    return .{ .variables = variables, .body = body };
}

/// The variables a quantifier or a reducer's `for` declares, with the
/// domain and the filter that range them (0 where absent). `in` is the
/// token of `in` when there is a domain.
const Binder = struct { variables: Node.Index, relation: Node.Index, filter: Node.Index, in: Ast.TokenIndex };

/// Binder <- (Variables / Variable 'in' Domain / '(' Variables ')' 'in' Domain)
///           ('where' Predicate)?
/// `forall`, `exists` and a reducer's `for` share it: `x, y` names
/// variables, `x in r` or `(a, b) in r` ranges them over the keys or
/// columns of `r`, and `where` filters. It declares names only; a term
/// (`k + 1 in r`) is a membership formula, written in `where` or a body.
fn expectBinder(p: *Parse, quantifier: bool) Error!Binder {
    return p.binderList(quantifier, false);
}

fn binderList(p: *Parse, quantifier: bool, existential: bool) Error!Binder {
    const tuple = p.eatToken(.paren_open) != null;
    const variables = blk: {
        const main = p.tok_i;
        const top = p.scratch.items.len;
        defer p.scratch.shrinkRetainingCapacity(top);
        while (true) {
            if (p.tokenTag(p.tok_i) != .identifier or startsTermOperator(p.tokenTag(p.tok_i + 1))) return p.fail(.binder_term);
            try p.scratch.append(p.gpa, try p.expectIdentifier());
            _ = p.eatToken(.comma) orelse break;
            if (tuple and p.tokenTag(p.tok_i) == .paren_close) break;
        }
        break :blk try p.addNode(.{ .tag = .variables, .main_token = main, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
    };
    if (tuple) _ = try p.expectToken(.paren_close);
    var binder: Binder = .{ .variables = variables, .relation = 0, .filter = 0, .in = 0 };
    if (tuple or p.tokenTag(p.tok_i) == .keyword_in) {
        binder.in = try p.expectToken(.keyword_in);
        const span = p.nodes.items(.data)[variables].extra_range;
        if (!tuple and span.end - span.start != 1) return p.fail(.tuple_parentheses);
        binder.relation = try p.expectDomain();
    }
    if (binder.relation != 0 and p.eatToken(.comma) != null) {
        const more = try p.binderList(quantifier, existential);
        if (!existential and more.relation == 0 and more.filter == 0) return p.fail(.forall_domain);
        // Preserve the domains of composite keys after combining ranges.
        for ([_]Binder{ binder, more }) |part| {
            if (part.relation == 0) continue;
            const span = p.nodes.items(.data)[part.variables].extra_range;
            for (p.extra_data.items[span.start..span.end]) |v|
                p.nodes.items(.data)[v] = .{ .binding = .{ .name = part.variables, .value = part.relation } };
        }
        var rest = more.filter;
        if (more.relation != 0) {
            const range = try p.binary(.range_binding, more.in, p.boundBy(more.variables), more.relation);
            rest = if (rest == 0) range else try p.binary(.logical_and, more.in, range, rest);
        }
        const combined = try p.variablesNode(p.nodes.items(.main_token)[variables], &.{});
        try p.concatVariables(combined, variables);
        try p.concatVariables(combined, more.variables);
        const first = try p.binary(.range_binding, binder.in, p.boundBy(variables), binder.relation);
        return .{ .variables = combined, .relation = 0, .in = 0, .filter = if (rest == 0) first else try p.binary(.logical_and, binder.in, first, rest) };
    }
    if (p.eatToken(.keyword_where) != null) {
        const aggregates = p.aggregates;
        defer p.aggregates = aggregates;
        p.aggregates = !quantifier;
        binder.filter = try p.expectPredicate();
    }
    return binder;
}

/// Whether a token after a name continues a term (`k + 1`, `d.f`, `r[k]`,
/// `p(x)`): in a binder, where names are declared, it shows a term.
fn startsTermOperator(tag: Token.Tag) bool {
    return switch (tag) {
        .plus, .minus, .star, .slash, .percent, .period, .bracket_open, .paren_open, .double_colon => true,
        else => false,
    };
}

/// What `in` binds of a binder's variables: the one variable, or the list.
fn boundBy(p: *const Parse, variables: Node.Index) Node.Index {
    const span = p.nodes.items(.data)[variables].extra_range;
    return if (span.end - span.start == 1) p.extra_data.items[span.start] else variables;
}

/// Precedence climbing, as in Zig's parseExprPrecedence. The recursive RHS
/// uses precedence+1, making operators left-associative and bounding the
/// recursion for a flat operator chain by the number of precedence levels.
fn expectExpr(p: *Parse, min_prec: u8) Error!Node.Index {
    const block = profile.beginBlock("parse.expression");
    defer profile.endBlock(block);
    const start = p.tok_i;
    var lhs = try p.expectUnary();
    while (true) {
        // `a implies b`: binds loosest, and nests to the right.
        if (min_prec == 0 and p.tokenTag(p.tok_i) == .keyword_implies) {
            lhs = try p.condition(lhs, start);
            const main = p.nextToken();
            const rhs_start = p.tok_i;
            const rhs = try p.expectExpr(0);
            lhs = try p.binary(.implies, main, lhs, try p.condition(rhs, rhs_start));
            continue;
        }
        // `term in domain`: a membership, binding like a comparison. Its
        // left side is a term, as a call's argument is.
        if (p.tokenTag(p.tok_i) == .keyword_in) {
            if (min_prec > 3) break;
            if (!p.asTerm(lhs)) return p.fail(.expected_term);
            const main = p.nextToken();
            const domain = try p.expectDomain();
            lhs = try p.addNode(.{ .tag = .range_binding, .main_token = main, .data = .{ .node_and_node = .{ lhs, domain } } });
            continue;
        }
        const prec: u8, const tag: Node.Tag = switch (p.tokenTag(p.tok_i)) {
            .keyword_or => .{ 1, .logical_or },
            .keyword_and => .{ 2, .logical_and },
            .equal => .{ 3, .equal },
            .not_equal => .{ 3, .not_equal },
            .less => .{ 3, .less },
            .less_equal => .{ 3, .less_equal },
            .greater => .{ 3, .greater },
            .greater_equal => .{ 3, .greater_equal },
            .plus => .{ 4, .add },
            .minus => .{ 4, .subtract },
            .star => .{ 5, .multiply },
            .slash => .{ 5, .divide },
            .percent => .{ 5, .remainder },
            else => break,
        };
        if (prec < min_prec) break;
        if (prec <= 2) lhs = try p.condition(lhs, start);
        const main = p.nextToken();
        const rhs_start = p.tok_i;
        var rhs = try p.expectExpr(prec + 1);
        if (prec <= 2) {
            rhs = try p.condition(rhs, rhs_start);
        } else if (!p.asTerm(lhs) or !p.asTerm(rhs)) return p.fail(.expected_term);
        lhs = try p.addNode(.{ .tag = tag, .main_token = main, .data = .{ .node_and_node = .{ lhs, rhs } } });
    }
    return lhs;
}

fn expectUnary(p: *Parse) Error!Node.Index {
    if (p.eatToken(.keyword_not)) |main| {
        const start = p.tok_i;
        const operand = try p.expectExpr(3);
        return p.addNode(.{ .tag = .logical_not, .main_token = main, .data = .{ .node = try p.condition(operand, start) } });
    }
    return p.expectAtom();
}

/// Parentheses in a formula are ambiguous until the surrounding operator
/// requires a value. Analysis checks the callee's declaration.
fn asTerm(p: *Parse, index: Node.Index) bool {
    var node = index;
    while (p.nodes.items(.tag)[node] == .grouped) node = p.nodes.items(.data)[node].node;
    if (p.nodes.items(.tag)[node] == .call) p.nodes.items(.tag)[node] = .read;
    return !Ast.isPredicateTag(p.nodes.items(.tag)[node]);
}

fn isPredicate(p: *Parse, index: Node.Index) bool {
    var node = index;
    while (p.nodes.items(.tag)[node] == .grouped) node = p.nodes.items(.data)[node].node;
    return Ast.isPredicateTag(p.nodes.items(.tag)[node]);
}
fn expectPredicate(p: *Parse) Error!Node.Index {
    const start = p.tok_i;
    const node = try p.expectExpr(0);
    return p.condition(node, start);
}

/// Only lift terms once the surrounding syntax requires a condition.
fn condition(p: *Parse, node: Node.Index, start: TokenIndex) Error!Node.Index {
    if (p.isPredicate(node)) return node;
    return p.addNode(.{ .tag = .is_true, .main_token = start, .data = .{ .node = node } });
}

fn expectAtom(p: *Parse) Error!Node.Index {
    switch (p.tokenTag(p.tok_i)) {
        .at => if (p.tokenTag(p.tok_i + 1) == .string) return p.expectExternal(),
        .paren_open => {
            // `(a, k + 1) in relation`: a comma after the first term makes a
            // tuple, which only `in` takes.
            const main = p.nextToken();
            const aggregates = p.aggregates;
            defer p.aggregates = aggregates;
            p.aggregates = true;
            const first = try p.expectExpr(0);
            if (p.tokenTag(p.tok_i) != .comma) {
                _ = try p.expectToken(.paren_close);
                // What follows the parentheses is outside them.
                p.aggregates = aggregates;
                const grouped = try p.addNode(.{ .tag = .grouped, .main_token = main, .data = .{ .node = first } });
                if (p.isPredicate(first)) return grouped;
                return p.postfix(grouped);
            }
            if (!p.asTerm(first)) return p.fail(.expected_comparison);
            const top = p.scratch.items.len;
            defer p.scratch.shrinkRetainingCapacity(top);
            try p.scratch.append(p.gpa, first);
            while (p.eatListComma(.paren_close)) try p.scratch.append(p.gpa, try p.expectTerm());
            if (p.scratch.items.len == top + 1) return p.fail(.expected_term);
            _ = try p.expectToken(.paren_close);
            const tuple = try p.addNode(.{ .tag = .tuple, .main_token = main, .data = .{ .extra_range = try p.listToSpan(p.scratch.items[top..]) } });
            p.aggregates = aggregates;
            // `(o, s) as Op`: a key of an entity with a composite key, from
            // its key values.
            if (p.tokenTag(p.tok_i) == .keyword_as) return p.postfix(tuple);
            const in = try p.expectToken(.keyword_in);
            const domain = try p.expectDomain();
            return p.addNode(.{ .tag = .range_binding, .main_token = in, .data = .{ .node_and_node = .{ tuple, domain } } });
        },
        .keyword_exists, .keyword_forall => |tag| {
            const main = p.nextToken();
            const binder = try p.binderList(true, tag == .keyword_exists);
            // A `forall` states its domain; the body of an `exists` binds.
            if (tag == .keyword_forall and binder.relation == 0 and binder.filter == 0) return p.fail(.forall_domain);
            const body = try p.expectQuantifierBody();
            return p.addNode(.{ .tag = if (tag == .keyword_forall) .forall else .exists, .main_token = main, .data = .{ .forall = .{ .variables = binder.variables, .relation = binder.relation, .filter = binder.filter, .body = body } } });
        },
        else => {},
    }
    // Only calls and reads may contain '[' or '::'. Decide with two tokens,
    // regardless of the length of the name; never scan ahead for the
    // opening paren.
    if (p.tokenTag(p.tok_i) == .identifier and
        (p.tokenTag(p.tok_i + 1) == .double_colon or p.tokenTag(p.tok_i + 1) == .bracket_open or p.tokenTag(p.tok_i + 1) == .paren_open))
    {
        const main = p.tok_i;
        const name = try p.expectRelationName();
        if (p.tokenTag(p.tok_i) != .paren_open) return p.postfix(try p.expectNamedTerm(main, name));
        _ = try p.expectToken(.paren_open);
        const aggregates = p.aggregates;
        defer p.aggregates = aggregates;
        p.aggregates = true;
        const top = p.scratch.items.len;
        defer p.scratch.shrinkRetainingCapacity(top);
        if (p.tokenTag(p.tok_i) != .paren_close) while (true) {
            // In a call `r(k, v orelse d)` binds v. Use `fee[] orelse d`
            // to pass a defaulted scalar read in this position.
            const value = if (p.tokenTag(p.tok_i) == .identifier and p.tokenTag(p.tok_i + 1) == .keyword_orelse)
                try p.expectIdentifier()
            else
                try p.expectTerm();
            const arg = if (p.isDefault()) arg: {
                const main_else = p.nextToken();
                const default = try p.expectDefault();
                break :arg try p.addNode(.{ .tag = .defaulted, .main_token = main_else, .data = .{ .node_and_node = .{ value, default } } });
            } else value;
            try p.scratch.append(p.gpa, arg);
            if (!p.eatListComma(.paren_close)) break;
        };
        const end = try p.expectToken(.paren_close);
        const node = try p.addNode(.{ .tag = .call, .main_token = main, .data = .{ .call = .{ .name = name, .arguments = try p.listToSpan(p.scratch.items[top..]), .end = end } } });
        if (p.isDefault() or p.tokenTag(p.tok_i) == .keyword_as or p.tokenTag(p.tok_i) == .period) {
            _ = p.asTerm(node);
            return p.postfix(node);
        }
        return node;
    }
    return p.expectScalarPrimary();
}

fn expectQuantifierBody(p: *Parse) Error!Node.Index {
    const main = try p.expectToken(.brace_open);
    const aggregates = p.aggregates;
    defer p.aggregates = aggregates;
    p.aggregates = true;
    const body = try p.blockBody(true);
    _ = try p.expectToken(.brace_close);
    return p.addNode(.{ .tag = .grouped, .main_token = main, .data = .{ .node = body } });
}

/// External <- '@' string '(' (Argument (',' Argument)*)? ')'
/// Argument <- '_' / '..' / Term
/// Arguments are positional: the i-th stands for the source's i-th column,
/// read as the type analysis infers for its term; a bare `_` column is not
/// read.
fn expectExternal(p: *Parse) Error!Node.Index {
    const main = try p.expectToken(.at);
    const table = try p.addNode(.{ .tag = .string, .main_token = try p.expectToken(.string) });
    _ = try p.expectToken(.paren_open);
    const aggregates = p.aggregates;
    defer p.aggregates = aggregates;
    p.aggregates = true;
    const top = p.scratch.items.len;
    defer p.scratch.shrinkRetainingCapacity(top);
    if (p.tokenTag(p.tok_i) != .paren_close) while (true) {
        try p.scratch.append(p.gpa, try p.expectTerm());
        if (p.tokenTag(p.tok_i) == .colon) return p.fail(.typed_external_column);
        if (!p.eatListComma(.paren_close)) break;
    };
    const end = try p.expectToken(.paren_close);
    return p.addNode(.{ .tag = .external, .main_token = main, .data = .{ .external = .{ .table = table, .arguments = try p.listToSpan(p.scratch.items[top..]), .end = end } } });
}

/// Whether the braces opened at `open` directly contain a `for`, as an
/// aggregate's do. A nested aggregate does not count.
fn bracesHoldFor(p: *const Parse, open: TokenIndex) bool {
    assert(p.tokenTag(open) == .brace_open);
    var depth: usize = 0;
    var i = open;
    while (true) : (i += 1) switch (p.tokenTag(i)) {
        .brace_open, .paren_open, .bracket_open => depth += 1,
        .brace_close, .paren_close, .bracket_close => {
            depth -|= 1;
            if (depth == 0) return false;
        },
        .keyword_for => if (depth == 1) return true,
        .eof => return false,
        else => {},
    };
}

fn expectDomain(p: *Parse) Error!Node.Index {
    if (p.tokenTag(p.tok_i) == .brace_open) return p.expectComprehension();
    if (p.tokenTag(p.tok_i) == .identifier) return p.expectRelationName();
    const lhs = try p.expectLiteral();
    const main = try p.expectToken(.range);
    const rhs = try p.expectLiteral();
    return p.addNode(.{ .tag = .range_domain, .main_token = main, .data = .{ .node_and_node = .{ lhs, rhs } } });
}

test "bindings, symbol paths, quantifiers and empty bodies" {
    var tree = try Ast.parse(std.testing.allocator,
        \\// Literal data is introduced through ordinary predicates.
        \\define family::parent(x: string, y: string) { (x = "alice" and y = "bob") or (x = "bob" and y = "carol") }
        \\define numbers(x: f64) { x = -1 or x =  2.5 or x = true or x = false }
        \\define empty(x: i64) {}
        \\define grandparent(x: string, z: string) {
        \\    exists y, w {family::parent(x, y) and family::parent(y, z)}
        \\}
        \\define all(x: string) { forall y in family::parent {y != x or y = x} }
    );
    defer tree.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    const defs = tree.span(tree.node(0).data.extra_range);
    try std.testing.expectEqual(@as(usize, 5), defs.len);
    const parent = tree.node(defs[0]).data.definition;
    try std.testing.expectEqual(@as(usize, 2), tree.span(tree.node(parent.name).data.extra_range).len);
    try std.testing.expectEqual(Node.Tag.logical_or, tree.nodeTag(parent.body));
    try std.testing.expectEqual(@as(Node.Index, 0), tree.node(defs[2]).data.definition.body);
    try std.testing.expectEqual(Node.Tag.exists, tree.node(tree.node(defs[3]).data.definition.body).tag);
    try std.testing.expectEqual(Node.Tag.forall, tree.node(tree.node(defs[4]).data.definition.body).tag);
}

test "precedence and left associativity" {
    var tree = try Ast.parse(std.testing.allocator, "define p(x: i64) { a(x) or b(x) or not c(x) and x < 3 }");
    defer tree.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    const def = tree.node(tree.span(tree.node(0).data.extra_range)[0]).data.definition;
    const root = tree.node(def.body);
    try std.testing.expectEqual(Node.Tag.logical_or, root.tag);
    const left = tree.node(root.data.node_and_node[0]);
    const right = tree.node(root.data.node_and_node[1]);
    try std.testing.expectEqual(Node.Tag.logical_or, left.tag);
    try std.testing.expectEqual(Node.Tag.logical_and, right.tag);
    try std.testing.expectEqual(Node.Tag.logical_not, tree.node(right.data.node_and_node[0]).tag);
    try std.testing.expectEqual(Node.Tag.less, tree.node(right.data.node_and_node[1]).tag);
}

test "literal bindings and grouped predicates" {
    for ([_][:0]const u8{
        "",                                            "// only a comment",                                           "define p(x: i64) { 1 < x }",
        "define p(x: i64) { x = 1 }",                  "define p(x: i64) { ((x = 1)) }",                              "define p(x: i64) { x = 1 }",
        "define p(x: i64,y: i64) { x = 1 and y = 2 }", "define p(x: i64) { x <= 1 and x > 0 and x >= 0 and x != 2 }",
    }) |source| {
        var tree = try Ast.parse(std.testing.allocator, source);
        defer tree.deinit(std.testing.allocator);
        try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    }
}

test "default arithmetic needs explicit grouping" {
    for ([_][:0]const u8{
        "define f -> i64 { fee orelse 2 * 3 }",
        "define f -> i64 { cost[k] orelse 0 + 1 }",
        "define f -> i64 { std::min { k for k in item } orelse 0 - 1 }",
        "define f() { cost(k, v orelse 2 * 3) }",
    }) |source| {
        var tree = try Ast.parse(std.testing.allocator, source);
        defer tree.deinit(std.testing.allocator);
        try std.testing.expectEqual(@as(usize, 1), tree.errors.items.len);
        try std.testing.expectEqual(Ast.Error.Tag.default_parentheses, tree.errors.items[0].tag);
    }
}

test "a top-level for distinguishes an aggregate from a condition's body" {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa,
        \\define total(n: u64) { n = count { for k where item(k) } }
        \\define mode(k: i64, t: f64) { sensor(k) and t = std::max { v for v where reading(k, v) } orelse 0.0 }
        \\expect bounded { forall x, cap where bound(x, cap) and x > cap { (max { v for v where reading(x, v) }) <= cap } }
        \\expect filtered { forall x where (sum { v for v where reading(x, v) }) > 0.0 { bound(x, _) } }
    );
    defer tree.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    var names: std.ArrayList(u8) = .empty;
    defer names.deinit(gpa);
    for (tree.nodes.items(.tag), 0..) |tag, i| {
        if (tag != .reducer) continue;
        const name = try tree.aggregateName(gpa, @intCast(i));
        defer gpa.free(name);
        try names.print(gpa, "{s}\n", .{name});
    }
    try snaptest.snap(@src(),
        \\count
        \\std::max
        \\max
        \\sum
        \\
    ).diff(names.items);

    // Any name parses as an aggregate (analysis resolves it), even in a filter.
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    for ([_][:0]const u8{
        "define out(s: i64) { s = mode { x for x where p(x) } }",
        "define out(s: i64) { s = mode { x } }",
        "expect c { forall x where p(x) and sum { v for v where q(x, v) } > 0 { r(x) } }",
        "expect c { forall x where p(x) and x > sum { v for v where q(x, v) } { r(x) } }",
        // After the parentheses the filter goes on: `s {` starts the body.
        "expect c { forall k in p where not (k, k) as E . f orelse t >= (k).x orelse s { q(k) } }",
        // Analysis checks that terms in conditions are bool.
        "define p(w: string, n: N) { w = \"general\" or n.icu }",
        "define p(x: i64) { (x + 1) and q(x) }",
        "expect e { not flag }",
    }) |source| {
        var bad = try Ast.parse(gpa, source);
        defer bad.deinit(gpa);
        try err.writer.print("{d}", .{bad.errors.items.len});
        for (bad.errors.items) |e| {
            try err.writer.writeAll(": ");
            try bad.renderError(e, &err.writer);
        }
        try err.writer.writeByte('\n');
    }
    try snaptest.snap(@src(),
        \\0
        \\1: expected 'for', found '}': 'mode {' starts an aggregate, mode { value for x where ... }
        \\0
        \\0
        \\0
        \\0
        \\0
        \\0
        \\
    ).diff(err.written());
}

test "forall, exists and a reducer's for share one binder" {
    const gpa = std.testing.allocator;
    var tree = try Ast.parse(gpa,
        \\use std::{sum, min};
        \\define a(t: f64) { t = sum { r[k] for k } + sum { r[k] for k in d } + sum { p[i, j] for (i, j) in p where i > 1 } + min { r[k] for k } orelse 0.0 }
        \\expect b { exists k in d where k > 1 { r[k] > 0.0 } }
        \\expect c { exists (i, j) in p { p[i, j] > 0.0 } }
        \\expect e { forall (i, j) in p where i > 1 { p[i, j] > 0.0 } }
    );
    defer tree.deinit(gpa);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    var err: std.Io.Writer.Allocating = .init(gpa);
    defer err.deinit();
    // A `forall` states its domain; `in` binds one variable or a tuple.
    for ([_][:0]const u8{
        "expect c { forall k { r[k] > 0.0 } }",
        "use std::{sum}; define a(t: f64) { t = sum { r[i] for i, j in p } }",
        "expect c { exists i, j in p { i < j } }",
    }) |source| {
        var bad = try Ast.parse(gpa, source);
        defer bad.deinit(gpa);
        try std.testing.expectEqual(@as(usize, 1), bad.errors.items.len);
        try bad.renderError(bad.errors.items[0], &err.writer);
        try err.writer.writeByte('\n');
    }
    try snaptest.snap(@src(),
        \\a `forall` states its domain: forall x in relation { ... }, or forall x, y where formula { ... }
        \\`in` binds one variable, or several in parentheses: forall (a, b) in relation { ... }; `forall a, b where ...` takes a filter
        \\`in` binds one variable, or several in parentheses: forall (a, b) in relation { ... }; `forall a, b where ...` takes a filter
        \\
    ).diff(err.written());
}

test "membership takes terms, a binder names, a reducer's default follows its braces" {
    const gpa = std.testing.allocator;
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    for ([_][:0]const u8{
        "define a(k: i64) { 1 in d and k + 1 in d and (k, 1) in u and (k) in d and not k in r }",
        "define a(k: i64) { (1, k + 1) in u }",
        "define a(k: i64) { k in 1..3 and -k in -3..-1 and r[k] in d }",
        "use std::{min}; define a(t: f64) { t = (min { r[k] for k } orelse 0.0) + 1.0 }",
        "use std::{min, max}; define a(t: f64) { t = min { v for k, v where p(k, v) and v = max { w for w where q(k, w) } orelse 0.0 } }",
    }) |source| {
        var tree = try Ast.parse(gpa, source);
        defer tree.deinit(gpa);
        try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
        for (tree.nodes.items(.tag), 0..) |tag, i| {
            const index: Node.Index = @intCast(i);
            switch (tag) {
                .range_binding, .logical_not => try out.writer.print("{s}: {s}\n", .{ @tagName(tag), tree.getNodeSource(index) }),
                .reducer => {
                    const default = tree.nodeData(index).reducer.default;
                    try out.writer.print("reducer: {s}; default: {s}\n", .{ tree.getNodeSource(index), if (default == 0) "none" else tree.getNodeSource(default) });
                },
                else => {},
            }
        }
    }
    for ([_][:0]const u8{
        "define a(k: i64) { k in d in e }",
        "define a(k: i64) { (k, 1) }",
        "expect c { forall k + 1 in d { true } }",
        "expect c { exists (k, 1) in u { true } }",
        "use std::{sum}; define a(t: f64) { t = sum { 1.0 for r[k] } }",
        "use std::{min}; define a(t: f64) { t = min { r[k] for k orelse 0.0 } orelse 0.0 }",
    }) |source| {
        var bad = try Ast.parse(gpa, source);
        defer bad.deinit(gpa);
        try std.testing.expectEqual(@as(usize, 1), bad.errors.items.len);
        try bad.renderError(bad.errors.items[0], &out.writer);
        try out.writer.writeByte('\n');
    }
    try snaptest.snap(@src(),
        \\range_binding: 1 in d
        \\range_binding: k + 1 in d
        \\range_binding: (k, 1) in u
        \\range_binding: (k) in d
        \\range_binding: k in r
        \\logical_not: not k in r
        \\range_binding: (1, k + 1) in u
        \\range_binding: k in 1..3
        \\range_binding: -k in -3..-1
        \\range_binding: r[k] in d
        \\reducer: min { r[k] for k } orelse 0.0; default: 0.0
        \\reducer: max { w for w where q(k, w) } orelse 0.0; default: 0.0
        \\reducer: min { v for k, v where p(k, v) and v = max { w for w where q(k, w) } orelse 0.0 }; default: none
        \\expected identifier or literal, found 'in'
        \\expected 'in', found '}'
        \\`forall`, `exists` and `for` declare variables: write names here, e.g. forall k in r { ... } or forall (a, b) in r { ... }; to test a term, write `k + 1 in r` as a formula, e.g. after `where`
        \\`forall`, `exists` and `for` declare variables: write names here, e.g. forall k in r { ... } or forall (a, b) in r { ... }; to test a term, write `k + 1 in r` as a formula, e.g. after `where`
        \\`forall`, `exists` and `for` declare variables: write names here, e.g. forall k in r { ... } or forall (a, b) in r { ... }; to test a term, write `k + 1 in r` as a formula, e.g. after `where`
        \\a reducer's default follows its braces: `min { ... } orelse 0.0`
        \\
    ).diff(out.written());
}

test "postfix casts bind before arithmetic and unary minus" {
    const gpa = std.testing.allocator;
    var out: std.Io.Writer.Allocating = .init(gpa);
    defer out.deinit();
    for ([_][:0]const u8{
        "define a(y: f64) { y = x as f64 and x as f64 <= y and r(x as f64) and r[x as f64] = y }",
        "define a(y: f64) { y = (c as f64) * x + ((a + b) as f64) and y = (a + b) as f64 and y = -(x as f64) and y = (-x) as f64 }",
        "define a(y: f64) { y = x as u64 as E and y = s as P.cap * 2.0 and y = (o, 2) as Op.due + 1.0 }",
        "use std::sum; define a(y: f64) { y = sum { (c as f64) * v for v } as f64 and y = r[k] orelse (0 as f64) }",
        "expect e { forall k where x as f64 > 0.0 { k = 1 } }",
        "define a(y: f64) { y = c as f64 * x }",
        "define a(y: f64) { y = x * c as f64 }",
        "define a(y: f64) { y = 1.0 + (2 as f64 - x) }",
        "define a(y: u64) { y = -x as u64 }",
        "define a(y: f64) { y = r[k] orelse 0 as f64 }",
        "define a(y: f64) { y = d.f orelse 0 as f64 }",
        "use std::sum; define a(y: f64) { y = sum { v for v } orelse 0 as f64 }",
        "define a(y: f64) { r(x as f64 * 2.0) }",
        "define a(y: f64) { r(x orelse 0 as f64) }",
        "expect e { forall k where x as f64 * 2.0 > 0.0 { k = 1 } }",
    }) |source| {
        var tree = try Ast.parse(gpa, source);
        defer tree.deinit(gpa);
        try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
        for (tree.nodes.items(.tag), 0..) |tag, i| {
            if (tag == .cast) try out.writer.print("cast: {s}\n", .{tree.getNodeSource(@intCast(i))});
        }
    }
    try snaptest.snap(@src(),
        \\cast: x as f64
        \\cast: x as f64
        \\cast: x as f64
        \\cast: x as f64
        \\cast: c as f64
        \\cast: (a + b) as f64
        \\cast: (a + b) as f64
        \\cast: x as f64
        \\cast: (-x) as f64
        \\cast: x as u64
        \\cast: x as u64 as E
        \\cast: s as P
        \\cast: (o, 2) as Op
        \\cast: c as f64
        \\cast: sum { (c as f64) * v for v } as f64
        \\cast: 0 as f64
        \\cast: x as f64
        \\cast: c as f64
        \\cast: c as f64
        \\cast: 2 as f64
        \\cast: x as u64
        \\cast: 0 as f64
        \\cast: 0 as f64
        \\cast: 0 as f64
        \\cast: x as f64
        \\cast: 0 as f64
        \\cast: x as f64
        \\
    ).diff(out.written());
}

test "rejects malformed and truncated input without retrying alternatives" {
    for ([_][:0]const u8{
        "define p(x: i64) { x in 1.. }",             "define p(x: i64) { x in 1 }",                       "define p(x: i64) { exists y { y in 1..3 }",
        "define p(x: i64) { forall y in 1..3 { } }", "define p(x: i64) { exists a,b in 1..3 { x = a } }", "define",
        "define p(x: i64) {",                        "define p(x: i64) { (",                              "define p(x: i64) { (1",
        "define p(x: i64) { (1,",                    "define p(x: i64) { (1,,) }",                        "define p(x: i64) { (,) }",
        "define p(x: i64) { 1; q(x) }",              "define p(x: i64) { q(x); 1 }",                      "define p(x: i64) { q(,) }",
        "define p(x: i64,,) {}",                     "define p(,) {}",                                    "define p(x: i64) { x < 1 < 2 }",
        "define let(x: i64) { x = 1 }",              "define p(x: i64) { not }",                          "define p(x: i64) { @ }",
        "define p(x: i64) {} garbage",               "define a::(x: i64) { x = 1 }",                      "define a[](x: i64) { x = 1 }",
        "define a[b](x: i64) { x = 1 }",             "define a[:b,](x: i64) { x = 1 }",                   "define a[:](x: i64) { x = 1 }",
        "define a[:b](x: i64) { a[:c](x) and }",     "module",                                            "module a {",
        "module a { define p(x: i64) {}",            "import std",                                        "use std::math::{};",
        "use std::math::{,};",                       "module a[:b] {}",                                   "use std::{sum}; define p(x: i64) { x = sum { 1, x } }",
    }) |source| {
        var p = try Parse.init(std.testing.allocator, source);
        defer p.deinit();
        try std.testing.expectError(error.ParseError, p.parseRoot());
        try std.testing.expectEqual(@as(usize, 1), p.errors.items.len);
        try std.testing.expectEqual(p.tok_i, p.errors.items[0].token);
        try std.testing.expectEqual(@as(usize, 0), p.scratch.items.len);
    }
    var tree = try Ast.parse(std.testing.allocator, "define p(x: i64) { # }");
    defer tree.deinit(std.testing.allocator);
    try std.testing.expectEqual(Ast.Error.Tag.invalid_token, tree.errors.items[0].tag);
    try std.testing.expectEqual("define p(x: i64) { ".len, tree.tokens.items[tree.errors.items[0].token].loc.start);
}

test "predicate-only definitions and scalar operands" {
    for ([_][:0]const u8{
        "define p(x: i64) { x = - 1 or x = -1 }",
        "define p(x: i64) { x in - 2..- 1 }",
        "define p(x: i64) { (x+1)*2 = 4 and not (x = 0 or x = 2) }",
        "define p(x: bool) { x = true and q(\"literal\",- 1,x+2) }",
        "define p(x: i64) { 1; 2 }",
        "define p(x: i64, y: i64) { (1, 2) }",
        "define p(x: i64) -> (y: i64) { (1, 2) }",
        "define p(x: i64) { 1 }",
        "define p(x: i64) { -1 }",
        "define p(x: i64) { (1) }",
        "define p(x: i64) { (1) = x }",
        "define p(x: i64) { (1); (2) }",
        "define p(x: bool) { true }",
        "define a(k: i64) { p(k) in d }",
        "define p(x: i64) { q(x)+1=2 }",
        "define p(x: i64) { q(x)=q(x) }",
        "define p(x: i64, y: i64) { (1, 2,) }",
        "define p(x: i64, y: i64) { (1, 2,); (3, 4) }",
        "define p(x: i64) { x = q + r::s and r::s < x }",
    }) |source| {
        var tree = try Ast.parse(std.testing.allocator, source);
        defer tree.deinit(std.testing.allocator);
        try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    }
    for ([_][:0]const u8{
        "define p(x: i64) { x=1; }",          "define p(x: i64) { x = (1 and 2) }",
        "define p(x: i64) { (x=1)=true }",    "define p(x: i64) { x=(1=1) }",
        "define p(x: i64) { q(x=1) }",        "define p(x: i64) { x < 2 < 3 }",
        "define p(x: i64) -> bool { x > 1 }", "define p(x: bool) -> bool { not x }",
        "define p[:1](x: i64) { x=1 }",       "define p[\"name\"](x: i64) { x=1 }",
        "define p[1](x: i64) { x=1 }",        "define p[:a, true](x: i64) { x=1 }",
        "define p[:true](x: i64) { x=1 }",    "define p[:a::](x: i64) { x=1 }",
    }) |source| {
        var tree = try Ast.parse(std.testing.allocator, source);
        defer tree.deinit(std.testing.allocator);
        try std.testing.expectEqual(@as(usize, 1), tree.errors.items.len);
    }
}

test "model declarations reject malformed bindings and external syntax" {
    for ([_][:0]const u8{
        "choose p(x -> y: binary) { x=1 }",
        "choose p(x -> y): binary { x=1 }",
        "choose p(x: i64) -> (y): binary { x=1 }",
        "choose p(x: i64) -> (y: binary): binary { x=1 }",
        "choose p(x: i64) -> () { x=1 }",
        "choose p(x: i64) -> (y: binary, z) { x=1 }",
        "choose p(x: i64): binary;",
        "choose p -> (: binary);",
        "choose p(x: i64,,) -> (y: binary) { x = 1 }",
        "choose p(x -> y,): binary { x = 1 }",
        "choose p -> (y:);",
        "choose p -> (y: binary)",
        "require p(x: i64) { x >= }",
        "minimize p { x for x where ",
        "define p(x: i64) { @() }",
        "define p(x: i64) { @(table)(id: x) }",
        "define p(x: i64) { @(\"table\")(id: x) }",
        "define p(x: i64) { @\"table\"(x: i64) }",
        "define p(x: i64) { @\"table\"(x,,) }",
        "define p(x: i64) { @\"table\"(x }",
        "define p(x: i64) { @\"table\"(x) } trailing",
    }) |source| {
        var p = try Parse.init(std.testing.allocator, source);
        defer p.deinit();
        try std.testing.expectError(error.ParseError, p.parseRoot());
        try std.testing.expectEqual(@as(usize, 0), p.scratch.items.len);
    }
}

test "trailing commas close delimited lists" {
    for ([_][:0]const u8{
        "use a::{p, q,};",
        "define p(x: i64,) { q(x, 1,) }",
        "define p(\n    x: i64,\n    y: i64,\n) { @\"table\"(x, y,) }",
        "choose p(x: i64,) -> (y: binary,) { q(x,) }",
        "expect pairs { forall (a, b,) in pairs { (a, b,) in allowed } }",
        "output result { for (o, s,) in steps { key: (o, s,) as Op, } }",
    }) |source| {
        var tree = try Ast.parse(std.testing.allocator, source);
        defer tree.deinit(std.testing.allocator);
        try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    }
}

fn checkAllocationFailures(gpa: Allocator, source: [:0]const u8) !void {
    var tree = try Ast.parse(gpa, source);
    defer tree.deinit(gpa);
}

test "headless definitions hold literal rows" {
    var tree = try Ast.parse(std.testing.allocator, "define p { (1, \"a\"); (-2, \"b\"); } define q { 1; -2 } define r { 0..3 }");
    defer tree.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    const decls = tree.rootDecls();
    for (decls, [_]usize{ 2, 2, 1 }) |decl, rows| {
        const def = tree.fullDefinition(decl).?;
        try std.testing.expect(def.headless);
        try std.testing.expectEqual(@as(usize, 0), def.parameters.len);
        try std.testing.expectEqual(Node.Tag.rows, tree.nodeTag(def.body.?));
        try std.testing.expectEqual(rows, tree.listItems(def.body.?).?.len);
    }
    try std.testing.expectEqual(Node.Tag.range, tree.nodeTag(tree.listItems(tree.fullDefinition(decls[2]).?.body.?).?[0]));
    for ([_]struct { source: [:0]const u8, tag: Ast.Error.Tag }{
        .{ .source = "define p {}", .tag = .empty_rows },
        .{ .source = "choose p(x: i64) -> (v: continuous) { (1, 2) }", .tag = .rows_need_headless },
        .{ .source = "define p { x }", .tag = .expected_literal },
        .{ .source = "define p { (1, }", .tag = .expected_literal },
        .{ .source = "define p { (1, 2) (3, 4) }", .tag = .expected_token },
        // Rows are the body of a definition or a change only.
        .{ .source = "require r { 1; 2 }", .tag = .expected_token },
        .{ .source = "expect e { (1, 2) }", .tag = .expected_token },
        .{ .source = "define p(key x: i64) { x = 1 }", .tag = .expected_token },
        .{ .source = "insert p(key ..) { true = true }", .tag = .expected_token },
    }) |case| {
        var bad = try Ast.parse(std.testing.allocator, case.source);
        defer bad.deinit(std.testing.allocator);
        try std.testing.expectEqual(case.tag, bad.errors.items[0].tag);
    }
    // A predicate may still start with a literal or a parenthesis, and a
    // tuple's cast starts one too.
    var predicate = try Ast.parse(std.testing.allocator, "define p(x: i64) { 1 = x } define q(x: i64) { (1 = x) } update q(x: i64) { (\"a\", 1) as E = x }");
    defer predicate.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 0), predicate.errors.items.len);
}

test "a module of one name and `;` is a file" {
    var tree = try Ast.parse(std.testing.allocator, "module data; module a { module b; define p { 1 } }");
    defer tree.deinit(std.testing.allocator);
    try std.testing.expectEqual(@as(usize, 0), tree.errors.items.len);
    const decls = tree.rootDecls();
    try std.testing.expectEqual(Node.Tag.file_module, tree.nodeTag(decls[0]));
    try std.testing.expectEqualStrings("module data;", tree.getNodeSource(decls[0]));
    for ([_]struct { source: [:0]const u8, tag: Ast.Error.Tag }{
        .{ .source = "module a::b;", .tag = .file_module_qualified },
    }) |case| {
        var bad = try Ast.parse(std.testing.allocator, case.source);
        defer bad.deinit(std.testing.allocator);
        try std.testing.expectEqual(case.tag, bad.errors.items[0].tag);
    }
}

test "allocation failure cleanup on success and syntax error" {
    // In release builds the testing allocator grows a slice in place on one
    // run and not on the next, which changes the allocation count that
    // `checkAllAllocationFailures` compares across runs: grow by allocating.
    var vtable = std.testing.allocator.vtable.*;
    vtable.resize = Allocator.noResize;
    vtable.remap = Allocator.noRemap;
    const gpa: Allocator = .{ .ptr = std.testing.allocator.ptr, .vtable = &vtable };
    try std.testing.checkAllAllocationFailures(gpa, checkAllocationFailures, .{
        "module app::data { use std::math::{sqrt,exp}; define p(x: i64) { x = 1 } } use app::data;",
    });
    try std.testing.checkAllAllocationFailures(gpa, checkAllocationFailures, .{
        "define a::b(x: i64,y: i64) { (x = 1 and y = 2) or (x = 3 and y = 4) } define p(x: i64) { exists y {a::b(x,y) and not x = 0} }",
    });
    try std.testing.checkAllAllocationFailures(gpa, checkAllocationFailures, .{
        "define p(x: i64) { exists y {a(x) and } }",
    });
}
