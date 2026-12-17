//! A query shell's definitions. Keep source rather than evaluated rows:
//! dependent definitions are checked on edit and evaluated only on demand.
const Scope = @This();
const std = @import("std");
const Ast = @import("../language/Ast.zig");
const Tokenizer = @import("../language/Tokenizer.zig");
const query = @import("../query.zig");
const Text = []const u8;
const Allocator = std.mem.Allocator;
const eql = std.mem.eql;

const Declaration = struct {
    name: Text,
    text: Text,
    table: bool,
};

// Names and text borrow the editor's session history. The list itself is
// reused across edits; proposed replacements live in submission scratch.
items: std.ArrayList(Declaration) = .empty,

pub fn find(self: Scope, name: Text) ?Declaration {
    if (name.len == 0) return null;
    for (self.items.items) |decl| if (eql(u8, name, decl.name)) return decl;
    return null;
}

fn source(a: Allocator, declarations: []const Declaration, tail: Text) !Text {
    var buf: std.Io.Writer.Allocating = .init(a);
    for (declarations) |decl| {
        try buf.writer.writeAll(decl.text);
        try buf.writer.writeByte('\n');
    }
    try buf.writer.writeAll(tail);
    return buf.written();
}

pub fn show(self: Scope, out: *std.Io.Writer, name: ?Text) !void {
    if (self.items.items.len == 0) try out.writeAll("No session definitions.\n");
    for (self.items.items) |decl| {
        if (name) |filter| if (!eql(u8, decl.name, filter)) continue;
        try out.print("{s}\n", .{decl.text});
    }
}

pub const Input = enum { empty, definitions, program, name, projection, value };

/// Both the shell and command line accept the same shorthand.
pub fn classify(input: [:0]const u8) Input {
    var lexer = Tokenizer.init(input);
    return switch (lexer.next().tag) {
        .eof => .empty,
        .keyword_define, .keyword_use, .keyword_let, .keyword_function, .keyword_module, .keyword_entity => .definitions,
        .keyword_output, .keyword_choose, .keyword_require, .keyword_minimize, .keyword_maximize, .keyword_expect, .keyword_insert, .keyword_remove, .keyword_update => .program,
        .keyword_for => .projection,
        .identifier => if (query.nameable(input)) .name else .value,
        else => .value,
    };
}

pub fn submit(self: *Scope, arena: Allocator, a: Allocator, explorer: query.Explorer, text: Text) !void {
    const input = try a.dupeSentinel(u8, text, 0);
    const kind = classify(input);
    switch (kind) {
        .empty => return,
        .definitions => {
            const tree = try Ast.parse(a, input);
            if (tree.errors.items.len == 0) {
                for (tree.nodes.items(.tag)) |tag| {
                    if (tag == .output_decl) break;
                } else return self.edit(arena, a, explorer, text, &tree);
            }
        },
        .program => {},
        else => {
            const local = self.find(text);
            if (kind == .name and local == null and
                (query.resolve(explorer.relations, text) != null or self.items.items.len == 0))
            {
                _ = try explorer.submit(a, .{ .show = &.{text} }, "");
            } else {
                _ = try explorer.read(a, try source(a, self.items.items, ""), text, if (kind == .projection) .projection else if (local != null and local.?.table) .table else .value);
            }
            return;
        },
    }
    // Explicit output programs are one-shot, even if they include helpers.
    _ = try explorer.submit(a, .query, try source(a, self.items.items, text));
}

fn edit(self: *Scope, arena: Allocator, a: Allocator, explorer: query.Explorer, text: Text, tree: *const Ast) !void {
    const nodes = tree.rootDecls();
    const incoming = try a.alloc(Declaration, nodes.len);
    for (nodes, incoming) |id, *entry| {
        const name = switch (tree.nodeTag(id)) {
            .definition, .entity_decl => tree.nodeData(id).definition.name,
            .module_decl => tree.nodeData(id).module_decl.name,
            .use_decl => 0,
            else => {
                _ = try explorer.submit(a, .query, try source(a, self.items.items, text));
                return;
            },
        };
        const loc = tree.nodeLocation(id);
        const key = tree.nodeLocation(name);
        const keyword = tree.tokenTag(tree.nodeMainToken(id));
        entry.* = .{
            .name = if (name == 0) "" else text[key.start..key.end],
            .text = text[loc.start..loc.end],
            .table = keyword == .keyword_define or keyword == .keyword_entity,
        };
    }
    // Replace all old rules of a name together, preserving multiple rules
    // supplied in a single submission. Don't discard a working definition
    // when the replacement breaks another definition.
    var candidate: std.ArrayList(Declaration) = .empty;
    try candidate.ensureTotalCapacity(a, self.items.items.len + incoming.len);
    old: for (self.items.items) |decl| {
        for (incoming) |next| {
            if (decl.name.len != 0 and eql(u8, decl.name, next.name)) continue :old;
            if (eql(u8, decl.text, next.text)) continue :old;
        }
        candidate.appendAssumeCapacity(decl);
    }
    candidate.appendSliceAssumeCapacity(incoming);
    if (!try explorer.check(a, try source(a, candidate.items, ""))) return;
    try self.items.ensureTotalCapacity(arena, candidate.items.len);
    self.items.clearRetainingCapacity();
    self.items.appendSliceAssumeCapacity(candidate.items);
    for (incoming) |entry| {
        if (entry.name.len == 0) try explorer.out.writeAll("Imported.\n") else try explorer.out.print("Defined {s}.\n", .{entry.name});
    }
}
