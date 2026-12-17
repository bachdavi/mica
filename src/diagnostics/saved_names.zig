//! Look up declarations in the saved source, including requirements with no
//! instances. A short name is only a hint, never an implicit import.
const std = @import("std");
const Ast = @import("../language/Ast.zig");
const Air = @import("../language/Air.zig");
const Allocator = std.mem.Allocator;
const Text = []const u8;
const eql = std.mem.eql;

pub const Decl = struct { id: Ast.Node.Index, prefix: Text };

const Match = enum { qualified, local, all };

pub fn find(a: Allocator, tree: *const Ast, name: Text, by: Match) ![]const Decl {
    var found: std.ArrayList(Decl) = .empty;
    try collect(a, tree, tree.rootDecls(), "", name, by, &found);
    return found.items;
}

fn collect(a: Allocator, tree: *const Ast, decls: []const Ast.Node.Index, prefix: Text, name: Text, by: Match, found: *std.ArrayList(Decl)) !void {
    for (decls) |id| switch (tree.nodeTag(id)) {
        .module_decl => {
            const m = tree.nodeData(id).module_decl;
            const child = try std.mem.concat(a, u8, &.{ prefix, tree.getNodeSource(m.name), "::" });
            if (by != .qualified or std.mem.startsWith(u8, name, child))
                try collect(a, tree, tree.span(m.declarations), child, name, by, found);
        },
        .definition, .entity_decl, .choose_decl, .require_decl, .expect_decl, .minimize_decl, .maximize_decl, .output_decl => {
            const local = tree.getNodeSource(tree.nodeData(id).definition.name);
            if (by == .all or eql(u8, local, if (by == .qualified) name[prefix.len..] else name))
                try found.append(a, .{ .id = id, .prefix = prefix });
        },
        else => {},
    };
}

pub const Context = enum { explain, table, expression };

/// Only refine failed lookups. Lexical bindings and imports always take
/// precedence, and a suggestion never changes what the compiler executes.
pub fn contextualize(a: Allocator, tree: *const Ast, original: Air.Diagnostic, context: Context) !Air.Diagnostic {
    const name = original.unresolved_name orelse return original;
    if (original.help != null) return original;
    const help = try hint(a, tree, name, context);
    if (help == null and context != .explain) return original;
    var d = original;
    d.message = try std.fmt.allocPrint(a, "'{s}' is not in scope here", .{name});
    d.help = help orelse "check the module path with `mica query --list`";
    return d;
}

/// Multiple rules of the same relation produce just one suggestion.
pub fn hint(a: Allocator, tree: *const Ast, written: Text, context: Context) !?Text {
    const name = std.mem.cutPrefix(u8, written, "model::") orelse written;
    if (std.mem.startsWith(u8, name, "solution::")) return null;
    const local = if (std.mem.lastIndexOf(u8, name, "::")) |i| name[i + 2 ..] else name;
    const exact = try find(a, tree, name, .qualified);
    const found = if (exact.len != 0) exact else try find(a, tree, local, .local);
    var out: std.Io.Writer.Allocating = .init(a);
    const w = &out.writer;
    var count: usize = 0;
    candidates: for (found, 0..) |decl, i| {
        for (found[0..i]) |prev| if (eql(u8, prev.prefix, decl.prefix)) continue :candidates;
        const full = try std.mem.concat(a, u8, &.{ decl.prefix, local });
        const tag = tree.nodeTag(decl.id);
        const keyword = tree.tokenTag(tree.nodeMainToken(decl.id));
        const function = keyword == .keyword_function;
        if (tag != .require_decl and tag != .expect_decl and !function and eql(u8, written, full) and context != .expression) continue;
        if (count == 5) {
            try w.writeAll("\n  More matches: `mica query --list`.");
            break;
        }
        if (count != 0) try w.writeAll("\n  ");
        count += 1;
        const kind: Text = switch (tag) {
            .require_decl => "requirement",
            .expect_decl => "expectation",
            .choose_decl => "decision",
            .minimize_decl, .maximize_decl => "objective",
            .output_decl => "output",
            .entity_decl => "entity",
            else => if (function) "function" else if (keyword == .keyword_let) "constant" else "relation",
        };
        try w.print("{s} `{s}`", .{ kind, full });
        if (tag == .require_decl) {
            try w.print(": use `mica explain {s}` or `mica query solution::{s}::status`", .{ full, full });
        } else if (tag == .expect_decl) {
            try w.print(": use `mica explain {s}`", .{full});
        } else if (function) {
            try w.print(": call `{s}{s}(...)` with its arguments", .{ if (context == .explain) "" else "model::", full });
        } else switch (context) {
            .expression => try w.print(": use `model::{s}` in the query", .{full}),
            .table => try w.print(": use `mica query {s}`", .{full}),
            .explain => try w.print(": use `{s}` in the target", .{full}),
        }
    }
    return if (count == 0) null else out.written();
}
