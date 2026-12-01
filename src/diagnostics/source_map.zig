//! Where each declaration of a run's model is defined: file, line, column,
//! definition text, and parameter names, as one JSON document per declaration.
//! Saved with every run so explanations can quote the model.
//!
//! Lifetimes: `entries` allocates every string and the slice in `a`.
const std = @import("std");
const Air = @import("../language/Air.zig");
const Ast = @import("../language/Ast.zig");
const SourceSet = @import("SourceSet.zig");

/// The analyzed model behind a run. With `files`, excerpts name the original
/// file and line of each definition instead of `path`.
pub const Source = struct { path: []const u8, tree: *const Ast, air: *const Air, files: ?*const SourceSet = null };

pub const Entry = struct { declaration: Air.RelationId, json: []const u8 };

pub fn entries(a: std.mem.Allocator, source: Source) ![]const Entry {
    var result: std.ArrayList(Entry) = .empty;
    for (source.air.definitions) |definition| {
        const loc = source.air.instructions[definition.body].location;
        for (source.tree.nodes.items(.data), source.tree.nodes.items(.main_token)) |data, token| {
            if (data != .definition) continue;
            const start = source.tree.tokens.items[token].loc.start;
            const end = source.tree.tokens.items[data.definition.end].loc.end;
            if (loc.start < start or loc.start >= end) continue;
            var file = source.path;
            var line: usize = 1;
            var column: usize = 1;
            if (source.files) |files| {
                const at = files.position(start);
                file = at.path;
                line = at.line;
                column = at.column;
            } else for (source.tree.source[0..start]) |ch| {
                if (ch == '\n') {
                    line += 1;
                    column = 1;
                } else column += 1;
            }
            const names = try a.alloc([]const u8, definition.parameters.len);
            for (definition.parameters, names) |ref, *name| name.* = switch (source.air.instructions[ref].data) {
                .arg => |v| v,
                else => "",
            };
            var json: std.Io.Writer.Allocating = .init(a);
            try std.json.Stringify.value(.{ .file = file, .line = line, .column = column, .text = source.tree.source[start..end], .parameters = names }, .{}, &json.writer);
            try result.append(a, .{ .declaration = definition.relation, .json = json.written() });
            break;
        }
    }
    return result.items;
}
