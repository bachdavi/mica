//! Ship the example names and their source together. Selecting a model in
//! the editor needs no network access after the page has loaded.
const std = @import("std");

pub fn main(init: std.process.Init) !void {
    const a = init.arena.allocator();
    const args = try init.minimal.args.toSlice(a);
    const dir = std.Io.Dir.cwd();
    var out: std.Io.Writer.Allocating = .init(a);
    try out.writer.writeAll("export default {\n");
    var i: usize = 2;
    while (i < args.len) : (i += 2) {
        const source = try dir.readFileAlloc(init.io, args[i + 1], a, .unlimited);
        try std.json.Stringify.value(args[i], .{}, &out.writer);
        try out.writer.writeAll(": ");
        try std.json.Stringify.value(source, .{}, &out.writer);
        try out.writer.writeAll(",\n");
    }
    try out.writer.writeAll("};\n");
    try dir.writeFile(init.io, .{ .sub_path = args[1], .data = out.written() });
}
