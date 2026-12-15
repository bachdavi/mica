//! Logical bytes backed by an ordered directory of physical blocks.
//! The file and directory are borrowed. Standalone files use a flat range.
const std = @import("std");
const BlockSource = @This();

pub const block_size = 64 * 1024;
pub const Block = struct { offset: usize, length: usize };

file: std.Io.File,
io: std.Io,
length: usize,
storage: union(enum) { flat: usize, blocks: []const Block },

pub const ReadError = std.Io.File.ReadPositionalError || error{InvalidPackedRelation};

/// The catalog validates block lengths and offsets once when opened.
/// Combine adjacent blocks, reading only the requested byte range.
pub fn read(source: BlockSource, bytes: []u8, offset: usize) ReadError!void {
    if (offset > source.length or bytes.len > source.length - offset) return error.InvalidPackedRelation;
    var done: usize = 0;
    while (done < bytes.len) {
        const logical = offset + done;
        // Stay below the per-call I/O limit even for very large columns.
        const limit = @min(bytes.len - done, 16 * 1024 * 1024);
        var count = limit;
        const physical = switch (source.storage) {
            .flat => |base| std.math.add(usize, base, logical) catch return error.InvalidPackedRelation,
            .blocks => |blocks| blk: {
                const i = logical / block_size;
                const within = logical % block_size;
                const start = blocks[i].offset + within;
                count = @min(limit, blocks[i].length - within);
                var next = i + 1;
                while (count < limit and blocks[next].offset == start + count) : (next += 1) {
                    count += @min(limit - count, blocks[next].length);
                }
                break :blk start;
            },
        };
        if (try source.file.readPositionalAll(source.io, bytes[done..][0..count], physical) != count) return error.InvalidPackedRelation;
        done += count;
    }
}
