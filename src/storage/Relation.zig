//! In-memory relation backed by contiguous typed columns. String cells reference
//! a relation-owned dictionary, so repeated text is stored only once.
//!
//! Append into an unordered batch, then call sortAndDeduplicate to establish
//! lexicographic tuple order and set semantics. No per-cell tags or allocations
//! are stored. All columns always have row_count elements, even on failure.
//!
//! Views and row IDs are invalidated by mutation (including failed allocations
//! that grow a column's capacity). Batch inputs must not alias this relation.
//! Execution operators own selection vectors and join indexes; stable/delta
//! relations can each use this storage independently.
const std = @import("std");
const BlockSource = @import("BlockSource.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Relation = @This();
const profile = @import("../diagnostics/profile.zig");
const progress = @import("../diagnostics/progress.zig");
const types = @import("../types.zig");
const snaptest = @import("../testing/snaptest.zig");
pub const StringTable = @import("StringTable.zig");
pub const StringIndex = StringTable.StringIndex;
pub const Type = types.Type;
pub const Value = types.Value;

schema: []const Type,
columns: []Column,
row_count: usize = 0,
sorted_unique: bool = true,
strings: StringTable = .{},
frozen_buffer: ?PackedBuffer = null,
owns_packed: bool = false,

/// Local snapshot layout. All addresses inside the bytes are offsets. Saved
/// runs persist it, so a layout change must bump `run_results.format_version`.
/// Fixed-width and aligned the same on every target (wasm32 included): the
/// header and column offsets are u64, and cells align to their size.
const Header = extern struct {
    rows: u64,
    columns: u64,
    strings_offset: u64,
    strings_len: u64,

    /// The fields as `usize`, or `InvalidPackedRelation` where one does not
    /// fit (on a 32-bit target).
    fn native(h: Header) Error!struct { rows: usize, columns: usize, strings_offset: usize, strings_len: usize } {
        return .{
            .rows = std.math.cast(usize, h.rows) orelse return error.InvalidPackedRelation,
            .columns = std.math.cast(usize, h.columns) orelse return error.InvalidPackedRelation,
            .strings_offset = std.math.cast(usize, h.strings_offset) orelse return error.InvalidPackedRelation,
            .strings_len = std.math.cast(usize, h.strings_len) orelse return error.InvalidPackedRelation,
        };
    }
};
pub const packed_alignment = 16;
comptime {
    assert(packed_alignment >= @alignOf(Header) and packed_alignment >= @alignOf(u128) and packed_alignment >= @alignOf(f64));
}
pub const PackedBuffer = std.array_list.Aligned(u8, .fromByteUnits(packed_alignment));

/// File, schema and block directory are borrowed from the snapshot.
pub const DiskSource = struct {
    bytes: BlockSource,
    schema: []const Type,
    rows: usize,

    pub fn load(source: DiskSource, gpa: Allocator) DiskIterator.ReadError!Relation {
        var result = try readPacked(gpa, source.bytes);
        errdefer result.deinit(gpa);
        if (result.row_count != source.rows or !std.mem.eql(Type, source.schema, result.schema)) return error.InvalidPackedRelation;
        return result;
    }

    pub fn scan(source: DiskSource, gpa: Allocator, batch: usize, options: DiskIterator.BufferOptions) DiskIterator.ReadError!DiskIterator {
        var it = try DiskIterator.initSource(gpa, source.bytes, batch, options);
        errdefer it.deinit();
        if (it.rows != source.rows or !std.mem.eql(Type, source.schema, it.buffers.schema)) return error.InvalidPackedRelation;
        return it;
    }
};

pub const Error = Allocator.Error || error{
    StringTableTooLarge,
    ArityMismatch,
    TypeMismatch,
    LengthMismatch,
    InvalidString,
    NonFiniteFloat,
    NotSorted,
    TooManyRows,
    InvalidPackedRelation,
    /// A column type analysis could not resolve; it has no physical layout.
    UnresolvedType,
};

/// Borrowed string handle. Materialized relations intern text into their own
/// dictionary; batch handles borrow from the input relation or immutable plan.
/// The explicit length preserves embedded NULs and supports variable lengths.
pub const String = struct {
    text: []const u8,

    pub fn init(text: []const u8) error{InvalidString}!String {
        try validateString(text);
        return .{ .text = text };
    }

    pub fn slice(text: *const String) []const u8 {
        return text.text;
    }
};

/// Field names match `Type` tags (except `unknown`, which has no layout).
const Column = union(enum) {
    u8: std.ArrayList(u8),
    u32: std.ArrayList(u32),
    u64: std.ArrayList(u64),
    u128: std.ArrayList(u128),
    i32: std.ArrayList(i32),
    i64: std.ArrayList(i64),
    f32: std.ArrayList(f32),
    f64: std.ArrayList(f64),
    string: std.ArrayList(StringIndex),
    bool: std.ArrayList(bool),

    fn init(ty: Type) Column {
        return switch (ty) {
            .unknown => unreachable,
            inline else => |t| @unionInit(Column, @tagName(t), .empty),
        };
    }

    /// The stored element type of a column of `ty`.
    fn Cell(comptime ty: Type) type {
        return @typeInfo(@FieldType(@FieldType(Column, @tagName(ty)), "items")).pointer.child;
    }

    fn deinit(col: *Column, gpa: Allocator) void {
        switch (col.*) {
            inline else => |*values| values.deinit(gpa),
        }
    }
};

pub const ColumnSlice = union(enum) {
    u8: []const u8,
    u32: []const u32,
    u64: []const u64,
    u128: []const u128,
    i32: []const i32,
    i64: []const i64,
    f32: []const f32,
    f64: []const f64,
    string: []const String,
    string_ids: struct { ids: []const StringIndex, table: *const StringTable },
    bool: []const bool,

    pub fn len(col: ColumnSlice) usize {
        return switch (col) {
            .string_ids => |encoded| encoded.ids.len,
            inline else => |items| items.len,
        };
    }

    pub fn columnType(col: ColumnSlice) Type {
        return switch (col) {
            .string_ids => .string,
            inline else => |_, tag| @field(Type, @tagName(tag)),
        };
    }

    pub fn stringAt(col: ColumnSlice, row: usize) []const u8 {
        return switch (col) {
            .string => |items| items[row].slice(),
            .string_ids => |encoded| encoded.table.get(encoded.ids[row]),
            else => unreachable,
        };
    }

    pub fn slice(col: ColumnSlice, start: usize, end: usize) ColumnSlice {
        return switch (col) {
            .string_ids => |encoded| .{ .string_ids = .{ .ids = encoded.ids[start..end], .table = encoded.table } },
            inline else => |items, tag| @unionInit(ColumnSlice, @tagName(tag), items[start..end]),
        };
    }
};

/// A borrowed, row-aligned view. Explicit length also supports zero-column
/// relations (the empty tuple), useful for scalar predicates and projections.
pub const Batch = struct {
    columns: []const ColumnSlice,
    row_count: usize,
};

/// Allocation-free scan cursor. The caller owns the column descriptor buffer.
/// A returned batch is valid until the next next/reset call. The relation and
/// descriptor buffer must outlive the cursor, and the relation must not be
/// mutated during the scan. Multiple cursors need separate buffers.
pub const Iterator = struct {
    relation: *const Relation,
    descriptors: []ColumnSlice,
    batch_size: usize,
    position: usize = 0,

    pub fn next(it: *Iterator) ?Batch {
        if (it.position == it.relation.row_count) return null;
        const end = it.position + @min(it.batch_size, it.relation.row_count - it.position);
        const batch = it.relation.view(it.position, end, it.descriptors);
        it.position = end;
        return batch;
    }

    pub fn reset(it: *Iterator) void {
        it.position = 0;
    }
};

/// Scans physical row order; finalize writes first if sorted/set output is
/// required. No allocator or per-batch allocation is needed.
pub fn iterator(relation: *const Relation, batch_size: usize, descriptors: []ColumnSlice) error{ InvalidBatchSize, ArityMismatch }!Iterator {
    if (batch_size == 0) return error.InvalidBatchSize;
    if (descriptors.len != relation.schema.len) return error.ArityMismatch;
    return .{ .relation = relation, .batch_size = batch_size, .descriptors = descriptors };
}

/// Copies the scalar column schema.
pub fn init(gpa: Allocator, schema: []const Type) Error!Relation {
    for (schema) |ty| if (ty == .unknown) return error.UnresolvedType;
    const owned = try gpa.dupe(Type, schema);
    errdefer gpa.free(owned);
    const columns = try gpa.alloc(Column, schema.len);
    for (schema, columns) |ty, *col| col.* = Column.init(ty);
    return .{ .schema = owned, .columns = columns };
}

fn addSize(a: usize, b: usize) Error!usize {
    return std.math.add(usize, a, b) catch error.InvalidPackedRelation;
}

fn alignSize(size: usize, alignment: usize) Error!usize {
    return (try addSize(size, alignment - 1)) & ~(alignment - 1);
}

fn cellSize(ty: Type) usize {
    return switch (ty) {
        .unknown => unreachable,
        inline else => |t| @sizeOf(Column.Cell(t)),
    };
}

/// A cell's size, which is a power of two at least its alignment on every
/// target, unlike `@alignOf` (u128 aligns to 8 on wasm32).
fn cellAlignment(ty: Type) usize {
    return switch (ty) {
        .unknown => unreachable,
        inline else => |t| comptime blk: {
            const T = Column.Cell(t);
            assert(std.math.isPowerOfTwo(@sizeOf(T)) and @sizeOf(T) >= @alignOf(T) and @sizeOf(T) <= packed_alignment);
            break :blk @sizeOf(T);
        },
    };
}

fn offsetStart(count: usize) Error!usize {
    return alignSize(try addSize(@sizeOf(Header), count), @alignOf(u64));
}

fn dataStart(count: usize) Error!usize {
    return addSize(try offsetStart(count), std.math.mul(usize, count, @sizeOf(u64)) catch return error.InvalidPackedRelation);
}

fn header(bytes: []align(packed_alignment) const u8) *const Header {
    return @ptrCast(bytes.ptr);
}

fn offsets(bytes: []align(packed_alignment) const u8, count: usize) []const u64 {
    const start = offsetStart(count) catch unreachable;
    const ptr: [*]const u64 = @ptrCast(@alignCast(bytes.ptr + start));
    return ptr[0..count];
}

/// Borrowed raw bytes, suitable for a direct local file write. A cleared frozen
/// relation must be frozen again before obtaining its updated snapshot.
pub fn packedBytes(relation: *const Relation) ?[]align(packed_alignment) const u8 {
    const buffer = relation.frozen_buffer orelse return null;
    if (header(buffer.items).rows != relation.row_count) return null;
    return buffer.items;
}

/// Compact a sorted builder into one aligned allocation. On failure the builder
/// is unchanged. Runtime column descriptors and schema stay outside the bytes.
pub fn freeze(relation: *Relation, gpa: Allocator) Error!void {
    if (relation.packedBytes() != null) return;
    if (!relation.sorted_unique) return error.NotSorted;
    var size = try dataStart(relation.schema.len);
    for (relation.schema) |ty| {
        size = try alignSize(size, cellAlignment(ty));
        size = try addSize(size, std.math.mul(usize, relation.row_count, cellSize(ty)) catch return error.InvalidPackedRelation);
    }
    const strings_offset = size;
    size = try addSize(size, relation.strings.buffer.items.len);
    var buffer: PackedBuffer = .empty;
    errdefer buffer.deinit(gpa);
    try buffer.ensureTotalCapacityPrecise(gpa, size);
    try buffer.resize(gpa, size);
    @memset(buffer.items, 0);
    const h: *Header = @ptrCast(buffer.items.ptr);
    h.* = .{ .rows = relation.row_count, .columns = relation.schema.len, .strings_offset = strings_offset, .strings_len = relation.strings.buffer.items.len };
    const column_offsets = @constCast(offsets(buffer.items, relation.schema.len));
    var position = try dataStart(relation.schema.len);
    for (relation.schema, relation.columns, column_offsets, 0..) |ty, col, *off, i| {
        buffer.items[@sizeOf(Header) + i] = @backingInt(ty);
        position = try alignSize(position, cellAlignment(ty));
        off.* = position;
        switch (col) {
            inline else => |values| {
                const bytes = std.mem.sliceAsBytes(values.items);
                @memcpy(buffer.items[position..][0..bytes.len], bytes);
                position += bytes.len;
            },
        }
    }
    @memcpy(buffer.items[strings_offset..], relation.strings.buffer.items);
    var frozen = try wrapPacked(gpa, buffer.items, false);
    frozen.frozen_buffer = buffer;
    frozen.owns_packed = true;
    relation.deinit(gpa);
    relation.* = frozen;
}

/// Copy bytes from a file/read buffer into aligned owned storage, then validate
/// cells. Sort order is not checked: the bytes must come from `freeze`.
pub fn fromPacked(gpa: Allocator, bytes: []const u8) Error!Relation {
    var buffer: PackedBuffer = .empty;
    errdefer buffer.deinit(gpa);
    try buffer.appendSlice(gpa, bytes);
    var result = try wrapPacked(gpa, buffer.items, true);
    result.frozen_buffer = buffer;
    result.owns_packed = true;
    return result;
}

/// Read `length` bytes at `offset` into owned storage. Like `DiskIterator`, only
/// the layout is checked: the bytes must be a `freeze` snapshot, e.g. written by
/// `writeFile` / `DatabaseFile.write`.
pub fn readTrusted(gpa: Allocator, file: std.Io.File, io: std.Io, offset: usize, length: usize) DiskIterator.ReadError!Relation {
    return readPacked(gpa, .{ .file = file, .io = io, .storage = .{ .flat = offset }, .length = length });
}

fn readPacked(gpa: Allocator, source: BlockSource) DiskIterator.ReadError!Relation {
    var buffer: PackedBuffer = .empty;
    errdefer buffer.deinit(gpa);
    try buffer.ensureTotalCapacityPrecise(gpa, source.length);
    try buffer.resize(gpa, source.length);
    try source.read(buffer.items, 0);
    var result = try wrapPacked(gpa, buffer.items, false);
    result.frozen_buffer = buffer;
    result.owns_packed = true;
    return result;
}

/// Zero-copy view of aligned bytes (e.g. an mmap). Caller retains ownership and
/// must keep them alive until deinit or mutation. Mutation first makes a builder.
pub fn borrowPacked(gpa: Allocator, bytes: []align(packed_alignment) const u8) Error!Relation {
    return wrapPacked(gpa, bytes, true);
}

/// Write a finalized snapshot directly. The destination must be a new/truncated file.
pub fn writeFile(relation: *const Relation, file: std.Io.File, io: std.Io) (std.Io.File.WritePositionalError || error{NotFrozen})!void {
    const bytes = relation.packedBytes() orelse return error.NotFrozen;
    try file.writePositionalAll(io, bytes, 0);
}

/// File-backed batches. A cursor holds column slices and the relation's
/// dictionary independently of physical block boundaries. The file and catalog
/// are borrowed until deinit. A returned batch lasts until the next call.
///
/// Trusts cell contents: the file must have been written by `writeFile` /
/// `DatabaseFile.write`. Only the header and column layout are checked; cells
/// (bools, floats, string indexes) are not validated per scan. Use `fromPacked`
/// for untrusted bytes.
pub const DiskIterator = struct {
    gpa: Allocator,
    source: BlockSource,
    buffers: Relation,
    column_offsets: []usize,
    descriptors: []ColumnSlice,
    rows: usize,
    batch_size: usize,
    position: usize = 0,
    buffer_rows: usize,
    buffer_start: usize = 0,
    buffer_end: usize = 0,
    /// Logical column read requests, excluding metadata/dictionary reads.
    column_reads: usize = 0,

    pub const BufferOptions = struct {
        /// Set to the widest cell size for sparse point reads.
        column_bytes: usize = 1024 * 1024,
        total_bytes: usize = 8 * 1024 * 1024,
    };

    fn readCapacity(schema: []const Type, options: BufferOptions) usize {
        var width: usize = 0;
        var widest: usize = 1;
        for (schema) |ty| {
            width += cellSize(ty);
            widest = @max(widest, cellSize(ty));
        }
        // One row is the minimum even if the schema exceeds the byte budget.
        return @max(1, @min(options.column_bytes / widest, options.total_bytes / @max(width, 1)));
    }

    pub const ReadError = Error || std.Io.File.ReadPositionalError || std.Io.File.StatError || error{InvalidBatchSize};

    pub fn init(gpa: Allocator, file: std.Io.File, io: std.Io, batch_size: usize) ReadError!DiskIterator {
        return initAt(gpa, file, io, batch_size, 0, @intCast((try file.stat(io)).size));
    }

    pub const Metadata = struct {
        schema: []Type,
        column_offsets: []usize,
        rows: usize,
        strings_offset: usize,
        strings_len: usize,

        pub fn deinit(meta: Metadata, gpa: Allocator) void {
            gpa.free(meta.schema);
            gpa.free(meta.column_offsets);
        }
    };

    fn readMetadata(gpa: Allocator, source: BlockSource) ReadError!Metadata {
        var stored: Header = undefined;
        try source.read(std.mem.asBytes(&stored), 0);
        const h = try stored.native();
        const file_size = source.length;
        const metadata_size = try dataStart(h.columns);
        if (metadata_size > file_size or h.strings_len > std.math.maxInt(u32)) return error.InvalidPackedRelation;
        var metadata: PackedBuffer = .empty;
        defer metadata.deinit(gpa);
        try metadata.resize(gpa, metadata_size);
        try source.read(metadata.items, 0);
        const schema = try gpa.alloc(Type, h.columns);
        errdefer gpa.free(schema);
        const column_offsets = try gpa.alloc(usize, h.columns);
        errdefer gpa.free(column_offsets);
        for (column_offsets, offsets(metadata.items, h.columns)) |*off, stored_offset| off.* = std.math.cast(usize, stored_offset) orelse return error.InvalidPackedRelation;
        var position = metadata_size;
        for (schema, column_offsets, 0..) |*ty, off, i| {
            const tag = metadata.items[@sizeOf(Header) + i];
            if (tag >= @typeInfo(Type).@"enum".field_names.len or tag == @backingInt(Type.unknown)) return error.InvalidPackedRelation;
            ty.* = @fromBackingInt(@intCast(tag));
            position = try alignSize(position, cellAlignment(ty.*));
            if (position != off) return error.InvalidPackedRelation;
            position = try addSize(position, std.math.mul(usize, h.rows, cellSize(ty.*)) catch return error.InvalidPackedRelation);
        }
        if (position != h.strings_offset or try addSize(position, h.strings_len) != file_size) return error.InvalidPackedRelation;
        return .{ .schema = schema, .column_offsets = column_offsets, .rows = h.rows, .strings_offset = h.strings_offset, .strings_len = h.strings_len };
    }

    pub fn initAt(gpa: Allocator, file: std.Io.File, io: std.Io, batch_size: usize, base: usize, length: usize) ReadError!DiskIterator {
        return initAtWithOptions(gpa, file, io, batch_size, base, length, .{});
    }

    pub fn initAtWithOptions(gpa: Allocator, file: std.Io.File, io: std.Io, batch_size: usize, base: usize, length: usize, options: BufferOptions) ReadError!DiskIterator {
        return initSource(gpa, .{ .file = file, .io = io, .storage = .{ .flat = base }, .length = length }, batch_size, options);
    }

    fn initSource(gpa: Allocator, source: BlockSource, batch_size: usize, options: BufferOptions) ReadError!DiskIterator {
        if (batch_size == 0) return error.InvalidBatchSize;
        const meta = try readMetadata(gpa, source);
        defer gpa.free(meta.schema);
        errdefer gpa.free(meta.column_offsets);
        var buffers = try Relation.init(gpa, meta.schema);
        errdefer buffers.deinit(gpa);
        const buffer_rows = @min(readCapacity(meta.schema, options), meta.rows);
        try buffers.ensureTotalCapacityPrecise(gpa, buffer_rows);
        try buffers.strings.buffer.resize(gpa, meta.strings_len);
        try source.read(buffers.strings.buffer.items, meta.strings_offset);
        const descriptors = try gpa.alloc(ColumnSlice, meta.schema.len);
        return .{ .gpa = gpa, .source = source, .buffers = buffers, .column_offsets = meta.column_offsets, .descriptors = descriptors, .rows = meta.rows, .batch_size = batch_size, .buffer_rows = buffer_rows };
    }

    pub fn deinit(it: *DiskIterator) void {
        it.buffers.deinit(it.gpa);
        it.gpa.free(it.column_offsets);
        it.gpa.free(it.descriptors);
    }

    /// One borrowed row, valid until the next rowAt/next. Does not advance next().
    pub fn rowAt(it: *DiskIterator, row: usize) ReadError!?Batch {
        if (row >= it.rows) return null;
        if (row < it.buffer_start or row >= it.buffer_end) try it.refill(row - row % it.buffer_rows);
        const start = row - it.buffer_start;
        return it.buffers.view(start, start + 1, it.descriptors);
    }

    pub fn next(it: *DiskIterator) ReadError!?Batch {
        if (it.batch_size == 0) return error.InvalidBatchSize;
        if (it.position > it.rows) return error.InvalidPackedRelation;
        if (it.position == it.rows) return null;
        if (it.position < it.buffer_start or it.position >= it.buffer_end) try it.refill(it.position);
        const start = it.position - it.buffer_start;
        const count = @min(it.batch_size, it.buffer_end - it.position);
        it.position += count;
        return it.buffers.view(start, start + count, it.descriptors);
    }

    fn refill(it: *DiskIterator, row: usize) ReadError!void {
        const block = profile.beginBlock("relation.disk_refill");
        defer profile.endBlock(block);
        // A failed refill must not leave a partially overwritten block usable.
        it.buffer_end = 0;
        const count = @min(it.buffer_rows, it.rows - row);
        for (it.buffers.columns, it.column_offsets) |*col, off| switch (col.*) {
            inline else => |*values| {
                values.items.len = count;
                const T = @typeInfo(@TypeOf(values.items)).pointer.child;
                try it.source.read(std.mem.sliceAsBytes(values.items), off + row * @sizeOf(T));
                it.column_reads += 1;
            },
        };
        it.buffers.row_count = count;
        it.buffer_start = row;
        it.buffer_end = row + count;
    }
};

/// Byte offsets in a packed string dictionary where an entry starts; a stored
/// `StringIndex` is valid iff its bit is set. One bit per dictionary byte keeps
/// per-cell validation O(1) on scan hot paths. Caller owns the returned set.
fn stringStarts(gpa: Allocator, text: []const u8) Error!std.DynamicBitSetUnmanaged {
    var starts = try std.DynamicBitSetUnmanaged.initEmpty(gpa, text.len);
    errdefer starts.deinit(gpa);
    var start: usize = 0;
    while (start < text.len) {
        if (text.len - start < 4) return error.InvalidPackedRelation;
        starts.set(start);
        const len = std.mem.readInt(u32, text[start..][0..4], .little);
        start += 4;
        if (len > text.len - start) return error.InvalidPackedRelation;
        validateString(text[start..][0..len]) catch return error.InvalidPackedRelation;
        start += len;
    }
    return starts;
}

/// Whether every index names a dictionary entry. Accumulates instead of
/// returning early: indexes are almost always valid, so this stays branch-light.
fn validStringIndexes(starts: *const std.DynamicBitSetUnmanaged, indexes: []const StringIndex) bool {
    var invalid = false;
    for (indexes) |index| {
        const offset = @backingInt(index);
        invalid = invalid or offset >= starts.bit_length or !starts.isSet(offset);
    }
    return !invalid;
}

/// Stored floats are finite and never negative zero. Branch-free so the
/// compiler can vectorize the check over whole columns.
fn validFloats(comptime T: type, values: []const T) bool {
    const Bits = @Int(.unsigned, @bitSizeOf(T));
    // Infinities and NaNs are exactly the values with an all-ones exponent.
    const exponent_mask: Bits = ((1 << std.math.floatExponentBits(T)) - 1) << std.math.floatMantissaBits(T);
    const negative_zero: Bits = @bitCast(@as(T, -0.0));
    var invalid: Bits = 0;
    for (values) |v| {
        const bits: Bits = @bitCast(v);
        invalid |= @intFromBool(bits & exponent_mask == exponent_mask) | @intFromBool(bits == negative_zero);
    }
    return invalid == 0;
}

fn wrapPacked(gpa: Allocator, bytes: []align(packed_alignment) const u8, validate: bool) Error!Relation {
    if (bytes.len < @sizeOf(Header)) return error.InvalidPackedRelation;
    const h = try header(bytes).native();
    var position = try dataStart(h.columns);
    if (position > bytes.len) return error.InvalidPackedRelation;
    const schema = try gpa.alloc(Type, h.columns);
    errdefer gpa.free(schema);
    const columns = try gpa.alloc(Column, h.columns);
    errdefer gpa.free(columns);
    const column_offsets = offsets(bytes, h.columns);
    for (schema, columns, column_offsets, 0..) |*ty, *col, off, i| {
        const tag = bytes[@sizeOf(Header) + i];
        if (tag >= @typeInfo(Type).@"enum".field_names.len or tag == @backingInt(Type.unknown)) return error.InvalidPackedRelation;
        ty.* = @fromBackingInt(@intCast(tag));
        position = try alignSize(position, cellAlignment(ty.*));
        if (off != position) return error.InvalidPackedRelation;
        const start = position;
        const length = std.math.mul(usize, h.rows, cellSize(ty.*)) catch return error.InvalidPackedRelation;
        position = try addSize(position, length);
        if (position > bytes.len) return error.InvalidPackedRelation;
        if (validate and ty.* == .bool) for (bytes[start..position]) |value_byte| {
            if (value_byte > 1) return error.InvalidPackedRelation;
        };
        col.* = switch (ty.*) {
            .unknown => unreachable,
            inline else => |t| blk: {
                const T = Column.Cell(t);
                const ptr: [*]T = @ptrCast(@alignCast(@constCast(bytes.ptr + start)));
                break :blk @unionInit(Column, @tagName(t), std.ArrayList(T).fromOwnedSlice(ptr[0..h.rows]));
            },
        };
    }
    if (h.strings_offset != position or try addSize(position, h.strings_len) != bytes.len or h.strings_len > std.math.maxInt(u32)) return error.InvalidPackedRelation;
    const result: Relation = .{
        .schema = schema,
        .columns = columns,
        .row_count = h.rows,
        .frozen_buffer = PackedBuffer.fromOwnedSlice(@constCast(bytes)),
        .strings = .{ .buffer = std.ArrayList(u8).fromOwnedSlice(@constCast(bytes[position..])) },
    };
    if (validate) {
        // Validate entry boundaries before resolving any column offsets.
        var starts = try stringStarts(gpa, result.strings.buffer.items);
        defer starts.deinit(gpa);
        for (columns) |col| switch (col) {
            .string => |values| if (!validStringIndexes(&starts, values.items)) return error.InvalidPackedRelation,
            inline .f32, .f64 => |values| if (!validFloats(@TypeOf(values.items[0]), values.items)) return error.InvalidPackedRelation,
            else => {},
        };
    }
    return result;
}

fn thaw(relation: *Relation, gpa: Allocator) Error!void {
    if (relation.frozen_buffer == null) return;
    var builder = try Relation.init(gpa, relation.schema);
    errdefer builder.deinit(gpa);
    const views = try gpa.alloc(ColumnSlice, relation.schema.len);
    defer gpa.free(views);
    try builder.ensureTotalCapacityPrecise(gpa, relation.row_count);
    try builder.appendBatch(gpa, relation.view(0, relation.row_count, views));
    builder.sorted_unique = relation.sorted_unique;
    relation.deinit(gpa);
    relation.* = builder;
}

pub fn deinit(relation: *Relation, gpa: Allocator) void {
    if (relation.frozen_buffer) |*buffer| {
        if (relation.owns_packed) buffer.deinit(gpa);
    } else {
        for (relation.columns) |*col| col.deinit(gpa);
        relation.strings.deinit(gpa);
    }
    gpa.free(relation.columns);
    gpa.free(relation.schema);
    relation.* = undefined;
}

pub fn clearRetainingCapacity(relation: *Relation) void {
    for (relation.columns) |*col| switch (col.*) {
        inline else => |*values| values.clearRetainingCapacity(),
    };
    relation.row_count = 0;
    relation.sorted_unique = true;
}

/// Retained column capacity, dictionary key slots/metadata, and text payloads.
/// Excludes small hash-table headers, allocator overhead, and transient scratch.
pub fn storageBytes(relation: *const Relation) usize {
    if (relation.frozen_buffer) |buffer| return buffer.capacity;
    var bytes: usize = relation.strings.storageBytes();
    for (relation.columns) |col| switch (col) {
        inline else => |items| bytes += items.capacity * @sizeOf(@TypeOf(items.items[0])),
    };
    return bytes;
}

pub fn column(relation: *const Relation, index: usize) ColumnSlice {
    return switch (relation.columns[index]) {
        .string => |values| .{ .string_ids = .{ .ids = values.items, .table = &relation.strings } },
        inline else => |values, tag| @unionInit(ColumnSlice, @tagName(tag), values.items),
    };
}

/// Allocation-free batch access, using caller-owned column descriptors. The
/// buffer must have schema.len entries and outlive the returned Batch.
pub fn view(relation: *const Relation, start: usize, end: usize, buffer: []ColumnSlice) Batch {
    assert(start <= end and end <= relation.row_count);
    assert(buffer.len == relation.schema.len);
    for (buffer, 0..) |*col, i| {
        col.* = relation.column(i).slice(start, end);
    }
    return .{ .columns = buffer, .row_count = end - start };
}

/// Scalar convenience accessor. Vectorized operators should use column/view.
/// A returned string borrows storage from the relation.
pub fn value(relation: *const Relation, row: usize, col: usize) Value {
    assert(row < relation.row_count);
    return switch (relation.columns[col]) {
        .string => |values| .{ .string = relation.strings.get(values.items[row]) },
        inline else => |values, tag| @unionInit(Value, @tagName(tag), values.items[row]),
    };
}

/// Reserve all columns before changing any lengths. Allocation failure may
/// change capacities but never changes logical contents or row alignment.
pub fn ensureUnusedCapacity(relation: *Relation, gpa: Allocator, count: usize) Error!void {
    try relation.thaw(gpa);
    _ = std.math.add(usize, relation.row_count, count) catch return error.TooManyRows;
    for (relation.columns) |*col| switch (col.*) {
        inline else => |*values| try values.ensureUnusedCapacity(gpa, count),
    };
}

/// Reserve a known materialization cardinality without geometric growth.
pub fn ensureTotalCapacityPrecise(relation: *Relation, gpa: Allocator, count: usize) Error!void {
    try relation.thaw(gpa);
    for (relation.columns) |*col| switch (col.*) {
        inline else => |*values| {
            const T = @typeInfo(@TypeOf(values.items)).pointer.child;
            _ = std.math.mul(usize, count, @sizeOf(T)) catch return error.TooManyRows;
            try values.ensureTotalCapacityPrecise(gpa, count);
        },
    };
}

/// For literals and small writes; use appendBatch on vectorized hot paths.
/// Copies strings and normalizes floating-point negative zero to positive zero.
pub fn appendRow(relation: *Relation, gpa: Allocator, row: []const Value) Error!void {
    try relation.validateRow(row);
    // Intern all strings before changing column lengths. Dictionary additions
    // on failure are harmless; row alignment and logical contents stay intact.
    var string_count: usize = 0;
    for (relation.schema) |ty| if (ty == .string) {
        string_count += 1;
    };
    var local: [8]StringIndex = undefined;
    const strings = if (string_count <= local.len) local[0..string_count] else try gpa.alloc(StringIndex, string_count);
    defer if (string_count > local.len) gpa.free(strings);
    // Snapshot all text first: row values may borrow this table, which an
    // insertion can relocate before a later cell has been read.
    var total: usize = 0;
    for (row) |cell| if (cell == .string) {
        total = std.math.add(usize, total, cell.string.len) catch return error.StringTableTooLarge;
    };
    var scratch: [512]u8 = undefined;
    const text = if (total <= scratch.len) scratch[0..total] else try gpa.alloc(u8, total);
    defer if (total > scratch.len) gpa.free(text);
    var offset: usize = 0;
    for (row) |cell| if (cell == .string) {
        @memcpy(text[offset..][0..cell.string.len], cell.string);
        offset += cell.string.len;
    };
    offset = 0;
    try relation.thaw(gpa);
    var string_index: usize = 0;
    for (row) |cell| if (cell == .string) {
        strings[string_index] = try relation.strings.insert(gpa, text[offset..][0..cell.string.len]);
        offset += cell.string.len;
        string_index += 1;
    };
    try relation.ensureUnusedCapacity(gpa, 1);
    string_index = 0;
    for (relation.columns, row) |*col, cell| switch (col.*) {
        .string => |*values| {
            values.appendAssumeCapacity(strings[string_index]);
            string_index += 1;
        },
        inline .f32, .f64 => |*values, tag| {
            const number = @field(cell, @tagName(tag));
            values.appendAssumeCapacity(if (number == 0) 0 else number);
        },
        inline else => |*values, tag| values.appendAssumeCapacity(@field(cell, @tagName(tag))),
    };
    relation.row_count += 1;
    relation.sorted_unique = relation.row_count <= 1;
}

/// Appends columns without transposing through tagged scalar values. All input
/// types, lengths, and values are checked before the relation is mutated.
/// The input must not borrow this relation's buffers; use a separate batch.
pub fn appendBatch(relation: *Relation, gpa: Allocator, batch: Batch) Error!void {
    const bytes = if (comptime profile.profiling_enabled) blk: {
        var count: u64 = 0;
        for (batch.columns) |col| switch (col) {
            .string_ids => |encoded| count += encoded.ids.len * @sizeOf(u32),
            inline else => |items| count += items.len * @sizeOf(@typeInfo(@TypeOf(items)).pointer.child),
        };
        break :blk count;
    } else 0;
    const block = profile.beginBlockWithBandwidth("relation.append_batch", bytes);
    defer profile.endBlock(block);
    if (batch.columns.len != relation.schema.len) return error.ArityMismatch;
    for (batch.columns, relation.schema) |col, ty| {
        if (col.columnType() != ty) return error.TypeMismatch;
        if (col.len() != batch.row_count) return error.LengthMismatch;
        switch (col) {
            inline .f32, .f64 => |items| for (items) |item| {
                if (!std.math.isFinite(item)) return error.NonFiniteFloat;
            },
            .string => |items| for (items) |*item| {
                try validateString(item.slice());
            },
            else => {},
        }
    }
    if (batch.row_count == 0) return;
    try relation.ensureUnusedCapacity(gpa, batch.row_count);
    // Populate the dictionary before any append, so OOM cannot leave columns
    // with different lengths: each string's index goes into its column's
    // reserved capacity, which the second pass then claims.
    for (relation.columns, batch.columns) |*col, input| switch (col.*) {
        .string => |*values| {
            const slots = values.unusedCapacitySlice()[0..input.len()];
            switch (input) {
                .string => |items| for (items, slots) |item, *slot| {
                    slot.* = try relation.strings.insert(gpa, item.slice());
                },
                .string_ids => |encoded| for (encoded.ids, slots) |id, *slot| {
                    slot.* = try relation.strings.insert(gpa, encoded.table.get(id));
                },
                else => unreachable,
            }
        },
        else => {},
    };
    for (relation.columns, batch.columns) |*col, input| switch (col.*) {
        .string => |*values| values.items.len += input.len(),
        inline .f32, .f64 => |*values, tag| for (@field(input, @tagName(tag))) |item| {
            values.appendAssumeCapacity(if (item == 0) 0 else item);
        },
        inline else => |*values, tag| values.appendSliceAssumeCapacity(@field(input, @tagName(tag))),
    };
    relation.row_count += batch.row_count;
    relation.sorted_unique = relation.row_count <= 1;
}

fn validateString(text: []const u8) error{InvalidString}!void {
    if (!std.unicode.utf8ValidateSlice(text)) return error.InvalidString;
}

fn validateRow(relation: *const Relation, row: []const Value) Error!void {
    if (row.len != relation.schema.len) return error.ArityMismatch;
    for (row, relation.schema) |cell, ty| {
        const actual: Type = switch (cell) {
            inline else => |_, tag| @field(Type, @tagName(tag)),
        };
        if (actual != ty) return error.TypeMismatch;
        switch (cell) {
            .string => |text| try validateString(text),
            inline .f32, .f64 => |number| if (!std.math.isFinite(number)) {
                return error.NonFiniteFloat;
            },
            else => {},
        }
    }
}

fn compare(comptime T: type, a: T, b: T) std.math.Order {
    if (T == String) return std.mem.order(u8, a.slice(), b.slice());
    if (T == bool) return std.math.order(@intFromBool(a), @intFromBool(b));
    return std.math.order(a, b);
}

/// Sorts rows that are distinct and already sorted by their first `prefix`
/// columns: only rows within a run of equal leading columns move, each run
/// sorted on its own. Cheap where runs are short, as a key's rows are.
pub fn sortWithinRuns(relation: *Relation, gpa: Allocator, prefix: usize) Error!void {
    assert(prefix >= 1 and prefix <= relation.columns.len);
    const block = profile.beginBlock("relation.sort_within_runs");
    defer profile.endBlock(block);
    const order = try gpa.alloc(usize, relation.row_count);
    defer gpa.free(order);
    for (order, 0..) |*row, i| row.* = i;
    const Context = struct {
        relation: *const Relation,
        fn less(c: @This(), a: usize, b: usize) bool {
            return c.relation.compareRows(a, b) == .lt;
        }
    };
    var moved = false;
    var start: usize = 0;
    while (start < relation.row_count) {
        var end = start + 1;
        while (end < relation.row_count and relation.compareColumns(start, end, prefix) == .eq) end += 1;
        const run = order[start..end];
        for (run[1..], 1..) |row, i| {
            if (relation.compareRows(run[i - 1], row) == .gt) {
                std.sort.pdq(usize, run, Context{ .relation = relation }, Context.less);
                moved = true;
                break;
            }
        }
        start = end;
    }
    if (moved) try relation.gatherRows(gpa, order);
    relation.sorted_unique = true;
}

/// The order of rows `a` and `b` by their first `count` columns.
fn compareColumns(relation: *const Relation, a: usize, b: usize, count: usize) std.math.Order {
    for (relation.columns[0..count]) |col| {
        const order = switch (col) {
            .string => |values| std.mem.order(u8, relation.strings.get(values.items[a]), relation.strings.get(values.items[b])),
            inline else => |values| compare(@TypeOf(values.items[a]), values.items[a], values.items[b]),
        };
        if (order != .eq) return order;
    }
    return .eq;
}

fn compareRows(relation: *const Relation, a: usize, b: usize) std.math.Order {
    for (relation.columns) |col| {
        const order = switch (col) {
            .string => |values| std.mem.order(u8, relation.strings.get(values.items[a]), relation.strings.get(values.items[b])),
            inline else => |values| compare(@TypeOf(values.items[a]), values.items[a], values.items[b]),
        };
        if (order != .eq) return order;
    }
    return .eq;
}

/// Sort row IDs, deduplicate the permutation, then gather each column in turn.
/// This preserves row alignment and avoids moving every column during sorting.
/// O(n log n) comparisons plus O(columns*n) gathering; O(n) comparisons
/// for rows already in order, and one column of fixed width sorts in place. On allocation failure,
/// the original relation remains unchanged.
pub fn sortAndDeduplicate(relation: *Relation, gpa: Allocator) Error!void {
    const status = progress.start("Sorting and deduplicating", 0);
    defer status.end();
    const block = profile.beginBlock("relation.sort_deduplicate");
    defer profile.endBlock(block);
    return relation.sortRows(gpa, true);
}

/// Sorts the rows and keeps equal rows, for a caller that knows they are
/// distinct contributions (`Sort` in a `Reduce`); `sorted_unique` stays
/// false. As `sortAndDeduplicate` otherwise.
pub fn sort(relation: *Relation, gpa: Allocator) Error!void {
    const block = profile.beginBlock("relation.sort");
    defer profile.endBlock(block);
    return relation.sortRows(gpa, false);
}

fn sortRows(relation: *Relation, gpa: Allocator, comptime deduplicate: bool) Error!void {
    if (relation.sorted_unique) return;
    // One column of fixed width: sorted and deduplicated in place.
    if (relation.columns.len == 1) switch (relation.columns[0]) {
        .string => {},
        inline else => |*values| return relation.sortColumn(values, deduplicate),
    };
    // Rows often arrive in order already: one pass finds out, and then only
    // adjacent duplicates go. This pass compares rows directly: encoding
    // them (below) costs more than one comparison per row.
    var ordered = true;
    var duplicates = false;
    for (1..@max(relation.row_count, 1)) |row| switch (relation.compareRows(row - 1, row)) {
        .lt => {},
        .eq => duplicates = true,
        .gt => {
            ordered = false;
            break;
        },
    };
    if (ordered and !duplicates) {
        relation.sorted_unique = true;
        return;
    }
    if (ordered and !deduplicate) return;
    // Every comparison below reads order-preserving words, encoded once per
    // column: no switch on a column's type per comparison.
    const words = try relation.sortWords(gpa);
    defer {
        for (words) |word_column| gpa.free(word_column);
        gpa.free(words);
    }
    const keys: Words = .{ .columns = words };
    const order = try gpa.alloc(usize, relation.row_count);
    defer gpa.free(order);
    for (order, 0..) |*row, i| row.* = i;
    // The block sort adapts to partly ordered rows, as aggregates' inputs
    // often are: measured faster here than pdq.
    if (!ordered) std.mem.sort(usize, order, keys, Words.lessThan);
    var count: usize = 0;
    for (order) |row| {
        if (!deduplicate or count == 0 or keys.order(order[count - 1], row) != .eq) {
            order[count] = row;
            count += 1;
        }
    }
    try relation.gatherRows(gpa, order[0..count]);
    if (!deduplicate) relation.sorted_unique = false;
}

/// The one column `values` of a relation, sorted (and deduplicated) in
/// place.
fn sortColumn(relation: *Relation, values: anytype, comptime deduplicate: bool) void {
    const T = @TypeOf(values.items[0]);
    const items = values.items;
    var ordered = true;
    var duplicates = false;
    for (1..@max(items.len, 1)) |row| switch (compare(T, items[row - 1], items[row])) {
        .lt => {},
        .eq => duplicates = true,
        .gt => {
            ordered = false;
            break;
        },
    };
    if (!ordered) std.sort.pdq(T, items, {}, struct {
        fn less(_: void, a: T, b: T) bool {
            return compare(T, a, b) == .lt;
        }
    }.less);
    if (!deduplicate) return;
    if (duplicates or !ordered) {
        var count: usize = 0;
        for (items) |item| {
            if (count == 0 or compare(T, items[count - 1], item) != .eq) {
                items[count] = item;
                count += 1;
            }
        }
        values.shrinkRetainingCapacity(count);
        relation.row_count = count;
    }
    relation.sorted_unique = true;
}

/// Rows compared by their columns' order-preserving words (`sortWords`).
const Words = struct {
    columns: []const []const u64,

    fn order(words: Words, a: usize, b: usize) std.math.Order {
        for (words.columns) |word| {
            if (word[a] != word[b]) return if (word[a] < word[b]) .lt else .gt;
        }
        return .eq;
    }

    fn lessThan(words: Words, a: usize, b: usize) bool {
        return words.order(a, b) == .lt;
    }
};

/// Per column (two for a u128), one word per row whose unsigned order is
/// the column's order: integers with the sign bit flipped, floats by their
/// sortable bits (relations hold no NaN, and no -0), strings by the rank of
/// their text among the column's distinct dictionary ids, so only those
/// compare as text. Owned by the caller (`gpa`).
fn sortWords(relation: *const Relation, gpa: Allocator) Allocator.Error![][]u64 {
    var count: usize = 0;
    for (relation.columns) |source| count += if (source == .u128) 2 else 1;
    const words = try gpa.alloc([]u64, count);
    var filled: usize = 0;
    errdefer {
        for (words[0..filled]) |word_column| gpa.free(word_column);
        gpa.free(words);
    }
    for (relation.columns) |source| {
        const first = try gpa.alloc(u64, relation.row_count);
        words[filled] = first;
        filled += 1;
        switch (source) {
            .bool => |values| for (values.items, first) |v, *w| {
                w.* = @intFromBool(v);
            },
            inline .u8, .u32, .u64 => |values| for (values.items, first) |v, *w| {
                w.* = v;
            },
            inline .i32, .i64 => |values| for (values.items, first) |v, *w| {
                w.* = @as(u64, @bitCast(@as(i64, v))) ^ (1 << 63);
            },
            inline .f32, .f64 => |values| for (values.items, first) |v, *w| {
                const Bits = @Int(.unsigned, @bitSizeOf(@TypeOf(v)));
                const bits: Bits = @bitCast(v);
                const sign: Bits = 1 << (@bitSizeOf(Bits) - 1);
                w.* = if (bits & sign != 0) ~bits else bits | sign;
            },
            .u128 => |values| {
                const second = try gpa.alloc(u64, relation.row_count);
                words[filled] = second;
                filled += 1;
                for (values.items, first, second) |v, *high, *low| {
                    high.* = @truncate(v >> 64);
                    low.* = @truncate(v);
                }
            },
            .string => |values| try rankStrings(gpa, &relation.strings, values.items, first),
        }
    }
    return words;
}

/// The rank of each id's text among the distinct ids of `ids`.
fn rankStrings(gpa: Allocator, table: *const StringTable, ids: []const StringIndex, ranks: []u64) Allocator.Error!void {
    var rank: std.AutoHashMapUnmanaged(StringIndex, u64) = .empty;
    defer rank.deinit(gpa);
    // At most one entry per string of the table, or per row.
    const bound: u32 = @intCast(@min(ids.len, table.count() + @intFromBool(table.count() == 0) * ids.len));
    try rank.ensureTotalCapacity(gpa, bound);
    var distinct: std.ArrayList(StringIndex) = .empty;
    defer distinct.deinit(gpa);
    try distinct.ensureTotalCapacity(gpa, bound);
    for (ids) |id| {
        const entry = try rank.getOrPut(gpa, id);
        if (!entry.found_existing) try distinct.append(gpa, id);
    }
    std.sort.pdq(StringIndex, distinct.items, table, struct {
        fn less(strings: *const StringTable, a: StringIndex, b: StringIndex) bool {
            return std.mem.order(u8, strings.get(a), strings.get(b)) == .lt;
        }
    }.less);
    for (distinct.items, 0..) |id, i| rank.getPtr(id).?.* = i;
    for (ids, ranks) |id, *r| r.* = rank.get(id).?;
}

/// The first index in `[start, end]` at which `context.less(index)` is
/// false, for a `less` that is true up to some index and false after it:
/// an exponential search from `start`, then a binary search. O(log d)
/// calls for an answer `d` past `start`, so a sorted sequence of lookups
/// that each start at the previous answer costs O(n log(m / n)) overall.
pub fn gallop(context: anytype, start: usize, end: usize) usize {
    assert(start <= end);
    // Every index below `low` is less; `high` is `end` or not less.
    var low = start;
    var high = start;
    var step: usize = 1;
    while (high < end and context.less(high)) {
        low = high + 1;
        high = @min(end, high + step);
        step *|= 2;
    }
    while (low < high) {
        const mid = low + (high - low) / 2;
        if (context.less(mid)) low = mid + 1 else high = mid;
    }
    return low;
}

/// The rows of another relation, sorted, unique and disjoint from this
/// one, ready to merge into it in place (`applyMerge`). Owned by the
/// caller, who frees it with `deinit`.
pub const Merge = struct {
    /// For each row of the other relation, the number of this relation's
    /// rows that sort before it: nondecreasing.
    positions: []usize,
    /// For each column, the other relation's strings as indexes into this
    /// relation's dictionary; empty for other column types.
    strings: [][]const StringIndex,

    pub fn deinit(merge: *Merge, gpa: Allocator) void {
        for (merge.strings) |ids| gpa.free(ids);
        gpa.free(merge.strings);
        gpa.free(merge.positions);
        merge.* = undefined;
    }
};

/// Prepares merging `other`, sorted, unique and disjoint from this sorted
/// relation, into it: everything that can fail. Reserves the rows, finds
/// where each of `other`'s rows goes (galloping, O(n log(m / n))
/// comparisons for n new rows among m), and interns `other`'s strings, so
/// only the new text is hashed. On failure the rows are unchanged; the
/// dictionary may keep strings no row refers to. Nothing may change either
/// relation until `applyMerge`.
pub fn prepareMerge(relation: *Relation, gpa: Allocator, other: *const Relation) Error!Merge {
    assert(relation.sorted_unique and other.sorted_unique);
    if (other.schema.len != relation.schema.len) return error.ArityMismatch;
    for (other.schema, relation.schema) |a, b| if (a != b) return error.TypeMismatch;
    try relation.ensureUnusedCapacity(gpa, other.row_count);
    const positions = try gpa.alloc(usize, other.row_count);
    errdefer gpa.free(positions);
    const strings = try gpa.alloc([]const StringIndex, relation.columns.len);
    @memset(strings, &.{});
    errdefer {
        for (strings) |ids| gpa.free(ids);
        gpa.free(strings);
    }

    const Before = struct {
        relation: *const Relation,
        other: *const Relation,
        row: usize,
        pub fn less(before: @This(), index: usize) bool {
            return compareAcross(before.relation, index, before.other, before.row) == .lt;
        }
    };
    var start: usize = 0;
    for (positions, 0..) |*position, row| {
        start = gallop(Before{ .relation = relation, .other = other, .row = row }, start, relation.row_count);
        // Disjoint: the row at the position, if any, sorts after.
        assert(start == relation.row_count or compareAcross(relation, start, other, row) == .gt);
        position.* = start;
    }
    for (relation.columns, other.columns, strings) |col, input, *ids| switch (col) {
        .string => {
            const interned = try gpa.alloc(StringIndex, other.row_count);
            ids.* = interned;
            for (input.string.items, interned) |id, *slot| slot.* = try relation.strings.insert(gpa, other.strings.get(id));
        },
        else => {},
    };
    return .{ .positions = positions, .strings = strings };
}

/// Merges `other` into this relation as `merge` (from `prepareMerge` on
/// the same two relations) prepared it: no allocation, no comparisons, and
/// per column one move of the rows after the first insertion point.
pub fn applyMerge(relation: *Relation, merge: *const Merge, other: *const Relation) void {
    assert(merge.positions.len == other.row_count);
    assert(relation.sorted_unique and relation.frozen_buffer == null);
    for (relation.columns, other.columns, merge.strings) |*col, input, ids| switch (col.*) {
        inline else => |*values, tag| {
            const source = if (tag == .string) ids else @field(input, @tagName(tag)).items;
            insertSorted(@TypeOf(values.items[0]), values, source, merge.positions);
        },
    };
    relation.row_count += other.row_count;
    if (std.debug.runtime_safety) for (1..@max(relation.row_count, 1)) |row| {
        assert(relation.compareRows(row - 1, row) == .lt);
    };
}

/// Inserts `source[i]` before the element at `positions[i]` of `values`,
/// whose capacity holds them, moving each element once, from the back.
fn insertSorted(comptime T: type, values: *std.ArrayList(T), source: []const T, positions: []const usize) void {
    assert(source.len == positions.len);
    assert(values.capacity - values.items.len >= source.len);
    const old = values.items.len;
    values.items.len = old + source.len;
    // Elements `[0, end)` have not moved yet.
    var end = old;
    var i = source.len;
    while (i > 0) {
        i -= 1;
        const position = positions[i];
        assert(position <= end);
        std.mem.copyBackwards(T, values.items[position + i + 1 .. end + i + 1], values.items[position..end]);
        values.items[position + i] = source[i];
        end = position;
    }
}

/// Row `row` of `relation` against row `other_row` of `other`, of the same
/// schema; strings compare by their text.
fn compareAcross(relation: *const Relation, row: usize, other: *const Relation, other_row: usize) std.math.Order {
    for (relation.columns, other.columns) |col, input| {
        const order = switch (col) {
            .string => |values| std.mem.order(u8, relation.strings.get(values.items[row]), other.strings.get(input.string.items[other_row])),
            inline else => |values, tag| compare(@TypeOf(values.items[0]), values.items[row], @field(input, @tagName(tag)).items[other_row]),
        };
        if (order != .eq) return order;
    }
    return .eq;
}

/// Replaces the rows by those of `order` (row indices, sorted and unique
/// rows in that order), gathered column by column.
fn gatherRows(relation: *Relation, gpa: Allocator, order: []const usize) Error!void {
    const count = order.len;
    var sorted = try Relation.init(gpa, relation.schema);
    errdefer sorted.deinit(gpa);
    try sorted.ensureUnusedCapacity(gpa, count);
    for (relation.columns, sorted.columns) |col, *dest| switch (col) {
        inline else => |values, tag| {
            const target = &@field(dest, @tagName(tag));
            for (order) |row| target.appendAssumeCapacity(values.items[row]);
        },
    };
    sorted.row_count = count;
    // Gathered handles still point into this dictionary. Transfer ownership
    // without copying text or invalidating any handles. A frozen relation's
    // dictionary is part of its packed bytes, freed with them: its bytes are
    // copied, the same offsets (unindexed, as read from a packed relation).
    if (relation.frozen_buffer != null) {
        var text: std.ArrayList(u8) = .empty;
        try text.appendSlice(gpa, relation.strings.buffer.items);
        sorted.strings = .{ .buffer = text };
    } else {
        sorted.strings = relation.strings;
        relation.strings = .{};
    }
    relation.deinit(gpa);
    relation.* = sorted;
}

/// Whole-tuple membership via binary search. Finalize unordered writes first.
pub fn contains(relation: *const Relation, row: []const Value) Error!bool {
    try relation.validateRow(row);
    if (!relation.sorted_unique) return error.NotSorted;
    var low: usize = 0;
    var high = relation.row_count;
    while (low < high) {
        const mid = low + (high - low) / 2;
        const order = blk: {
            for (relation.columns, row) |col, cell| {
                const order = switch (col) {
                    .string => |values| std.mem.order(u8, relation.strings.get(values.items[mid]), cell.string),
                    inline else => |values, tag| compare(@TypeOf(values.items[mid]), values.items[mid], @field(cell, @tagName(tag))),
                };
                if (order != .eq) break :blk order;
            }
            break :blk std.math.Order.eq;
        };
        switch (order) {
            .eq => return true,
            .lt => low = mid + 1,
            .gt => high = mid,
        }
    }
    return false;
}

test "typed columns, sorted tuple set, and membership" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{ .i64, .string, .bool, .u64, .f64 });
    defer relation.deinit(gpa);
    const a = [_]Value{ .{ .i64 = 2 }, .{ .string = "b" }, .{ .bool = true }, .{ .u64 = std.math.maxInt(u64) }, .{ .f64 = 1.5 } };
    const b = [_]Value{ .{ .i64 = -1 }, .{ .string = "a\x00b" }, .{ .bool = false }, .{ .u64 = 0 }, .{ .f64 = -0.0 } };
    try relation.appendRow(gpa, &a);
    try relation.appendRow(gpa, &b);
    try relation.appendRow(gpa, &a);
    try std.testing.expectEqual(@as(usize, 3), relation.row_count);
    try std.testing.expectError(error.NotSorted, relation.contains(&a));
    try relation.sortAndDeduplicate(gpa);
    try std.testing.expectEqual(@as(usize, 2), relation.row_count);
    try std.testing.expect(try relation.contains(&a));
    try std.testing.expect(try relation.contains(&b));
    try std.testing.expectEqualSlices(i64, &.{ -1, 2 }, relation.column(0).i64);
    try std.testing.expectEqualStrings("a\x00b", relation.value(0, 1).string);
    try std.testing.expectEqualSlices(bool, &.{ false, true }, relation.column(2).bool);
    try std.testing.expectEqualSlices(u64, &.{ 0, std.math.maxInt(u64) }, relation.column(3).u64);
    try std.testing.expectEqual(@as(u64, 0), @as(u64, @bitCast(relation.column(4).f64[0])));
    var missing = a;
    missing[0] = .{ .i64 = 3 };
    try std.testing.expect(!try relation.contains(&missing));
    try relation.sortAndDeduplicate(gpa);
    try std.testing.expectEqual(@as(usize, 2), relation.row_count);
}

test "vectorized batch append and slicing" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{ .i64, .string });
    defer relation.deinit(gpa);
    var strings = [_]String{ try String.init("z"), try String.init("a"), try String.init("z") };
    try relation.appendBatch(gpa, .{
        .columns = &.{ .{ .i64 = &.{ 2, 1, 2 } }, .{ .string = &strings } },
        .row_count = 3,
    });
    strings[0] = try String.init("changed");
    try std.testing.expectEqualStrings("z", relation.value(0, 1).string);
    var descriptors: [2]ColumnSlice = undefined;
    const batch = relation.view(1, 3, &descriptors);
    try std.testing.expectEqual(@as(usize, 2), batch.row_count);
    try std.testing.expectEqualSlices(i64, &.{ 1, 2 }, batch.columns[0].i64);
    var other = try Relation.init(gpa, relation.schema);
    defer other.deinit(gpa);
    try other.appendBatch(gpa, batch);
    try relation.sortAndDeduplicate(gpa);
    try std.testing.expectEqualStrings("a", other.value(0, 1).string);
    other.clearRetainingCapacity();
    try std.testing.expectEqual(@as(usize, 0), other.row_count);
    for (other.schema, 0..) |_, i| try std.testing.expectEqual(@as(usize, 0), other.column(i).len());
    try other.appendRow(gpa, &.{ .{ .i64 = 4 }, .{ .string = "reused" } });
    try std.testing.expect(try other.contains(&.{ .{ .i64 = 4 }, .{ .string = "reused" } }));
}

test "validates writes before mutation" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{ .i64, .f64, .string });
    defer relation.deinit(gpa);
    const valid = [_]Value{ .{ .i64 = 1 }, .{ .f64 = 2 }, .{ .string = "ok" } };
    try relation.appendRow(gpa, &valid);
    try std.testing.expectError(error.ArityMismatch, relation.appendRow(gpa, &.{}));
    var invalid = valid;
    invalid[0] = .{ .u64 = 1 };
    try std.testing.expectError(error.TypeMismatch, relation.appendRow(gpa, &invalid));
    invalid = valid;
    invalid[1] = .{ .f64 = std.math.nan(f64) };
    try std.testing.expectError(error.NonFiniteFloat, relation.appendRow(gpa, &invalid));
    invalid[1] = .{ .f64 = std.math.inf(f64) };
    try std.testing.expectError(error.NonFiniteFloat, relation.appendRow(gpa, &invalid));
    invalid = valid;
    invalid[2] = .{ .string = "\xff" };
    try std.testing.expectError(error.InvalidString, relation.appendRow(gpa, &invalid));
    const strings = [_]String{try String.init("ok")};
    try std.testing.expectError(error.LengthMismatch, relation.appendBatch(gpa, .{
        .columns = &.{ .{ .i64 = &.{ 1, 2 } }, .{ .f64 = &.{1} }, .{ .string = &strings } },
        .row_count = 1,
    }));
    try std.testing.expectError(error.TypeMismatch, relation.appendBatch(gpa, .{
        .columns = &.{ .{ .u64 = &.{1} }, .{ .f64 = &.{1} }, .{ .string = &strings } },
        .row_count = 1,
    }));
    try std.testing.expectError(error.NonFiniteFloat, relation.appendBatch(gpa, .{
        .columns = &.{ .{ .i64 = &.{1} }, .{ .f64 = &.{std.math.inf(f64)} }, .{ .string = &strings } },
        .row_count = 1,
    }));
    try std.testing.expectEqual(@as(usize, 1), relation.row_count);
    try std.testing.expect(try relation.contains(&valid));
    for (relation.schema, 0..) |_, i| try std.testing.expectEqual(@as(usize, 1), relation.column(i).len());
}

test "unresolved column types have no storage" {
    try std.testing.expectError(error.UnresolvedType, Relation.init(std.testing.allocator, &.{ .i64, .unknown }));
}

test "zero-column set and empty batch" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{});
    defer relation.deinit(gpa);
    try std.testing.expect(!try relation.contains(&.{}));
    try relation.appendBatch(gpa, .{ .columns = &.{}, .row_count = 0 });
    try std.testing.expect(relation.sorted_unique);
    try relation.appendBatch(gpa, .{ .columns = &.{}, .row_count = 3 });
    try relation.sortAndDeduplicate(gpa);
    try std.testing.expectEqual(@as(usize, 1), relation.row_count);
    try std.testing.expect(try relation.contains(&.{}));
}

test "lexicographic ordering includes every column" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{ .string, .bool, .f64 });
    defer relation.deinit(gpa);
    const strings = [_]String{ try String.init("a"), try String.init("a"), try String.init("a"), try String.init("a"), try String.init("a\x00") };
    try relation.appendBatch(gpa, .{
        .columns = &.{ .{ .string = &strings }, .{ .bool = &.{ true, false, false, false, false } }, .{ .f64 = &.{ 0, 1, -0.0, 0.0, 0 } } },
        .row_count = 5,
    });
    try relation.sortAndDeduplicate(gpa);
    try std.testing.expectEqual(@as(usize, 4), relation.row_count);
    try std.testing.expectEqualSlices(bool, &.{ false, false, true, false }, relation.column(1).bool);
    try std.testing.expectEqualSlices(f64, &.{ 0, 1, 0, 0 }, relation.column(2).f64);
    try std.testing.expectEqualStrings("a\x00", relation.value(3, 0).string);
}

fn allocationCheck(gpa: Allocator) !void {
    var relation = try Relation.init(gpa, &.{ .i64, .string });
    defer relation.deinit(gpa);
    try relation.appendRow(gpa, &.{ .{ .i64 = 2 }, .{ .string = "b" } });
    const strings = [_]String{ try String.init("a"), try String.init("b") };
    relation.appendBatch(gpa, .{ .columns = &.{ .{ .i64 = &.{ 1, 2 } }, .{ .string = &strings } }, .row_count = 2 }) catch |err| {
        try std.testing.expectEqual(@as(usize, 1), relation.row_count);
        try std.testing.expectEqualStrings("b", relation.value(0, 1).string);
        for (relation.schema, 0..) |_, i| try std.testing.expectEqual(relation.row_count, relation.column(i).len());
        return err;
    };
    relation.sortAndDeduplicate(gpa) catch |err| {
        try std.testing.expectEqualSlices(i64, &.{ 2, 1, 2 }, relation.column(0).i64);
        try std.testing.expectEqual(@as(usize, 3), relation.row_count);
        return err;
    };
    try std.testing.expectEqual(@as(usize, 2), relation.row_count);
}

test "allocation failures preserve contents and column alignment" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, allocationCheck, .{});
}

test "string dictionaries share text and own copies across relation lifetimes" {
    const gpa = std.testing.allocator;
    var dest = try Relation.init(gpa, &.{ .string, .string });
    defer dest.deinit(gpa);
    {
        var source = try Relation.init(gpa, &.{ .string, .string });
        defer source.deinit(gpa);
        var text = [_]u8{ 'b', 0, 'c' };
        try source.appendRow(gpa, &.{ .{ .string = &text }, .{ .string = &text } });
        text[0] = 'z';
        try std.testing.expectEqualStrings("b\x00c", source.value(0, 0).string);
        try std.testing.expect(source.value(0, 0).string.ptr == source.value(0, 1).string.ptr);
        try std.testing.expectEqual(@as(u32, 1), source.strings.count());
        var views: [2]ColumnSlice = undefined;
        try dest.appendBatch(gpa, source.view(0, 1, &views));
        try std.testing.expect(dest.value(0, 0).string.ptr != source.value(0, 0).string.ptr);
    }
    try dest.appendRow(gpa, &.{ .{ .string = "" }, .{ .string = "a" } });
    try dest.sortAndDeduplicate(gpa);
    try std.testing.expectEqualStrings("b\x00c", dest.value(1, 0).string);
    try std.testing.expect(dest.value(1, 0).string.ptr == dest.value(1, 1).string.ptr);
    dest.clearRetainingCapacity();
    try dest.appendRow(gpa, &.{ .{ .string = "a" }, .{ .string = "a" } });
    try std.testing.expectEqualStrings("a", dest.value(0, 0).string);
    try std.testing.expectEqual(@as(u32, 3), dest.strings.count());
}

test "repeated strings use four-byte index storage" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{.string});
    defer relation.deinit(gpa);
    try relation.ensureTotalCapacityPrecise(gpa, 1000);
    for (0..1000) |_| try relation.appendRow(gpa, &.{.{ .string = "premium" }});
    try std.testing.expectEqual(@as(u32, 1), relation.strings.count());
    try std.testing.expectEqual(@as(usize, 4), @sizeOf(StringIndex));
    try std.testing.expect(relation.storageBytes() < 1000 * @sizeOf(StringIndex) + 1024);
}

test "appendRow snapshots borrowed strings before table growth" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{ .string, .string });
    defer relation.deinit(gpa);
    try relation.appendRow(gpa, &.{ .{ .string = "original" }, .{ .string = "original" } });
    const long: [8192]u8 = @splat('x');
    const borrowed = relation.value(0, 0);
    try relation.appendRow(gpa, &.{ .{ .string = &long }, borrowed });
    try std.testing.expectEqualStrings(&long, relation.value(1, 0).string);
    try std.testing.expectEqualStrings("original", relation.value(1, 1).string);
}

fn frozenAllocationCheck(gpa: Allocator) !void {
    var source = try Relation.init(gpa, &.{ .i64, .string, .bool, .u64, .f64 });
    defer source.deinit(gpa);
    try source.appendRow(gpa, &.{ .{ .i64 = -2 }, .{ .string = "a\x00b" }, .{ .bool = true }, .{ .u64 = 7 }, .{ .f64 = 1.5 } });
    try source.freeze(gpa);
    const bytes = source.packedBytes().?;
    try std.testing.expectEqual(bytes.len, source.storageBytes());
    try std.testing.expectEqual(@as(u32, 0), source.strings.count());
    var loaded = try Relation.fromPacked(gpa, bytes);
    defer loaded.deinit(gpa);
    try std.testing.expectEqualStrings("a\x00b", loaded.value(0, 1).string);
    var borrowed = try Relation.borrowPacked(gpa, bytes);
    defer borrowed.deinit(gpa);
    try std.testing.expect(borrowed.column(0).i64.ptr == source.column(0).i64.ptr);
    const row = [_]Value{ .{ .i64 = 3 }, borrowed.value(0, 1), .{ .bool = false }, .{ .u64 = 8 }, .{ .f64 = 2.5 } };
    try borrowed.appendRow(gpa, &row);
    try borrowed.sortAndDeduplicate(gpa);
    try borrowed.freeze(gpa);
    try std.testing.expectEqual(@as(usize, 1), source.row_count);
    try std.testing.expectEqual(@as(usize, 2), borrowed.row_count);
    try std.testing.expectEqualStrings("a\x00b", borrowed.value(1, 1).string);
    loaded.clearRetainingCapacity();
    try std.testing.expect(loaded.packedBytes() == null);
    try loaded.freeze(gpa);
    try std.testing.expectEqual(@as(usize, 0), loaded.row_count);
}

test "frozen relations relocate, borrow, thaw, and clean up allocation failures" {
    var backing = std.testing.FailingAllocator.init(std.testing.allocator, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), frozenAllocationCheck, .{});
}

test "frozen reader rejects truncated and invalid metadata and string offsets" {
    const gpa = std.testing.allocator;
    var source = try Relation.init(gpa, &.{.string});
    defer source.deinit(gpa);
    try source.appendRow(gpa, &.{.{ .string = "abc" }});
    try source.freeze(gpa);
    const bytes = source.packedBytes().?;
    for (0..bytes.len) |len| try std.testing.expectError(error.InvalidPackedRelation, Relation.fromPacked(gpa, bytes[0..len]));
    var corrupt: PackedBuffer = .empty;
    defer corrupt.deinit(gpa);
    try corrupt.appendSlice(gpa, bytes);
    corrupt.items[@sizeOf(Header)] = 255;
    try std.testing.expectError(error.InvalidPackedRelation, Relation.borrowPacked(gpa, corrupt.items));
    @memcpy(corrupt.items, bytes);
    @constCast(offsets(corrupt.items, 1))[0] += 1;
    try std.testing.expectError(error.InvalidPackedRelation, Relation.borrowPacked(gpa, corrupt.items));
    @memcpy(corrupt.items, bytes);
    const ptr: *StringIndex = @ptrCast(@alignCast(corrupt.items.ptr + @as(usize, @intCast(offsets(corrupt.items, 1)[0]))));
    ptr.* = @fromBackingInt(@intCast(1));
    try std.testing.expectError(error.InvalidPackedRelation, Relation.borrowPacked(gpa, corrupt.items));
}

test "disk iterator reads bounded reusable column batches without materializing rows" {
    const gpa = std.testing.allocator;
    const io = std.testing.io;
    var tmp = std.testing.tmpDir(.{});
    defer tmp.cleanup();
    const file = try tmp.dir.createFile(io, "relation", .{ .read = true });
    defer file.close(io);
    {
        var source = try Relation.init(gpa, &.{ .i64, .string, .bool });
        defer source.deinit(gpa);
        try source.ensureTotalCapacityPrecise(gpa, 10000);
        for (0..10000) |i| try source.appendRow(gpa, &.{ .{ .i64 = @intCast(i) }, .{ .string = "text\x00value" }, .{ .bool = i % 2 == 0 } });
        try source.sortAndDeduplicate(gpa);
        try source.freeze(gpa);
        try source.writeFile(file, io);
    }
    var memory: [64 * 1024]u8 = undefined;
    var fixed: std.heap.FixedBufferAllocator = .init(&memory);
    var scan = try DiskIterator.initAtWithOptions(fixed.allocator(), file, io, 7, 0, @intCast((try file.stat(io)).size), .{ .column_bytes = 4096, .total_bytes = 8192 });
    defer scan.deinit();
    const allocated = fixed.end_index;
    var row: usize = 0;
    while (try scan.next()) |batch| {
        try std.testing.expect(batch.row_count <= 7);
        for (0..batch.row_count) |i| {
            try std.testing.expectEqual(@as(i64, @intCast(row)), batch.columns[0].i64[i]);
            try std.testing.expectEqualStrings("text\x00value", batch.columns[1].stringAt(i));
            try std.testing.expectEqual(row % 2 == 0, batch.columns[2].bool[i]);
            row += 1;
        }
        try std.testing.expectEqual(allocated, fixed.end_index);
    }
    try std.testing.expectEqual(@as(usize, 10000), row);
    try std.testing.expectEqual(@as(usize, 512), scan.buffer_rows);
    try std.testing.expectEqual(@as(usize, 60), scan.column_reads);
    // Seek within a cached block, then back outside it. Returned rows stay
    // correct and cache hits do not perform additional column reads.
    scan.position = 9990;
    try std.testing.expectEqual(@as(i64, 9990), (try scan.next()).?.columns[0].i64[0]);
    try std.testing.expectEqual(@as(usize, 60), scan.column_reads);
    scan.position = 1;
    try std.testing.expectEqual(@as(i64, 1), (try scan.next()).?.columns[0].i64[0]);
    try std.testing.expectEqual(@as(usize, 63), scan.column_reads);
    var backing = std.testing.FailingAllocator.init(gpa, .{ .resize_fail_index = 0 });
    try std.testing.checkAllAllocationFailures(backing.allocator(), diskAllocationCheck, .{file});
}

fn diskAllocationCheck(gpa: Allocator, file: std.Io.File) !void {
    var scan = try DiskIterator.init(gpa, file, std.testing.io, 7);
    defer scan.deinit();
    try std.testing.expectEqual(@as(usize, 7), (try scan.next()).?.row_count);
    try std.testing.expectEqual(@as(usize, 7), (try scan.next()).?.row_count);
    try std.testing.expectEqual(@as(usize, 3), scan.column_reads);
}

test "disk read-ahead defaults and wide schema budget" {
    try std.testing.expectEqual(@as(usize, 131072), DiskIterator.readCapacity(&.{ .i64, .string, .bool }, .{}));
    const wide: [32]Type = @splat(.i64);
    const rows = DiskIterator.readCapacity(&wide, .{});
    try std.testing.expectEqual(@as(usize, 32768), rows);
    try std.testing.expectEqual(@as(usize, 8 * 1024 * 1024), rows * wide.len * @sizeOf(i64));
    try std.testing.expectEqual(@as(usize, 1), DiskIterator.readCapacity(&wide, .{ .column_bytes = 0, .total_bytes = 0 }));
}

test "iterators are independent, reusable, and batch aligned" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{ .i64, .bool });
    defer relation.deinit(gpa);
    var a_buffer: [2]ColumnSlice = undefined;
    var b_buffer: [2]ColumnSlice = undefined;
    var empty = try relation.iterator(2, &a_buffer);
    try std.testing.expect(empty.next() == null);
    try std.testing.expectError(error.InvalidBatchSize, relation.iterator(0, &a_buffer));
    try std.testing.expectError(error.ArityMismatch, relation.iterator(1, &.{}));
    try relation.appendBatch(gpa, .{
        .columns = &.{ .{ .i64 = &.{ 1, 2, 3, 4 } }, .{ .bool = &.{ true, false, true, false } } },
        .row_count = 4,
    });
    var a = try relation.iterator(2, &a_buffer);
    var b = try relation.iterator(3, &b_buffer);
    const first = a.next().?;
    try std.testing.expectEqual(@as(usize, 2), first.row_count);
    try std.testing.expectEqualSlices(i64, &.{ 1, 2 }, first.columns[0].i64);
    try std.testing.expectEqualSlices(bool, &.{ true, false }, first.columns[1].bool);
    try std.testing.expectEqualSlices(i64, &.{ 1, 2, 3 }, b.next().?.columns[0].i64);
    try std.testing.expectEqualSlices(i64, &.{ 1, 2 }, first.columns[0].i64);
    try std.testing.expectEqualSlices(i64, &.{ 3, 4 }, a.next().?.columns[0].i64);
    try std.testing.expect(a.next() == null);
    try std.testing.expect(a.next() == null);
    try std.testing.expectEqualSlices(i64, &.{4}, b.next().?.columns[0].i64);
    try std.testing.expect(b.next() == null);
    a.reset();
    try std.testing.expectEqualSlices(i64, &.{ 1, 2 }, a.next().?.columns[0].i64);
    var large = try relation.iterator(std.math.maxInt(usize), &b_buffer);
    try std.testing.expectEqual(@as(usize, 4), large.next().?.row_count);
    try std.testing.expect(large.next() == null);
}

test "iterator preserves zero-column tuple counts" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{});
    defer relation.deinit(gpa);
    try relation.appendRow(gpa, &.{});
    var scan = try relation.iterator(8, &.{});
    const batch = scan.next().?;
    try std.testing.expectEqual(@as(usize, 1), batch.row_count);
    try std.testing.expectEqual(@as(usize, 0), batch.columns.len);
    try std.testing.expect(scan.next() == null);
}

test "sorting by encoded words orders like compareRows: signs, floats, strings and u128" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{ .i64, .f64, .string, .u128 });
    defer relation.deinit(gpa);
    var prng: std.Random.DefaultPrng = .init(7);
    const random = prng.random();
    const texts = [_][]const u8{ "b", "a", "", "ab", "é", "B" };
    var rows: usize = 0;
    for (0..500) |_| {
        const row = [_]Value{
            .{ .i64 = random.intRangeAtMost(i64, -3, 3) * std.math.maxInt(i32) },
            .{ .f64 = if (random.boolean()) -@as(f64, @floatFromInt(random.intRangeAtMost(u8, 0, 4))) / 2 + 0 else @floatFromInt(random.intRangeAtMost(u8, 0, 4)) },
            .{ .string = texts[random.uintLessThan(usize, texts.len)] },
            .{ .u128 = @as(u128, random.intRangeAtMost(u8, 0, 2)) << 100 | random.intRangeAtMost(u8, 0, 2) },
        };
        // `-0` is stored as `0`, as `appendBatch` stores it.
        var normalized = row;
        if (normalized[1].f64 == 0) normalized[1] = .{ .f64 = 0 };
        try relation.appendRow(gpa, &normalized);
        rows += 1;
        if (random.uintLessThan(u8, 4) == 0) {
            try relation.appendRow(gpa, &normalized);
            rows += 1;
        }
    }
    try relation.sortAndDeduplicate(gpa);
    for (1..relation.row_count) |row| try std.testing.expectEqual(std.math.Order.lt, relation.compareRows(row - 1, row));
    try std.testing.expect(relation.row_count < rows);
}

test "rows sorted by their leading columns are sorted within each run" {
    const gpa = std.testing.allocator;
    var relation = try Relation.init(gpa, &.{ .i64, .string });
    defer relation.deinit(gpa);
    const keys = [_]i64{ 1, 1, 1, 2, 3, 3 };
    const names = [_]String{ .{ .text = "c" }, .{ .text = "a" }, .{ .text = "b" }, .{ .text = "z" }, .{ .text = "y" }, .{ .text = "x" } };
    try relation.appendBatch(gpa, .{ .columns = &.{ .{ .i64 = &keys }, .{ .string = &names } }, .row_count = keys.len });
    // Frozen, as read from a snapshot: its dictionary is part of its bytes.
    relation.sorted_unique = true;
    try relation.freeze(gpa);
    relation.sorted_unique = false;
    try relation.sortWithinRuns(gpa, 1);
    try std.testing.expect(relation.sorted_unique);
    var text: std.Io.Writer.Allocating = .init(gpa);
    defer text.deinit();
    for (0..relation.row_count) |row| try text.writer.print("{d}{s} ", .{ relation.value(row, 0).i64, relation.value(row, 1).string });
    try std.testing.expectEqualStrings("1a 1b 1c 2z 3x 3y ", text.written());
}

/// `relation`'s rows, one per line.
fn render(gpa: Allocator, relation: *const Relation) ![]u8 {
    var text: std.Io.Writer.Allocating = .init(gpa);
    errdefer text.deinit();
    for (0..relation.row_count) |row| {
        for (0..relation.schema.len) |col| {
            if (col != 0) try text.writer.writeByte(' ');
            switch (relation.value(row, col)) {
                .string => |string| try text.writer.print("{s}", .{string}),
                inline else => |cell| try text.writer.print("{any}", .{cell}),
            }
        }
        try text.writer.writeByte('\n');
    }
    return text.toOwnedSlice();
}

/// A frozen relation of `rows`, sorted, as `commit` keeps known rows and
/// deltas.
fn sortedRelation(gpa: Allocator, rows: []const [2]Value) !Relation {
    var relation = try Relation.init(gpa, &.{ .i64, .string });
    errdefer relation.deinit(gpa);
    for (rows) |row| try relation.appendRow(gpa, &row);
    try relation.sortAndDeduplicate(gpa);
    try relation.freeze(gpa);
    return relation;
}

test "a disjoint sorted relation merges in place, interning only its strings" {
    const gpa = std.testing.allocator;
    var known = try sortedRelation(gpa, &.{
        .{ .{ .i64 = 1 }, .{ .string = "a/b" } },
        .{ .{ .i64 = 3 }, .{ .string = "c" } },
        .{ .{ .i64 = 5 }, .{ .string = "a/b" } },
        .{ .{ .i64 = 7 }, .{ .string = "e" } },
    });
    defer known.deinit(gpa);
    // Before every row, between rows (two at one place), and after all.
    var delta = try sortedRelation(gpa, &.{
        .{ .{ .i64 = 0 }, .{ .string = "z" } },
        .{ .{ .i64 = 3 }, .{ .string = "a/b" } },
        .{ .{ .i64 = 3 }, .{ .string = "d" } },
        .{ .{ .i64 = 9 }, .{ .string = "c/d" } },
    });
    defer delta.deinit(gpa);
    var merge = try known.prepareMerge(gpa, &delta);
    defer merge.deinit(gpa);
    try std.testing.expectEqualSlices(usize, &.{ 0, 1, 2, 4 }, merge.positions);
    known.applyMerge(&merge, &delta);
    const text = try render(gpa, &known);
    defer gpa.free(text);
    try snaptest.snap(@src(),
        \\0 z
        \\1 a/b
        \\3 a/b
        \\3 c
        \\3 d
        \\5 a/b
        \\7 e
        \\9 c/d
        \\
    ).diff(text);
    // "a/b" and "c" were known: the dictionary holds each text once.
    try std.testing.expectEqual(@as(u32, 6), known.strings.count());
    try std.testing.expect(known.sorted_unique);
}

fn mergeAllocationCheck(gpa: Allocator) !void {
    var known = try sortedRelation(gpa, &.{
        .{ .{ .i64 = 1 }, .{ .string = "a" } },
        .{ .{ .i64 = 4 }, .{ .string = "b" } },
    });
    defer known.deinit(gpa);
    var delta = try sortedRelation(gpa, &.{
        .{ .{ .i64 = 2 }, .{ .string = "c" } },
        .{ .{ .i64 = 5 }, .{ .string = "a" } },
    });
    defer delta.deinit(gpa);
    var merge = known.prepareMerge(gpa, &delta) catch |err| {
        // The rows are unchanged.
        const text = try render(std.testing.allocator, &known);
        defer std.testing.allocator.free(text);
        try std.testing.expectEqualStrings("1 a\n4 b\n", text);
        return err;
    };
    defer merge.deinit(gpa);
    known.applyMerge(&merge, &delta);
    const text = try render(std.testing.allocator, &known);
    defer std.testing.allocator.free(text);
    try std.testing.expectEqualStrings("1 a\n2 c\n4 b\n5 a\n", text);
}

test "a failed merge preparation leaves the rows unchanged" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, mergeAllocationCheck, .{});
}

test "gallop finds the first index that is not less" {
    const Below = struct {
        values: []const i64,
        target: i64,
        pub fn less(below: @This(), index: usize) bool {
            return below.values[index] < below.target;
        }
    };
    const values = [_]i64{ 1, 3, 3, 5, 8, 13, 21, 34, 55 };
    for ([_]i64{ 0, 1, 2, 3, 4, 13, 14, 55, 56 }) |target| {
        const expected = for (values, 0..) |item, i| {
            if (item >= target) break i;
        } else values.len;
        for (0..expected + 1) |start| {
            try std.testing.expectEqual(expected, gallop(Below{ .values = &values, .target = target }, start, values.len));
        }
    }
}
