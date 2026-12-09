//! DuckDB, loaded at runtime from an installed shared library, so building
//! mica never requires DuckDB and only projects with input databases
//! need it installed. The types below mirror the subset of `duckdb.h` (C API,
//! stable since v1.0) that mica uses; handles stay nullable like in C.
//!
//! Lifetimes: the library is opened at most once per process by `load` and
//! never closed, so the returned `Api` and every handle created through it
//! stay valid for the rest of the process. Code that already holds a handle
//! reaches the same table through `loaded`.
const std = @import("std");
const builtin = @import("builtin");
const assert = std.debug.assert;
const DuckDbLibrary = @This();

/// WASI (the browser) loads no shared libraries: DuckDB is unavailable there.
const supported = builtin.os.tag != .wasi;

handle: if (supported) std.DynLib else void,
api: Api,

pub const Error = error{DuckDbUnavailable};

pub const Database = ?*opaque {};
pub const Connection = ?*opaque {};
pub const PreparedStatement = ?*opaque {};
pub const DataChunk = ?*opaque {};
pub const Vector = ?*opaque {};

pub const State = enum(c_int) { success = 0, failure = 1, _ };

/// `duckdb_type`; values are contiguous from `invalid` (see `type_names`).
pub const Type = enum(c_int) {
    invalid = 0,
    boolean = 1,
    tinyint = 2,
    smallint = 3,
    integer = 4,
    bigint = 5,
    utinyint = 6,
    usmallint = 7,
    uinteger = 8,
    ubigint = 9,
    float = 10,
    double = 11,
    varchar = 17,
    uhugeint = 32,
    _,
};

/// `DUCKDB_TYPE_*` names indexed by `Type` value.
pub const type_names = [_][]const u8{ "INVALID", "BOOLEAN", "TINYINT", "SMALLINT", "INTEGER", "BIGINT", "UTINYINT", "USMALLINT", "UINTEGER", "UBIGINT", "FLOAT", "DOUBLE", "TIMESTAMP", "DATE", "TIME", "INTERVAL", "HUGEINT", "VARCHAR", "BLOB", "DECIMAL", "TIMESTAMP_S", "TIMESTAMP_MS", "TIMESTAMP_NS", "ENUM", "LIST", "STRUCT", "MAP", "UUID", "UNION", "BIT", "TIME_TZ", "TIMESTAMP_TZ", "UHUGEINT", "ARRAY", "ANY", "BIGNUM", "SQLNULL", "STRING_LITERAL", "INTEGER_LITERAL", "TIME_NS", "GEOMETRY", "VARIANT", "TIMESTAMP_TZ_NS" };

/// `duckdb_result`: caller-allocated, freed with `destroy_result`. Only
/// DuckDB reads the fields.
pub const Result = extern struct {
    deprecated_column_count: u64,
    deprecated_row_count: u64,
    deprecated_rows_changed: u64,
    deprecated_columns: ?*anyopaque,
    deprecated_error_message: ?[*:0]u8,
    internal_data: ?*anyopaque,
};

/// `duckdb_string_t`: up to 12 bytes inline, otherwise a borrowed pointer.
pub const String = extern struct {
    length: u32,
    prefix: [4]u8,
    ptr: [*]const u8,

    const inline_capacity = 12;

    /// Borrows `self` (inline) or DuckDB's vector (pointer); both live as
    /// long as the chunk.
    pub fn slice(self: *const String) []const u8 {
        if (self.length <= inline_capacity) return @as([*]const u8, @ptrCast(&self.prefix))[0..self.length];
        return self.ptr[0..self.length];
    }
};

comptime {
    if (supported) {
        assert(@sizeOf(String) == 16);
        assert(@sizeOf(Result) == 48);
    }
}

/// One bit per row, least significant first; a null mask means all valid.
pub fn rowIsValid(validity: [*]const u64, row: usize) bool {
    return (validity[row / 64] >> @intCast(row % 64)) & 1 != 0;
}

/// Field names are the exported symbol names without the `duckdb_` prefix.
pub const Api = struct {
    open: *const fn (?[*:0]const u8, *Database) callconv(.c) State,
    close: *const fn (*Database) callconv(.c) void,
    connect: *const fn (Database, *Connection) callconv(.c) State,
    disconnect: *const fn (*Connection) callconv(.c) void,
    query: *const fn (Connection, [*:0]const u8, *Result) callconv(.c) State,
    destroy_result: *const fn (*Result) callconv(.c) void,
    result_error: *const fn (*Result) callconv(.c) ?[*:0]const u8,
    row_count: *const fn (*Result) callconv(.c) u64,
    fetch_chunk: *const fn (Result) callconv(.c) DataChunk,
    destroy_data_chunk: *const fn (*DataChunk) callconv(.c) void,
    data_chunk_get_size: *const fn (DataChunk) callconv(.c) u64,
    data_chunk_get_vector: *const fn (DataChunk, u64) callconv(.c) Vector,
    vector_get_data: *const fn (Vector) callconv(.c) ?*anyopaque,
    vector_get_validity: *const fn (Vector) callconv(.c) ?[*]u64,
    vector_size: *const fn () callconv(.c) u64,
    prepare: *const fn (Connection, [*:0]const u8, *PreparedStatement) callconv(.c) State,
    destroy_prepare: *const fn (*PreparedStatement) callconv(.c) void,
    prepare_error: *const fn (PreparedStatement) callconv(.c) ?[*:0]const u8,
    prepared_statement_column_count: *const fn (PreparedStatement) callconv(.c) u64,
    prepared_statement_column_name: *const fn (PreparedStatement, u64) callconv(.c) ?[*:0]const u8,
    prepared_statement_column_type: *const fn (PreparedStatement, u64) callconv(.c) Type,
    bind_varchar_length: *const fn (PreparedStatement, u64, [*]const u8, u64) callconv(.c) State,
    execute_prepared: *const fn (PreparedStatement, *Result) callconv(.c) State,
    free: *const fn (?*anyopaque) callconv(.c) void,
};

var library: ?DuckDbLibrary = null;
var mutex: std.atomic.Mutex = .unlocked;

/// Open the library on first use. `$DUCKDB_HOME/lib/libduckdb` wins when set;
/// otherwise the dynamic loader's search path, then common install
/// directories (Homebrew, `/usr/local/lib`). Thread-safe.
pub fn load() Error!*const Api {
    while (!mutex.tryLock()) std.atomic.spinLoopHint();
    defer mutex.unlock();
    if (library == null) library = try open();
    return &library.?.api;
}

/// The table opened by an earlier successful `load`.
pub fn loaded() *const Api {
    assert(library != null);
    return &library.?.api;
}

pub const filename = "libduckdb." ++ if (builtin.os.tag.isDarwin()) "dylib" else "so";
const install_dirs: []const []const u8 = if (builtin.os.tag.isDarwin())
    &.{ "/opt/homebrew/lib", "/usr/local/lib" }
else
    &.{ "/usr/local/lib", "/usr/lib", "/usr/lib64" };

fn open() Error!DuckDbLibrary {
    if (!supported) return error.DuckDbUnavailable;
    var buffer: [std.Io.Dir.max_path_bytes]u8 = undefined;
    if (std.c.getenv("DUCKDB_HOME")) |home| {
        if (std.mem.printSentinel(&buffer, "{s}/lib/" ++ filename, .{home}, 0)) |path| {
            if (tryOpen(path)) |found| return found;
        } else |_| {}
    }
    if (tryOpen(filename)) |found| return found;
    for (install_dirs) |dir| {
        const path = std.mem.printSentinel(&buffer, "{s}/" ++ filename, .{dir}, 0) catch unreachable;
        if (tryOpen(path)) |found| return found;
    }
    return error.DuckDbUnavailable;
}

fn tryOpen(path: [:0]const u8) ?DuckDbLibrary {
    var handle = std.DynLib.openZ(path) catch return null;
    var api: Api = undefined;
    inline for (@typeInfo(Api).@"struct".field_names, @typeInfo(Api).@"struct".field_types) |name, Field| {
        @field(api, name) = handle.lookup(Field, "duckdb_" ++ name) orelse {
            handle.close();
            return null;
        };
    }
    return .{ .handle = handle, .api = api };
}

test "duckdb strings slice inline and pointer storage" {
    const long = "a string longer than twelve bytes";
    var inline_string: String = .{ .length = 5, .prefix = "hell".*, .ptr = undefined };
    @as([*]u8, @ptrCast(&inline_string.prefix))[4] = 'o';
    try std.testing.expectEqualStrings("hello", inline_string.slice());
    const pointer: String = .{ .length = long.len, .prefix = long[0..4].*, .ptr = long };
    try std.testing.expectEqualStrings(long, pointer.slice());
}
