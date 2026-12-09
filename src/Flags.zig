//! Struct fields before `@"--"` are options; fields after it are positional.
//! Unions select subcommands. Defaults make fields optional, and string slices
//! of slices collect repeated options or remaining positional arguments.
const std = @import("std");
const assert = std.debug.assert;
const Flags = @This();
const snaptest = @import("testing/snaptest.zig");

arena: std.mem.Allocator,
args: []const []const u8,
diagnostics: *std.Io.Writer,
help: []const u8 = "",
/// The commands parsed so far, e.g. `build run`: the first `command_len`
/// arguments, set by `parse`.
command_len: usize = 0,

pub const Error = error{ InvalidArguments, Help, OutOfMemory, WriteFailed };

/// Strings borrow argv; collected slices belong to arena and live until it resets.
pub fn parse(self: *Flags, comptime T: type) Error!T {
    self.command_len = 0;
    return self.parseCommand(T, self.args.len);
}

fn parseCommand(self: *Flags, comptime T: type, start: usize) Error!T {
    if (@hasDecl(T, "help")) self.help = T.help;
    switch (@typeInfo(T)) {
        .@"union" => |info| {
            // `default_command` names the variant parsed when no command is
            // given (no arguments, or an option first); it has no name of
            // its own on the command line. Its options share the union's help.
            const default: ?[]const u8 = if (@hasDecl(T, "default_command")) T.default_command else null;
            if (default != null and (self.args.len == 0 or (std.mem.startsWith(u8, self.args[0], "-") and !isHelp(self.args[0])))) {
                inline for (info.field_names, info.field_types) |field_name, Field| {
                    if (comptime std.mem.eql(u8, field_name, default.?)) {
                        return @unionInit(T, field_name, try self.parseStruct(Field));
                    }
                }
                unreachable;
            }
            if (self.args.len == 0) {
                if (@hasDecl(T, "help_on_empty") and T.help_on_empty) return error.Help;
                return self.fail("Missing command", "");
            }
            const name = self.args[0];
            self.args = self.args[1..];
            if (isHelp(name)) return error.Help;
            inline for (info.field_names, info.field_types) |field_name, Field| {
                const selectable = comptime if (default) |d| !std.mem.eql(u8, field_name, d) else true;
                if (selectable and std.mem.eql(u8, name, field_name)) {
                    self.command_len = start - self.args.len;
                    return @unionInit(T, field_name, try self.parseCommand(Field, start));
                }
            }
            return self.fail("Unknown command", name);
        },
        .@"struct" => return self.parseStruct(T),
        else => @compileError("Commands must be unions or structs"),
    }
}

fn parseStruct(self: *Flags, comptime T: type) Error!T {
    const info = @typeInfo(T).@"struct";
    var result: T = undefined;
    var seen: [info.field_names.len]bool = @splat(false);
    inline for (info.field_names, info.field_types, info.field_attrs) |name, Field, attrs| {
        if (attrs.defaultValue(Field)) |value| @field(result, name) = value;
        if (Field == void) @field(result, name) = {};
    }
    var options = true;
    while (self.args.len > 0) {
        const arg = self.args[0];
        self.args = self.args[1..];
        if (options and isHelp(arg)) return error.Help;
        if (options and std.mem.eql(u8, arg, "--")) {
            options = false;
            continue;
        }
        const option = options and std.mem.startsWith(u8, arg, "-");
        var positional = false;
        var matched = false;
        inline for (info.field_names, info.field_types, 0..) |name, Field, index| {
            if (comptime std.mem.eql(u8, name, "--")) {
                positional = true;
            } else if (!matched and (if (option) !positional and std.mem.eql(u8, arg, comptime optionName(name)) else positional and (!seen[index] or Field == []const []const u8))) {
                if (seen[index] and Field != []const []const u8) return self.fail("Repeated argument", arg);
                const value = if (option and Field != bool) blk: {
                    if (self.args.len == 0 or self.args[0].len == 0 or std.mem.startsWith(u8, self.args[0], "--")) return self.fail("Missing value for", arg);
                    const value = self.args[0];
                    self.args = self.args[1..];
                    break :blk value;
                } else arg;
                if (Field == []const []const u8) {
                    // Allocate once per repeated field, bounded by the remaining argv.
                    if (!seen[index]) @field(result, name) = (try self.arena.alloc([]const u8, self.args.len + 1))[0..0];
                    const values = @field(result, name);
                    const extended = values.ptr[0 .. values.len + 1];
                    @constCast(extended)[values.len] = value;
                    @field(result, name) = extended;
                } else if (Field == bool) {
                    @field(result, name) = true;
                } else {
                    @field(result, name) = try self.parseValue(Field, value);
                }
                seen[index] = true;
                matched = true;
            }
        }
        if (!matched) return self.fail(if (option) "Unknown option" else "Unexpected argument", arg);
    }
    inline for (info.field_names, info.field_types, info.field_attrs, 0..) |name, Field, attrs, index| {
        if (Field != void and attrs.default_value_ptr == null and !seen[index]) return self.fail("Missing argument", name);
    }
    assert(self.args.len == 0);
    return result;
}

fn parseValue(self: *Flags, comptime T: type, value: []const u8) Error!T {
    if (T == []const u8) return value;
    return switch (@typeInfo(T)) {
        .optional => |info| try self.parseValue(info.child, value),
        .@"enum" => std.meta.stringToEnum(T, value) orelse return self.fail("Invalid value", value),
        .int => std.fmt.parseInt(T, value, 10) catch return self.fail("Invalid value", value),
        else => @compileError("Unsupported CLI field type: " ++ @typeName(T)),
    };
}

fn fail(self: *Flags, message: []const u8, argument: []const u8) Error {
    const written = if (argument.len == 0) self.diagnostics.print("{s}\n", .{message}) else self.diagnostics.print("{s}: {s}\n", .{ message, argument });
    written catch return error.WriteFailed;
    return error.InvalidArguments;
}

fn isHelp(arg: []const u8) bool {
    return std.mem.eql(u8, arg, "--help") or std.mem.eql(u8, arg, "-h");
}

fn optionName(comptime name: []const u8) []const u8 {
    comptime {
        var result: [name.len + 2]u8 = undefined;
        result[0..2].* = "--".*;
        for (name, 2..) |char, i| result[i] = if (char == '_') '-' else char;
        const final = result;
        return &final;
    }
}

const TestArgs = union(enum) {
    pub const help = "root help";
    mica: union(enum) {
        pub const help = "mica help";
        pub const help_on_empty = true;
        run: struct {
            pub const help = "run help";
            database: ?[]const u8 = null,
            solver_option: []const []const u8 = &.{},
            full: bool = false,
            mode: enum { fast, slow } = .fast,
            keep: ?u32 = null,
            @"--": void,
            file: []const u8,
        },
        fmt: struct {
            check: bool = false,
            @"--": void,
            files: []const []const u8 = &.{},
        },
    },
    build: union(enum) {
        pub const help = "build help";
        pub const default_command = "check";
        check: struct { profile: ?[]const u8 = null },
        run: struct { profile: ?[]const u8 = null },
    },
};

test "CLI flags default command" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var diagnostics = std.Io.Writer.Allocating.init(std.testing.allocator);
    defer diagnostics.deinit();
    var flags: Flags = .{ .arena = arena.allocator(), .diagnostics = &diagnostics.writer, .args = &.{"build"} };
    try std.testing.expect((try flags.parse(TestArgs)).build.check.profile == null);
    flags.args = &.{ "build", "--profile", "quick" };
    try std.testing.expectEqualStrings("quick", (try flags.parse(TestArgs)).build.check.profile.?);
    flags.args = &.{ "build", "run", "--profile", "quick" };
    try std.testing.expectEqualStrings("quick", (try flags.parse(TestArgs)).build.run.profile.?);
    flags.args = &.{ "build", "check" };
    try std.testing.expectError(error.InvalidArguments, flags.parse(TestArgs));
    for ([_][]const []const u8{ &.{ "build", "--help" }, &.{ "build", "--profile", "q", "-h" } }) |args| {
        flags.args = args;
        try std.testing.expectError(error.Help, flags.parse(TestArgs));
        try std.testing.expectEqualStrings("build help", flags.help);
    }
    try snaptest.snap(@src(),
        \\Unknown command: check
        \\
    ).diff(diagnostics.written());
}

test "CLI flags nested commands, defaults, repeated options and terminator" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var diagnostics = std.Io.Writer.Allocating.init(std.testing.allocator);
    defer diagnostics.deinit();
    var flags: Flags = .{
        .arena = arena.allocator(),
        .diagnostics = &diagnostics.writer,
        .args = &.{ "mica", "run", "--solver-option", "time_limit=60", "--full", "--database", "input.db", "--solver-option", "mip_rel_gap=0.01", "--mode", "slow", "--keep", "3", "--", "--help" },
    };
    const run = (try flags.parse(TestArgs)).mica.run;
    try std.testing.expectEqualStrings("--help", run.file);
    try std.testing.expectEqualStrings("input.db", run.database.?);
    try std.testing.expect(run.full);
    try std.testing.expectEqual(.slow, run.mode);
    try std.testing.expectEqual(@as(?u32, 3), run.keep);
    try std.testing.expectEqual(@as(usize, 2), run.solver_option.len);
    try std.testing.expectEqualStrings("time_limit=60", run.solver_option[0]);
    try std.testing.expectEqualStrings("mip_rel_gap=0.01", run.solver_option[1]);
    flags.args = &.{ "mica", "run", "model.mica" };
    const defaults = (try flags.parse(TestArgs)).mica.run;
    try std.testing.expect(defaults.database == null and !defaults.full);
    try std.testing.expectEqual(.fast, defaults.mode);
    try std.testing.expectEqual(@as(usize, 0), defaults.solver_option.len);
    flags.args = &.{ "mica", "fmt", "one.mica", "--check", "two.mica", "--", "-three.mica" };
    const fmt = (try flags.parse(TestArgs)).mica.fmt;
    try std.testing.expect(fmt.check);
    try std.testing.expectEqual(@as(usize, 3), fmt.files.len);
    try std.testing.expectEqualStrings("one.mica", fmt.files[0]);
    try std.testing.expectEqualStrings("two.mica", fmt.files[1]);
    try std.testing.expectEqualStrings("-three.mica", fmt.files[2]);
    try std.testing.expectEqualStrings("", diagnostics.written());
}

test "CLI flags usage errors and contextual help" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    var diagnostics = std.Io.Writer.Allocating.init(std.testing.allocator);
    defer diagnostics.deinit();
    var flags: Flags = .{ .arena = arena.allocator(), .diagnostics = &diagnostics.writer, .args = &.{} };
    const invalid: []const []const []const u8 = &.{
        &.{},
        &.{ "mica", "nope" },
        &.{ "mica", "run" },
        &.{ "mica", "run", "a", "b" },
        &.{ "mica", "run", "--nope" },
        &.{ "mica", "run", "--full", "--full" },
        &.{ "mica", "run", "--database", "a", "--database", "b" },
        &.{ "mica", "run", "--database" },
        &.{ "mica", "run", "--database", "" },
        &.{ "mica", "run", "--database", "--full" },
        &.{ "mica", "run", "--mode", "invalid" },
        &.{ "mica", "run", "--keep", "-1", "a" },
    };
    // The commands parsed before the error, for a pointer to their help.
    const commands = [_]usize{ 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2 };
    for (invalid, commands) |args, command_len| {
        flags.args = args;
        try std.testing.expectError(error.InvalidArguments, flags.parse(TestArgs));
        try std.testing.expectEqual(command_len, flags.command_len);
    }
    try snaptest.snap(@src(),
        \\Missing command
        \\Unknown command: nope
        \\Missing argument: file
        \\Unexpected argument: b
        \\Unknown option: --nope
        \\Repeated argument: --full
        \\Repeated argument: --database
        \\Missing value for: --database
        \\Missing value for: --database
        \\Missing value for: --database
        \\Invalid value: invalid
        \\Invalid value: -1
        \\
    ).diff(diagnostics.written());
    const help_args: []const []const []const u8 = &.{ &.{"--help"}, &.{"mica"}, &.{ "mica", "-h" }, &.{ "mica", "run", "--help" } };
    for (help_args, [_][]const u8{ "root help", "mica help", "mica help", "run help" }) |args, help| {
        flags.args = args;
        try std.testing.expectError(error.Help, flags.parse(TestArgs));
        try std.testing.expectEqualStrings(help, flags.help);
    }
}
