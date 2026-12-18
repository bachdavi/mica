//! Gurobi backend, loaded at runtime from an installed distribution (see
//! `Library`), so building mica never requires Gurobi. Gurobi owns its
//! copy of the model; load borrows the input only for the call. run writes
//! into caller-owned assignment storage.
//!
//! Gurobi constraints are one-sided, so a ranged comparison (finite lower <
//! upper) becomes two native rows. `rows` maps every native row back to its
//! model row and side; duals, certificates and IIS members fold back through
//! it so callers only ever see model rows.
//!
//! Large or unbounded relaxations use native indicator constraints instead
//! of linear rows. Their order follows the alternatives for IIS reporting.
const std = @import("std");
const builtin = @import("builtin");
const Model = @import("../Model.zig");
const Solver = @import("../Solver.zig");
const profile = @import("../../diagnostics/profile.zig");
const progress = @import("../../diagnostics/progress.zig");
const fixture = @import("../../testing/affine_fixture.zig");
const assert = std.debug.assert;
const Gurobi = @This();

pub const Error = std.mem.Allocator.Error || error{ GurobiUnavailable, GurobiEnvironment, GurobiFailure, CapacityExceeded, ObjectiveRequired, InvalidObjective, NotLoaded, InvalidSolutionBuffer };
pub const Result = Solver.Result;
pub const Sensitivity = Solver.Sensitivity;

/// Borrow this backend after it has reached its final address.
pub fn interface(self: *Gurobi) Solver {
    return .{ .ptr = self, .vtable = &vtable };
}

const vtable: Solver.VTable = .{
    .diagnostics = diagnostics,
    .load = Adapter.load,
    .warm_start = Adapter.warmStart,
    .set_options = Adapter.setOptions,
    .run = Adapter.run,
    .info = Adapter.info,
    .configure_output = Adapter.configureOutput,
    .write_options = Adapter.writeOptions,
    .write_model = Adapter.writeModel,
    .write_solution = Adapter.writeSolution,
};

pub const diagnostics: Solver.Diagnostics = .{ .certificate = certificate, .iis = iis };

const Env = opaque {};
const Native = opaque {};
/// GRB_INFINITY: Gurobi treats bounds at or beyond it as infinite.
const infinity: f64 = 1e100;
const error_iis_not_infeasible = 10015;

/// Gurobi status codes (GRB_LOADED ... GRB_MEM_LIMIT).
const Status = struct {
    const loaded = 1;
    const optimal = 2;
    const infeasible = 3;
    const inf_or_unbd = 4;
    const unbounded = 5;
    const cutoff = 6;
    const iteration_limit = 7;
    const node_limit = 8;
    const time_limit = 9;
    const solution_limit = 10;
    const interrupted = 11;
    const numeric = 12;
    const suboptimal = 13;
    const user_obj_limit = 15;
    const work_limit = 16;
    const mem_limit = 17;
};

/// The subset of the Gurobi C API mica uses. Field names are the exported
/// symbol names; signatures have been stable since Gurobi 9. Environment
/// creation is the exception, see `Library.emptyEnv`.
const Api = struct {
    GRBsetlogcallbackfunc: *const fn (*Native, *const fn ([*:0]const u8, *anyopaque) callconv(.c) c_int, *anyopaque) callconv(.c) c_int,
    GRBstartenv: *const fn (*Env) callconv(.c) c_int,
    GRBfreeenv: *const fn (*Env) callconv(.c) void,
    GRBgeterrormsg: *const fn (*Env) callconv(.c) [*:0]const u8,
    GRBversion: *const fn (*c_int, *c_int, *c_int) callconv(.c) void,
    GRBsetparam: *const fn (*Env, [*:0]const u8, [*:0]const u8) callconv(.c) c_int,
    GRBsetintparam: *const fn (*Env, [*:0]const u8, c_int) callconv(.c) c_int,
    GRBsetdblparam: *const fn (*Env, [*:0]const u8, f64) callconv(.c) c_int,
    GRBwriteparams: *const fn (*Env, [*:0]const u8) callconv(.c) c_int,
    GRBnewmodel: *const fn (*Env, *?*Native, ?[*:0]const u8, c_int, ?[*]const f64, ?[*]const f64, ?[*]const f64, ?[*]const u8, ?[*]const ?[*:0]const u8) callconv(.c) c_int,
    GRBfreemodel: *const fn (*Native) callconv(.c) c_int,
    GRBgetenv: *const fn (*Native) callconv(.c) ?*Env,
    GRBaddgenconstrIndicator: *const fn (*Native, ?[*:0]const u8, c_int, c_int, c_int, ?[*]const c_int, ?[*]const f64, u8, f64) callconv(.c) c_int,
    GRBXaddconstrs: *const fn (*Native, c_int, usize, ?[*]const usize, ?[*]const c_int, ?[*]const f64, ?[*]const u8, ?[*]const f64, ?[*]const ?[*:0]const u8) callconv(.c) c_int,
    GRBupdatemodel: *const fn (*Native) callconv(.c) c_int,
    GRBoptimize: *const fn (*Native) callconv(.c) c_int,
    GRBcomputeIIS: *const fn (*Native) callconv(.c) c_int,
    GRBwrite: *const fn (*Native, [*:0]const u8) callconv(.c) c_int,
    GRBgetintattr: *const fn (*Native, [*:0]const u8, *c_int) callconv(.c) c_int,
    GRBsetintattr: *const fn (*Native, [*:0]const u8, c_int) callconv(.c) c_int,
    GRBgetdblattr: *const fn (*Native, [*:0]const u8, *f64) callconv(.c) c_int,
    GRBsetdblattr: *const fn (*Native, [*:0]const u8, f64) callconv(.c) c_int,
    GRBgetintattrarray: *const fn (*Native, [*:0]const u8, c_int, c_int, [*]c_int) callconv(.c) c_int,
    GRBgetdblattrarray: *const fn (*Native, [*:0]const u8, c_int, c_int, [*]f64) callconv(.c) c_int,
    GRBsetdblattrarray: *const fn (*Native, [*:0]const u8, c_int, c_int, [*]const f64) callconv(.c) c_int,
    GRBsetcharattrarray: *const fn (*Native, [*:0]const u8, c_int, c_int, [*]const u8) callconv(.c) c_int,
};

/// A loaded Gurobi shared library. `$GUROBI_HOME/lib/libgurobiNNN` wins when
/// set; otherwise the newest version found either through the dynamic
/// loader's search path or in a default install directory
/// (`/Library/gurobiNNNP/macos_universal2/lib`, `/opt/gurobiNNNP/linux64/lib`).
pub const Library = struct {
    handle: if (supported) std.DynLib else void,
    api: Api,
    /// Gurobi 12 turned `GRBemptyenv` into a macro over this versioned
    /// entry point; older releases export only `GRBemptyenv`.
    emptyenv_internal: ?*const fn (*?*Env, c_int, c_int, c_int) callconv(.c) c_int,
    emptyenv: ?*const fn (*?*Env) callconv(.c) c_int,

    const versions = [_]u16{ 140, 130, 120, 110, 100, 95, 91, 90 };
    const extension = if (builtin.os.tag.isDarwin()) "dylib" else "so";
    const platform = if (builtin.os.tag.isDarwin()) "macos_universal2" else if (builtin.cpu.arch == .aarch64) "armlinux64" else "linux64";
    const install_root = if (builtin.os.tag.isDarwin()) "/Library" else "/opt";
    /// WASI (the browser) loads no shared libraries: Gurobi is unavailable there.
    const supported = builtin.os.tag != .wasi;

    pub fn open() error{GurobiUnavailable}!Library {
        if (!supported) return error.GurobiUnavailable;
        var buffer: [std.Io.Dir.max_path_bytes]u8 = undefined;
        if (std.c.getenv("GUROBI_HOME")) |home| for (versions) |version| {
            const path = std.mem.printSentinel(&buffer, "{s}/lib/libgurobi{d}." ++ extension, .{ home, version }, 0) catch continue;
            if (tryOpen(path)) |library| return library;
        };
        for (versions) |version| {
            const name = std.mem.printSentinel(&buffer, "libgurobi{d}." ++ extension, .{version}, 0) catch unreachable;
            if (tryOpen(name)) |library| return library;
            // Newest patch release first.
            var patch: usize = 10;
            while (patch > 0) {
                patch -= 1;
                const path = std.mem.printSentinel(&buffer, install_root ++ "/gurobi{d}{d}/" ++ platform ++ "/lib/libgurobi{d}." ++ extension, .{ version, patch, version }, 0) catch unreachable;
                if (tryOpen(path)) |library| return library;
            }
        }
        return error.GurobiUnavailable;
    }

    fn tryOpen(path: [:0]const u8) ?Library {
        var handle = std.DynLib.openZ(path) catch return null;
        const emptyenv_internal = handle.lookup(*const fn (*?*Env, c_int, c_int, c_int) callconv(.c) c_int, "GRBemptyenvinternal");
        const emptyenv = handle.lookup(*const fn (*?*Env) callconv(.c) c_int, "GRBemptyenv");
        if (emptyenv_internal == null and emptyenv == null) {
            handle.close();
            return null;
        }
        var api: Api = undefined;
        inline for (@typeInfo(Api).@"struct".field_names, @typeInfo(Api).@"struct".field_types) |name, Field| {
            @field(api, name) = handle.lookup(Field, name) orelse {
                handle.close();
                return null;
            };
        }
        return .{ .handle = handle, .api = api, .emptyenv_internal = emptyenv_internal, .emptyenv = emptyenv };
    }

    fn emptyEnv(self: *const Library, env: *?*Env) c_int {
        if (self.emptyenv_internal) |create| {
            var major: c_int = 0;
            var minor: c_int = 0;
            var technical: c_int = 0;
            self.api.GRBversion(&major, &minor, &technical);
            return create(env, major, minor, technical);
        }
        return self.emptyenv.?(env);
    }

    pub fn close(self: *Library) void {
        if (supported) self.handle.close();
        self.* = undefined;
    }
};

/// Native row provenance. `free` rows (no finite side) never bind.
const Side = enum(u8) { lower, upper, both, free };
const Row = struct { row: u32, side: Side };

/// Owns `library` and `env` (with its license token). Persistent column
/// workspace lives in `arena`; per-load row maps live in `load_arena`, reset
/// on every load. Sensitivity buffers are separately owned by the child
/// allocator so they can grow independently.
library: Library,
env: *Env,
native: ?*Native = null,
warnings: ?*Solver.Warnings = null,
arena: std.heap.ArenaAllocator,
load_arena: std.heap.ArenaAllocator,
coefficients: []f64,
lower: []f64,
upper: []f64,
types: []u8,
/// Native row -> model row, valid while loaded.
rows: []Row = &.{},
/// One slot per native row for duals and Farkas multipliers.
native_values: []f64 = &.{},
model_rows: usize = 0,
columns: usize = 0,
loaded: bool = false,
integer: bool = false,
infeasible: bool = false,
objective_offset: f64 = 0,
version: [32]u8 = undefined,
version_len: usize = 0,
reduced_costs: []f64 = &.{},
shadow_prices: []f64 = &.{},

/// Loads the library and starts a licensed environment. When `report` is
/// given, Gurobi's own message for a failed environment start is written to it.
pub fn init(gpa: std.mem.Allocator, variables: usize, report: ?*std.Io.Writer) Error!Gurobi {
    if (variables > std.math.maxInt(c_int)) return error.CapacityExceeded;
    var library = try Library.open();
    errdefer library.close();
    const api = &library.api;
    var created: ?*Env = null;
    if (library.emptyEnv(&created) != 0) {
        if (created) |env| api.GRBfreeenv(env);
        return error.GurobiEnvironment;
    }
    const env = created.?;
    errdefer api.GRBfreeenv(env);
    // Silences the license banner as well as solver logs.
    if (api.GRBsetintparam(env, "OutputFlag", 0) != 0) return error.GurobiFailure;
    if (api.GRBstartenv(env) != 0) {
        if (report) |writer| writer.print("Gurobi: {s}\n", .{api.GRBgeterrormsg(env)}) catch {};
        return error.GurobiEnvironment;
    }
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    var self: Gurobi = .{
        .library = library,
        .env = env,
        .arena = undefined,
        .load_arena = std.heap.ArenaAllocator.init(gpa),
        .coefficients = try a.alloc(f64, variables),
        .lower = try a.alloc(f64, variables),
        .upper = try a.alloc(f64, variables),
        .types = try a.alloc(u8, variables),
    };
    self.arena = arena;
    var major: c_int = 0;
    var minor: c_int = 0;
    var technical: c_int = 0;
    api.GRBversion(&major, &minor, &technical);
    self.version_len = (std.fmt.bufPrint(&self.version, "{d}.{d}.{d}", .{ major, minor, technical }) catch unreachable).len;
    return self;
}

pub fn deinit(self: *Gurobi) void {
    const api = &self.library.api;
    if (self.native) |native| _ = api.GRBfreemodel(native);
    api.GRBfreeenv(self.env);
    self.library.close();
    self.arena.child_allocator.free(self.reduced_costs);
    self.arena.child_allocator.free(self.shadow_prices);
    self.load_arena.deinit();
    self.arena.deinit();
    self.* = undefined;
}

fn check(code: c_int) Error!void {
    if (code != 0) return error.GurobiFailure;
}

/// The loaded model's environment: a copy of `env` made at load time.
fn modelEnv(self: *Gurobi) ?*Env {
    const native = self.native orelse return null;
    return self.library.api.GRBgetenv(native);
}

/// Applies a parameter to the master environment (inherited by later loads)
/// and to the loaded model's copy.
fn setParam(self: *Gurobi, name: [*:0]const u8, value: [*:0]const u8) Error!void {
    const api = &self.library.api;
    if (api.GRBsetparam(self.env, name, value) != 0) return error.GurobiFailure;
    if (self.modelEnv()) |env| try check(api.GRBsetparam(env, name, value));
}

/// Gurobi parses and validates every parameter type from strings; names are
/// case-insensitive. Temporary C strings are borrowed only during this call;
/// repeated options use the last value.
pub fn setOption(self: *Gurobi, assignment: []const u8) !void {
    const separator = std.mem.indexOfScalar(u8, assignment, '=') orelse return error.InvalidSolverOption;
    if (separator == 0 or separator + 1 == assignment.len or std.mem.indexOfScalar(u8, assignment, 0) != null) return error.InvalidSolverOption;
    const a = self.arena.child_allocator;
    const name = try a.dupeSentinel(u8, assignment[0..separator], 0);
    defer a.free(name);
    const value = try a.dupeSentinel(u8, assignment[separator + 1 ..], 0);
    defer a.free(value);
    self.setParam(name, value) catch return error.InvalidSolverOption;
}

fn intAttr(self: *Gurobi, name: [*:0]const u8) ?c_int {
    var value: c_int = 0;
    if (self.library.api.GRBgetintattr(self.native.?, name, &value) != 0) return null;
    return value;
}

fn finiteAttr(self: *Gurobi, name: [*:0]const u8) ?f64 {
    var value: f64 = 0;
    if (self.library.api.GRBgetdblattr(self.native.?, name, &value) != 0 or !std.math.isFinite(value) or @abs(value) >= infinity) return null;
    return value;
}

fn countAttr(self: *Gurobi, name: [*:0]const u8) ?i64 {
    const value = self.finiteAttr(name) orelse return null;
    return if (value < 0) null else @intFromFloat(value);
}

fn clamp(value: f64) f64 {
    return std.math.clamp(value, -infinity, infinity);
}

/// Null selects the sole objective, or feasibility when there are none.
/// Multiple objectives require an explicit root index. Replaces any loaded
/// model; the native model inherits all options set so far.
pub fn load(self: *Gurobi, model: *const Model, requested: ?Model.RootIndex) Error!void {
    const m = model.matrix;
    const api = &self.library.api;
    self.loaded = false;
    self.infeasible = false;
    self.integer = false;
    if (self.native) |native| _ = api.GRBfreemodel(native);
    self.native = null;
    const n = model.variables.len;
    if (n > self.coefficients.len) return error.CapacityExceeded;
    const chosen = try model.selectObjective(requested);
    @memset(self.coefficients[0..n], 0);
    if (chosen) |objective| for (m.objective_columns[objective.start..objective.end], m.objective_values[objective.start..objective.end]) |col, value| {
        self.coefficients[col] = value;
    };
    for (model.variables, 0..) |variable, i| {
        self.lower[i] = clamp(if (variable.kind == .binary) @max(0, variable.lower) else variable.lower);
        self.upper[i] = clamp(if (variable.kind == .binary) @min(1, variable.upper) else variable.upper);
        self.types[i] = switch (variable.kind) {
            .continuous => 'C',
            .integer => 'I',
            .binary => 'B',
        };
        if (variable.kind != .continuous) self.integer = true;
        if (self.lower[i] > self.upper[i]) self.infeasible = true;
    }

    // Size the native rows first so every buffer is allocated once.
    var guarded = try std.DynamicBitSetUnmanaged.initEmpty(self.arena.child_allocator, m.lower.len);
    defer guarded.deinit(self.arena.child_allocator);
    for (model.alternatives) |alt| for (alt.start..alt.end) |row| {
        if (alt.native(row)) guarded.set(row);
    };
    var native_rows: usize = 0;
    var native_nonzeros: usize = 0;
    for (m.lower, m.upper, 0..) |lo, hi, row| {
        if (guarded.isSet(row)) continue;
        const width = m.starts[row + 1] - m.starts[row];
        const copies: usize = if (std.math.isFinite(lo) and std.math.isFinite(hi) and lo != hi) 2 else 1;
        native_rows += copies;
        native_nonzeros += copies * width;
        if (lo > hi or (width == 0 and (lo > 0 or hi < 0))) self.infeasible = true;
    }
    if (native_rows > std.math.maxInt(c_int)) return error.CapacityExceeded;
    _ = self.load_arena.reset(.retain_capacity);
    const persistent = self.load_arena.allocator();
    self.rows = try persistent.alloc(Row, native_rows);
    self.native_values = try persistent.alloc(f64, native_rows);
    // Gurobi copies these arrays; they die on return.
    var scratch = std.heap.ArenaAllocator.init(self.arena.child_allocator);
    defer scratch.deinit();
    const s = scratch.allocator();
    const begins = try s.alloc(usize, native_rows);
    const indices = try s.alloc(c_int, native_nonzeros);
    const values = try s.alloc(f64, native_nonzeros);
    const senses = try s.alloc(u8, native_rows);
    const rhs = try s.alloc(f64, native_rows);
    var next: usize = 0;
    var nonzeros: usize = 0;
    for (m.lower, m.upper, 0..) |lo, hi, row| {
        if (guarded.isSet(row)) continue;
        for (nativeSides(lo, hi)) |side| {
            begins[next] = nonzeros;
            for (m.columns[m.starts[row]..m.starts[row + 1]], m.values[m.starts[row]..m.starts[row + 1]]) |col, value| {
                indices[nonzeros] = @intCast(col);
                values[nonzeros] = value;
                nonzeros += 1;
            }
            senses[next], rhs[next] = switch (side) {
                .lower => .{ '>', lo },
                .upper => .{ '<', hi },
                .both => .{ '=', lo },
                .free => .{ '<', infinity },
            };
            self.rows[next] = .{ .row = @intCast(row), .side = side };
            next += 1;
        }
    }
    assert(next == native_rows and nonzeros == native_nonzeros);

    var created: ?*Native = null;
    try check(api.GRBnewmodel(self.env, &created, "mica", @intCast(n), self.coefficients.ptr, self.lower.ptr, self.upper.ptr, self.types.ptr, null));
    self.native = created.?;
    errdefer {
        _ = api.GRBfreemodel(self.native.?);
        self.native = null;
    }
    if (self.warnings) |warnings| try check(api.GRBsetlogcallbackfunc(self.native.?, Adapter.logCallback, warnings));
    self.objective_offset = if (chosen) |objective| objective.offset else 0;
    try check(api.GRBsetdblattr(self.native.?, "ObjCon", self.objective_offset));
    try check(api.GRBsetintattr(self.native.?, "ModelSense", if (chosen != null and chosen.?.maximize) -1 else 1));
    // Keep the native model complete for export, including contradictory rows.
    if (native_rows > 0) try check(api.GRBXaddconstrs(self.native.?, @intCast(native_rows), native_nonzeros, begins.ptr, indices.ptr, values.ptr, senses.ptr, rhs.ptr, null));
    try self.addIndicators(s, model);
    try check(api.GRBupdatemodel(self.native.?));
    self.model_rows = m.lower.len;
    self.columns = n;
    self.loaded = true;
}

/// A big-M coefficient from which the alternative's rows are stated as
/// indicator constraints: at Gurobi's integrality tolerance (1e-5) its rows
/// would be loose by 1e-2 and more.
pub const indicator_big_m = 1e3;

/// Indicator constraints for the rows of alternatives with a large big-M
/// (module comment). `s` holds scratch for the call.
fn addIndicators(self: *Gurobi, s: std.mem.Allocator, model: *const Model) Error!void {
    const m = &model.matrix;
    const api = &self.library.api;
    for (model.alternatives) |alternative| {
        if (alternative.literal) continue;
        for (alternative.start..alternative.end, alternative.comparisons) |row, comparison| {
            const columns = m.columns[m.starts[row]..m.starts[row + 1]];
            const values = m.values[m.starts[row]..m.starts[row + 1]];
            if (comparison.encoding != .native) continue;
            const indices = try s.alloc(c_int, columns.len);
            for (columns, indices) |col, *index| index.* = @intCast(col);
            try check(api.GRBaddgenconstrIndicator(
                self.native.?,
                null,
                @intCast(alternative.indicator),
                @intFromBool(alternative.active),
                @intCast(columns.len),
                indices.ptr,
                values.ptr,
                if (comparison.upper) '<' else '>',
                comparison.bound,
            ));
        }
    }
}

fn normalizedStatus(status: c_int) i32 {
    const S = Solver.Status;
    return switch (status) {
        Status.loaded => S.not_started,
        Status.optimal => S.optimal,
        Status.infeasible => S.infeasible,
        Status.inf_or_unbd => S.unbounded_or_infeasible,
        Status.unbounded => S.unbounded,
        Status.cutoff => S.objective_bound,
        Status.iteration_limit, Status.node_limit => S.iteration_limit,
        Status.time_limit, Status.work_limit => S.time_limit,
        Status.solution_limit => S.solution_limit,
        Status.interrupted => S.interrupted,
        Status.user_obj_limit => S.objective_target,
        Status.numeric, Status.mem_limit => S.solve_error,
        else => S.unknown,
    };
}

/// Folds per-native-row values into per-model-row sums.
fn foldRows(self: *Gurobi, native: []const f64, out: []f64) void {
    assert(native.len == self.rows.len and out.len == self.model_rows);
    @memset(out, 0);
    for (self.rows, native) |row, value| out[row.row] += value;
}

pub fn run(self: *Gurobi, solution: []f64) Error!Result {
    const status = progress.startWith("Solving (Gurobi)", 0, .{ .rows = self.rows.len, .model_rows = self.model_rows, .columns = self.columns, .integer = self.integer });
    const result = self.solve(solution, status) catch |e| {
        status.endWith(.{ .@"error" = @errorName(e) });
        return e;
    };
    status.endWith(result.summary());
    return result;
}

/// `run` within its progress `status`.
fn solve(self: *Gurobi, solution: []f64, status: progress.Scope) Error!Result {
    if (!self.loaded) return error.NotLoaded;
    if (solution.len != self.columns) return error.InvalidSolutionBuffer;
    if (self.infeasible) return .{ .status = Solver.Status.infeasible, .has_primal = false, .objective = null, .solve_seconds = 0, .backend = Adapter.info(self) };
    if (self.columns == 0) return .{ .status = Solver.Status.optimal, .has_primal = true, .objective = self.objective_offset, .best_bound = self.objective_offset, .solve_seconds = 0, .backend = Adapter.info(self) };
    const block = profile.beginBlock("solver.gurobi.run");
    defer profile.endBlock(block);
    const api = &self.library.api;
    const native = self.native.?;
    progress.flush();
    try check(api.GRBoptimize(native));
    var native_status = self.intAttr("Status") orelse return error.GurobiFailure;
    var seconds = self.finiteAttr("Runtime") orelse 0;
    if (native_status == Status.inf_or_unbd) {
        // Presolve's dual reductions leave the outcome ambiguous; resolve it
        // without them so infeasible runs get a diagnosis.
        const env = self.modelEnv().?;
        try check(api.GRBsetintparam(env, "DualReductions", 0));
        defer _ = api.GRBsetintparam(env, "DualReductions", 1);
        try check(api.GRBoptimize(native));
        native_status = self.intAttr("Status") orelse return error.GurobiFailure;
        seconds += self.finiteAttr("Runtime") orelse 0;
    }
    status.node.setName("Extracting solver results");
    const valid = (self.intAttr("SolCount") orelse 0) > 0;
    if (valid) try check(api.GRBgetdblattrarray(native, "X", 0, @intCast(self.columns), solution.ptr));
    var sensitivity: ?Sensitivity = null;
    if (valid and !self.integer and native_status == Status.optimal) {
        const a = self.arena.child_allocator;
        if (self.reduced_costs.len < self.columns) self.reduced_costs = try a.realloc(self.reduced_costs, self.columns);
        if (self.shadow_prices.len < self.model_rows) self.shadow_prices = try a.realloc(self.shadow_prices, self.model_rows);
        const reduced = self.reduced_costs[0..self.columns];
        const prices = self.shadow_prices[0..self.model_rows];
        const duals_ok = api.GRBgetdblattrarray(native, "RC", 0, @intCast(self.columns), reduced.ptr) == 0 and
            (self.rows.len == 0 or api.GRBgetdblattrarray(native, "Pi", 0, @intCast(self.rows.len), self.native_values.ptr) == 0);
        if (duals_ok) {
            self.foldRows(self.native_values, prices);
            sensitivity = .{ .reduced_costs = reduced, .shadow_prices = prices };
        }
    }
    const objective = if (valid) self.finiteAttr("ObjVal") else null;
    return .{
        .status = normalizedStatus(native_status),
        .backend = Adapter.info(self),
        .has_primal = valid,
        .objective = objective,
        .best_bound = if (self.integer) self.finiteAttr("ObjBound") else if (native_status == Status.optimal) objective else null,
        .mip_gap = if (self.integer and valid) self.finiteAttr("MIPGap") else null,
        .solve_seconds = seconds,
        .work = .{
            .simplex_iterations = self.countAttr("IterCount"),
            .ipm_iterations = if (self.intAttr("BarIterCount")) |count| (if (count > 0) count else null) else null,
            .mip_nodes = if (self.integer) self.countAttr("NodeCount") else null,
        },
        .sensitivity = sensitivity,
    };
}

/// The continuous relaxation of `model` in a fresh environment.
fn relaxation(gpa: std.mem.Allocator, model: *const Model, seconds: f64) !Gurobi {
    var self = try Gurobi.init(gpa, model.variables.len, null);
    errdefer self.deinit();
    try self.load(model, model.anyObjective());
    const api = &self.library.api;
    const native = self.native.?;
    if (self.columns != 0) {
        @memset(self.types[0..self.columns], 'C');
        try check(api.GRBsetcharattrarray(native, "VType", 0, @intCast(self.columns), self.types.ptr));
        try check(api.GRBupdatemodel(native));
    }
    self.integer = false;
    try check(api.GRBsetdblparam(self.modelEnv().?, "TimeLimit", seconds));
    return self;
}

fn certificate(gpa: std.mem.Allocator, model: *const Model, seconds: f64, ray: []f64) !Solver.Diagnostics.Verdict {
    assert(ray.len == model.matrix.lower.len);
    var self = try relaxation(gpa, model, seconds);
    defer self.deinit();
    const api = &self.library.api;
    const native = self.native.?;
    const env = self.modelEnv().?;
    try check(api.GRBsetintparam(env, "InfUnbdInfo", 1));
    try check(api.GRBsetintparam(env, "DualReductions", 0));
    try check(api.GRBoptimize(native));
    switch (self.intAttr("Status") orelse return .unknown) {
        Status.optimal, Status.unbounded => return .feasible,
        Status.time_limit => return .time_limit,
        Status.infeasible => {},
        else => return .unknown,
    }
    if (self.rows.len == 0 or api.GRBgetdblattrarray(native, "FarkasDual", 0, @intCast(self.rows.len), self.native_values.ptr) != 0) return .no_certificate;
    // Gurobi's multipliers are nonnegative on `<=` rows; mica's are
    // positive on lower bounds.
    for (self.native_values) |*value| value.* = -value.*;
    self.foldRows(self.native_values, ray);
    for (ray) |value| if (value != 0) return .certificate;
    return .no_certificate;
}

fn iis(gpa: std.mem.Allocator, model: *const Model, seconds: f64, rows: []Solver.Diagnostics.Member, cols: []Solver.Diagnostics.Member) !Solver.Diagnostics.Subset {
    assert(rows.len == model.matrix.lower.len and cols.len == model.variables.len);
    var self = try relaxation(gpa, model, seconds);
    defer self.deinit();
    const api = &self.library.api;
    const native = self.native.?;
    switch (api.GRBcomputeIIS(native)) {
        0 => {},
        error_iis_not_infeasible => return .{ .rows = 0, .columns = 0, .irreducible = true, .relaxation_feasible = true },
        else => return error.IisFailed,
    }
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const a = scratch.allocator();
    const in_row = try a.alloc(c_int, self.rows.len);
    const in_lower = try a.alloc(c_int, self.columns);
    const in_upper = try a.alloc(c_int, self.columns);
    if (self.rows.len != 0) try check(api.GRBgetintattrarray(native, "IISConstr", 0, @intCast(self.rows.len), in_row.ptr));
    if (self.columns != 0) {
        try check(api.GRBgetintattrarray(native, "IISLB", 0, @intCast(self.columns), in_lower.ptr));
        try check(api.GRBgetintattrarray(native, "IISUB", 0, @intCast(self.columns), in_upper.ptr));
    }
    // Per model row: bit 0 lower side, bit 1 upper side.
    const sides = try a.alloc(u2, self.model_rows);
    @memset(sides, 0);
    var general: std.ArrayList(usize) = .empty;
    for (model.alternatives) |alt| for (alt.start..alt.end) |row| {
        if (alt.native(row)) try general.append(a, row);
    };
    if (general.items.len != 0) {
        const members = try a.alloc(c_int, general.items.len);
        try check(api.GRBgetintattrarray(native, "IISGenConstr", 0, @intCast(members.len), members.ptr));
        for (general.items, members) |row, member| if (member != 0) {
            sides[row] = if (std.math.isFinite(model.matrix.upper[row])) 2 else 1;
        };
    }
    for (self.rows, in_row) |row, member| if (member != 0) {
        sides[row.row] |= switch (row.side) {
            .lower => 1,
            .upper => 2,
            .both, .free => 3,
        };
    };
    const bounds = [_]Solver.Diagnostics.Bound{ .lower, .lower, .upper, .both };
    var row_count: usize = 0;
    for (sides, 0..) |mask, row| if (mask != 0) {
        rows[row_count] = .{ .index = @intCast(row), .bound = bounds[mask] };
        row_count += 1;
    };
    var column_count: usize = 0;
    for (in_lower, in_upper, 0..) |lower, upper, col| {
        const mask: u2 = @as(u2, @intFromBool(lower != 0)) | (@as(u2, @intFromBool(upper != 0)) << 1);
        if (mask == 0) continue;
        cols[column_count] = .{ .index = @intCast(col), .bound = bounds[mask] };
        column_count += 1;
    }
    return .{ .rows = row_count, .columns = column_count, .irreducible = (self.intAttr("IISMinimal") orelse 0) != 0, .relaxation_feasible = false };
}

const Adapter = struct {
    fn cast(ptr: *anyopaque) *Gurobi {
        return @ptrCast(@alignCast(ptr));
    }
    fn warmStart(ptr: *anyopaque, values: []const f64) bool {
        const self = cast(ptr);
        if (!self.loaded or self.columns != values.len) return false;
        const attr = if (self.integer) "Start" else "PStart";
        return self.library.api.GRBsetdblattrarray(self.native.?, attr, 0, @intCast(values.len), values.ptr) == 0;
    }
    fn load(ptr: *anyopaque, model: *const Model, objective: ?Model.RootIndex) !void {
        try cast(ptr).load(model, objective);
    }
    fn setOptions(ptr: *anyopaque, options: []const []const u8) !void {
        for (options) |option| try cast(ptr).setOption(option);
    }
    fn run(ptr: *anyopaque, solution: []f64) !Result {
        return cast(ptr).run(solution);
    }
    fn info(ptr: *anyopaque) Solver.Info {
        const self = cast(ptr);
        return .{ .name = "Gurobi", .version = self.version[0..self.version_len], .file_stem = "gurobi" };
    }
    fn logCallback(message: [*:0]const u8, context: *anyopaque) callconv(.c) c_int {
        const warnings: *Solver.Warnings = @ptrCast(@alignCast(context));
        var lines = std.mem.splitScalar(u8, std.mem.span(message), '\n');
        while (lines.next()) |line| warnings.capture(line, false);
        return 0;
    }
    fn configureOutput(ptr: *anyopaque, output: Solver.Output) !void {
        const self = cast(ptr);
        self.warnings = output.warnings;
        if (output.directory) |directory| {
            const a = self.arena.child_allocator;
            const path = try std.fmt.allocPrintSentinel(a, "{s}/gurobi.log", .{directory}, 0);
            defer a.free(path);
            try self.setParam("LogFile", path);
        }
        try self.setParam("LogToConsole", "0");
        try self.setParam("OutputFlag", "1");
    }
    fn writeOptions(ptr: *anyopaque, path: [:0]const u8) !void {
        const self = cast(ptr);
        try check(self.library.api.GRBwriteparams(self.modelEnv() orelse self.env, path));
        try redactCredentials(self.arena.child_allocator, path);
    }
    fn writeModel(ptr: *anyopaque, path: [:0]const u8) !void {
        const self = cast(ptr);
        const native = self.native orelse return error.NotLoaded;
        try check(self.library.api.GRBwrite(native, path));
    }
    /// `path` must end in `.sol`; Gurobi picks the format by extension.
    fn writeSolution(ptr: *anyopaque, path: [:0]const u8) !void {
        const self = cast(ptr);
        const native = self.native orelse return error.NotLoaded;
        try check(self.library.api.GRBwrite(native, path));
    }
};

/// The native rows of a model row with bounds `lo` and `hi`, in order.
fn nativeSides(lo: f64, hi: f64) []const Side {
    const finite_lower = std.math.isFinite(lo);
    const finite_upper = std.math.isFinite(hi);
    return if (finite_lower and finite_upper)
        (if (lo == hi) &.{.both} else &.{ .lower, .upper })
    else if (finite_lower) &.{.lower} else if (finite_upper) &.{.upper} else &.{.free};
}

/// License and connection parameters that Gurobi includes in a parameter file.
/// Run artifacts are shared, so they never keep these.
const credential_prefixes = [_][]const u8{ "WLS", "CS", "Cloud", "ComputeServer", "Server", "Token", "TSPort", "LicenseID", "UserName", "JobID" };

fn isCredential(line: []const u8) bool {
    for (credential_prefixes) |prefix| if (std.ascii.startsWithIgnoreCase(line, prefix)) return true;
    return false;
}

/// Rewrites a `.prm` file without credential lines. The file is small; it is
/// read whole into `gpa`-owned memory freed on return.
fn redactCredentials(gpa: std.mem.Allocator, path: [:0]const u8) !void {
    var text: std.ArrayList(u8) = .empty;
    defer text.deinit(gpa);
    {
        const file = std.c.fopen(path, "rb") orelse return error.GurobiFailure;
        defer _ = std.c.fclose(file);
        var chunk: [4096]u8 = undefined;
        while (true) {
            const count = std.c.fread(&chunk, 1, chunk.len, file);
            try text.appendSlice(gpa, chunk[0..count]);
            if (count < chunk.len) break;
        }
    }
    const file = std.c.fopen(path, "wb") orelse return error.GurobiFailure;
    defer _ = std.c.fclose(file);
    var lines = std.mem.splitScalar(u8, text.items, '\n');
    while (lines.next()) |line| {
        if (line.len == 0 or isCredential(line)) continue;
        if (std.c.fwrite(line.ptr, 1, line.len, file) != line.len or std.c.fwrite("\n", 1, 1, file) != 1) return error.GurobiFailure;
    }
}

/// Tests skip when no Gurobi distribution or license is available.
fn testInit(variables: usize) !Gurobi {
    return Gurobi.init(std.testing.allocator, variables, null) catch |e| switch (e) {
        error.GurobiUnavailable, error.GurobiEnvironment => error.SkipZigTest,
        else => e,
    };
}

/// Two columns in [0, 100] and one row per (lower, upper) pair over x0 + x1.
fn sumModel(bounds: []const [2]f64) !Model {
    var model = try fixture.create(std.testing.allocator, 2, bounds.len);
    errdefer model.deinit();
    const a = model.arena.allocator();
    const columns = try a.alloc(u32, 2 * bounds.len);
    const values = try a.alloc(f64, 2 * bounds.len);
    for (bounds, 0..) |bound, row| {
        model.matrix.lower[row] = bound[0];
        model.matrix.upper[row] = bound[1];
        model.matrix.starts[row + 1] = @intCast(2 * (row + 1));
        columns[2 * row ..][0..2].* = .{ 0, 1 };
        values[2 * row ..][0..2].* = .{ 1, 1 };
    }
    model.matrix.columns = columns;
    model.matrix.values = values;
    try model.matrix.validate(2, bounds.len);
    return model;
}

test "diagnostic Gurobi callback groups repeated warnings within a solve" {
    var warnings: Solver.Warnings = .{};
    const text = "Warning: max constraint violation exceeds tolerance\n";
    _ = Adapter.logCallback("Presolve\n" ++ text ++ text, &warnings);
    warnings.round = 2;
    _ = Adapter.logCallback(text, &warnings);
    try std.testing.expectEqual(2, warnings.items().len);
    try std.testing.expectEqual(2, warnings.items()[0].occurrences);
    try std.testing.expectEqualStrings("constraint_violation", warnings.items()[1].category);
    const large: [2048]u8 = @splat('x');
    warnings.capture(&large, true);
    try std.testing.expectEqual(1, warnings.dropped);
}

test "Gurobi options validate names and values across parameter types" {
    var solver = try testInit(0);
    defer solver.deinit();
    for ([_][]const u8{ "TimeLimit=12.5", "MIPGap=0.01", "Threads=1", "Method=1", "presolve=0", "LogToConsole=0" }) |option| try solver.setOption(option);
    for ([_][]const u8{ "", "TimeLimit", "=1", "TimeLimit=", "NoSuchParameter=1", "TimeLimit=-1", "TimeLimit=abc", "Threads=1\x00junk" }) |option|
        try std.testing.expectError(error.InvalidSolverOption, solver.setOption(option));
}

test "Gurobi preserves MIP offsets, splits ranged rows and reuses workspace" {
    var model = try sumModel(&.{ .{ 1, 2.5 }, .{ -std.math.inf(f64), std.math.inf(f64) } });
    defer model.deinit();
    var variables = [_]Model.Variable{ model.variables[0], model.variables[1] };
    variables[0].kind = .integer;
    variables[1].kind = .binary;
    model.variables = &variables;
    var roots = [_]Model.Root{ model.roots[0], model.roots[1], .{ .root = 2, .declaration = 2, .name = "profit", .keys = &.{}, .kind = .maximize } };
    model.roots = &roots;
    var objectives = [_]Model.Matrix.Objective{.{ .root = 2, .maximize = true, .offset = 1, .start = 0, .end = 2 }};
    var columns = [_]u32{ 0, 1 };
    var costs = [_]f64{ 2, 2 };
    model.matrix.objectives = &objectives;
    model.matrix.objective_columns = &columns;
    model.matrix.objective_values = &costs;
    var backend = try testInit(2);
    defer backend.deinit();
    const solver = backend.interface();
    try solver.setOptions(&.{ "Threads=1", "Presolve=0", "Presolve=-1" });
    var solution: [2]f64 = undefined;
    for (0..2) |_| {
        try solver.load(&model, null);
        try std.testing.expectEqual(@as(usize, 3), backend.rows.len);
        const result = try solver.run(&solution);
        try std.testing.expectEqual(Solver.Status.optimal, result.status);
        try std.testing.expectEqualStrings("Gurobi", result.backend.name);
        try std.testing.expectApproxEqAbs(@as(f64, 5), result.objective.?, 1e-8);
        try std.testing.expectApproxEqAbs(@as(f64, 5), result.best_bound.?, 1e-6);
        try std.testing.expectApproxEqAbs(@as(f64, 0), result.mip_gap.?, 1e-8);
        try std.testing.expect(result.sensitivity == null);
        try std.testing.expect(result.work.mip_nodes.? >= 0);
        try std.testing.expectApproxEqAbs(@as(f64, 2), solution[0] + solution[1], 1e-8);
    }
    try std.testing.expectError(error.InvalidObjective, solver.load(&model, @fromBackingInt(0)));
    try std.testing.expectError(error.NotLoaded, solver.run(&solution));
}

test "Gurobi LP duals match objective sense and bound perturbations on ranged rows" {
    // 0 <= x0 + x1 <= 10, a ranged row whose upper side binds.
    var model = try sumModel(&.{.{ 0, 10 }});
    defer model.deinit();
    var roots = [_]Model.Root{ model.roots[0], .{ .root = 1, .declaration = 2, .name = "cost", .keys = &.{}, .kind = .minimize } };
    model.roots = &roots;
    var objectives = [_]Model.Matrix.Objective{.{ .root = 1, .maximize = false, .offset = 7, .start = 0, .end = 2 }};
    var columns = [_]u32{ 0, 1 };
    var costs = [_]f64{ 0, 0 };
    model.matrix.objectives = &objectives;
    model.matrix.objective_columns = &columns;
    model.matrix.objective_values = &costs;
    var solver = try testInit(2);
    defer solver.deinit();
    try solver.setOption("Presolve=0");
    try solver.setOption("Method=0");
    var solution: [2]f64 = undefined;
    for ([_]bool{ false, true }) |maximize| {
        objectives[0].maximize = maximize;
        const sign: f64 = if (maximize) 1 else -1;
        costs = .{ 3 * sign, -2 * sign };
        model.matrix.upper[0] = 10;
        try solver.load(&model, null);
        const result = try solver.run(&solution);
        const dual = result.sensitivity orelse return error.MissingSensitivity;
        try std.testing.expectEqual(result.objective, result.best_bound);
        try std.testing.expect(result.mip_gap == null and result.work.mip_nodes == null);
        try std.testing.expectApproxEqAbs(3 * sign, dual.shadow_prices[0], 1e-8);
        try std.testing.expectApproxEqAbs(@as(f64, 0), dual.reduced_costs[0], 1e-8);
        try std.testing.expectApproxEqAbs(-5 * sign, dual.reduced_costs[1], 1e-8);
        const price = dual.shadow_prices[0];
        model.matrix.upper[0] = 11;
        try solver.load(&model, null);
        const perturbed = try solver.run(&solution);
        try std.testing.expectApproxEqAbs(price, perturbed.objective.? - result.objective.?, 1e-8);
    }
}

test "Gurobi resolves unbounded outcomes and retains constant contradictions" {
    var model = try fixture.create(std.testing.allocator, 1, 0);
    defer model.deinit();
    var roots = [_]Model.Root{.{ .root = 0, .declaration = 1, .name = "maximum", .keys = &.{}, .kind = .maximize }};
    model.roots = &roots;
    var objectives = [_]Model.Matrix.Objective{.{ .root = 0, .maximize = true, .offset = 0, .start = 0, .end = 1 }};
    var columns = [_]u32{0};
    var coefficients = [_]f64{1};
    model.matrix.objectives = &objectives;
    model.matrix.objective_columns = &columns;
    model.matrix.objective_values = &coefficients;
    var variables = [_]Model.Variable{model.variables[0]};
    variables[0].upper = std.math.inf(f64);
    model.variables = &variables;
    var solver = try testInit(1);
    defer solver.deinit();
    var solution: [1]f64 = undefined;
    try solver.load(&model, null);
    try std.testing.expectEqual(Solver.Status.unbounded, (try solver.run(&solution)).status);

    var contradiction = try fixture.create(std.testing.allocator, 1, 1);
    defer contradiction.deinit();
    contradiction.matrix.columns = &.{};
    contradiction.matrix.values = &.{};
    contradiction.matrix.starts[1] = 0;
    contradiction.matrix.lower[0] = 1;
    try solver.load(&contradiction, null);
    try std.testing.expectError(error.InvalidSolutionBuffer, solver.run(&.{}));
    solution[0] = 42;
    const result = try solver.run(&solution);
    try std.testing.expectEqual(Solver.Status.infeasible, result.status);
    try std.testing.expect(!result.has_primal);
    try std.testing.expectEqual(@as(f64, 42), solution[0]);
}

test "Gurobi certificate and IIS fold native rows back to model rows" {
    // Row 0: x0 + x1 <= 1; row 1: 3 <= x0 + x1 <= 5 (ranged); row 2 is slack.
    var model = try sumModel(&.{ .{ -std.math.inf(f64), 1 }, .{ 3, 5 }, .{ 0, 200 } });
    defer model.deinit();
    var ray: [3]f64 = undefined;
    const verdict = certificate(std.testing.allocator, &model, 10, &ray) catch |e| switch (e) {
        error.GurobiUnavailable, error.GurobiEnvironment => return error.SkipZigTest,
        else => return e,
    };
    try std.testing.expectEqual(Solver.Diagnostics.Verdict.certificate, verdict);
    try std.testing.expect(ray[0] < 0 and ray[1] > 0);
    try std.testing.expectEqual(@as(f64, 0), ray[2]);
    // Multipliers add up to 0 >= 2: the combined row has no coefficients.
    try std.testing.expectApproxEqAbs(@as(f64, 0), ray[0] + ray[1], 1e-9);
    try std.testing.expect(ray[0] * 1 + ray[1] * 3 > 0);

    var rows: [3]Solver.Diagnostics.Member = undefined;
    var cols: [2]Solver.Diagnostics.Member = undefined;
    const subset = try iis(std.testing.allocator, &model, 10, &rows, &cols);
    try std.testing.expect(subset.irreducible and !subset.relaxation_feasible);
    try std.testing.expectEqual(@as(usize, 2), subset.rows);
    try std.testing.expectEqual(@as(usize, 0), subset.columns);
    try std.testing.expectEqual(Solver.Diagnostics.Member{ .index = 0, .bound = .upper }, rows[0]);
    try std.testing.expectEqual(Solver.Diagnostics.Member{ .index = 1, .bound = .lower }, rows[1]);

    model.matrix.lower[1] = 0;
    try std.testing.expectEqual(Solver.Diagnostics.Verdict.feasible, try certificate(std.testing.allocator, &model, 10, &ray));
    const feasible = try iis(std.testing.allocator, &model, 10, &rows, &cols);
    try std.testing.expect(feasible.relaxation_feasible);
}

test "Gurobi exports the model and its parameters" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    var model = try sumModel(&.{.{ 1, 4 }});
    defer model.deinit();
    var backend = try testInit(2);
    defer backend.deinit();
    const solver = backend.interface();
    try solver.setOptions(&.{"TimeLimit=60"});
    try solver.load(&model, null);
    const model_path = try std.fmt.allocPrintSentinel(a, "{s}/{s}.mps", .{ directory, solver.info().file_stem }, 0);
    defer a.free(model_path);
    try solver.writeModel(model_path);
    const options_path = try std.fmt.allocPrintSentinel(a, "{s}/solver.options", .{directory}, 0);
    defer a.free(options_path);
    try solver.writeOptions(options_path);
    const options = try std.Io.Dir.cwd().readFileAlloc(std.testing.io, options_path, a, .unlimited);
    defer a.free(options);
    var lines = std.mem.splitScalar(u8, options, '\n');
    var time_limit = false;
    while (lines.next()) |line| {
        try std.testing.expect(!isCredential(line));
        if (std.mem.startsWith(u8, line, "TimeLimit")) time_limit = true;
    }
    try std.testing.expect(time_limit);
    const mps = try std.Io.Dir.cwd().readFileAlloc(std.testing.io, model_path, a, .unlimited);
    defer a.free(mps);
    try std.testing.expect(std.mem.indexOf(u8, mps, "ROWS") != null);
}
