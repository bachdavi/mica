//! Borrowed solver interface. The backend must stay at a stable address and
//! outlive this value; its owner is responsible for destruction.
//! Each dispatch handles an entire model, option batch, or solution vector.
const Model = @import("Model.zig");
const fixture = @import("../testing/affine_fixture.zig");
const std = @import("std");
const assert = std.debug.assert;
const Solver = @This();
pub const Warnings = @import("Warnings.zig");
pub const Output = struct {
    directory: ?[]const u8,
    warnings: *Warnings,
};

ptr: *anyopaque,
vtable: *const VTable,

pub const VTable = struct {
    diagnostics: Diagnostics = .{},
    load: *const fn (*anyopaque, *const Model, ?Model.RootIndex) anyerror!void,
    warm_start: ?*const fn (*anyopaque, []const f64) bool = null,
    set_options: *const fn (*anyopaque, []const []const u8) anyerror!void,
    run: *const fn (*anyopaque, []f64) anyerror!Result,
    info: *const fn (*anyopaque) Info,
    configure_output: ?*const fn (*anyopaque, Output) anyerror!void = null,
    /// The options that differ from the backend's defaults.
    write_options: ?*const fn (*anyopaque, [:0]const u8) anyerror!void = null,
    /// The format follows the path's extension (`.mps` or `.lp`).
    write_model: ?*const fn (*anyopaque, [:0]const u8) anyerror!void = null,
    /// The backend's native solution file, after `run`.
    write_solution: ?*const fn (*anyopaque, [:0]const u8) anyerror!void = null,
};

/// Independent LP-relaxation operations (also usable when querying a saved
/// model without a live solver). Do not change the state of an active solve.
/// Both calls borrow the model and output buffers only for their duration.
pub const Diagnostics = struct {
    /// On `.certificate`, fills one multiplier per matrix row.
    certificate: ?*const fn (std.mem.Allocator, *const Model, f64, []f64) anyerror!Verdict = null,
    /// Fills the prefixes of the row/column buffers (one slot per input row/
    /// column) with the indexed bounds in the IIS of the supplied model.
    iis: ?*const fn (std.mem.Allocator, *const Model, f64, []Member, []Member) anyerror!Subset = null,

    pub const Verdict = enum { certificate, feasible, time_limit, no_certificate, unknown };
    pub const Bound = enum { lower, upper, both };
    pub const Member = struct { index: u32, bound: Bound };
    pub const Subset = struct { rows: usize, columns: usize, irreducible: bool, relaxation_feasible: bool };
};

pub const Info = struct {
    name: []const u8,
    version: []const u8,
    /// Base name of the backend's files in a run directory, e.g. `highs.log`.
    file_stem: []const u8 = "solver",
};

/// Stable artifact codes, independent of any backend's native status codes.
pub const Status = struct {
    pub const not_started = 0;
    pub const load_error = 1;
    pub const model_error = 2;
    pub const presolve_error = 3;
    pub const solve_error = 4;
    pub const postsolve_error = 5;
    pub const empty_model = 6;
    pub const optimal = 7;
    pub const infeasible = 8;
    pub const unbounded_or_infeasible = 9;
    pub const unbounded = 10;
    pub const objective_bound = 11;
    pub const objective_target = 12;
    pub const time_limit = 13;
    pub const iteration_limit = 14;
    pub const unknown = 15;
    pub const solution_limit = 16;
    pub const interrupted = 17;
};

pub fn statusName(status: i32) []const u8 {
    inline for (@typeInfo(Status).@"struct".decl_names) |name| {
        if (status == @field(Status, name)) return name;
    }
    return "unknown";
}

pub const Result = struct {
    status: i32,
    has_primal: bool,
    objective: ?f64,
    backend: Info = .{ .name = "unknown", .version = "" },
    best_bound: ?f64 = null,
    mip_gap: ?f64 = null,
    solve_seconds: ?f64 = null,
    work: Work = .{},
    /// Backend-owned; valid until the next load/run or backend destruction.
    sensitivity: ?Sensitivity = null,

    /// What a solve's progress span records when it ends.
    pub const Summary = struct {
        status: []const u8,
        has_primal: bool,
        objective: ?f64,
        best_bound: ?f64,
        mip_gap: ?f64,
        solve_seconds: ?f64,
        simplex_iterations: ?i64,
        ipm_iterations: ?i64,
        crossover_iterations: ?i64,
        pdlp_iterations: ?i64,
        mip_nodes: ?i64,
    };

    pub fn summary(self: Result) Summary {
        return .{
            .status = statusName(self.status),
            .has_primal = self.has_primal,
            .objective = self.objective,
            .best_bound = self.best_bound,
            .mip_gap = self.mip_gap,
            .solve_seconds = self.solve_seconds,
            .simplex_iterations = self.work.simplex_iterations,
            .ipm_iterations = self.work.ipm_iterations,
            .crossover_iterations = self.work.crossover_iterations,
            .pdlp_iterations = self.work.pdlp_iterations,
            .mip_nodes = self.work.mip_nodes,
        };
    }

    pub fn succeeded(self: Result) bool {
        if (!self.has_primal) return false;
        return switch (self.status) {
            Status.optimal, Status.time_limit, Status.iteration_limit, Status.solution_limit, Status.objective_bound, Status.objective_target => true,
            else => false,
        };
    }
};
pub const Sensitivity = struct { reduced_costs: []const f64, shadow_prices: []const f64 };
pub const Work = struct {
    simplex_iterations: ?i64 = null,
    ipm_iterations: ?i64 = null,
    crossover_iterations: ?i64 = null,
    pdlp_iterations: ?i64 = null,
    mip_nodes: ?i64 = null,
};

/// Replaces the model. Input slices are borrowed only during this call.
/// Null selects the sole objective (or feasibility); ambiguous objectives fail.
pub fn load(self: Solver, model: *const Model, objective: ?Model.RootIndex) !void {
    try self.vtable.load(self.ptr, model, objective);
}

/// Offer a primal hint after load. The backend copies it synchronously;
/// success means submitted, not necessarily feasible or used by the solve.
pub fn warmStart(self: Solver, values: []const f64) bool {
    const submit = self.vtable.warm_start orelse return false;
    return values.len != 0 and submit(self.ptr, values);
}

/// Backend-specific name=value options, applied in order, last value wins.
/// On failure preceding options may already have been applied.
pub fn setOptions(self: Solver, options: []const []const u8) !void {
    try self.vtable.set_options(self.ptr, options);
}

/// Writes all primal values in model variable order into caller-owned storage.
/// The buffer must have exactly one entry per variable; only read it when
/// has_primal is true.
pub fn run(self: Solver, solution: []f64) !Result {
    var result = try self.vtable.run(self.ptr, solution);
    result.backend = self.info();
    return result;
}

/// Returned strings must outlive the interface.
pub fn info(self: Solver) Info {
    return self.vtable.info(self.ptr);
}

pub fn configureOutput(self: Solver, output: Output) !void {
    const call = self.vtable.configure_output orelse return error.UnsupportedOperation;
    try call(self.ptr, output);
}

pub fn writeOptions(self: Solver, path: [:0]const u8) !void {
    const call = self.vtable.write_options orelse return error.UnsupportedOperation;
    try call(self.ptr, path);
}

pub fn writeModel(self: Solver, path: [:0]const u8) !void {
    const call = self.vtable.write_model orelse return error.UnsupportedOperation;
    try call(self.ptr, path);
}

pub fn writeSolution(self: Solver, path: [:0]const u8) !void {
    const call = self.vtable.write_solution orelse return error.UnsupportedOperation;
    try call(self.ptr, path);
}

test "solver dispatch supports an independent backend and optional capabilities" {
    const Fake = struct {
        columns: usize = 0,
        batches: usize = 0,
        loaded: bool = false,
        fn load(ptr: *anyopaque, model: *const Model, _: ?Model.RootIndex) !void {
            const self: *@This() = @ptrCast(@alignCast(ptr));
            self.columns = model.variables.len;
            self.loaded = true;
        }
        fn options(ptr: *anyopaque, values: []const []const u8) !void {
            const self: *@This() = @ptrCast(@alignCast(ptr));
            self.batches += 1;
            for (values) |value| if (!std.mem.eql(u8, value, "valid=1")) return error.InvalidSolverOption;
        }
        fn run(ptr: *anyopaque, values: []f64) !Result {
            const self: *@This() = @ptrCast(@alignCast(ptr));
            if (!self.loaded) return error.NotLoaded;
            if (values.len != self.columns) return error.InvalidSolutionBuffer;
            @memset(values, 1);
            return .{ .status = Status.optimal, .has_primal = true, .objective = 0 };
        }
        fn info(_: *anyopaque) Info {
            return .{ .name = "test", .version = "1" };
        }
        const table: VTable = .{ .load = @This().load, .set_options = options, .run = @This().run, .info = @This().info };
    };
    var backend: Fake = .{};
    const solver: Solver = .{ .ptr = &backend, .vtable = &Fake.table };
    try solver.setOptions(&.{ "valid=1", "valid=1" });
    try std.testing.expectEqual(@as(usize, 1), backend.batches);
    try std.testing.expectError(error.InvalidSolverOption, solver.setOptions(&.{"invalid"}));
    try std.testing.expectError(error.NotLoaded, solver.run(&.{}));
    var model = try fixture.create(std.testing.allocator, 3, 5);
    defer model.deinit();
    try solver.load(&model, null);
    var wrong_size: [1]f64 = undefined;
    try std.testing.expectError(error.InvalidSolutionBuffer, solver.run(&wrong_size));
    var values: [3]f64 = undefined;
    const result = try solver.run(&values);
    try std.testing.expectEqualSlices(f64, &.{ 1, 1, 1 }, &values);
    try std.testing.expect(result.succeeded());
    try std.testing.expectEqualStrings("test", result.backend.name);
    try std.testing.expectError(error.UnsupportedOperation, solver.writeModel("model.mps"));
    try std.testing.expectError(error.UnsupportedOperation, solver.writeSolution("model.sol"));
    try std.testing.expectError(error.UnsupportedOperation, solver.writeOptions("options"));
    var warnings: Warnings = .{};
    try std.testing.expectError(error.UnsupportedOperation, solver.configureOutput(.{ .directory = ".", .warnings = &warnings }));
}
