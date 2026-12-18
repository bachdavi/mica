//! Direct affine CSR ingestion. HiGHS owns its copy; load borrows the model only
//! for the duration of the call. run writes into caller-owned assignment storage.
const std = @import("std");
const c = @import("c");
const Model = @import("../Model.zig");
const profile = @import("../../diagnostics/profile.zig");
const progress = @import("../../diagnostics/progress.zig");
const fixture = @import("../../testing/affine_fixture.zig");
const Highs = @This();
const assert = std.debug.assert;
const Solver = @import("../Solver.zig");
pub const Error = std.mem.Allocator.Error || error{ HighsFailure, CapacityExceeded, ValueBeyondSolverRange, ObjectiveRequired, InvalidObjective, NotLoaded, InvalidSolutionBuffer };

/// HiGHS reads every finite value at or above its `infinite_bound` option
/// (default 1e20) as infinite, so a larger finite bound or coefficient would
/// change the model (or make HiGHS reject it).
const infinite_bound = 1e20;

fn representable(values: []const f64) bool {
    for (values) |value| if (std.math.isFinite(value) and @abs(value) >= infinite_bound) return false;
    return true;
}
pub const Result = Solver.Result;
pub const Sensitivity = Solver.Sensitivity;
pub const Work = Solver.Work;

/// Borrow this backend after it has reached its final address.
pub fn interface(self: *Highs) Solver {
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

fn relaxation(gpa: std.mem.Allocator, model: *const Model) !Highs {
    const n = model.variables.len;
    var self = try Highs.init(gpa, n);
    errdefer self.deinit();
    try self.load(model, model.anyObjective());
    if (n != 0) {
        @memset(self.integrality, c.kHighsVarTypeContinuous);
        try check(c.Highs_changeColsIntegralityByRange(self.handle, 0, @intCast(n - 1), self.integrality.ptr));
    }
    return self;
}

fn certificate(gpa: std.mem.Allocator, model: *const Model, seconds: f64, ray: []f64) !Solver.Diagnostics.Verdict {
    assert(ray.len == model.matrix.lower.len);
    var self = try relaxation(gpa, model);
    defer self.deinit();
    const h = self.handle;
    try check(c.Highs_setDoubleOptionValue(h, "time_limit", seconds));
    try check(c.Highs_run(h));
    switch (c.Highs_getModelStatus(h)) {
        c.kHighsModelStatusOptimal, c.kHighsModelStatusUnbounded => return .feasible,
        c.kHighsModelStatusTimeLimit => return .time_limit,
        c.kHighsModelStatusInfeasible => {},
        else => return .unknown,
    }
    var has: c.HighsInt = 0;
    return if (c.Highs_getDualRay(h, &has, ray.ptr) != c.kHighsStatusError and has != 0) .certificate else .no_certificate;
}

fn iis(gpa: std.mem.Allocator, model: *const Model, seconds: f64, rows: []Solver.Diagnostics.Member, cols: []Solver.Diagnostics.Member) !Solver.Diagnostics.Subset {
    assert(rows.len == model.matrix.lower.len and cols.len == model.variables.len);
    var self = try relaxation(gpa, model);
    defer self.deinit();
    const h = self.handle;
    try check(c.Highs_setIntOptionValue(h, "iis_strategy", c.kHighsIisStrategyFromLpRowPriority));
    try check(c.Highs_setDoubleOptionValue(h, "iis_time_limit", seconds));
    var scratch = std.heap.ArenaAllocator.init(gpa);
    defer scratch.deinit();
    const a = scratch.allocator();
    const ri = try a.alloc(c.HighsInt, rows.len);
    const ci = try a.alloc(c.HighsInt, cols.len);
    const rb = try a.alloc(c.HighsInt, rows.len);
    const cb = try a.alloc(c.HighsInt, cols.len);
    var nr: c.HighsInt = 0;
    var nc: c.HighsInt = 0;
    const started = c.Highs_getRunTime(h);
    try check(c.Highs_getIis(h, &nc, &nr, ci.ptr, ri.ptr, cb.ptr, rb.ptr, null, null));
    var sizes: [2]usize = .{ 0, 0 };
    inline for (.{ nr, nc }, .{ ri, ci }, .{ rb, cb }, .{ rows, cols }, 0..) |count, indices, bounds, members, kind| {
        if (count < 0 or count > members.len) return error.IisFailed;
        for (0..@intCast(count)) |i| {
            if (indices[i] < 0 or indices[i] >= members.len) return error.IisFailed;
            // HiGHS also lists free columns participating in a row. They
            // contribute no decision bound to the conflict.
            if (kind == 1 and bounds[i] == c.kHighsIisBoundFree) continue;
            members[sizes[kind]] = .{ .index = @intCast(indices[i]), .bound = switch (bounds[i]) {
                c.kHighsIisBoundLower => .lower,
                c.kHighsIisBoundUpper => .upper,
                else => .both,
            } };
            sizes[kind] += 1;
        }
    }
    return .{ .rows = sizes[0], .columns = sizes[1], .irreducible = c.Highs_getRunTime(h) - started < seconds, .relaxation_feasible = nc == 0 and nr == 0 };
}

const Adapter = struct {
    fn cast(ptr: *anyopaque) *Highs {
        return @ptrCast(@alignCast(ptr));
    }
    fn warmStart(ptr: *anyopaque, values: []const f64) bool {
        const self = cast(ptr);
        if (!self.loaded or self.infeasible or self.columns != values.len) return false;
        return c.Highs_setSolution(self.handle, values.ptr, null, null, null) != c.kHighsStatusError;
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
    fn info(_: *anyopaque) Solver.Info {
        return .{ .name = "HiGHS", .version = std.mem.span(c.Highs_version()), .file_stem = "highs" };
    }
    fn logCallback(_: c_int, message: [*c]const u8, data: [*c]const c.HighsCallbackDataOut, _: [*c]c.HighsCallbackDataIn, context: ?*anyopaque) callconv(.c) void {
        const warnings: *Solver.Warnings = @ptrCast(@alignCast(context.?));
        // HighsLogType::kWarning (not the API return code kHighsStatusWarning).
        if (data[0].log_type == 4) warnings.capture(std.mem.span(message), true);
    }
    fn configureOutput(ptr: *anyopaque, output: Solver.Output) !void {
        const self = cast(ptr);
        if (output.directory) |directory| {
            const a = self.arena.child_allocator;
            const path = try std.fmt.allocPrintSentinel(a, "{s}/highs.log", .{directory}, 0);
            defer a.free(path);
            try check(c.Highs_setStringOptionValue(self.handle, "log_file", path));
        }
        try check(c.Highs_setCallback(self.handle, logCallback, output.warnings));
        try check(c.Highs_startCallback(self.handle, c.kHighsCallbackLogging));
        try check(c.Highs_setBoolOptionValue(self.handle, "log_to_console", 0));
        try check(c.Highs_setBoolOptionValue(self.handle, "output_flag", 1));
    }
    /// Only options that differ from HiGHS's defaults, which the recorded
    /// version determines; Gurobi's parameter files are written the same way.
    fn writeOptions(ptr: *anyopaque, path: [:0]const u8) !void {
        try check(c.Highs_writeOptionsDeviations(cast(ptr).handle, path));
    }
    fn writeModel(ptr: *anyopaque, path: [:0]const u8) !void {
        try check(c.Highs_writeModel(cast(ptr).handle, path));
    }
    fn writeSolution(ptr: *anyopaque, path: [:0]const u8) !void {
        try check(c.Highs_writeSolution(cast(ptr).handle, path));
    }
};

fn iterationInfo(self: *Highs, name: [:0]const u8) ?i64 {
    var value: c.HighsInt = 0;
    if (c.Highs_getIntInfoValue(self.handle, name, &value) != c.kHighsStatusOk or value < 0) return null;
    return @intCast(value);
}

fn nodeInfo(self: *Highs) ?i64 {
    var value: i64 = 0;
    if (c.Highs_getInt64InfoValue(self.handle, "mip_node_count", &value) != c.kHighsStatusOk or value < 0) return null;
    return value;
}

fn normalizedStatus(status: c.HighsInt) i32 {
    const S = Solver.Status;
    return switch (status) {
        c.kHighsModelStatusNotset => S.not_started,
        c.kHighsModelStatusLoadError => S.load_error,
        c.kHighsModelStatusModelError => S.model_error,
        c.kHighsModelStatusPresolveError => S.presolve_error,
        c.kHighsModelStatusSolveError => S.solve_error,
        c.kHighsModelStatusPostsolveError => S.postsolve_error,
        c.kHighsModelStatusModelEmpty => S.empty_model,
        c.kHighsModelStatusOptimal => S.optimal,
        c.kHighsModelStatusInfeasible => S.infeasible,
        c.kHighsModelStatusUnboundedOrInfeasible => S.unbounded_or_infeasible,
        c.kHighsModelStatusUnbounded => S.unbounded,
        c.kHighsModelStatusObjectiveBound => S.objective_bound,
        c.kHighsModelStatusObjectiveTarget => S.objective_target,
        c.kHighsModelStatusTimeLimit => S.time_limit,
        c.kHighsModelStatusIterationLimit => S.iteration_limit,
        c.kHighsModelStatusSolutionLimit => S.solution_limit,
        c.kHighsModelStatusInterrupt => S.interrupted,
        else => S.unknown,
    };
}

fn finiteInfo(self: *Highs, name: [:0]const u8) ?f64 {
    var value: f64 = undefined;
    if (c.Highs_getDoubleInfoValue(self.handle, name, &value) != c.kHighsStatusOk or !std.math.isFinite(value)) return null;
    return value;
}

arena: std.heap.ArenaAllocator,
handle: *anyopaque,
coefficients: []f64,
lower: []f64,
upper: []f64,
integrality: []c.HighsInt,
loaded: bool = false,
columns: usize = 0,
rows: usize = 0,
infeasible: bool = false,
objective_offset: f64 = 0,
reduced_costs: []f64 = &.{},
shadow_prices: []f64 = &.{},

pub fn init(gpa: std.mem.Allocator, variables: usize) !Highs {
    if (variables > std.math.maxInt(c.HighsInt)) return error.CapacityExceeded;
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    const handle = c.Highs_create() orelse return error.HighsFailure;
    errdefer c.Highs_destroy(handle);
    try check(c.Highs_setBoolOptionValue(handle, "output_flag", 0));
    var result: Highs = .{ .arena = undefined, .handle = handle, .coefficients = try a.alloc(f64, variables), .lower = try a.alloc(f64, variables), .upper = try a.alloc(f64, variables), .integrality = try a.alloc(c.HighsInt, variables) };
    result.arena = arena;
    return result;
}
pub fn deinit(self: *Highs) void {
    c.Highs_destroy(self.handle);
    self.arena.child_allocator.free(self.reduced_costs);
    self.arena.child_allocator.free(self.shadow_prices);
    self.arena.deinit();
    self.* = undefined;
}
fn check(status: c.HighsInt) Error!void {
    if (status == c.kHighsStatusError) return error.HighsFailure;
}

/// HiGHS parses and validates all option types from strings. Temporary C strings
/// are borrowed only during this call; repeated options use the last value.
pub fn setOption(self: *Highs, assignment: []const u8) !void {
    const separator = std.mem.indexOfScalar(u8, assignment, '=') orelse return error.InvalidSolverOption;
    if (separator == 0 or separator + 1 == assignment.len or std.mem.indexOfScalar(u8, assignment, 0) != null) return error.InvalidSolverOption;
    const a = self.arena.child_allocator;
    const name = try a.dupeSentinel(u8, assignment[0..separator], 0);
    defer a.free(name);
    const value = try a.dupeSentinel(u8, assignment[separator + 1 ..], 0);
    defer a.free(value);
    if (c.Highs_setStringOptionValue(self.handle, name, value) != c.kHighsStatusOk) return error.InvalidSolverOption;
}

/// Null selects the sole objective, or feasibility when there are none.
/// Multiple objectives require an explicit root index.
pub fn load(self: *Highs, model: *const Model, requested: ?Model.RootIndex) Error!void {
    const m = model.matrix;
    self.loaded = false;
    self.infeasible = false;
    if (model.variables.len > self.coefficients.len or m.lower.len > std.math.maxInt(c.HighsInt) or m.values.len > std.math.maxInt(c.HighsInt)) return error.CapacityExceeded;
    const chosen = try model.selectObjective(requested);
    if (!representable(m.lower) or !representable(m.upper) or !representable(m.values) or !representable(m.objective_values)) return error.ValueBeyondSolverRange;
    for (model.variables) |variable| if (!representable(&.{ variable.lower, variable.upper })) return error.ValueBeyondSolverRange;
    @memset(self.coefficients, 0);
    if (chosen) |obj| for (m.objective_columns[obj.start..obj.end], m.objective_values[obj.start..obj.end]) |col, value| {
        self.coefficients[col] = value;
    };
    for (model.variables, 0..) |variable, i| {
        self.lower[i] = if (variable.kind == .binary) @max(0, variable.lower) else variable.lower;
        self.upper[i] = if (variable.kind == .binary) @min(1, variable.upper) else variable.upper;
        self.integrality[i] = if (variable.kind == .continuous) c.kHighsVarTypeContinuous else c.kHighsVarTypeInteger;
        if (self.lower[i] > self.upper[i]) {
            // Bounds no value satisfies (e.g. [inf, -inf] for a `choose` key
            // whose body is false): HiGHS rejects infinite lower bounds, so
            // pass a finite empty interval; the model is infeasible anyway.
            self.infeasible = true;
            self.lower[i] = 1;
            self.upper[i] = 0;
        }
    }
    try check(c.Highs_clearModel(self.handle));
    errdefer {
        _ = c.Highs_clearModel(self.handle);
    }
    const n: c.HighsInt = @intCast(model.variables.len);
    try check(c.Highs_addCols(self.handle, n, self.coefficients.ptr, self.lower.ptr, self.upper.ptr, 0, null, null, null));
    if (n > 0) try check(c.Highs_changeColsIntegralityByRange(self.handle, 0, n - 1, self.integrality.ptr));
    self.objective_offset = if (chosen) |obj| obj.offset else 0;
    try check(c.Highs_changeObjectiveOffset(self.handle, self.objective_offset));
    try check(c.Highs_changeObjectiveSense(self.handle, if (chosen != null and chosen.?.maximize) c.kHighsObjSenseMaximize else c.kHighsObjSenseMinimize));
    // HiGHS copies these arrays; native-index conversion storage dies on return.
    var scratch = std.heap.ArenaAllocator.init(self.arena.child_allocator);
    defer scratch.deinit();
    const starts = try scratch.allocator().alloc(c.HighsInt, m.starts.len);
    const indices = try scratch.allocator().alloc(c.HighsInt, m.columns.len);
    for (starts, m.starts) |*dst, src| dst.* = @intCast(src);
    for (indices, m.columns) |*dst, src| dst.* = @intCast(src);
    for (m.lower, m.upper, 0..) |lo, hi, row| {
        if (lo > hi or (m.starts[row] == m.starts[row + 1] and (lo > 0 or hi < 0))) self.infeasible = true;
    }
    // Keep the native model complete for export, including contradictory rows.
    if (m.lower.len > 0) try check(c.Highs_addRows(self.handle, @intCast(m.lower.len), m.lower.ptr, m.upper.ptr, @intCast(m.values.len), starts.ptr, indices.ptr, m.values.ptr));
    self.rows = m.lower.len;
    self.columns = model.variables.len;
    self.loaded = true;
}

pub fn run(self: *Highs, solution: []f64) Error!Result {
    var integer = false;
    for (self.integrality[0..self.columns]) |kind| integer = integer or kind != c.kHighsVarTypeContinuous;
    const status = progress.startWith("Solving (HiGHS)", 0, .{ .rows = self.rows, .columns = self.columns, .integer = integer });
    const result = self.solve(solution, status) catch |e| {
        status.endWith(.{ .@"error" = @errorName(e) });
        return e;
    };
    status.endWith(result.summary());
    return result;
}

/// `run` within its progress `status`.
fn solve(self: *Highs, solution: []f64, status: progress.Scope) Error!Result {
    if (!self.loaded) return error.NotLoaded;
    if (solution.len != self.columns) return error.InvalidSolutionBuffer;
    if (self.infeasible) return .{ .status = Solver.Status.infeasible, .has_primal = false, .objective = null, .solve_seconds = 0, .backend = Adapter.info(self) };
    if (self.columns == 0) return .{ .status = Solver.Status.optimal, .has_primal = true, .objective = self.objective_offset, .best_bound = self.objective_offset, .solve_seconds = 0, .backend = Adapter.info(self) };
    const block = profile.beginBlock("solver.highs.run");
    defer profile.endBlock(block);
    const started = c.Highs_getRunTime(self.handle);
    progress.flush();
    // HiGHS shares one scheduler between all instances on a thread and fails
    // a run whose nonzero `threads` option differs from its size. No run is
    // in progress on this thread, so a scheduler of another size can go.
    var threads: c.HighsInt = 0;
    try check(c.Highs_getIntOptionValue(self.handle, "threads", &threads));
    const scheduler_threads = c.Highs_getThreadSchedulerNumThreads();
    if (threads != 0 and scheduler_threads != 0 and threads != scheduler_threads) c.Highs_resetThreadScheduler(0);
    try check(c.Highs_run(self.handle));
    const elapsed = @max(0, c.Highs_getRunTime(self.handle) - started);
    var primal: c.HighsInt = 0;
    try check(c.Highs_getIntInfoValue(self.handle, "primal_solution_status", &primal));
    const valid = primal == c.kHighsSolutionStatusFeasible;
    status.node.setName("Extracting solver results");
    if (valid) try check(c.Highs_getSolution(self.handle, solution.ptr, null, null, null));
    const model_status = c.Highs_getModelStatus(self.handle);
    var continuous = true;
    for (self.integrality[0..self.columns]) |kind| if (kind != c.kHighsVarTypeContinuous) {
        continuous = false;
    };
    var sensitivity: ?Sensitivity = null;
    if (valid and continuous and model_status == c.kHighsModelStatusOptimal) {
        var dual: c.HighsInt = 0;
        try check(c.Highs_getIntInfoValue(self.handle, "dual_solution_status", &dual));
        if (dual == c.kHighsSolutionStatusFeasible) {
            const a = self.arena.child_allocator;
            if (self.reduced_costs.len < self.columns) self.reduced_costs = try a.realloc(self.reduced_costs, self.columns);
            if (self.shadow_prices.len < self.rows) self.shadow_prices = try a.realloc(self.shadow_prices, self.rows);
            const reduced = self.reduced_costs[0..self.columns];
            const prices = self.shadow_prices[0..self.rows];
            try check(c.Highs_getSolution(self.handle, null, reduced.ptr, null, prices.ptr));
            sensitivity = .{ .reduced_costs = reduced, .shadow_prices = prices };
        }
    }
    return .{
        .status = normalizedStatus(model_status),
        .backend = Adapter.info(self),
        .has_primal = valid,
        .objective = if (valid) c.Highs_getObjectiveValue(self.handle) else null,
        .best_bound = if (!continuous) self.finiteInfo("mip_dual_bound") else if (valid and model_status == c.kHighsModelStatusOptimal) c.Highs_getObjectiveValue(self.handle) else null,
        .mip_gap = if (!continuous and valid) self.finiteInfo("mip_gap") else null,
        .solve_seconds = elapsed,
        .work = .{
            .simplex_iterations = self.iterationInfo("simplex_iteration_count"),
            .ipm_iterations = self.iterationInfo("ipm_iteration_count"),
            .crossover_iterations = self.iterationInfo("crossover_iteration_count"),
            .pdlp_iterations = self.iterationInfo("pdlp_iteration_count"),
            .mip_nodes = if (continuous) null else self.nodeInfo(),
        },
        .sensitivity = sensitivity,
    };
}

test "HiGHS options validate names and values across option types" {
    var solver = try init(std.testing.allocator, 0);
    defer solver.deinit();
    try solver.setOption("time_limit=12.5");
    try solver.setOption("mip_max_nodes=7");
    try solver.setOption("presolve=off");
    try solver.setOption("output_flag=false");
    var seconds: f64 = 0;
    try check(c.Highs_getDoubleOptionValue(solver.handle, "time_limit", &seconds));
    try std.testing.expectEqual(@as(f64, 12.5), seconds);
    var nodes: c.HighsInt = 0;
    try check(c.Highs_getIntOptionValue(solver.handle, "mip_max_nodes", &nodes));
    try std.testing.expectEqual(@as(c.HighsInt, 7), nodes);
    for ([_][]const u8{ "", "time_limit", "=1", "time_limit=", "no_such_option=1", "time_limit=-1", "time_limit=abc", "presolve=invalid", "time_limit=1\x00junk" }) |option|
        try std.testing.expectError(error.InvalidSolverOption, solver.setOption(option));
}

test "time limit preserves an incumbent and distinguishes no solution" {
    var model = try fixture.create(std.testing.allocator, 2, 1);
    defer model.deinit();
    var variables = [_]Model.Variable{ model.variables[0], model.variables[1] };
    for (&variables) |*variable| variable.kind = .integer;
    model.variables = &variables;
    var roots = [_]Model.Root{ model.roots[0], .{ .root = 1, .declaration = 2, .name = "profit", .keys = &.{}, .kind = .maximize } };
    model.roots = &roots;
    var objectives = [_]Model.Matrix.Objective{.{ .root = 1, .maximize = true, .offset = 7, .start = 0, .end = 2 }};
    var columns = [_]u32{ 0, 1 };
    var costs = [_]f64{ 1, 1 };
    model.matrix.objectives = &objectives;
    model.matrix.objective_columns = &columns;
    model.matrix.objective_values = &costs;
    for ([_]bool{ false, true }) |seed| {
        var solver = try init(std.testing.allocator, 2);
        defer solver.deinit();
        try solver.setOption("presolve=off");
        try solver.setOption("time_limit=0");
        try solver.load(&model, null);
        const incumbent = [_]f64{ 2, 3 };
        if (seed) try std.testing.expect(solver.interface().warmStart(&incumbent));
        var solution = [_]f64{ -99, -99 };
        const result = try solver.run(&solution);
        try std.testing.expectEqual(c.kHighsModelStatusTimeLimit, result.status);
        try std.testing.expectEqual(seed, result.has_primal);
        try std.testing.expectEqual(seed, result.succeeded());
        try std.testing.expect(result.sensitivity == null);
        if (seed) {
            try std.testing.expectEqualSlices(f64, &incumbent, &solution);
            try std.testing.expectEqual(@as(?f64, 12), result.objective);
        } else {
            try std.testing.expect(result.objective == null);
            try std.testing.expectEqualSlices(f64, &.{ -99, -99 }, &solution);
        }
    }
}

test "LP dual signs match objective sense and bound perturbations; MIP has no duals" {
    var model = try fixture.create(std.testing.allocator, 2, 1);
    defer model.deinit();
    var roots = [_]Model.Root{ model.roots[0], .{ .root = 1, .declaration = 2, .name = "cost", .keys = &.{}, .kind = .minimize } };
    model.roots = &roots;
    var objectives = [_]Model.Matrix.Objective{.{ .root = 1, .maximize = false, .offset = 7, .start = 0, .end = 2 }};
    var columns = [_]u32{ 0, 1 };
    var costs = [_]f64{ -3, 2 };
    model.matrix.objectives = &objectives;
    model.matrix.objective_columns = &columns;
    model.matrix.objective_values = &costs;
    var solver = try init(std.testing.allocator, 2);
    defer solver.deinit();
    try check(c.Highs_setStringOptionValue(solver.handle, "presolve", "off"));
    try check(c.Highs_setStringOptionValue(solver.handle, "solver", "simplex"));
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
        try std.testing.expect(result.mip_gap == null);
        try std.testing.expect(result.solve_seconds.? >= 0);
        try std.testing.expect(result.work.simplex_iterations.? > 0);
        try std.testing.expect(result.work.mip_nodes == null);
        try std.testing.expectApproxEqAbs(3 * sign, dual.shadow_prices[0], 1e-8);
        try std.testing.expectApproxEqAbs(@as(f64, 0), dual.reduced_costs[0], 1e-8);
        try std.testing.expectApproxEqAbs(-2 * sign, dual.reduced_costs[1], 1e-8);
        const price = dual.shadow_prices[0];
        model.matrix.upper[0] = 11;
        try solver.load(&model, null);
        const perturbed = try solver.run(&solution);
        try std.testing.expectApproxEqAbs(price, perturbed.objective.? - result.objective.?, 1e-8);
    }
    var variables = [_]Model.Variable{ model.variables[0], model.variables[1] };
    variables[0].kind = .integer;
    model.variables = &variables;
    try check(c.Highs_setStringOptionValue(solver.handle, "solver", "choose"));
    try solver.load(&model, null);
    try std.testing.expect((try solver.run(&solution)).sensitivity == null);
}

test "affine HiGHS preserves MIP offsets and reuses workspace" {
    var model = try fixture.create(std.testing.allocator, 2, 1);
    defer model.deinit();
    var variables = [_]Model.Variable{ model.variables[0], model.variables[1] };
    variables[0].kind = .integer;
    variables[1].kind = .binary;
    model.variables = &variables;
    var roots = [_]Model.Root{ model.roots[0], .{ .root = 1, .declaration = 2, .name = "profit", .keys = &.{}, .kind = .maximize } };
    model.roots = &roots;
    var columns = [_]u32{ 0, 1 };
    var coefficients = [_]f64{ 1, 1 };
    model.matrix.columns = &columns;
    model.matrix.values = &coefficients;
    model.matrix.starts[1] = 2;
    model.matrix.upper[0] = 2.5;
    var objectives = [_]Model.Matrix.Objective{.{ .root = 1, .maximize = true, .offset = 1, .start = 0, .end = 2 }};
    var costs = [_]f64{ 2, 2 };
    model.matrix.objectives = &objectives;
    model.matrix.objective_columns = &columns;
    model.matrix.objective_values = &costs;
    try model.matrix.validate(2, 2);
    var backend = try init(std.testing.allocator, 2);
    defer backend.deinit();
    const solver = backend.interface();
    try solver.setOptions(&.{ "threads=1", "presolve=off", "presolve=on" });
    var solution: [2]f64 = undefined;
    for (0..2) |_| {
        try solver.load(&model, null);
        const result = try solver.run(&solution);
        try std.testing.expectEqual(Solver.Status.optimal, result.status);
        try std.testing.expectEqualStrings("HiGHS", result.backend.name);
        try std.testing.expectApproxEqAbs(@as(f64, 5), result.objective.?, 1e-8);
        try std.testing.expectApproxEqAbs(@as(f64, 5), result.best_bound.?, 1e-8);
        try std.testing.expectApproxEqAbs(@as(f64, 0), result.mip_gap.?, 1e-8);
        try std.testing.expect(result.work.mip_nodes.? >= 0);
        try std.testing.expectApproxEqAbs(@as(f64, 2), solution[0] + solution[1], 1e-8);
    }
    try std.testing.expectError(error.InvalidObjective, solver.load(&model, @fromBackingInt(0)));
    try std.testing.expectError(error.NotLoaded, solver.run(&solution));
}

test "affine HiGHS selects objectives explicitly and preserves unbounded outcomes" {
    var model = try fixture.create(std.testing.allocator, 1, 0);
    defer model.deinit();
    var roots = [_]Model.Root{
        .{ .root = 0, .declaration = 1, .name = "minimum", .keys = &.{}, .kind = .minimize },
        .{ .root = 1, .declaration = 2, .name = "maximum", .keys = &.{}, .kind = .maximize },
    };
    model.roots = &roots;
    var objectives = [_]Model.Matrix.Objective{
        .{ .root = 0, .maximize = false, .offset = 3, .start = 0, .end = 1 },
        .{ .root = 1, .maximize = true, .offset = 0, .start = 1, .end = 2 },
    };
    var columns = [_]u32{ 0, 0 };
    var coefficients = [_]f64{ 1, 1 };
    model.matrix.objectives = &objectives;
    model.matrix.objective_columns = &columns;
    model.matrix.objective_values = &coefficients;
    var variables = [_]Model.Variable{model.variables[0]};
    variables[0].upper = std.math.inf(f64);
    model.variables = &variables;
    var solver = try init(std.testing.allocator, 1);
    defer solver.deinit();
    var solution: [1]f64 = undefined;
    try std.testing.expectError(error.ObjectiveRequired, solver.load(&model, null));
    try solver.load(&model, @fromBackingInt(0));
    try std.testing.expectEqual(@as(?f64, 3), (try solver.run(&solution)).objective);
    try solver.load(&model, @fromBackingInt(1));
    try std.testing.expectEqual(c.kHighsModelStatusUnbounded, (try solver.run(&solution)).status);
}

test "affine HiGHS retains coefficient-free contradictions and checks buffers" {
    var model = try fixture.create(std.testing.allocator, 1, 1);
    defer model.deinit();
    model.matrix.columns = &.{};
    model.matrix.values = &.{};
    model.matrix.starts[1] = 0;
    model.matrix.lower[0] = 1;
    var solver = try init(std.testing.allocator, 1);
    defer solver.deinit();
    try solver.load(&model, null);
    try std.testing.expectError(error.InvalidSolutionBuffer, solver.run(&.{}));
    var solution = [_]f64{42};
    const result = try solver.run(&solution);
    try std.testing.expectEqual(c.kHighsModelStatusInfeasible, result.status);
    try std.testing.expect(!result.has_primal);
    try std.testing.expectEqual(@as(f64, 42), solution[0]);
}

test "affine HiGHS rejects finite values it would read as infinite" {
    var model = try fixture.create(std.testing.allocator, 1, 1);
    defer model.deinit();
    model.matrix.upper[0] = -5e299;
    var solver = try init(std.testing.allocator, 1);
    defer solver.deinit();
    try std.testing.expectError(error.ValueBeyondSolverRange, solver.load(&model, null));
    model.matrix.upper[0] = std.math.inf(f64);
    try solver.load(&model, null);
}

test "exported MPS retains constant contradictions and other rows" {
    const a = std.testing.allocator;
    var temporary = std.testing.tmpDir(.{});
    defer temporary.cleanup();
    const directory = try temporary.dir.realPathFileAlloc(std.testing.io, ".", a);
    defer a.free(directory);
    const path = try std.fmt.allocPrintSentinel(a, "{s}/model.mps", .{directory}, 0);
    defer a.free(path);
    var model = try fixture.create(a, 1, 2);
    defer model.deinit();
    model.matrix.columns = model.matrix.columns[0..1];
    model.matrix.values = model.matrix.values[0..1];
    model.matrix.starts[1] = 0;
    model.matrix.starts[2] = 1;
    model.matrix.lower[0] = 1;
    try model.matrix.validate(1, 2);
    var solver = try init(a, 1);
    defer solver.deinit();
    try solver.load(&model, null);
    try check(c.Highs_writeModel(solver.handle, path));

    var restored = try init(a, 1);
    defer restored.deinit();
    try check(c.Highs_readModel(restored.handle, path));
    try std.testing.expectEqual(@as(c.HighsInt, 2), c.Highs_getNumRow(restored.handle));
    try check(c.Highs_run(restored.handle));
    try std.testing.expectEqual(c.kHighsModelStatusInfeasible, c.Highs_getModelStatus(restored.handle));
}
