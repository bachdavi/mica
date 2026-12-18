//! Infeasibility diagnosis, one benchmark per path `Conflict` and `Iis` take:
//! - a large transportation LP whose total demand exceeds total capacity.
//!   Bound propagation cannot refute it, so diagnosis falls back to the LP
//!   certificate; each phase is timed separately.
//! - a long precedence chain that bound propagation refutes, so the cost is
//!   the propagation trace and its explanation and minimization.
//! - the on-demand IIS (`solution::iis`) of a smaller transportation LP.
const std = @import("std");
const mica = @import("mica");
const Model = mica.SolverModel;
const Propagation = mica.Propagation;
const Conflict = mica.Conflict;
const Bench = mica.Bench;
const Highs = mica.Highs;
const Iis = mica.Iis;

/// `facilities` supply rows (sum over customers <= 10) and `customers` demand
/// rows (sum over facilities >= 1); infeasible when customers > 10 * facilities.
fn transportation(gpa: std.mem.Allocator, facilities: usize, customers: usize) !Model {
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    const n = facilities * customers;
    const rows = facilities + customers;
    const variables = try a.alloc(Model.Variable, n);
    for (variables, 0..) |*v, i| v.* = .{ .id = @intCast(i), .declaration = 0, .keys = &.{}, .column = 0, .name = "ship", .kind = .continuous, .lower = 0, .upper = std.math.inf(f64) };
    const roots = try a.alloc(Model.Root, rows);
    const lower = try a.alloc(f64, rows);
    const upper = try a.alloc(f64, rows);
    const owners = try a.alloc(u32, rows);
    const starts = try a.alloc(u32, rows + 1);
    const columns = try a.alloc(u32, 2 * n);
    const values = try a.alloc(f64, 2 * n);
    @memset(values, 1);
    var k: usize = 0;
    for (0..rows) |row| {
        const supply = row < facilities;
        roots[row] = .{ .declaration = if (supply) 1 else 2, .keys = &.{}, .name = if (supply) "supply" else "demand", .root = @intCast(row), .kind = .requirement };
        lower[row] = if (supply) -std.math.inf(f64) else 1;
        upper[row] = if (supply) 10 else std.math.inf(f64);
        owners[row] = @intCast(row);
        starts[row] = @intCast(k);
        // Variable f * customers + c ships from facility f to customer c.
        if (supply) {
            for (0..customers) |c| columns[k + c] = @intCast(row * customers + c);
            k += customers;
        } else {
            const customer = row - facilities;
            for (0..facilities) |f| columns[k + f] = @intCast(f * customers + customer);
            k += facilities;
        }
    }
    starts[rows] = @intCast(k);
    const model: Model = .{ .arena = arena, .variables = variables, .roots = roots, .matrix = .{ .lower = lower, .upper = upper, .starts = starts, .columns = columns, .values = values, .roots = owners, .objectives = &.{}, .objective_columns = &.{}, .objective_values = &.{} } };
    try model.matrix.validate(n, rows);
    return model;
}

test "benchmark: infeasibility diagnosis on a large transportation LP" {
    try Bench.expect(@src(), benchInfeasibilityDiagnosisOnALargeTransportationLP,
        \\facilities=70
        \\customers=1400
        \\propagation: 1.500 ms
        \\conflict (propagation + LP certificate): 489.062 ms
        \\variables=98000 rows=1470 events=98000 certificate_rows=1470
    );
}

fn benchInfeasibilityDiagnosisOnALargeTransportationLP(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const facilities = bench.parameter("facilities", 3, 70);
    const customers = bench.parameter("customers", 40, 1_400);
    var model = try transportation(gpa, facilities, customers);
    defer model.deinit();

    var propagation = try Propagation.init(gpa, &model);
    defer propagation.deinit(gpa);
    bench.start();
    const status = try propagation.run(gpa);
    bench.timing("propagation", bench.stop());

    bench.start();
    var conflict = try Conflict.analyze(gpa, &model, Highs.diagnostics);
    defer conflict.deinit(gpa);
    bench.timing("conflict (propagation + LP certificate)", bench.stop());

    try std.testing.expect(status != .conflict);
    try std.testing.expectEqual(Conflict.Method.lp_certificate, conflict.method);
    bench.report("variables={d} rows={d} events={d} certificate_rows={d}", .{ model.variables.len, model.matrix.lower.len, propagation.events.items.len, conflict.count });
}

/// Rows `x[0] >= 1` and `x[i] - x[i-1] >= 1` over reals in `[0, length / 2]`:
/// propagation raises `x[i]` to `i + 1` until it passes the upper bound, so
/// the conflict and its explanation span about `length / 2` rows.
fn chain(gpa: std.mem.Allocator, length: usize) !Model {
    var arena = std.heap.ArenaAllocator.init(gpa);
    errdefer arena.deinit();
    const a = arena.allocator();
    const variables = try a.alloc(Model.Variable, length);
    for (variables, 0..) |*v, i| v.* = .{ .id = @intCast(i), .declaration = 0, .keys = &.{}, .column = 0, .name = "start", .kind = .continuous, .lower = 0, .upper = @floatFromInt(length / 2) };
    const roots = try a.alloc(Model.Root, length);
    const lower = try a.alloc(f64, length);
    const upper = try a.alloc(f64, length);
    const owners = try a.alloc(u32, length);
    const starts = try a.alloc(u32, length + 1);
    const columns = try a.alloc(u32, 2 * length - 1);
    const values = try a.alloc(f64, 2 * length - 1);
    var k: usize = 0;
    for (0..length) |row| {
        roots[row] = .{ .declaration = 1, .keys = &.{}, .name = "precedes", .root = @intCast(row), .kind = .requirement };
        lower[row] = 1;
        upper[row] = std.math.inf(f64);
        owners[row] = @intCast(row);
        starts[row] = @intCast(k);
        if (row > 0) {
            columns[k] = @intCast(row - 1);
            values[k] = -1;
            k += 1;
        }
        columns[k] = @intCast(row);
        values[k] = 1;
        k += 1;
    }
    starts[length] = @intCast(k);
    const model: Model = .{ .arena = arena, .variables = variables, .roots = roots, .matrix = .{ .lower = lower, .upper = upper, .starts = starts, .columns = columns, .values = values, .roots = owners, .objectives = &.{}, .objective_columns = &.{}, .objective_values = &.{} } };
    try model.matrix.validate(length, length);
    return model;
}

test "benchmark: infeasibility diagnosis by bound propagation on a long chain" {
    try Bench.expect(@src(), benchInfeasibilityDiagnosisByBoundPropagationOnALongChain,
        \\length=10000000
        \\conflict (propagation + explain + minimize): 368.469 ms
        \\variables=10000000 rows=10000000 events=5000000 conflict_rows=5000001
    );
}

fn benchInfeasibilityDiagnosisByBoundPropagationOnALongChain(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const length = bench.parameter("length", 64, 10_000_000);
    var model = try chain(gpa, length);
    defer model.deinit();
    bench.start();
    var conflict = try Conflict.find(gpa, &model);
    const elapsed = bench.stop();
    defer conflict.deinit(gpa);
    try std.testing.expectEqual(Conflict.Method.bound_propagation, conflict.method);
    try std.testing.expect(conflict.count > 0);
    bench.timing("conflict (propagation + explain + minimize)", elapsed);
    bench.report("variables={d} rows={d} events={d} conflict_rows={d}", .{ model.variables.len, model.matrix.lower.len, conflict.propagation.?.events.items.len, conflict.count });
}

test "benchmark: IIS of an infeasible transportation LP" {
    try Bench.expect(@src(), benchIISOfAnInfeasibleTransportationLP,
        \\facilities=10
        \\customers=135
        \\IIS: 1956.005 ms
        \\variables=1350 rows=145 iis_rows=111 iis_columns=340 irreducible=true
    );
}

fn benchIISOfAnInfeasibleTransportationLP(comptime benchmark_site: std.builtin.SourceLocation) !void {
    const gpa = std.testing.allocator;
    var bench: Bench = .init(benchmark_site);
    defer bench.deinit();
    const facilities = bench.parameter("facilities", 2, 10);
    const customers = bench.parameter("customers", 25, 135);
    var model = try transportation(gpa, facilities, customers);
    defer model.deinit();
    bench.start();
    var iis = try Iis.compute(gpa, &model, Highs.diagnostics);
    const elapsed = bench.stop();
    defer iis.deinit(gpa);
    try std.testing.expect(!iis.relaxation_feasible);
    try std.testing.expect(iis.rows.len > 0);
    bench.timing("IIS", elapsed);
    bench.report("variables={d} rows={d} iis_rows={d} iis_columns={d} irreducible={}", .{ model.variables.len, model.matrix.lower.len, iis.rows.len, iis.columns.len, iis.irreducible });
}
