//! Selects and owns one solver backend (see `backend/`).
const std = @import("std");
const Solver = @import("Solver.zig");
const Highs = @import("backend/Highs.zig");
const Gurobi = @import("backend/Gurobi.zig");
const backend_kind = @import("backend_kind.zig");
const Model = @import("Model.zig");
const Constraints = @import("Constraints.zig");
const Air = @import("../language/Air.zig");

pub const Kind = backend_kind.Kind;

pub fn indicatorPolicy(kind: Kind) Constraints.Policy {
    return switch (kind) {
        .highs => .linear,
        .gurobi => .{ .native_from = Gurobi.indicator_big_m },
    };
}

pub fn diagnostics(kind: Kind) Solver.Diagnostics {
    return switch (kind) {
        .highs => Highs.diagnostics,
        .gurobi => Gurobi.diagnostics,
    };
}

/// Owns the backend; `interface` borrows it, so the instance must not move
/// afterwards.
pub const Instance = union(Kind) {
    highs: Highs,
    gurobi: Gurobi,

    /// `report` receives backend messages that explain an init failure.
    pub fn init(kind: Kind, gpa: std.mem.Allocator, variables: usize, report: ?*std.Io.Writer) !Instance {
        return switch (kind) {
            .highs => .{ .highs = try Highs.init(gpa, variables) },
            .gurobi => .{ .gurobi = try Gurobi.init(gpa, variables, report) },
        };
    }

    pub fn deinit(self: *Instance) void {
        switch (self.*) {
            inline else => |*backend| backend.deinit(),
        }
        self.* = undefined;
    }

    pub fn interface(self: *Instance) Solver {
        return switch (self.*) {
            inline else => |*backend| backend.interface(),
        };
    }
};

test "backend names round-trip through solver info" {
    try std.testing.expectEqual(Kind.highs, Kind.fromName("HiGHS").?);
    try std.testing.expectEqual(Kind.gurobi, Kind.fromName("Gurobi").?);
    try std.testing.expect(Kind.fromName("unknown") == null);
    var instance = try Instance.init(.highs, std.testing.allocator, 0, null);
    defer instance.deinit();
    try std.testing.expectEqualStrings("HiGHS", instance.interface().info().name);
}
