//! Solver backend names, free of C dependencies so configuration code can
//! use them without linking a backend.
const std = @import("std");

pub const Kind = enum {
    highs,
    gurobi,

    /// Inverse of `Solver.Info.name`, as saved in run metadata.
    pub fn fromName(name: []const u8) ?Kind {
        if (std.mem.eql(u8, name, "HiGHS")) return .highs;
        if (std.mem.eql(u8, name, "Gurobi")) return .gurobi;
        return null;
    }
};
