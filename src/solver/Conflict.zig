//! Infeasibility analysis of a grounded model, run once when a solve is
//! infeasible and saved with the run (see `run_results.Diagnosis`). Only
//! bounded, cheap steps run automatically, in order:
//!
//! 1. Constant contradictions: comparisons without decisions that are false.
//! 2. Integer-aware bound propagation with a minimized derivation
//!    (milliseconds even on large models).
//! 3. A Farkas certificate of the LP relaxation: the backend's dual ray, i.e.
//!    multipliers that add comparisons up to a contradiction. One LP solve,
//!    capped at `certificate_time_limit_seconds`. If the relaxation is
//!    feasible, only integrality makes the model infeasible.
//!
//! Anything more expensive (a minimal IIS, a smallest repair) is the user's
//! choice: a softened what-if model, or an explicit query.
//!
//! Lifetimes: every slice and the propagation trace are owned by the `gpa`
//! passed to `find`/`analyze` and released by `deinit`. The model is borrowed
//! and must outlive the result (the propagation trace references its matrix).
const std = @import("std");
const Model = @import("Model.zig");
const Solver = @import("Solver.zig");
const Propagation = @import("Propagation.zig");
const profile = @import("../diagnostics/profile.zig");
const assert = std.debug.assert;
const Allocator = std.mem.Allocator;
const Conflict = @This();

pub const Method = enum {
    constant_contradiction,
    bound_propagation,
    /// A Farkas certificate of the LP relaxation (`certificate`).
    lp_certificate,
    /// The LP relaxation is feasible: integrality alone makes it infeasible.
    integrality,
    /// Nothing found within the limits.
    none,

    /// The step's name in prose, as "Infeasibility diagnosis" in mica.md
    /// names it.
    pub fn label(method: Method) []const u8 {
        return switch (method) {
            .constant_contradiction => "constant contradiction",
            .bound_propagation => "bound propagation",
            .lp_certificate => "LP certificate",
            .integrality => "integrality",
            .none => "none",
        };
    }
};

method: Method,
/// Some reduction relied on integer rounding (bound propagation only).
integral: bool = false,
/// Per root: the requirement instance takes part in the reported conflict.
affected: []bool,
/// Per original comparison row: part of the reported conflict.
rows: []bool,
/// Conflicting comparisons and decision bounds.
count: usize = 0,
/// Comparisons that are false without any decisions.
constant_rows: []u32 = &.{},
/// Bound propagation trace and its (minimized) explanation.
propagation: ?Propagation = null,
explanation: ?Propagation.Explanation = null,
/// Per row: the certificate's multiplier; positive on a lower bound,
/// negative on an upper bound, zero outside the certificate. Empty unless
/// `method` is `lp_certificate`.
certificate: []f64 = &.{},
/// Why the certificate step found nothing (e.g. its time limit).
note: ?[]const u8 = null,

/// Constant contradictions, then bound propagation. `method` is `.none` if
/// neither proves infeasibility.
pub fn find(gpa: Allocator, model: *const Model) !Conflict {
    const m = model.matrix;
    var self: Conflict = .{ .method = .none, .affected = try gpa.alloc(bool, model.roots.len), .rows = &.{} };
    errdefer self.deinit(gpa);
    @memset(self.affected, false);
    self.rows = try gpa.alloc(bool, m.lower.len);
    @memset(self.rows, false);
    var constants: std.ArrayList(u32) = .empty;
    errdefer constants.deinit(gpa);
    for (m.roots, 0..) |root, row| {
        if (m.contradicts(row)) {
            self.affected[root] = true;
            self.rows[row] = true;
            try constants.append(gpa, @intCast(row));
        }
    }
    self.constant_rows = try constants.toOwnedSlice(gpa);
    if (self.constant_rows.len > 0) {
        self.method = .constant_contradiction;
        self.count = self.constant_rows.len;
        return self;
    }
    const propagation_block = profile.beginBlock("conflict.propagation");
    self.propagation = try Propagation.init(gpa, model);
    const propagation = &self.propagation.?;
    const propagated = try propagation.run(gpa);
    profile.endBlock(propagation_block);
    if (propagated == .conflict) {
        const explain_block = profile.beginBlock("conflict.explain_minimize");
        defer profile.endBlock(explain_block);
        var explanation = try propagation.explain(gpa, gpa);
        if (try propagation.minimize(gpa, explanation.rows)) {
            Propagation.freeExplanation(gpa, explanation);
            explanation = try propagation.explain(gpa, gpa);
        }
        self.explanation = explanation;
        self.method = .bound_propagation;
        self.integral = explanation.integral;
        for (explanation.rows) |row| {
            self.affected[m.roots[row]] = true;
            self.rows[row] = true;
        }
        self.count = explanation.rows.len + @intFromBool(propagation.conflict.? == .column);
        return self;
    }
    propagation.deinit(gpa);
    self.propagation = null;
    return self;
}

/// `find`, then the LP certificate if that proves nothing. For `run`.
pub fn analyze(gpa: Allocator, model: *const Model, diagnostics: Solver.Diagnostics) !Conflict {
    var self = try find(gpa, model);
    errdefer self.deinit(gpa);
    if (self.method == .none) try self.certify(gpa, model, diagnostics);
    return self;
}

/// One LP solve of the relaxation; a dual ray rarely costs more than proving
/// infeasibility did.
pub const certificate_time_limit_seconds = 10;

fn certify(self: *Conflict, gpa: Allocator, model: *const Model, diagnostics: Solver.Diagnostics) !void {
    const block = profile.beginBlock("conflict.certificate");
    defer profile.endBlock(block);
    const m = model.matrix;
    const certificate = diagnostics.certificate orelse {
        self.note = "the solver does not support LP certificates";
        return;
    };
    const ray = try gpa.alloc(f64, m.lower.len);
    errdefer gpa.free(ray);
    const verdict = try certificate(gpa, model, certificate_time_limit_seconds, ray);
    if (verdict != .certificate) {
        gpa.free(ray);
        switch (verdict) {
            .feasible => self.method = .integrality,
            .time_limit => self.note = std.fmt.comptimePrint("the LP relaxation did not finish within {d} s", .{certificate_time_limit_seconds}),
            .unknown => self.note = "the solver gave no verdict on the LP relaxation",
            .no_certificate => self.note = "the solver proved the LP relaxation infeasible without a certificate",
            .certificate => unreachable,
        }
        return;
    }
    // Drop numerical noise relative to the largest multiplier.
    var largest: f64 = 0;
    for (ray) |y| largest = @max(largest, @abs(y));
    for (ray, 0..) |*y, row| {
        if (@abs(y.*) <= 1e-9 * largest) {
            y.* = 0;
            continue;
        }
        self.affected[m.roots[row]] = true;
        self.rows[row] = true;
        self.count += 1;
    }
    self.certificate = ray;
    self.method = .lp_certificate;
}

/// Restores a saved certificate (per row, owned by `gpa` afterwards) into a
/// conflict that `find` left empty.
pub fn adoptCertificate(self: *Conflict, gpa: Allocator, model: *const Model, multipliers: []f64) void {
    assert(self.method == .none and multipliers.len == model.matrix.lower.len);
    gpa.free(self.certificate);
    for (multipliers, 0..) |y, row| if (y != 0) {
        self.affected[model.matrix.roots[row]] = true;
        self.rows[row] = true;
        self.count += 1;
    };
    self.certificate = multipliers;
    self.method = .lp_certificate;
}

pub fn deinit(self: *Conflict, gpa: Allocator) void {
    gpa.free(self.affected);
    gpa.free(self.rows);
    gpa.free(self.constant_rows);
    gpa.free(self.certificate);
    if (self.explanation) |explanation| Propagation.freeExplanation(gpa, explanation);
    if (self.propagation) |*propagation| propagation.deinit(gpa);
    self.* = undefined;
}
