//! What grounding leaves for the later solves of a run with lazy
//! requirements (`Plan.Relation.round`): the evaluated relations with the
//! input snapshot they read, the grounding their rows refer to, the results
//! relations each solve fills, and the lazy requirements' instances so far.
//! `execute.ground` fills it; for any other model it is released before
//! solving. Owns every field; `deinit` releases them with the allocator
//! that made them.
const std = @import("std");
const Rounds = @This();
const DatabaseFile = @import("../storage/DatabaseFile.zig");
const Database = @import("../evaluation/Database.zig");
const Grounding = @import("../evaluation/Grounding.zig");
const RoundResults = @import("../evaluation/RoundResults.zig");
const model_builder = @import("../evaluation/model.zig");

snapshot: ?DatabaseFile = null,
state: ?Database = null,
grounding: ?Grounding = null,
results: ?RoundResults = null,
lazy: ?model_builder.Lazy = null,

/// Whether the model has a lazy requirement, and the evaluation is kept.
pub fn active(self: *const Rounds) bool {
    return if (self.lazy) |lazy| lazy.pools.len != 0 else false;
}

pub fn deinit(self: *Rounds, gpa: std.mem.Allocator) void {
    if (self.lazy) |*lazy| lazy.deinit(gpa);
    if (self.results) |*results| results.deinit(gpa);
    if (self.grounding) |*grounding| grounding.deinit();
    if (self.state) |*state| state.deinit(gpa);
    if (self.snapshot) |*file| file.deinit();
    self.* = .{};
}
