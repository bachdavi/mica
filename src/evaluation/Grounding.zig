//! Decision-dependent state the evaluator builds while it runs: solver
//! variables, interned affine forms, constraint rows, and guard sets. Relations
//! refer to these by ID in physical `u64` columns.
//!
//! - A form is `offset + sum(coefficient * variable)` with terms sorted by
//!   variable and no zero coefficients. A leaf `0 + 1 * variable` encodes
//!   its variable directly; other forms are interned. Equal expressions
//!   have equal IDs so set operations compare them like values.
//! - A row is one constraint `lower <= terms <= upper` (sense `closed`),
//!   `lower < terms < upper` (`strict`, one bound infinite) or `terms !=
//!   lower` (`not_equal`, `lower == upper`), interned by content and built
//!   directly from an accumulated `expression <cmp> 0` (no form is interned
//!   for it). Row 0 is the false row `0 >= 1`. Strict and `!=` rows come from
//!   strict comparisons and from complementing a row (`complement`, for
//!   negation); the solver model tightens them over integer decisions
//!   (`evaluation/model.zig`), as solvers state only closed rows.
//! - A guard set is a sorted set of rows that must all hold; conjunction is
//!   union. IDs are canonical: 0 is the empty set (true), `1 + r` is `{row r}`
//!   (so 1, `{row 0}`, is false), and sets of several rows are interned with
//!   `multiple_rows` set. One-row sets, the common case, need no table.
//! - Coefficients, offsets and bounds are exact rationals (`Number`), as in
//!   the semantics (`semantics/Mica/Symbolic.lean`): sums and products of
//!   forms never round. A number no f64 equals is interned in `rationals`;
//!   consumers read the nearest f64 with `rounded`.
//!
//! Lifetimes: everything is owned by the Grounding and lives until `deinit`;
//! variable keys are copied into its arena, so evaluation storage may be freed.
const std = @import("std");
const assert = std.debug.assert;
const Air = @import("../language/Air.zig");
const types = @import("../types.zig");
const Plan = @import("../planning/Plan.zig");
const exact = @import("exact.zig");
const Allocator = std.mem.Allocator;
const Grounding = @This();

/// An exact number. A non-NaN f64 is itself (finite, except infinite row
/// bounds); a quiet NaN carries an index: with `interned_tag` into
/// `rationals` (a value no f64 equals), with `slot_tag` into `slots` (a
/// partial sum while a form accumulates). Interning makes the encoding
/// canonical, so equal numbers have equal bits and zero is +0.
pub const Number = f64;
const nan_bits: u64 = 0x7FF8_0000_0000_0000;
const interned_tag: u64 = 1 << 50;
const slot_tag: u64 = 1 << 49;

fn box(tag: u64, index: u32) Number {
    return @bitCast(nan_bits | tag | index);
}

fn boxed(x: Number) bool {
    return std.math.isNan(x);
}

fn boxIndex(x: Number) u32 {
    return @truncate(@as(u64, @bitCast(x)));
}

fn isSlot(x: Number) bool {
    return boxed(x) and @as(u64, @bitCast(x)) & slot_tag != 0;
}

pub const FormId = u64;
pub const RowId = u32;
pub const SetId = u64;
pub const VariableId = u32;

// Stored forms have u32 indices. The high bit distinguishes a bare
// variable even when its index coincides with a stored form's.
const variable_tag: FormId = 1 << 63;
// A concrete row in a symbolic column still has data arithmetic. In
// particular it is distinct from a constant affine form after cancellation.
const data_tag: FormId = 1 << 62;

pub inline fn isData(form: FormId) bool {
    return form & data_tag != 0;
}

pub inline fn variableForm(id: VariableId) FormId {
    return variable_tag | id;
}

pub inline fn asVariable(form: FormId) ?VariableId {
    if (form & variable_tag == 0) return null;
    return @intCast(form ^ variable_tag);
}

/// The most alternatives one requirement instance (or tuple) may hold
/// under; each becomes an indicator binary of the solver model.
pub const max_alternatives = 1024;
pub const true_set: SetId = 0;
pub const false_set: SetId = 1;

pub const Error = Allocator.Error || error{ NonFiniteAffineValue, TooManyAffineValues };

/// How a row's bounds constrain its terms (see the module comment).
pub const Sense = enum(u8) {
    closed,
    strict,
    not_equal,
};

pub const Variable = struct {
    declaration: Air.RelationId,
    column: u32,
    kind: Air.DecisionType,
    lower: f64,
    upper: f64,
    keys: []const types.Value,
};

gpa: Allocator,
arena: std.heap.ArenaAllocator,
variables: std.ArrayList(Variable) = .empty,
/// Unused tail of the current arena block. Earlier blocks stay live for
/// the variable records that reference their keys.
key_space: []types.Value = &.{},

form_offset: std.ArrayList(f64) = .empty,
/// Terms of form i are `term_*[form_start[i]..form_start[i + 1]]`.
form_start: std.ArrayList(u32) = .empty,
term_variable: std.ArrayList(VariableId) = .empty,
term_coefficient: std.ArrayList(f64) = .empty,
forms: std.HashMapUnmanaged(u32, void, FormContext, std.hash_map.default_max_load_percentage) = .empty,

row_lower: std.ArrayList(f64) = .empty,
row_upper: std.ArrayList(f64) = .empty,
row_sense: std.ArrayList(Sense) = .empty,
/// Terms of row i are `row_*[row_start[i]..row_start[i + 1]]`.
row_start: std.ArrayList(u32) = .empty,
row_variable: std.ArrayList(VariableId) = .empty,
row_coefficient: std.ArrayList(f64) = .empty,
rows: std.HashMapUnmanaged(u32, void, RowContext, std.hash_map.default_max_load_percentage) = .empty,
/// `row_ids[r] == r`: the member slice of the one-row set `{row r}`.
row_ids: std.ArrayList(RowId) = .empty,

/// Sets of several rows, by index; their IDs carry `multiple_rows`.
set_start: std.ArrayList(u32) = .empty,
set_member: std.ArrayList(RowId) = .empty,
sets: std.HashMapUnmanaged(u32, void, SetContext, std.hash_map.default_max_load_percentage) = .empty,

/// Interned rationals no f64 equals, with their nearest f64 (infinite when
/// out of range), by `Number` index.
rationals: std.ArrayList(exact.Rational) = .empty,
rationals_rounded: std.ArrayList(f64) = .empty,
rational_index: std.HashMapUnmanaged(u32, void, RationalContext, std.hash_map.default_max_load_percentage) = .empty,
/// Partial sums of the form being accumulated that no f64 holds exactly;
/// the first `slots_used` are live. Reused across forms.
slots: std.ArrayList(exact.Rational) = .empty,
slots_used: u32 = 0,
/// Temporaries of exact arithmetic.
scratch: exact.Scratch,
left: exact.Rational,
right: exact.Rational,
result: exact.Rational,

/// Sparse accumulator: dense coefficients (`Number`s, possibly slots) by
/// variable plus touched variables.
dense: std.ArrayList(f64) = .empty,
/// Whether a variable is in `touched`; parallel to `dense`.
marked: std.ArrayList(bool) = .empty,
touched: std.ArrayList(VariableId) = .empty,
offset: Number = 0,
accumulating: bool = false,

const multiple_rows: SetId = 1 << 63;

pub fn init(gpa: Allocator) Error!Grounding {
    // The parts are freed on their own only until `self` owns them: after
    // that, `self.deinit` frees them (once).
    var self: Grounding = parts: {
        var scratch = try exact.Scratch.init(gpa);
        errdefer scratch.deinit();
        var left = try exact.Rational.init(gpa);
        errdefer left.deinit();
        var right = try exact.Rational.init(gpa);
        errdefer right.deinit();
        const result = try exact.Rational.init(gpa);
        break :parts .{ .gpa = gpa, .arena = .init(gpa), .scratch = scratch, .left = left, .right = right, .result = result };
    };
    errdefer self.deinit();
    try self.form_start.append(gpa, 0);
    try self.set_start.append(gpa, 0);
    try self.row_start.append(gpa, 0);
    // Row 0 is the constant false constraint 0 >= 1.
    _ = try self.constant(0);
    self.begin();
    try self.addOffset(-1);
    const set = try self.finishConstraint(.greater_equal);
    assert(set == false_set);
    return self;
}

pub fn deinit(self: *Grounding) void {
    const gpa = self.gpa;
    self.variables.deinit(gpa);
    self.form_offset.deinit(gpa);
    self.form_start.deinit(gpa);
    self.term_variable.deinit(gpa);
    self.term_coefficient.deinit(gpa);
    self.forms.deinit(gpa);
    self.row_lower.deinit(gpa);
    self.row_upper.deinit(gpa);
    self.row_sense.deinit(gpa);
    self.row_start.deinit(gpa);
    self.row_variable.deinit(gpa);
    self.row_coefficient.deinit(gpa);
    self.rows.deinit(gpa);
    self.row_ids.deinit(gpa);
    self.set_start.deinit(gpa);
    self.set_member.deinit(gpa);
    self.sets.deinit(gpa);
    self.dense.deinit(gpa);
    self.marked.deinit(gpa);
    self.touched.deinit(gpa);
    for (self.rationals.items) |*r| r.deinit();
    self.rationals.deinit(gpa);
    self.rationals_rounded.deinit(gpa);
    self.rational_index.deinit(gpa);
    for (self.slots.items) |*r| r.deinit();
    self.slots.deinit(gpa);
    self.scratch.deinit();
    self.left.deinit();
    self.right.deinit();
    self.result.deinit();
    self.arena.deinit();
    self.* = undefined;
}

/// Reserve one key tuple per row and one variable per decision column.
/// Successive declarations share the variable arrays, so keep geometric
/// growth for many small declarations without oversizing a large first one.
pub fn reserveDecisions(self: *Grounding, rows: usize, keys: usize, columns: usize) Error!void {
    const additional = std.math.mul(usize, rows, columns) catch return error.TooManyAffineValues;
    const total = std.math.add(usize, self.variables.items.len, additional) catch return error.TooManyAffineValues;
    if (total != 0 and total - 1 > std.math.maxInt(VariableId)) return error.TooManyAffineValues;
    const capacity = self.variables.capacity;
    if (total > capacity) {
        const target = @max(total, capacity +| capacity / 2);
        try self.variables.ensureTotalCapacityPrecise(self.gpa, target);
        try self.dense.ensureTotalCapacityPrecise(self.gpa, target);
        try self.marked.ensureTotalCapacityPrecise(self.gpa, target);
    }
    const cells = std.math.mul(usize, rows, keys) catch return error.OutOfMemory;
    if (cells > self.key_space.len) self.key_space = try self.arena.allocator().alloc(types.Value, cells);
}

/// Adds a variable and returns its leaf form. Keys are copied.
pub fn addVariable(self: *Grounding, variable: Variable) Error!FormId {
    var owned = variable;
    owned.keys = try self.ownKeys(variable.keys);
    return self.addVariableOwned(owned);
}

/// `keys` copied into the grounding's arena, for `addVariableOwned`: the
/// decision columns of one key share one copy.
pub fn ownKeys(self: *Grounding, keys: []const types.Value) Allocator.Error![]const types.Value {
    const a = self.arena.allocator();
    const owned = if (keys.len <= self.key_space.len) blk: {
        const dest = self.key_space[0..keys.len];
        self.key_space = self.key_space[keys.len..];
        @memcpy(dest, keys);
        break :blk dest;
    } else try a.dupe(types.Value, keys);
    for (owned) |*key| if (key.* == .string) {
        key.string = try a.dupe(u8, key.string);
    };
    return owned;
}

/// `addVariable` of a variable whose keys `ownKeys` returned.
pub fn addVariableOwned(self: *Grounding, variable: Variable) Error!FormId {
    const id: VariableId = std.math.cast(VariableId, self.variables.items.len) orelse return error.TooManyAffineValues;
    try self.variables.append(self.gpa, variable);
    try self.dense.append(self.gpa, 0);
    try self.marked.append(self.gpa, false);
    return variableForm(id);
}

pub fn constant(self: *Grounding, value: f64) Error!FormId {
    self.begin();
    try self.addOffset(value);
    return self.finish();
}

pub fn liftData(self: *Grounding, value: f64) Error!FormId {
    return data_tag | try self.constant(value);
}

/// Round a data-only result before it participates in row identity.
pub fn finishData(self: *Grounding) Error!FormId {
    assert(self.accumulating and self.touched.items.len == 0);
    const value = self.rounded(try self.settle(self.offset));
    self.abort();
    return self.liftData(value);
}

pub fn offsetOf(self: *const Grounding, form: FormId) Number {
    if (asVariable(form) != null) return 0;
    return self.form_offset.items[@intCast(form & ~data_tag)];
}

/// The f64 nearest to an interned number (offsets, coefficients and bounds
/// of finished forms and rows).
pub fn rounded(self: *const Grounding, x: Number) f64 {
    if (!boxed(x)) return x;
    assert(!isSlot(x));
    return self.rationals_rounded.items[boxIndex(x)];
}

/// Append the nearest f64 of each of `numbers` to `output`.
pub fn appendRounded(self: *const Grounding, gpa: Allocator, output: *std.ArrayList(f64), numbers: []const Number) Allocator.Error!void {
    // Without interned rationals every number is its own f64.
    if (self.rationals.items.len == 0) return output.appendSlice(gpa, numbers);
    try output.ensureUnusedCapacity(gpa, numbers.len);
    for (numbers) |x| output.appendAssumeCapacity(self.rounded(x));
}

/// Stored forms only: handle `asVariable` first. Decode coefficients with `rounded`.
pub fn termsOf(self: *const Grounding, form: FormId) struct { variables: []const VariableId, coefficients: []const Number } {
    assert(asVariable(form) == null);
    const index: usize = @intCast(form & ~data_tag);
    const start = self.form_start.items[index];
    const end = self.form_start.items[index + 1];
    return .{ .variables = self.term_variable.items[start..end], .coefficients = self.term_coefficient.items[start..end] };
}

/// Start accumulating a new form. Only one form is accumulated at a time.
pub fn begin(self: *Grounding) void {
    assert(!self.accumulating);
    assert(self.touched.items.len == 0 and self.slots_used == 0);
    self.accumulating = true;
    self.offset = 0;
}

pub fn addOffset(self: *Grounding, value: Number) Error!void {
    assert(self.accumulating);
    try self.accumulate(&self.offset, value, 1);
}

pub fn addTerm(self: *Grounding, variable: VariableId, coefficient: Number) Error!void {
    assert(self.accumulating);
    try self.touch(variable);
    try self.accumulate(&self.dense.items[variable], coefficient, 1);
}

inline fn touch(self: *Grounding, variable: VariableId) Error!void {
    if (!self.marked.items[variable]) {
        try self.touched.append(self.gpa, variable);
        self.marked.items[variable] = true;
    }
}

/// Add `coefficient * form`, exactly.
pub fn addForm(self: *Grounding, form: FormId, coefficient: Number) Error!void {
    assert(self.accumulating);
    if (asVariable(form)) |id| return self.addTerm(id, coefficient);
    try self.accumulate(&self.offset, coefficient, self.offsetOf(form));
    const terms = self.termsOf(form);
    for (terms.variables, terms.coefficients) |variable, value| {
        try self.touch(variable);
        try self.accumulate(&self.dense.items[variable], coefficient, value);
    }
}

/// Divide the accumulated expression by `divisor`, exactly (a mean).
pub fn divide(self: *Grounding, divisor: u64) Error!void {
    assert(self.accumulating and divisor > 0);
    try self.divideNumber(&self.offset, divisor);
    for (self.touched.items) |variable| try self.divideNumber(&self.dense.items[variable], divisor);
}

fn divideNumber(self: *Grounding, target: *Number, divisor: u64) Error!void {
    if (!boxed(target.*) and divisor <= 1 << 53) {
        if (exact.divExact(target.*, @floatFromInt(divisor))) |q| {
            target.* = q;
            return;
        }
    }
    const slot = &self.slots.items[try self.slotOf(target)];
    try self.right.num.set(divisor);
    try self.right.den.set(1);
    try slot.div(slot.view(), self.right.view(), &self.scratch);
}

/// `target += a * b`, exactly; `target` is the offset or a dense entry.
inline fn accumulate(self: *Grounding, target: *Number, a: Number, b: Number) Error!void {
    const t = target.*;
    if (!boxed(t) and !boxed(a) and !boxed(b)) {
        const product: ?f64 = if (b == 1) a else if (a == 1) b else exact.mulExact(a, b);
        if (product) |p| if (exact.addExact(t, p)) |sum| {
            target.* = sum;
            return;
        };
    }
    return self.accumulateSlow(target, a, b);
}

fn accumulateSlow(self: *Grounding, target: *Number, a: Number, b: Number) Error!void {
    const index = try self.slotOf(target);
    const va = try self.load(a, &self.left);
    const vb = try self.load(b, &self.right);
    try self.result.mul(va, vb, &self.scratch);
    const slot = &self.slots.items[index];
    try slot.add(slot.view(), self.result.view(), &self.scratch);
}

/// The slot holding `target`, moving a plain value into a new one.
fn slotOf(self: *Grounding, target: *Number) Error!u32 {
    if (isSlot(target.*)) return boxIndex(target.*);
    assert(!boxed(target.*));
    if (!std.math.isFinite(target.*)) return error.NonFiniteAffineValue;
    if (self.slots_used == self.slots.items.len) {
        try self.slots.ensureUnusedCapacity(self.gpa, 1);
        self.slots.appendAssumeCapacity(try exact.Rational.init(self.gpa));
    }
    const index = self.slots_used;
    try self.slots.items[index].setFloat(target.*);
    self.slots_used += 1;
    target.* = box(slot_tag, index);
    return index;
}

/// The exact value of `x`; a plain value is converted in `temporary`.
fn load(self: *Grounding, x: Number, temporary: *exact.Rational) Error!exact.View {
    if (!boxed(x)) {
        if (!std.math.isFinite(x)) return error.NonFiniteAffineValue;
        try temporary.setFloat(x);
        return temporary.view();
    }
    const index = boxIndex(x);
    return if (isSlot(x)) self.slots.items[index].view() else self.rationals.items[index].view();
}

/// The canonical number equal to `r` (copied when interned).
fn intern(self: *Grounding, r: *const exact.Rational) Error!Number {
    const v = r.view();
    if (v.float()) |value| return if (value == 0) 0 else value;
    try self.rationals.ensureUnusedCapacity(self.gpa, 1);
    try self.rationals_rounded.ensureUnusedCapacity(self.gpa, 1);
    const index: u32 = std.math.cast(u32, self.rationals.items.len) orelse return error.TooManyAffineValues;
    const entry = try self.rational_index.getOrPutContextAdapted(self.gpa, v, RationalAdapter{ .store = self }, RationalContext{ .store = self });
    if (entry.found_existing) return box(interned_tag, entry.key_ptr.*);
    var copy = exact.Rational.init(self.gpa) catch |e| {
        self.rational_index.removeByPtr(entry.key_ptr);
        return e;
    };
    copy.set(v) catch |e| {
        copy.deinit();
        self.rational_index.removeByPtr(entry.key_ptr);
        return e;
    };
    const nearest = exact.nearest(self.gpa, v.num, v.den) catch |e| {
        copy.deinit();
        self.rational_index.removeByPtr(entry.key_ptr);
        return e;
    };
    entry.key_ptr.* = index;
    self.rationals.appendAssumeCapacity(copy);
    self.rationals_rounded.appendAssumeCapacity(nearest orelse if (v.num.positive) std.math.inf(f64) else -std.math.inf(f64));
    return box(interned_tag, index);
}

/// A finished number: slots are interned.
fn settle(self: *Grounding, x: Number) Error!Number {
    if (isSlot(x)) return self.intern(&self.slots.items[boxIndex(x)]);
    return if (x == 0) 0 else x;
}

/// Exact arithmetic on interned numbers (coefficient expressions).
pub inline fn add(self: *Grounding, a: Number, b: Number) Error!Number {
    if (b == 0) return a;
    if (a == 0) return b;
    if (!boxed(a) and !boxed(b)) if (exact.addExact(a, b)) |sum| return if (sum == 0) 0 else sum;
    return self.binarySlow(.add, a, b);
}

pub inline fn subtract(self: *Grounding, a: Number, b: Number) Error!Number {
    if (!boxed(a) and !boxed(b)) if (exact.addExact(a, -b)) |difference| return if (difference == 0) 0 else difference;
    return self.binarySlow(.subtract, a, b);
}

pub inline fn multiply(self: *Grounding, a: Number, b: Number) Error!Number {
    if (a == 1) return b;
    if (b == 1) return a;
    if (!boxed(a) and !boxed(b)) if (exact.mulExact(a, b)) |product| return if (product == 0) 0 else product;
    return self.binarySlow(.multiply, a, b);
}

/// `a / b` for a nonzero `b`.
pub inline fn quotient(self: *Grounding, a: Number, b: Number) Error!Number {
    assert(b != 0);
    if (!boxed(a) and !boxed(b)) if (exact.divExact(a, b)) |q| return if (q == 0) 0 else q;
    return self.binarySlow(.divide, a, b);
}

pub fn negate(self: *Grounding, a: Number) Error!Number {
    if (!boxed(a)) return if (a == 0) 0 else -a;
    try self.result.set(try self.load(a, &self.left));
    self.result.negate();
    return self.intern(&self.result);
}

fn binarySlow(self: *Grounding, op: enum { add, subtract, multiply, divide }, a: Number, b: Number) Error!Number {
    const va = try self.load(a, &self.left);
    var vb = try self.load(b, &self.right);
    if (op == .subtract) {
        if (boxed(b)) try self.right.set(vb);
        self.right.negate();
        vb = self.right.view();
    }
    switch (op) {
        .add, .subtract => try self.result.add(va, vb, &self.scratch),
        .multiply => try self.result.mul(va, vb, &self.scratch),
        .divide => try self.result.div(va, vb, &self.scratch),
    }
    return self.intern(&self.result);
}

/// Drop the form being accumulated, if any; safe after `finish`.
pub fn abort(self: *Grounding) void {
    if (!self.accumulating) return;
    self.accumulating = false;
    self.clearTouched();
}

fn clearTouched(self: *Grounding) void {
    for (self.touched.items) |variable| {
        self.dense.items[variable] = 0;
        self.marked.items[variable] = false;
    }
    self.touched.clearRetainingCapacity();
    self.offset = 0;
    self.slots_used = 0;
}

/// Canonicalize the accumulated form, interning only non-leaves.
pub fn finish(self: *Grounding) Error!FormId {
    assert(self.accumulating);
    self.accumulating = false;
    defer self.clearTouched();
    const offset = try self.settle(self.offset);
    if (!std.math.isFinite(self.rounded(offset))) return error.NonFiniteAffineValue;
    if (offset == 0 and self.touched.items.len == 1) {
        const id = self.touched.items[0];
        if (self.dense.items[id] == 1) return variableForm(id);
    }
    const start = self.term_variable.items.len;
    // Stage the candidate as the next form, then keep it only if it is new.
    const candidate: u32 = std.math.cast(u32, self.form_offset.items.len) orelse return error.TooManyAffineValues;
    try self.form_offset.ensureUnusedCapacity(self.gpa, 1);
    try self.form_start.ensureUnusedCapacity(self.gpa, 1);
    const end = try self.appendTerms(&self.term_variable, &self.term_coefficient);
    // Exact arithmetic and cancellation can also leave a bare variable.
    if (offset == 0 and end == start + 1 and self.term_coefficient.items[start] == 1) {
        const id = self.term_variable.items[start];
        self.term_variable.shrinkRetainingCapacity(start);
        self.term_coefficient.shrinkRetainingCapacity(start);
        return variableForm(id);
    }
    self.form_offset.appendAssumeCapacity(offset);
    self.form_start.appendAssumeCapacity(end);
    const context: FormContext = .{ .store = self };
    const entry = self.forms.getOrPutContext(self.gpa, candidate, context) catch |e| {
        self.dropLastForm(start);
        return e;
    };
    if (entry.found_existing) {
        self.dropLastForm(start);
        return entry.key_ptr.*;
    }
    return candidate;
}

/// Append canonical terms to either store, leaving its length unchanged on error.
fn appendTerms(self: *Grounding, variables: *std.ArrayList(VariableId), coefficients: *std.ArrayList(f64)) Error!u32 {
    const start = variables.items.len;
    assert(start == coefficients.items.len);
    try variables.ensureUnusedCapacity(self.gpa, self.touched.items.len);
    try coefficients.ensureUnusedCapacity(self.gpa, self.touched.items.len);
    errdefer {
        variables.shrinkRetainingCapacity(start);
        coefficients.shrinkRetainingCapacity(start);
    }
    std.mem.sort(VariableId, self.touched.items, {}, std.sort.asc(VariableId));
    for (self.touched.items) |variable| {
        const value = try self.settle(self.dense.items[variable]);
        if (value == 0) continue;
        if (!std.math.isFinite(self.rounded(value))) return error.NonFiniteAffineValue;
        variables.appendAssumeCapacity(variable);
        coefficients.appendAssumeCapacity(value);
    }
    return std.math.cast(u32, variables.items.len) orelse error.TooManyAffineValues;
}

fn dropLastForm(self: *Grounding, terms_start: usize) void {
    self.form_offset.items.len -= 1;
    self.form_start.items.len -= 1;
    self.term_variable.shrinkRetainingCapacity(terms_start);
    self.term_coefficient.shrinkRetainingCapacity(terms_start);
}

/// The guard set of the single constraint `form <cmp> 0`.
pub fn constraint(self: *Grounding, form: FormId, comparison: Plan.Comparison) Error!SetId {
    self.begin();
    errdefer self.abort();
    try self.addForm(form, 1);
    return self.finishConstraint(comparison);
}

/// Finish the accumulated expression as the constraint `expression <cmp> 0`
/// and return its one-row guard set.
pub fn finishConstraint(self: *Grounding, comparison: Plan.Comparison) Error!SetId {
    assert(self.accumulating);
    self.accumulating = false;
    defer self.clearTouched();
    const offset = try self.settle(self.offset);
    if (!std.math.isFinite(self.rounded(offset))) return error.NonFiniteAffineValue;
    const bound = try self.negate(offset);
    const inf = std.math.inf(f64);
    const lower: Number, const upper: Number, const sense: Sense = switch (comparison) {
        .equal => .{ bound, bound, .closed },
        .less_equal => .{ -inf, bound, .closed },
        .greater_equal => .{ bound, inf, .closed },
        .less => .{ -inf, bound, .strict },
        .greater => .{ bound, inf, .strict },
        .not_equal => .{ bound, bound, .not_equal },
    };
    const start = self.row_variable.items.len;
    const candidate = try self.stageRow(lower, upper, sense);
    _ = self.appendTerms(&self.row_variable, &self.row_coefficient) catch |e| {
        self.dropLastRow(start);
        return e;
    };
    return self.internStagedRow(candidate, start);
}

/// Reserve the next row (its terms follow) with these bounds.
fn stageRow(self: *Grounding, lower: Number, upper: Number, sense: Sense) Error!RowId {
    const candidate: RowId = std.math.cast(RowId, self.row_lower.items.len) orelse return error.TooManyAffineValues;
    try self.row_lower.ensureUnusedCapacity(self.gpa, 1);
    try self.row_upper.ensureUnusedCapacity(self.gpa, 1);
    try self.row_sense.ensureUnusedCapacity(self.gpa, 1);
    try self.row_start.ensureUnusedCapacity(self.gpa, 1);
    try self.row_ids.ensureUnusedCapacity(self.gpa, 1);
    self.row_lower.appendAssumeCapacity(lower);
    self.row_upper.appendAssumeCapacity(upper);
    self.row_sense.appendAssumeCapacity(sense);
    return candidate;
}

/// Keep the staged row `candidate`, whose terms start at `start`, unless an
/// equal row exists; its one-row guard set either way.
fn internStagedRow(self: *Grounding, candidate: RowId, start: usize) Error!SetId {
    const end = std.math.cast(u32, self.row_variable.items.len) orelse {
        self.dropLastRow(start);
        return error.TooManyAffineValues;
    };
    self.row_start.appendAssumeCapacity(end);
    self.row_ids.appendAssumeCapacity(candidate);
    const entry = self.rows.getOrPutContext(self.gpa, candidate, .{ .store = self }) catch |e| {
        self.dropLastRow(start);
        return e;
    };
    if (entry.found_existing) {
        self.dropLastRow(start);
        return singleton(entry.key_ptr.*);
    }
    return singleton(candidate);
}

/// The guard set of the negation of `row`: the row with the complementary
/// bounds (`<=` becomes `>`, `=` becomes `!=`, and back), or true/false for
/// a row without terms. Complementing twice gives the row back.
pub fn complement(self: *Grounding, row: RowId) Error!SetId {
    assert(!self.accumulating);
    if (self.rowConstant(row)) |holds| return fromBool(!holds);
    const lower = self.row_lower.items[row];
    const upper = self.row_upper.items[row];
    const sense = self.row_sense.items[row];
    const inf = std.math.inf(f64);
    const flipped: struct { Number, Number, Sense } = switch (sense) {
        .not_equal => .{ lower, upper, .closed },
        .closed => if (lower == -inf) .{ upper, inf, .strict } else if (upper == inf) .{ -inf, lower, .strict } else blk: {
            assert(@as(u64, @bitCast(lower)) == @as(u64, @bitCast(upper)));
            break :blk .{ lower, upper, .not_equal };
        },
        .strict => if (lower == -inf) .{ upper, inf, .closed } else .{ -inf, lower, .closed },
    };
    return self.withBounds(row, flipped[0], flipped[1], flipped[2]);
}

/// The row with `row`'s terms and these bounds, interned.
fn withBounds(self: *Grounding, row: RowId, lower: Number, upper: Number, sense: Sense) Error!SetId {
    const start = self.row_variable.items.len;
    const first = self.row_start.items[row];
    const count = self.row_start.items[@as(usize, row) + 1] - first;
    try self.row_variable.ensureUnusedCapacity(self.gpa, count);
    try self.row_coefficient.ensureUnusedCapacity(self.gpa, count);
    const candidate = try self.stageRow(lower, upper, sense);
    // Capacity is reserved, so the source slices stay valid while copying.
    self.row_variable.appendSliceAssumeCapacity(self.row_variable.items[first..][0..count]);
    self.row_coefficient.appendSliceAssumeCapacity(self.row_coefficient.items[first..][0..count]);
    return self.internStagedRow(candidate, start);
}

/// A strict or `!=` row as closed rows, which solvers state. Its terms are
/// integral when every variable is integer or binary and every coefficient
/// times a common power of two `s` is an integer: then `s·terms` takes only
/// integer values, so `s·terms < s·b` is `s·terms <= ceil(s·b) - 1`, and
/// `terms != b` is two closed rows (an alternative each) or always true.
pub const Closed = union(enum) {
    /// The equivalent closed row.
    row: RowId,
    /// `!=` as `terms <= b - 1/s` or `terms >= b + 1/s`.
    either: [2]RowId,
    /// A `!=` row that holds for every integral value.
    always,
    /// Not integral (a continuous variable, an inexact coefficient or
    /// bound): no closed row states it exactly.
    inexact,
};

pub fn closed(self: *Grounding, row: RowId) Error!Closed {
    const sense = self.row_sense.items[row];
    if (sense == .closed) return .{ .row = row };
    assert(self.rowConstant(row) == null);
    const scale = self.integralScale(row) orelse return .inexact;
    const lower = self.row_lower.items[row];
    const upper = self.row_upper.items[row];
    const inf = std.math.inf(f64);
    const bound = if (lower == -inf) upper else lower;
    if (boxed(bound)) return .inexact;
    const scaled = bound * scale;
    // Beyond 2^52 every f64 is an integer and the steps below would round.
    if (!(@abs(scaled) < 1 << 52)) return .inexact;
    switch (sense) {
        .closed => unreachable,
        .strict => {
            const tight = if (lower == -inf) (@ceil(scaled) - 1) / scale else (@floor(scaled) + 1) / scale;
            const set = if (lower == -inf) try self.withBounds(row, -inf, tight, .closed) else try self.withBounds(row, tight, inf, .closed);
            return .{ .row = @intCast(set - 1) };
        },
        .not_equal => {
            if (@floor(scaled) != scaled) return .always;
            const below = try self.withBounds(row, -inf, (scaled - 1) / scale, .closed);
            const above = try self.withBounds(row, (scaled + 1) / scale, inf, .closed);
            return .{ .either = .{ @intCast(below - 1), @intCast(above - 1) } };
        },
    }
}

/// The power of two that makes `row`'s terms integral, or null.
fn integralScale(self: *const Grounding, row: RowId) ?f64 {
    const terms = self.rowTerms(row);
    var scale: f64 = 1;
    for (terms.variables, terms.coefficients) |variable, coefficient| {
        if (self.variables.items[variable].kind == .continuous or boxed(coefficient)) return null;
        var bits: u32 = 0;
        while (@floor(coefficient * scale) != coefficient * scale) : (bits += 1) {
            if (bits == 52) return null;
            scale *= 2;
        }
    }
    return scale;
}

/// Whether a row without terms holds (`0` within its bounds); null for a
/// row with terms.
pub fn rowConstant(self: *const Grounding, row: RowId) ?bool {
    if (self.row_start.items[row] != self.row_start.items[@as(usize, row) + 1]) return null;
    const lower = self.sign(self.row_lower.items[row]);
    const upper = self.sign(self.row_upper.items[row]);
    return switch (self.row_sense.items[row]) {
        .closed => lower <= 0 and upper >= 0,
        .strict => lower < 0 and upper > 0,
        .not_equal => lower != 0,
    };
}

/// -1, 0 or 1. Boxed numbers are never zero.
pub fn sign(self: *const Grounding, x: Number) i2 {
    if (!boxed(x)) return if (x < 0) -1 else if (x > 0) 1 else 0;
    if (isSlot(x)) unreachable;
    return if (self.rationals.items[boxIndex(x)].num.toConst().positive) 1 else -1;
}

pub fn rowSense(self: *const Grounding, row: RowId) Sense {
    return self.row_sense.items[row];
}

/// Undo `stageRow` (and `internStagedRow`'s appends, if it got that far).
fn dropLastRow(self: *Grounding, terms_start: usize) void {
    const staged = self.row_lower.items.len - 1;
    self.row_lower.items.len -= 1;
    self.row_upper.items.len -= 1;
    self.row_sense.items.len -= 1;
    if (self.row_start.items.len > staged + 1) self.row_start.items.len -= 1;
    if (self.row_ids.items.len > staged) self.row_ids.items.len -= 1;
    self.row_variable.shrinkRetainingCapacity(terms_start);
    self.row_coefficient.shrinkRetainingCapacity(terms_start);
}

fn singleton(row: RowId) SetId {
    return @as(SetId, row) + 1;
}

/// Exact coefficients are `Number`s: decode them with `rounded`.
pub fn rowTerms(self: *const Grounding, row: RowId) struct { variables: []const VariableId, coefficients: []const Number } {
    const start = self.row_start.items[row];
    const end = self.row_start.items[@as(usize, row) + 1];
    return .{ .variables = self.row_variable.items[start..end], .coefficients = self.row_coefficient.items[start..end] };
}

pub fn fromBool(value: bool) SetId {
    return if (value) true_set else false_set;
}

/// Conjunction of two guard sets.
pub fn conjoin(self: *Grounding, left: SetId, right: SetId) Error!SetId {
    if (left == false_set or right == false_set) return false_set;
    if (left == true_set or left == right) return right;
    if (right == true_set) return left;
    const a = self.members(left);
    const b = self.members(right);
    var merged: std.ArrayList(RowId) = .empty;
    defer merged.deinit(self.gpa);
    try merged.ensureTotalCapacity(self.gpa, a.len + b.len);
    var i: usize = 0;
    var j: usize = 0;
    while (i < a.len or j < b.len) {
        if (j == b.len or (i < a.len and a[i] < b[j])) {
            merged.appendAssumeCapacity(a[i]);
            i += 1;
        } else if (i == a.len or b[j] < a[i]) {
            merged.appendAssumeCapacity(b[j]);
            j += 1;
        } else {
            merged.appendAssumeCapacity(a[i]);
            i += 1;
            j += 1;
        }
    }
    return self.internSet(merged.items);
}

pub fn members(self: *const Grounding, set: SetId) []const RowId {
    if (set == true_set) return &.{};
    if (set & multiple_rows == 0) return self.row_ids.items[@intCast(set - 1)..@intCast(set)];
    return self.multiMembers(@intCast(set & ~multiple_rows));
}

fn multiMembers(self: *const Grounding, index: u32) []const RowId {
    return self.set_member.items[self.set_start.items[index]..self.set_start.items[@as(usize, index) + 1]];
}

/// `rows` must be sorted and unique; it may not borrow this store.
fn internSet(self: *Grounding, rows: []const RowId) Error!SetId {
    assert(std.sort.isSorted(RowId, rows, {}, std.sort.asc(RowId)));
    if (rows.len == 0) return true_set;
    if (rows.len == 1) return singleton(rows[0]);
    const start = self.set_member.items.len;
    const candidate: u32 = std.math.cast(u32, self.set_start.items.len - 1) orelse return error.TooManyAffineValues;
    const end = std.math.cast(u32, start + rows.len) orelse return error.TooManyAffineValues;
    try self.set_start.ensureUnusedCapacity(self.gpa, 1);
    try self.set_member.appendSlice(self.gpa, rows);
    self.set_start.appendAssumeCapacity(end);
    const entry = self.sets.getOrPutContext(self.gpa, candidate, .{ .store = self }) catch |e| {
        self.set_start.items.len -= 1;
        self.set_member.shrinkRetainingCapacity(start);
        return e;
    };
    if (entry.found_existing) {
        self.set_start.items.len -= 1;
        self.set_member.shrinkRetainingCapacity(start);
        return multiple_rows | entry.key_ptr.*;
    }
    return multiple_rows | candidate;
}

const FormContext = struct {
    store: *const Grounding,
    pub fn hash(ctx: FormContext, form: u32) u64 {
        const terms = ctx.store.termsOf(form);
        var hasher = std.hash.Wyhash.init(0);
        hasher.update(std.mem.asBytes(&ctx.store.offsetOf(form)));
        hasher.update(std.mem.sliceAsBytes(terms.variables));
        hasher.update(std.mem.sliceAsBytes(terms.coefficients));
        return hasher.final();
    }
    pub fn eql(ctx: FormContext, a: u32, b: u32) bool {
        const x = ctx.store.termsOf(a);
        const y = ctx.store.termsOf(b);
        return @as(u64, @bitCast(ctx.store.offsetOf(a))) == @as(u64, @bitCast(ctx.store.offsetOf(b))) and
            std.mem.eql(VariableId, x.variables, y.variables) and
            std.mem.eql(u64, @ptrCast(x.coefficients), @ptrCast(y.coefficients));
    }
};

const RationalContext = struct {
    store: *const Grounding,
    pub fn hash(ctx: RationalContext, index: u32) u64 {
        return hashView(ctx.store.rationals.items[index].view());
    }
    pub fn eql(_: RationalContext, a: u32, b: u32) bool {
        return a == b;
    }
};

const RationalAdapter = struct {
    store: *const Grounding,
    pub fn hash(_: RationalAdapter, v: exact.View) u64 {
        return hashView(v);
    }
    pub fn eql(ctx: RationalAdapter, v: exact.View, index: u32) bool {
        return v.eql(ctx.store.rationals.items[index].view());
    }
};

fn hashView(v: exact.View) u64 {
    var hasher = std.hash.Wyhash.init(0);
    v.hash(&hasher);
    return hasher.final();
}

const SetContext = struct {
    store: *const Grounding,
    pub fn hash(ctx: SetContext, set: u32) u64 {
        return std.hash.Wyhash.hash(0, std.mem.sliceAsBytes(ctx.store.multiMembers(set)));
    }
    pub fn eql(ctx: SetContext, a: u32, b: u32) bool {
        return std.mem.eql(RowId, ctx.store.multiMembers(a), ctx.store.multiMembers(b));
    }
};

const RowContext = struct {
    store: *const Grounding,
    pub fn hash(ctx: RowContext, row: u32) u64 {
        const terms = ctx.store.rowTerms(row);
        var hasher = std.hash.Wyhash.init(0);
        hasher.update(std.mem.asBytes(&ctx.store.row_lower.items[row]));
        hasher.update(std.mem.asBytes(&ctx.store.row_upper.items[row]));
        hasher.update(std.mem.asBytes(&ctx.store.row_sense.items[row]));
        hasher.update(std.mem.sliceAsBytes(terms.variables));
        hasher.update(std.mem.sliceAsBytes(terms.coefficients));
        return hasher.final();
    }
    pub fn eql(ctx: RowContext, a: u32, b: u32) bool {
        const s = ctx.store;
        const x = s.rowTerms(a);
        const y = s.rowTerms(b);
        return @as(u64, @bitCast(s.row_lower.items[a])) == @as(u64, @bitCast(s.row_lower.items[b])) and
            @as(u64, @bitCast(s.row_upper.items[a])) == @as(u64, @bitCast(s.row_upper.items[b])) and
            s.row_sense.items[a] == s.row_sense.items[b] and
            std.mem.eql(VariableId, x.variables, y.variables) and
            std.mem.eql(u64, @ptrCast(x.coefficients), @ptrCast(y.coefficients));
    }
};

test "init frees everything when an allocation fails" {
    try std.testing.checkAllAllocationFailures(std.testing.allocator, struct {
        fn run(gpa: Allocator) !void {
            var grounding = try Grounding.init(gpa);
            grounding.deinit();
        }
    }.run, .{});
}

test "forms intern by value and sets by members" {
    var g = try Grounding.init(std.testing.allocator);
    defer g.deinit();
    const x = try g.addVariable(.{ .declaration = 0, .column = 0, .kind = .continuous, .lower = 0, .upper = 1, .keys = &.{.{ .string = "k" }} });
    const y = try g.addVariable(.{ .declaration = 0, .column = 0, .kind = .continuous, .lower = 0, .upper = 1, .keys = &.{} });
    // 2y + x + 3, built in two different orders, is one form.
    g.begin();
    try g.addForm(y, 2);
    try g.addForm(x, 1);
    try g.addOffset(3);
    const first = try g.finish();
    g.begin();
    try g.addOffset(3);
    try g.addForm(x, 1);
    try g.addForm(y, 1);
    try g.addForm(y, 1);
    try std.testing.expectEqual(first, try g.finish());
    try std.testing.expectEqualSlices(VariableId, &.{ 0, 1 }, g.termsOf(first).variables);
    // (2y + x + 3) - 2y - 3 must compare equal to x in a symbolic relation.
    g.begin();
    try g.addForm(first, 1);
    try g.addForm(y, -2);
    try g.addOffset(-3);
    try std.testing.expectEqual(x, try g.finish());
    try std.testing.expectEqual(0, g.offsetOf(x));
    try std.testing.expectEqual(@as(?VariableId, 0), asVariable(x));
    try std.testing.expectEqual(@as(?VariableId, 1), asVariable(y));
    // x - x cancels to the zero constant.
    g.begin();
    try g.addForm(x, 1);
    try g.addForm(x, -1);
    const cancelled = try g.finish();
    try std.testing.expectEqual(try g.constant(0), cancelled);
    const a = try g.constraint(first, .less_equal);
    const b = try g.constraint(x, .greater_equal);
    g.begin();
    try g.addForm(y, 2);
    try g.addOffset(3);
    try g.addForm(x, 1);
    try std.testing.expectEqual(a, try g.finishConstraint(.less_equal));
    const c = try g.constraint(first, .equal);
    try std.testing.expect(a != c);
    try std.testing.expectEqualSlices(RowId, &.{}, g.members(true_set));
    try std.testing.expectEqualSlices(RowId, &.{0}, g.members(false_set));
    try std.testing.expectEqualSlices(RowId, &.{@intCast(a - 1)}, g.members(a));
    try std.testing.expectEqual(@as(u32, 0), g.sets.count());
    const both = try g.conjoin(a, b);
    try std.testing.expectEqual(both, try g.conjoin(b, a));
    try std.testing.expectEqual(both, try g.conjoin(both, a));
    try std.testing.expectEqualSlices(RowId, &.{ @intCast(a - 1), @intCast(b - 1) }, g.members(both));
    try std.testing.expectEqual(@as(u32, 1), g.sets.count());
    try std.testing.expectEqual(false_set, try g.conjoin(both, false_set));
    try std.testing.expectEqual(both, try g.conjoin(true_set, both));
    try std.testing.expectEqual(@as(f64, -3), g.row_upper.items[g.members(a)[0]]);
    try std.testing.expectError(error.NonFiniteAffineValue, g.constant(std.math.inf(f64)));
}
