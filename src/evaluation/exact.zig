//! Exact arithmetic where the semantics is exact (`semantics/Mica`):
//! aggregate totals are rationals rounded once to their result type
//! (`Exec.lean`: `totalD`, `nearestFloatBits`), and affine forms have
//! rational coefficients (`Symbolic.lean`).
//!
//! - `FloatSum` sums f64 values exactly: a plain f64 while every addition is
//!   exact (the common case, checked by TwoSum), then a fixed-point
//!   superaccumulator (`Digits`).
//! - `Rational` is an arbitrary-precision fraction, for affine coefficients
//!   no f64 represents. Every f64 is dyadic (`odd·2^e`), and sums and
//!   products of dyadic fractions stay dyadic, so the common case has a
//!   power-of-two denominator: it adds and multiplies by shifting, without
//!   gcd, and rounds without dividing. Only quotients (`div`, averages) need
//!   the general paths.
//! - `nearest` rounds a fraction to f64 exactly like `nearestFloatBits`.
const std = @import("std");
const assert = std.debug.assert;
const big = std.math.big;
const Allocator = std.mem.Allocator;

/// Magnitudes in `[tame_min, tame_max]` (or zero) multiply and divide with an
/// exactly representable rounding error, so `@mulAdd` decides exactness.
pub const tame_min = 0x1p-400;
pub const tame_max = 0x1p400;

pub fn tame(x: f64) bool {
    const magnitude = @abs(x);
    return x == 0 or (magnitude >= tame_min and magnitude <= tame_max);
}

/// `a + b` if it is exact (and finite), else null.
pub inline fn addExact(a: f64, b: f64) ?f64 {
    const sum = a + b;
    // TwoSum: the rounding error of `sum`, exactly (NaN on overflow).
    const bb = sum - a;
    const err = (a - (sum - bb)) + (b - bb);
    return if (err == 0) sum else null;
}

/// `a * b` if it is exact; null when inexact or not decidable cheaply.
pub inline fn mulExact(a: f64, b: f64) ?f64 {
    if (!tame(a) or !tame(b)) return null;
    const product = a * b;
    return if (@mulAdd(f64, a, b, -product) == 0) product else null;
}

/// `a / b` (b nonzero) if it is exact; null when inexact or not decidable cheaply.
pub inline fn divExact(a: f64, b: f64) ?f64 {
    assert(b != 0);
    if (!tame(a) or !tame(b)) return null;
    const quotient = a / b;
    if (!tame(quotient)) return null;
    return if (@mulAdd(f64, -quotient, b, a) == 0) quotient else null;
}

/// Fixed-point integer `Σ limbs[i]·2^(32i)` in units of 2^-1074, the
/// smallest subnormal, so every f64 is an exact multiple. Limbs hold 32-bit
/// digits plus signed carry headroom; carries propagate before the headroom
/// could overflow. After `carry`, limbs below the top are in `[0, 2^32)`
/// and the top limb carries the sign (two's complement).
pub const Digits = struct {
    /// 2^2304: f64 magnitudes reach 2^2098 units, times 2^64 terms, times
    /// a 2^64 multiplicity, with room to spare.
    pub const count = 72;
    const width = 32;
    const mask: i64 = (1 << width) - 1;
    /// Additions between carry propagations: each adds below 2^32 per limb.
    const headroom = 1 << 30;

    limbs: [count]i64 = @splat(0),
    pending: u32 = 0,

    pub fn addFloat(d: *Digits, x: f64) void {
        assert(std.math.isFinite(x));
        if (x == 0) return;
        const bits: u64 = @bitCast(x);
        const biased: u32 = @intCast((bits >> 52) & 0x7FF);
        const fraction = bits & ((1 << 52) - 1);
        const mantissa: u64 = if (biased == 0) fraction else fraction | (1 << 52);
        // A normal value is mantissa·2^(biased-1075); a subnormal one mantissa·2^-1074.
        const position: u32 = if (biased == 0) 0 else biased - 1;
        const limb = position / width;
        const shifted: u128 = @as(u128, mantissa) << @intCast(position % width);
        const negative = bits >> 63 != 0;
        inline for (0..3) |i| {
            const piece: i64 = @intCast((shifted >> (width * i)) & 0xFFFF_FFFF);
            d.limbs[limb + i] += if (negative) -piece else piece;
        }
        d.bump();
    }

    fn bump(d: *Digits) void {
        d.pending += 1;
        if (d.pending >= headroom) d.carry();
    }

    pub fn carry(d: *Digits) void {
        carryLimbs(&d.limbs);
        d.pending = 0;
    }

    fn carryLimbs(limbs: *[count]i64) void {
        var c: i64 = 0;
        for (limbs[0 .. count - 1]) |*limb| {
            const v = limb.* + c;
            limb.* = v & mask;
            c = v >> width;
        }
        limbs[count - 1] += c;
    }

    /// Sign and magnitude digits (each in `[0, 2^32)`), carried.
    fn magnitude(d: *Digits) struct { negative: bool, limbs: [count]i64 } {
        d.carry();
        var limbs = d.limbs;
        const negative = limbs[count - 1] < 0;
        if (negative) {
            for (&limbs) |*limb| limb.* = -limb.*;
            carryLimbs(&limbs);
        }
        assert(limbs[count - 1] == 0);
        return .{ .negative = negative, .limbs = limbs };
    }

    /// The value rounded to the nearest f64, ties to even; null when that
    /// overflows (`floatInRange` fails). Zero is +0.
    pub fn round(d: *Digits) ?f64 {
        return d.roundWith(.nearest_even);
    }

    /// Nearest-even rounds once to f64. `odd` rounds to odd (an inexact
    /// value sets the last mantissa bit), so rounding the result again to a
    /// float of at most 51 bits equals rounding the exact value directly.
    const Rounding = enum { nearest_even, odd };

    fn roundWith(d: *Digits, comptime rounding: Rounding) ?f64 {
        const m = d.magnitude();
        const limbs = m.limbs;
        var top: usize = count;
        while (top > 0) : (top -= 1) if (limbs[top - 1] != 0) break;
        if (top == 0) return 0;
        const h = top - 1;
        const head: u64 = @intCast(limbs[h]);
        const head_bits: u32 = 64 - @clz(head);
        const length = width * h + head_bits;
        var value: f64 = undefined;
        if (length <= 53) {
            var integer: u64 = 0;
            for (0..h + 1) |i| integer |= @as(u64, @intCast(limbs[i])) << @intCast(width * i);
            // Below 2^53 units every multiple of 2^-1074 is an f64.
            value = std.math.ldexp(@as(f64, @floatFromInt(integer)), -1074);
        } else {
            assert(h >= 1);
            var window: u128 = @as(u128, head) << 64 | @as(u128, @intCast(limbs[h - 1])) << 32;
            if (h >= 2) window |= @as(u128, @intCast(limbs[h - 2]));
            // `window` has 64 + head_bits bits; keep the top 64.
            const top64: u64 = @intCast(window >> @intCast(head_bits));
            var sticky = window & ((@as(u128, 1) << @intCast(head_bits)) - 1) != 0;
            if (h >= 3) for (limbs[0 .. h - 2]) |limb| {
                sticky = sticky or limb != 0;
            };
            var mantissa = top64 >> 11;
            const rest = top64 & 0x7FF;
            const half = 0x400;
            switch (rounding) {
                .nearest_even => if (rest > half or (rest == half and (sticky or mantissa & 1 == 1))) {
                    mantissa += 1;
                },
                .odd => if (rest != 0 or sticky) {
                    mantissa |= 1;
                },
            }
            var exponent: i32 = @as(i32, @intCast(length)) - 53 - 1074;
            if (mantissa == 1 << 53) {
                mantissa >>= 1;
                exponent += 1;
            }
            value = std.math.ldexp(@as(f64, @floatFromInt(mantissa)), exponent);
            if (!std.math.isFinite(value)) return null;
        }
        return if (m.negative) -value else value;
    }

    /// The value as a big integer in units of 2^-1074. Caller owns it.
    pub fn toBig(d: *Digits, gpa: Allocator) Allocator.Error!big.int.Managed {
        const m = d.magnitude();
        var result = try big.int.Managed.init(gpa);
        errdefer result.deinit();
        var i: usize = count;
        while (i > 0) {
            i -= 1;
            try result.shiftLeft(&result, width);
            try result.addScalar(&result, @as(u64, @intCast(m.limbs[i])));
        }
        if (m.negative) result.negate();
        return result;
    }
};

/// Exact sum of f64 values (a monoid state). `digits` is storage for the
/// slow path, allocated on the first inexact addition and owned by the
/// allocator passed to it (callers use an arena or reuse the state).
pub const FloatSum = struct {
    /// The exact total while `!slow`.
    value: f64 = 0,
    slow: bool = false,
    digits: ?*Digits = null,

    /// The empty sum, keeping `digits` storage for reuse.
    pub fn reset(s: *FloatSum) void {
        s.value = 0;
        s.slow = false;
    }

    pub inline fn add(s: *FloatSum, x: f64, gpa: Allocator) Allocator.Error!void {
        assert(std.math.isFinite(x));
        if (!s.slow) {
            if (addExact(s.value, x)) |sum| {
                s.value = sum;
                return;
            }
            try s.spill(gpa);
        }
        s.digits.?.addFloat(x);
    }

    fn spill(s: *FloatSum, gpa: Allocator) Allocator.Error!void {
        assert(!s.slow);
        const digits = s.digits orelse blk: {
            const d = try gpa.create(Digits);
            s.digits = d;
            break :blk d;
        };
        digits.* = .{};
        digits.addFloat(s.value);
        s.slow = true;
    }

    /// The total, rounded once; null when out of f64 range.
    pub fn round(s: *FloatSum) ?f64 {
        if (!s.slow) return if (s.value == 0) 0 else s.value;
        return s.digits.?.round();
    }

    /// The total rounded once to f32; null when out of f32 range. The fast
    /// path holds the exact total; the slow path rounds to odd first, which
    /// keeps the second rounding exact (53 >= 24 + 2 bits).
    pub fn roundF32(s: *FloatSum) ?f32 {
        const wide = if (s.slow) s.digits.?.roundWith(.odd) orelse return null else s.value;
        const narrow: f32 = @floatCast(wide);
        if (!std.math.isFinite(narrow)) return null;
        return if (narrow == 0) 0 else narrow;
    }

    /// The total divided by `count`, rounded once; null when out of range.
    pub fn quotient(s: *FloatSum, count: u128, gpa: Allocator) Allocator.Error!?f64 {
        assert(count > 0);
        if (!s.slow and count <= 1 << 53) {
            // Both operands are exact, and IEEE division rounds correctly.
            const q = s.value / @as(f64, @floatFromInt(count));
            return if (q == 0) 0 else q;
        }
        var numerator = if (s.slow) try s.digits.?.toBig(gpa) else try bigFromFloat(gpa, s.value);
        defer numerator.deinit();
        var denominator = try big.int.Managed.initSet(gpa, count);
        defer denominator.deinit();
        // `toBig` and `bigFromFloat` count units of 2^-1074.
        try denominator.shiftLeft(&denominator, 1074);
        return nearest(gpa, numerator.toConst(), denominator.toConst());
    }
};

/// `x` in units of 2^-1074, exactly.
fn bigFromFloat(gpa: Allocator, x: f64) Allocator.Error!big.int.Managed {
    var d: Digits = .{};
    d.addFloat(x);
    return d.toBig(gpa);
}

/// The quotient `numerator / denominator` (an integer total and a count)
/// rounded to f64 once; null when out of range.
pub fn integerQuotient(gpa: Allocator, numerator: i320, denominator: u128) Allocator.Error!?f64 {
    assert(denominator > 0);
    if (@abs(numerator) <= 1 << 53 and denominator <= 1 << 53) {
        const q = @as(f64, @floatFromInt(@as(i64, @intCast(numerator)))) / @as(f64, @floatFromInt(denominator));
        return if (q == 0) 0 else q;
    }
    var n = try big.int.Managed.initSet(gpa, numerator);
    defer n.deinit();
    var d = try big.int.Managed.initSet(gpa, denominator);
    defer d.deinit();
    return nearest(gpa, n.toConst(), d.toConst());
}

/// The f64 nearest to `numerator / denominator`, ties to even, exactly as
/// Lean's `nearestFloatBits`; null on overflow. Zero is +0.
pub fn nearest(gpa: Allocator, numerator: big.int.Const, denominator: big.int.Const) Allocator.Error!?f64 {
    assert(denominator.positive and !denominator.eqlZero());
    if (powerOfTwo(denominator)) |k| return nearestDyadic(numerator, k);
    return nearestGeneral(gpa, numerator, denominator);
}

/// `k` when `den` (positive) is `2^k`.
fn powerOfTwo(den: big.int.Const) ?usize {
    assert(den.positive and !den.eqlZero());
    const bits = den.bitCountAbs();
    return if (den.ctz(bits) == bits - 1) bits - 1 else null;
}

/// `nearest` for `numerator / 2^k`: the significand is read from the limbs
/// and rounded half to even on the dropped bits; nothing is divided or
/// allocated.
fn nearestDyadic(numerator: big.int.Const, k: usize) ?f64 {
    if (numerator.eqlZero()) return 0;
    const magnitude = numerator.abs();
    const bits = magnitude.bitCountAbs();
    // `e` with 2^e <= |n|/2^k < 2^(e+1).
    var e: i64 = @as(i64, @intCast(bits)) - 1 - @as(i64, @intCast(k));
    // Integer significand q = floor(|n| / 2^k * 2^shift), as in `nearestGeneral`.
    const shift: i64 = if (e < -1022) 1074 else 52 - e;
    const dropped: i64 = @as(i64, @intCast(k)) - shift;
    var m: u64 = undefined;
    if (dropped <= 0) {
        // Exact: at most 53 significant bits, shifted up.
        assert(bits <= 53);
        m = View.bitsAt(magnitude.limbs, 0) << @intCast(-dropped);
    } else {
        const low: usize = @intCast(dropped);
        // Below half the smallest subnormal every bit is dropped.
        m = if (low >= bits) 0 else View.bitsAt(magnitude.limbs, low);
        assert(m < 1 << 53);
        const half = bitAt(magnitude.limbs, low - 1);
        const sticky = magnitude.ctz(bits) < low - 1;
        if (half and (sticky or m & 1 == 1)) m += 1;
    }
    var value: f64 = undefined;
    if (e < -1022) {
        // Subnormal (m = 2^52 rolls over into the smallest normal).
        value = std.math.ldexp(@as(f64, @floatFromInt(m)), -1074);
    } else {
        if (m == 1 << 53) {
            m = 1 << 52;
            e += 1;
        }
        if (e > 1023) return null;
        value = std.math.ldexp(@as(f64, @floatFromInt(m)), @intCast(e - 52));
    }
    if (value == 0) return 0;
    return if (numerator.positive) value else -value;
}

fn bitAt(limbs: []const big.Limb, index: usize) bool {
    const word = index / @bitSizeOf(big.Limb);
    if (word >= limbs.len) return false;
    return (limbs[word] >> @intCast(index % @bitSizeOf(big.Limb))) & 1 == 1;
}

/// `nearest` by long division, for any positive denominator.
pub fn nearestGeneral(gpa: Allocator, numerator: big.int.Const, denominator: big.int.Const) Allocator.Error!?f64 {
    assert(denominator.positive and !denominator.eqlZero());
    if (numerator.eqlZero()) return 0;
    const negative = !numerator.positive;
    var n = try numerator.abs().toManaged(gpa);
    defer n.deinit();
    var d = try denominator.toManaged(gpa);
    defer d.deinit();
    var t = try big.int.Managed.init(gpa);
    defer t.deinit();
    // `e` with 2^e <= n/d < 2^(e+1).
    const e0: i64 = @as(i64, @intCast(n.bitCountAbs())) - @as(i64, @intCast(d.bitCountAbs()));
    const at_least = if (e0 >= 0) blk: {
        try t.shiftLeft(&d, @intCast(e0));
        break :blk n.order(t) != .lt;
    } else blk: {
        try t.shiftLeft(&n, @intCast(-e0));
        break :blk t.order(d) != .lt;
    };
    var e = if (at_least) e0 else e0 - 1;
    // Scale to an integer significand: n/d * 2^shift.
    const shift: i64 = if (e < -1022) 1074 else 52 - e;
    if (shift >= 0) try n.shiftLeft(&n, @intCast(shift)) else try d.shiftLeft(&d, @intCast(-shift));
    var q = try big.int.Managed.init(gpa);
    defer q.deinit();
    try q.divFloor(&t, &n, &d);
    // Round half to even: compare 2r with d.
    try t.shiftLeft(&t, 1);
    const order = t.order(d);
    if (order == .gt or (order == .eq and q.isOdd())) try q.addScalar(&q, 1);
    var m = q.toInt(u64) catch unreachable;
    var value: f64 = undefined;
    if (e < -1022) {
        // Subnormal (m = 2^52 rolls over into the smallest normal).
        value = std.math.ldexp(@as(f64, @floatFromInt(m)), -1074);
    } else {
        if (m == 1 << 53) {
            m = 1 << 52;
            e += 1;
        }
        if (e > 1023) return null;
        value = std.math.ldexp(@as(f64, @floatFromInt(m)), @intCast(e - 52));
    }
    if (value == 0) return 0;
    return if (negative) -value else value;
}

/// An exact fraction `num / den` with `den > 0` and `gcd(num, den) = 1`.
/// Owns its limbs (allocator of `init`).
pub const Rational = struct {
    num: big.int.Managed,
    den: big.int.Managed,

    pub fn init(gpa: Allocator) Allocator.Error!Rational {
        var num = try big.int.Managed.init(gpa);
        errdefer num.deinit();
        return .{ .num = num, .den = try big.int.Managed.initSet(gpa, 1) };
    }

    pub fn deinit(r: *Rational) void {
        r.num.deinit();
        r.den.deinit();
    }

    pub fn view(r: *const Rational) View {
        return .{ .num = r.num.toConst(), .den = r.den.toConst() };
    }

    /// Set to `x`, exactly.
    pub fn setFloat(r: *Rational, x: f64) Allocator.Error!void {
        assert(std.math.isFinite(x));
        if (x == 0) {
            try r.num.set(0);
            try r.den.set(1);
            return;
        }
        const frexp = std.math.frexp(x);
        // x = significand·2^exponent with |significand| in [0.5, 1): scale to an integer.
        const integer: i64 = @intFromFloat(std.math.ldexp(frexp.significand, 53));
        var exponent: i32 = frexp.exponent - 53;
        var mantissa = integer;
        while (mantissa & 1 == 0) {
            mantissa >>= 1;
            exponent += 1;
        }
        try r.num.set(mantissa);
        try r.den.set(1);
        if (exponent >= 0)
            try r.num.shiftLeft(&r.num, @intCast(exponent))
        else
            try r.den.shiftLeft(&r.den, @intCast(-exponent));
    }

    pub fn set(r: *Rational, v: View) Allocator.Error!void {
        try r.num.copy(v.num);
        try r.den.copy(v.den);
    }

    pub fn negate(r: *Rational) void {
        r.num.negate();
    }

    /// `r = a + b`, normalized. `r` may alias neither operand's limbs.
    pub fn add(r: *Rational, a: View, b: View, scratch: *Scratch) Allocator.Error!void {
        if (powerOfTwo(a.den)) |ka| if (powerOfTwo(b.den)) |kb| {
            // (an·2^(k-ka) + bn·2^(k-kb)) / 2^k with k = max(ka, kb).
            const k = @max(ka, kb);
            try scratch.x.copy(a.num);
            try scratch.x.shiftLeft(&scratch.x, k - ka);
            try scratch.y.copy(b.num);
            try scratch.y.shiftLeft(&scratch.y, k - kb);
            try r.num.add(&scratch.x, &scratch.y);
            return r.setDyadic(k);
        };
        return r.addGeneral(a, b, scratch);
    }

    pub fn addGeneral(r: *Rational, a: View, b: View, scratch: *Scratch) Allocator.Error!void {
        // (an·bd + bn·ad) / (ad·bd)
        try scratch.x.copy(a.num);
        try scratch.y.copy(b.den);
        try scratch.t.mul(&scratch.x, &scratch.y);
        try scratch.x.copy(b.num);
        try scratch.y.copy(a.den);
        try scratch.u.mul(&scratch.x, &scratch.y);
        try r.num.add(&scratch.t, &scratch.u);
        try scratch.x.copy(a.den);
        try scratch.y.copy(b.den);
        try r.den.mul(&scratch.x, &scratch.y);
        try r.normalize(scratch);
    }

    /// `r = a * b`, normalized.
    pub fn mul(r: *Rational, a: View, b: View, scratch: *Scratch) Allocator.Error!void {
        if (powerOfTwo(a.den)) |ka| if (powerOfTwo(b.den)) |kb| {
            try scratch.x.copy(a.num);
            try scratch.y.copy(b.num);
            try r.num.mul(&scratch.x, &scratch.y);
            return r.setDyadic(ka + kb);
        };
        return r.mulGeneral(a, b, scratch);
    }

    pub fn mulGeneral(r: *Rational, a: View, b: View, scratch: *Scratch) Allocator.Error!void {
        try scratch.x.copy(a.num);
        try scratch.y.copy(b.num);
        try r.num.mul(&scratch.x, &scratch.y);
        try scratch.x.copy(a.den);
        try scratch.y.copy(b.den);
        try r.den.mul(&scratch.x, &scratch.y);
        try r.normalize(scratch);
    }

    /// `r = a / b`, normalized; `b` nonzero.
    pub fn div(r: *Rational, a: View, b: View, scratch: *Scratch) Allocator.Error!void {
        assert(!b.num.eqlZero());
        try scratch.x.copy(a.num);
        try scratch.y.copy(b.den);
        try r.num.mul(&scratch.x, &scratch.y);
        try scratch.x.copy(a.den);
        try scratch.y.copy(b.num);
        try r.den.mul(&scratch.x, &scratch.y);
        if (!r.den.isPositive()) {
            r.den.negate();
            r.num.negate();
        }
        try r.normalize(scratch);
    }

    /// With `r.num` set, make `r` the normalized `r.num / 2^k`: the only
    /// common factors are the numerator's trailing zeros.
    fn setDyadic(r: *Rational, k: usize) Allocator.Error!void {
        try r.den.set(1);
        if (r.num.eqlZero()) return;
        const magnitude = r.num.toConst().abs();
        const zeros = @min(magnitude.ctz(magnitude.bitCountAbs()), k);
        if (zeros != 0) try r.num.shiftRight(&r.num, zeros);
        try r.den.shiftLeft(&r.den, k - zeros);
        assert(powerOfTwo(r.den.toConst()) == k - zeros);
    }

    fn normalize(r: *Rational, scratch: *Scratch) Allocator.Error!void {
        if (r.num.eqlZero()) {
            try r.den.set(1);
            return;
        }
        try scratch.x.copy(r.num.toConst().abs());
        try scratch.t.gcd(&scratch.x, &r.den);
        if (scratch.t.toConst().orderAgainstScalar(1) == .eq) return;
        try scratch.x.copy(r.num.toConst());
        try r.num.divTrunc(&scratch.u, &scratch.x, &scratch.t);
        try scratch.x.copy(r.den.toConst());
        try r.den.divTrunc(&scratch.u, &scratch.x, &scratch.t);
    }
};

/// Borrowed limbs of a normalized fraction.
pub const View = struct {
    num: big.int.Const,
    den: big.int.Const,

    pub fn eql(a: View, b: View) bool {
        return a.num.eql(b.num) and a.den.eql(b.den);
    }

    /// The f64 equal to the fraction, if one is.
    pub fn float(v: View) ?f64 {
        // A dyadic fraction odd·2^exponent with an odd part of at most 53 bits.
        if (v.num.eqlZero()) return 0;
        const den_bits = v.den.bitCountAbs();
        if (v.den.ctz(den_bits) != den_bits - 1) return null; // not a power of two
        const num_bits = v.num.bitCountAbs();
        const zeros = v.num.ctz(num_bits);
        const odd_bits = num_bits - zeros;
        if (odd_bits > 53) return null;
        const exponent = @as(i64, @intCast(zeros)) - @as(i64, @intCast(den_bits - 1));
        if (exponent < -1074 or exponent + @as(i64, @intCast(odd_bits)) > 1024) return null;
        const odd = bitsAt(v.num.limbs, zeros);
        const value = std.math.ldexp(@as(f64, @floatFromInt(odd)), @intCast(exponent));
        return if (v.num.positive) value else -value;
    }

    /// Bits `start..start+64` of a magnitude, for limbs of any width (32
    /// bits on wasm32); bits past the last limb are zero.
    fn bitsAt(limbs: []const big.Limb, start: usize) u64 {
        const width = @bitSizeOf(big.Limb);
        var word = start / width;
        if (word >= limbs.len) return 0;
        const offset: std.math.Log2Int(big.Limb) = @intCast(start % width);
        var result: u64 = limbs[word] >> offset;
        var filled: usize = width - @as(usize, offset);
        word += 1;
        while (filled < 64 and word < limbs.len) : (word += 1) {
            result |= @as(u64, limbs[word]) << @intCast(filled);
            filled += width;
        }
        return result;
    }

    pub fn hash(v: View, hasher: *std.hash.Wyhash) void {
        hasher.update(std.mem.sliceAsBytes(v.num.limbs));
        hasher.update(std.mem.asBytes(&v.num.positive));
        hasher.update(std.mem.sliceAsBytes(v.den.limbs));
    }
};

/// Temporaries of rational arithmetic, reused across operations.
pub const Scratch = struct {
    x: big.int.Managed,
    y: big.int.Managed,
    t: big.int.Managed,
    u: big.int.Managed,

    pub fn init(gpa: Allocator) Allocator.Error!Scratch {
        var result: Scratch = undefined;
        inline for (@typeInfo(Scratch).@"struct".field_names, 0..) |name, i| {
            errdefer inline for (@typeInfo(Scratch).@"struct".field_names[0..i]) |done| @field(result, done).deinit();
            @field(result, name) = try big.int.Managed.init(gpa);
        }
        return result;
    }

    pub fn deinit(s: *Scratch) void {
        inline for (@typeInfo(Scratch).@"struct".field_names) |name| @field(s, name).deinit();
    }
};

test "float sums are exact and rounded once" {
    const gpa = std.testing.allocator;
    var arena = std.heap.ArenaAllocator.init(gpa);
    defer arena.deinit();
    const a = arena.allocator();
    // 0.1 + 0.2 - 0.3 is 2^-55 + ... in f64 arithmetic but exact here.
    var s: FloatSum = .{};
    for ([_]f64{ 0.1, 0.2, -0.1, -0.2 }) |x| try s.add(x, a);
    try std.testing.expectEqual(@as(?f64, 0), s.round());
    // Cancelling large terms keep the small one.
    s = .{};
    for ([_]f64{ 1e308, 1e308, 1.5, -1e308, -1e308 }) |x| try s.add(x, a);
    try std.testing.expectEqual(@as(?f64, 1.5), s.round());
    // Overflow of the exact total has no value; at the boundary it rounds up.
    s = .{};
    for ([_]f64{ std.math.floatMax(f64), std.math.floatMax(f64) }) |x| try s.add(x, a);
    try std.testing.expectEqual(@as(?f64, null), s.round());
    // Ties round to even: 2^53 + 1 is halfway.
    s = .{};
    for ([_]f64{ 0x1p53, 1 }) |x| try s.add(x, a);
    try std.testing.expectEqual(@as(?f64, 0x1p53), s.round());
    try s.add(0x1p-60, a);
    try std.testing.expectEqual(@as(?f64, 0x1p53 + 2), s.round());
    // Subnormals.
    s = .{};
    for ([_]f64{ 0x1p-1074, 0x1p-1074, -0x1p-1073, 0x1p-1074 }) |x| try s.add(x, a);
    try std.testing.expectEqual(@as(?f64, 0x1p-1074), s.round());
    // Means divide the exact total.
    s = .{};
    for ([_]f64{ 0.1, 0.2, 0.3 }) |x| try s.add(x, a);
    try std.testing.expectEqual(@as(?f64, 0.2), try s.quotient(3, a));
    try std.testing.expectEqual(@as(?f64, 2.5), try integerQuotient(a, 5, 2));
    try std.testing.expectEqual(@as(?f64, 0x1p64 / 3.0), try integerQuotient(a, 1 << 64, 3));
}

test "rationals normalize and round like nearestFloatBits" {
    const gpa = std.testing.allocator;
    var scratch = try Scratch.init(gpa);
    defer scratch.deinit();
    var third = try Rational.init(gpa);
    defer third.deinit();
    var one = try Rational.init(gpa);
    defer one.deinit();
    var r = try Rational.init(gpa);
    defer r.deinit();
    try one.setFloat(1);
    var minus_three = try Rational.init(gpa);
    defer minus_three.deinit();
    try minus_three.setFloat(-3.0);
    try third.div(one.view(), minus_three.view(), &scratch);
    try std.testing.expectEqual(@as(?f64, null), third.view().float());
    try std.testing.expectEqual(@as(?f64, -1.0 / 3.0), try nearest(gpa, third.num.toConst(), third.den.toConst()));
    // -1/3 + 2/15 + 1/5 = 0 exactly.
    var x = try Rational.init(gpa);
    defer x.deinit();
    try x.setFloat(7.5);
    var y = try Rational.init(gpa);
    defer y.deinit();
    try y.div(one.view(), x.view(), &scratch);
    try r.add(third.view(), y.view(), &scratch);
    try x.setFloat(5.0);
    try y.div(one.view(), x.view(), &scratch);
    var total = try Rational.init(gpa);
    defer total.deinit();
    try total.add(r.view(), y.view(), &scratch);
    try std.testing.expectEqual(@as(?f64, 0), total.view().float());
    try r.setFloat(0.1);
    try std.testing.expectEqual(@as(?f64, 0.1), r.view().float());
    try r.setFloat(0x1p-1074);
    try std.testing.expectEqual(@as(?f64, 0x1p-1074), r.view().float());
    try r.setFloat(-6.0);
    try std.testing.expectEqual(@as(?f64, -6.0), r.view().float());
    try std.testing.expectEqual(@as(?f64, -6.0), try nearest(gpa, r.num.toConst(), r.den.toConst()));
}

// The randomized comparison of the fast and general paths is
// `test/fuzz/exact_fuzz.zig` (zig build test-fuzz).
test "dyadic rounding: ties to even and overflow" {
    const gpa = std.testing.allocator;
    var scratch = try Scratch.init(gpa);
    defer scratch.deinit();
    var a = try Rational.init(gpa);
    defer a.deinit();
    var fast = try Rational.init(gpa);
    defer fast.deinit();
    // Ties to even, at a normal and at a subnormal significand.
    for ([_]struct { num: i64, k: usize }{
        .{ .num = (1 << 54) + 2, .k = 1 }, // 2^53 + 1: tie, rounds down to even
        .{ .num = (1 << 54) + 6, .k = 1 }, // 2^53 + 3: tie, rounds up to even
        .{ .num = 3, .k = 1076 }, // 1.5·2^-1075 rounds to 2^-1074
        .{ .num = 1, .k = 1075 }, // 2^-1075: tie, rounds to +0
    }) |case| {
        try a.num.set(case.num);
        try a.den.set(1);
        try a.den.shiftLeft(&a.den, case.k);
        try std.testing.expectEqual(try nearestGeneral(gpa, a.num.toConst(), a.den.toConst()), try nearest(gpa, a.num.toConst(), a.den.toConst()));
    }
    // Overflow has no value.
    try a.setFloat(std.math.floatMax(f64));
    try fast.add(a.view(), a.view(), &scratch);
    try std.testing.expectEqual(@as(?f64, null), try nearest(gpa, fast.num.toConst(), fast.den.toConst()));
}
