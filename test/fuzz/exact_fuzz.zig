//! Randomized check of exact arithmetic (`evaluation/exact.zig`): the dyadic
//! fast paths of addition, multiplication and rounding against the general
//! paths, over floats of extreme and ordinary exponents.
const std = @import("std");
const mica = @import("mica");
const exact = mica.exact;
const Rational = exact.Rational;
const View = exact.View;

test "fuzz mica dyadic fast paths agree with the general paths" {
    const gpa = std.testing.allocator;
    var scratch = try exact.Scratch.init(gpa);
    defer scratch.deinit();
    var a = try Rational.init(gpa);
    defer a.deinit();
    var b = try Rational.init(gpa);
    defer b.deinit();
    var fast = try Rational.init(gpa);
    defer fast.deinit();
    var general = try Rational.init(gpa);
    defer general.deinit();
    var acc = try Rational.init(gpa);
    defer acc.deinit();
    var prng = std.Random.DefaultPrng.init(0x5eed_d7ad1c);
    const random = prng.random();
    const exponents = [_]i32{ -1074, -1060, -1022, -600, -60, -8, 0, 7, 52, 300, 1000, 1023 };
    var rounded: usize = 0;
    for (0..500) |i| {
        const scale_a = exponents[random.uintLessThan(usize, exponents.len)];
        const scale_b = exponents[random.uintLessThan(usize, exponents.len)];
        var x = std.math.ldexp(random.float(f64) + 0.5, scale_a);
        var y = std.math.ldexp(random.float(f64) + 0.5, scale_b);
        if (!std.math.isFinite(x)) x = 1.5;
        if (!std.math.isFinite(y)) y = -0.75;
        if (random.boolean()) y = -y;
        try a.setFloat(x);
        try b.setFloat(y);
        try fast.add(a.view(), b.view(), &scratch);
        try general.addGeneral(a.view(), b.view(), &scratch);
        try std.testing.expect(fast.view().eql(general.view()));
        try fast.mul(a.view(), b.view(), &scratch);
        try general.mulGeneral(a.view(), b.view(), &scratch);
        try std.testing.expect(fast.view().eql(general.view()));
        // Long mantissas: a running sum of products, rounded both ways.
        try general.set(acc.view());
        try acc.add(general.view(), fast.view(), &scratch);
        const views = [_]View{ fast.view(), acc.view() };
        for (views) |v| {
            const expected = try exact.nearestGeneral(gpa, v.num, v.den);
            try std.testing.expectEqual(expected, try exact.nearest(gpa, v.num, v.den));
            rounded += 1;
        }
        if (i % 97 == 0) try acc.setFloat(0);
    }
    try std.testing.expect(rounded == 1000);
}
