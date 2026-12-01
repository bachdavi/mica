const differential_fuzz = @import("differential_fuzz.zig");
const oracle = @import("oracle.zig");
const grammar_fuzz = @import("grammar_fuzz.zig");
test {
    _ = differential_fuzz;
    _ = oracle;
    _ = grammar_fuzz;
}
