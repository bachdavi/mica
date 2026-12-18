//! Root of the suites under test/. They reach the compiler only through the
//! public `mica` module; `test_suite` picks which files are compiled in.
const suite = @import("test_suite").suite;
const builtin = @import("builtin");
const frontend_fuzz = @import("fuzz/frontend_fuzz.zig");
const syntax_fuzz = @import("fuzz/syntax_fuzz.zig");
const exact_fuzz = @import("fuzz/exact_fuzz.zig");
const differential_fuzz = @import("fuzz/differential_fuzz.zig");
const grammar_fuzz = @import("fuzz/grammar_fuzz.zig");
const engine_fuzz = @import("fuzz/engine_fuzz.zig");
const csv_fuzz = @import("fuzz/csv_fuzz.zig");
const cache_fuzz = @import("fuzz/cache_fuzz.zig");
const differential = @import("integration/differential.zig");
const oracle = @import("integration/oracle.zig");
const run_tests = @import("integration/run_tests.zig");
const explain_tests = @import("integration/explain_tests.zig");
const repl_tests = @import("integration/repl_tests.zig");
const doc_tests = @import("integration/doc_tests.zig");
const example_tests = @import("integration/example_tests.zig");
const compiler_bench = @import("benchmark/compiler_bench.zig");
const conflict_bench = @import("benchmark/conflict_bench.zig");
const csv_bench = @import("benchmark/csv_bench.zig");
const end_to_end_bench = @import("benchmark/end_to_end_bench.zig");
const evaluation_bench = @import("benchmark/evaluation_bench.zig");
const grounding_bench = @import("benchmark/grounding_bench.zig");
const highs_bench = @import("benchmark/highs_bench.zig");
const lazy_round_bench = @import("benchmark/lazy_round_bench.zig");
const kernel_bench = @import("benchmark/kernel_bench.zig");
const key_lookup_bench = @import("benchmark/key_lookup_bench.zig");
const operator_overhead_bench = @import("benchmark/operator_overhead_bench.zig");
const relational_bench = @import("benchmark/relational_bench.zig");
const run_bench = @import("benchmark/run_bench.zig");
const solver_bench = @import("benchmark/solver_bench.zig");
const storage_bench = @import("benchmark/storage_bench.zig");
const tpch_bench = @import("benchmark/tpch_bench.zig");

comptime {
    switch (suite) {
        .fuzz => {
            _ = frontend_fuzz;
            _ = syntax_fuzz;
            _ = exact_fuzz;
        },
        .differential_fuzz => {
            _ = differential_fuzz;
            _ = grammar_fuzz;
            _ = oracle;
        },
        .engine_fuzz => {
            _ = engine_fuzz;
            _ = csv_fuzz;
            _ = cache_fuzz;
        },
        .integration => {
            _ = differential;
            _ = run_tests;
            _ = explain_tests;
            if (builtin.os.tag == .macos or builtin.os.tag == .linux) _ = repl_tests;
        },
        .docs => _ = doc_tests,
        .examples => _ = example_tests,
        .benchmark => {
            _ = compiler_bench;
            _ = conflict_bench;
            _ = csv_bench;
            _ = end_to_end_bench;
            _ = evaluation_bench;
            _ = grounding_bench;
            _ = lazy_round_bench;
            _ = highs_bench;
            _ = kernel_bench;
            _ = key_lookup_bench;
            _ = operator_overhead_bench;
            _ = relational_bench;
            _ = run_bench;
            _ = solver_bench;
            _ = storage_bench;
            _ = tpch_bench;
        },
    }
}
