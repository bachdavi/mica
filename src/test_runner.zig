// Keep the module root in src so suites can import sibling source directories.
const suite = @import("test_suite").suite;
const tests = switch (suite) {
    .unit => @import("testing/unit_tests.zig"),
    .fuzz => @import("testing/fuzz_tests.zig"),
    .integration => @import("testing/integration_tests.zig"),
    .differential_fuzz => @import("testing/differential_fuzz_tests.zig"),
    .engine_fuzz => @import("testing/engine_fuzz_tests.zig"),
    .solver => @import("testing/solver_tests.zig"),
    .docs => @import("testing/doc_tests.zig"),
    .examples => @import("testing/example_tests.zig"),
};

comptime {
    _ = tests;
}
