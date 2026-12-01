const DuckDbCatalog = @import("../connector/DuckDbCatalog.zig");
const DuckDbInputs = @import("../connector/DuckDbInputs.zig");
const DuckDbLibrary = @import("../connector/DuckDbLibrary.zig");
const duckdb_connector = @import("../connector/duckdb.zig");
const Inputs = @import("../connector/Inputs.zig");
const differential = @import("differential.zig");
const run_tests = @import("run_tests.zig");
const run_bench = @import("run_bench.zig");

test {
    _ = DuckDbCatalog;
    _ = DuckDbInputs;
    _ = DuckDbLibrary;
    _ = duckdb_connector;
    _ = Inputs;
    _ = differential;
    _ = run_tests;
    _ = run_bench;
}
