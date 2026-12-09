//! The mica library used by `main.zig`: the Mica frontend (AST, AIR),
//! planning, evaluation into a solver model, solver backends, run storage, and
//! the `mica query` engine over saved runs.
pub const Ast = @import("language/Ast.zig");
pub const Air = @import("language/Air.zig");
pub const Flags = @import("Flags.zig");
pub const ProjectConfig = @import("ProjectConfig.zig");
pub const Artifact = @import("Artifact.zig");
pub const Catalog = @import("language/Catalog.zig");
pub const DuckDbCatalog = @import("connector/DuckDbCatalog.zig");
pub const DuckDbInputs = @import("connector/DuckDbInputs.zig");
pub const DuckDbLibrary = @import("connector/DuckDbLibrary.zig");
pub const c = @import("c");
pub const Plan = @import("planning/Plan.zig");
pub const SolverModel = @import("solver/Model.zig");
pub const Value = @import("types.zig").Value;
pub const backend = @import("solver/backend.zig");
pub const Solver = @import("solver/Solver.zig");
pub const solve = @import("solver/solve.zig");
pub const verify = @import("solver/verify.zig");
pub const format = @import("language/format.zig");
pub const SourceSet = @import("diagnostics/SourceSet.zig");
pub const file_modules = @import("language/file_modules.zig");
pub const Conflict = @import("solver/Conflict.zig");
pub const progress = @import("diagnostics/progress.zig");
pub const Database = @import("evaluation/Database.zig");
pub const evaluator = @import("evaluation/evaluator.zig");
pub const Grounding = @import("evaluation/Grounding.zig");
pub const model_builder = @import("evaluation/model.zig");
pub const RoundResults = @import("evaluation/RoundResults.zig");
pub const undefined_rows = @import("evaluation/undefined.zig");
pub const DatabaseFile = @import("storage/DatabaseFile.zig");
pub const run_results = @import("storage/run_results.zig");
pub const duckdb_connector = @import("connector/duckdb.zig");
pub const csv_connector = @import("connector/csv.zig");
pub const external = @import("connector/external.zig");
pub const Inputs = @import("connector/Inputs.zig");
pub const source_map = @import("diagnostics/source_map.zig");
pub const query = @import("query.zig");
pub const Tokenizer = @import("language/Tokenizer.zig");
pub const Core = @import("language/Core.zig");
pub const Calls = @import("language/Calls.zig");
pub const types = @import("types.zig");
pub const text_table = @import("text_table.zig");
pub const profile = @import("diagnostics/profile.zig");
pub const Relation = @import("storage/Relation.zig");
pub const kernels = @import("evaluation/kernels.zig");
pub const exact = @import("evaluation/exact.zig");
pub const Highs = @import("solver/backend/Highs.zig");
pub const Propagation = @import("solver/Propagation.zig");
pub const Iis = @import("solver/Iis.zig");
pub const diagnosis = @import("solver/diagnosis.zig");

// Test support shared by the in-file unit tests and the suites under test/.
pub const snaptest = @import("testing/snaptest.zig");
pub const Bench = @import("testing/Bench.zig");
pub const affine_fixture = @import("testing/affine_fixture.zig");
