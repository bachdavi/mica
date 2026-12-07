This is the codebase for `mica`. It is primarily written in Zig.

Here are a few guidelines for working in this codebase:

- Don't do inline imports, always define imports top-level.
- When a Zig file defines a struct use the name of the struct uppercase as the filename, e.g. `Ast.zig`. If that is not the case use a lowercase name such as `stdx.zig`.
- Try to use `snaptest.zig` for as many tests as possible (`SNAP_UPDATE=1` rewrites the expected text in place).
- Write short (~500ms) microbenchmarks via `Bench.zig` in `test/benchmark/` for performance relevant parts. Run them after a larger refactoring: `zig build bench -Doptimize=ReleaseFast`, narrowed with `-Dtest-filter='benchmark: <name>'`.
- Attempt to allocate upfront. Both with ordinary slices or with containers using `ensureTotalCapacity`.
- Use arenas when many allocations are involved and `scratch` allocators for memory that can be freed after a function returns
- Prefer slices and typed indices (`enum(u32) { _ }`, such as `StringTable.StringIndex`) over hashmaps. See `language/Ast.zig` for inspiration: nodes in a `MultiArrayList`, addressed by index.
- Describe lifetimes of memory if it is non-trivial (who owns the memory after an operation etc.)
- For every larger component first attempt to design the data structures, their lifetimes and access patterns.
- Use `assert` to encode pre and post conditions of functions that are complicated. Always define `const assert = std.debug.assert`.
- Don't write any design docs or edit the README.
- **Don't** test historical states of the repository. The following is bad: `try std.testing.expect(std.mem.indexOf(u8, sql, "STRUCT(") == null);` We used to have `STRUCT` in the sql but we removed it. No need to test that.
- Don't attempt to be backwards compatible unless explicitly asked. This is a research project.

`src/testing/conventions.zig` (part of `zig build test`) checks the import, file name and `assert` rules, that every file with tests is registered in `src/unit_tests.zig` or `test/test_runner.zig`, and that backticked `.zig` paths in comments exist.

## Testing

- `zig build test`: in-file unit tests of `src/`. `zig build test-integration`, `test-docs`, `test-examples`, `test-fuzz`, `test-fuzz-differential`, `test-fuzz-engine`: the suites under `test/` (`zig build --help` describes each). Narrow any of them with `-Dtest-filter=<substring>`.
- Each step should finish in about 30 s, 60 s at most. A step that runs for minutes is a defect: measure wall time before and after changing tests or fuzz generators, keep generated programs bounded, and don't test tiny evaluation batch sizes (the batch size is effectively a constant).
- Steps that use Gurobi can fail with "Single-use license" while another Gurobi process runs; rerun before treating that as a real failure.
- `src/language/mica.md`, `src/language/mica_cheatsheet.md` and `.agents/skills/mica/SKILL.md` ship in the binary for users who don't have this repository: don't reference source files there. `zig build test-docs` runs every Mica snippet in them; update them with any change to the language or the CLI.
- The differential tests compare against the Lean oracle `semantics/.lake/build/bin/mica-oracle` (or `MICA_ORACLE`). After editing `semantics/`, run `lake build` (checks the proofs; up to ~16 minutes after a change to `Syntax.lean`), then `lake build mica-oracle`, which is not a default target. `FUZZ_VERBOSE=1` prints why fuzz programs are skipped.
