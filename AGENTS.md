This is the codebase for `mica`. It is primarily written in Zig.

Here are a few guidelines for working in this codebase:

- Don't do inline imports, alwasy define imports top-level.
- When a Zig file defines a struct use the name of the struct uppercase as the filename, i.e. `Ast.zig`. If that is not the case use lower case name such as `hash_map.zig` or others.
- Try to use `snaptest.zig` for as many tests as possible
- Write short (~500ms) microbenchmarks via `Bench.zig` for performance relevant parts. Run them after a larger refactoring.
- Attempt to allocate upfront. Both with ordinary slices or with containers using `ensureTotalCapacity`.
- Use arenas when many allocations are involved and `scratch` allocators for memory that can be freed after a function returns
- Prefer slices and typed indices (such as `Node.Index`) over hashmaps (see `language` for inspiration).
- Describe lifetimes of memory if it is non-trivial (who owns the memory after an operation etc.)
- For every larger component first attempt to design the data structures, their lifetimes and access patterns. 
- Use `assert` to encode pre and post conditions of functions that are complicated. Always define `const assert = std.debug.assert`.
- Don't write any design docs or edit the README.
- **Don't** test historical states of the repository. The following is bad: `try std.testing.expect(std.mem.indexOf(u8, sql, "STRUCT(") == null);` We used to have `STRUCT` in the sql but we removed it. No need to test that.
- Don't attempt to be backwards compatible unless explicitly asked. This is a research project.
