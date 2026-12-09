# Native Zig dependency builds

The package exposes a static artifact and its C headers. All C/C++ compilation
and configuration-header generation is performed by Zig, with content-hashed
upstream releases in `build.zig.zon`.

- **HiGHS 1.16.1:** Builds the MIT solver components, including simplex, MIP, IPX, and CPU PDLP. Optional
  HiPO/BLAS and GPU backends are disabled.
  For wasm32-wasi (the browser playground, `zig build site`), `highs/wasi/`
  stands in for what Zig's libc++ lacks there: file streams that never open,
  the thread symbols HiGHS references (it runs with one thread), and a C++
  runtime that traps on a throw.

Upstream licenses and third-party notices are included in the downloaded source
package. HiGHS is MIT-licensed; its vendored components retain their own licenses.
Keep release URLs, hashes, source-root paths, and version macros in sync when
upgrading the wrapper.

DuckDB is not built here: the connector loads an installed `libduckdb` at
runtime (see `src/connector/DuckDbLibrary.zig`).
