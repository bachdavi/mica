// Runs mica.wasm off the page's thread. Each request is one `mica` command
// in a fresh instance with its own in-memory file system:
//   { id, args, files, stdin } -> { id, code, stdout, stderr, ms }
// The page ends a long solve by terminating the worker.
import { Wasi } from "./wasi.js";

const module = WebAssembly.compileStreaming(fetch(new URL("mica.wasm", import.meta.url), { cache: "no-cache" }));

self.onmessage = async ({ data: { id, args, files = {}, stdin = "" } }) => {
  try {
    const wasi = new Wasi({ args: ["mica", ...args], env: { NO_COLOR: "1" }, files, stdin });
    const instance = await WebAssembly.instantiate(await module, wasi.imports());
    const started = performance.now();
    const code = wasi.run(instance);
    self.postMessage({ id, code, ...wasi.output(), ms: performance.now() - started });
  } catch (error) {
    self.postMessage({ id, code: -1, stdout: "", stderr: `mica stopped: ${error}\n`, ms: 0 });
  }
};
