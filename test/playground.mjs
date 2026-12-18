// Use the shipped worker, WASI host and wasm. Only the browser's fetch and
// message transport are replaced; every request gets a fresh memory filesystem.
import assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import test from "node:test";
import { highlight } from "../site/assets/highlight.js";
import models from "../site/assets/examples.js";

const assets = new URL("../site/assets/", import.meta.url);
const read = (path) => readFile(new URL(path, assets), "utf8");

test("Tree-sitter and the playground recognize the compiler's keywords", async () => {
  const tokenizer = await read("../../src/language/Tokenizer.zig");
  const words = [...tokenizer.matchAll(/^\s*keyword_(\w+),/gm)].map((match) => match[1]);
  const grammar = JSON.parse(await read("../../editors/tree-sitter-mica/src/grammar.json"));
  assert.deepEqual(grammar.reserved.global.map(({ value }) => value).sort(), words.sort());
  for (const word of words) {
    const cls = ["true", "false"].includes(word) ? "constant" : "keyword";
    assert.equal(highlight(word), `<span class="${cls}">${word}</span>`);
  }
});
test("membership, reads and function calls in Boolean expressions", () => {
  const html = highlight("define ok(i in data::item) -> bool { i in stock and positive(price[i]) }");
  for (const name of ["item", "stock", "price"]) {
    assert.ok(html.includes(`<span class="variable">${name}</span>`), html);
  }
  assert.match(html, /<span class="function_call">positive<\/span>/);
  assert.match(html, /<span class="type">bool<\/span>/);
});

globalThis.fetch = async (url) => {
  assert.equal(url.href, new URL("mica.wasm", assets).href);
  return new Response(await readFile(url), { headers: { "Content-Type": "application/wasm" } });
};
globalThis.self = {};
await import("../site/assets/worker.js");

let nextId = 0;
async function request(args, options = {}) {
  const id = ++nextId;
  const replies = [];
  self.postMessage = (reply) => replies.push(reply);
  await self.onmessage({ data: { id, args, ...options } });
  assert.equal(replies.length, 1);
  const [reply] = replies;
  assert.equal(reply.id, id);
  assert.notEqual(reply.code, -1, reply.stderr);
  return reply;
}

const examples = JSON.parse(await read("examples/index.json"));
assert.deepEqual(Object.keys(models), examples);
assert.ok(examples.includes("first_model"));
for (const name of examples) {
  test(`format and solve ${name}`, async () => {
    const source = models[name];
    assert.equal(source, await read(`examples/${name}.mica`));
    assert.match(highlight(source), /class="keyword"/);
    const formatted = await request(["fmt", "--stdin"], { stdin: source });
    assert.equal(formatted.code, 0, formatted.stderr);
    assert.ok(formatted.stdout.trim());

    const files = { "model.mica": formatted.stdout };
    const args = ["run", "--jsonl"];
    let result = await request([...args, "model.mica"], { files });
    // Like the page, select the first objective if the model offers several.
    if (result.stderr.includes("Available objectives:\n")) {
      const objective = result.stderr.match(/^ {2}(\S+) \((minimize|maximize)\)$/m);
      assert.ok(objective, result.stderr);
      result = await request([...args, "--objective", objective[1], "model.mica"], { files });
    }
    assert.equal(result.code, 0, result.stderr);
    const rows = result.stdout.trim().split("\n").map((line) => JSON.parse(line));
    for (const row of rows) assert.ok(row.relation);
    if (name === "functions_and_domains") {
      assert.deepEqual(Object.fromEntries(rows.map(({ p, discounted }) => [p, discounted])), { tea: true, coffee: false });
    }
    if (name === "first_model") {
      assert.deepEqual(rows, [0, 1, 2].map((k) => ({ relation: "amounts", k, value: 2 })));
    }
    if (name === "controlling_binaries") {
      assert.deepEqual(rows, [{ relation: "dispatch", opened: 1, shipped: 3, courier: 0, used: true }]);
    }
  });
}

test("the browser log distinguishes solver warnings from verification failures", async () => {
  const model = `
    choose x -> (v: continuous) { v >= 0.0 and v <= 1000000000.0 }
    require small { 0.0000000001 * x <= 0.01 }
    maximize z { x }
    output result { x }
  `;
  const { code, stdout, stderr } = await request(["run", "--jsonl", "model.mica"], { files: { "model.mica": model } });
  assert.equal(code, 0, stderr);
  assert.equal(JSON.parse(stdout).x, 1000000000);
  assert.match(stderr, /^Status: optimal/m);
  assert.match(stderr, /^Solver warnings: [1-9]/m);
  assert.match(stderr, /^Solution: warning: verification failed/m);
});

test("diagnostics and files are isolated between requests", async () => {
  const args = ["run", "--jsonl", "model.mica"];
  const invalid = await request(args, { files: { "model.mica": "define broken {" } });
  assert.equal(invalid.code, 1);
  assert.match(invalid.stderr, /model\.mica:\d+:\d+: error:/);
  assert.equal(invalid.stdout, "");
  const missing = await request(args);
  assert.notEqual(missing.code, 0);
  assert.match(missing.stderr, /FileNotFound|not found/i);
});
