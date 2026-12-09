// The playground: an editor for one Mica file, run by mica.wasm in a worker
// (`mica run --jsonl`), with each output as a table.
import { highlight } from "./highlight.js";

const first = `// A complete first model (see the documentation's first section).
use std::sum;

def item { 0..3 }
var amount(k: i64) -> (value: integer) { item(k) and value >= 2 }

minimize total { sum { amount[k] for k } }

output amounts(k, value) { k in item and value = amount[k] }
`;

const $ = (id) => document.getElementById(id);
const source = $("source");
const highlighted = $("highlighted");
const gutter = $("gutter");
const exampleSelect = $("example");
const objectiveSelect = $("objective");
const runButton = $("run");
const status = $("status");
const outputs = $("outputs");
const log = $("log");

// Editor

let gutterLines = 0;

function render() {
  // A trailing newline keeps the last line of the copy as tall as the textarea's.
  highlighted.innerHTML = highlight(source.value) + "\n";
  const lines = source.value.split("\n").length;
  if (gutterLines !== lines) {
    gutter.textContent = Array.from({ length: lines }, (_, i) => i + 1).join("\n") + "\n";
    gutterLines = lines;
  }
  syncScroll();
  localStorage.setItem("mica-playground-source", source.value);
}

function syncScroll() {
  highlighted.parentElement.scrollTop = source.scrollTop;
  highlighted.parentElement.scrollLeft = source.scrollLeft;
  gutter.scrollTop = source.scrollTop;
}

/// Replaces the selection with `text`, as typing would (undo keeps working).
function insert(text) {
  if (!document.execCommand("insertText", false, text)) {
    source.setRangeText(text, source.selectionStart, source.selectionEnd, "end");
    render();
  }
}

source.addEventListener("input", render);
source.addEventListener("scroll", syncScroll);
source.addEventListener("keydown", (event) => {
  if (event.key === "Enter" && (event.ctrlKey || event.metaKey)) {
    event.preventDefault();
    run();
  } else if (event.key === "Tab" && !event.shiftKey) {
    event.preventDefault();
    insert("    ");
  } else if (event.key === "Enter") {
    // Keep the line's indentation, one level more after an opening brace.
    const before = source.value.slice(0, source.selectionStart);
    const line = before.slice(before.lastIndexOf("\n") + 1);
    const indent = line.match(/^ */)[0] + (/[{(]\s*$/.test(line) ? "    " : "");
    event.preventDefault();
    insert("\n" + indent);
  }
});

function setSource(text) {
  source.value = text;
  render();
}

// Running mica

let worker = null;
let pending = null;
let requests = 0;

function startWorker() {
  worker = new Worker(new URL("./worker.js", import.meta.url), { type: "module" });
  worker.onmessage = ({ data }) => {
    if (pending && pending.id === data.id) {
      const { resolve } = pending;
      pending = null;
      resolve(data);
    }
  };
}

function mica(args, { stdin = "" } = {}) {
  const id = ++requests;
  return new Promise((resolve) => {
    pending = { id, resolve };
    worker.postMessage({ id, args, files: { "model.mica": source.value }, stdin });
  });
}

function setRunning(running) {
  runButton.textContent = running ? "Stop" : "Run";
  runButton.classList.toggle("running", running);
}

function setStatus(text, failed = false) {
  status.textContent = text;
  status.classList.toggle("failed", failed);
}

async function run() {
  if (pending) return stop();
  setRunning(true);
  setStatus("Solving…");
  const args = ["run", "--jsonl"];
  if (objectiveSelect.value) args.push("--objective", objectiveSelect.value);
  const result = await mica([...args, "model.mica"]);
  setRunning(false);
  // Several objectives and none chosen: offer them, and solve the first.
  const offered = parseObjectives(result.stderr);
  if (result.code === 2 && offered.length > 0) {
    setObjectives(offered);
    if (!args.includes("--objective")) return run();
  }
  show(result);
}

function stop() {
  const { resolve } = pending;
  pending = null;
  worker.terminate();
  startWorker();
  resolve({ code: -1, stdout: "", stderr: "Stopped.\n", ms: 0 });
}

async function format() {
  if (pending) return;
  const result = await mica(["fmt", "--stdin"], { stdin: source.value });
  if (result.code === 0) {
    source.focus();
    source.select();
    insert(result.stdout);
    setStatus("Formatted.");
  } else {
    show(result);
  }
}

/// The objectives `mica run` lists when it needs one chosen.
function parseObjectives(stderr) {
  const list = stderr.split("Available objectives:\n")[1];
  if (!list) return [];
  return [...list.matchAll(/^ {2}(\S+) \((minimize|maximize)\)$/gm)].map((m) => ({ name: m[1], sense: m[2] }));
}

function setObjectives(objectives) {
  objectiveSelect.replaceChildren(...objectives.map(({ name, sense }) => new Option(`${name} (${sense})`, name)));
}

function resetObjectives() {
  objectiveSelect.replaceChildren(new Option("the model's only one", ""));
}

// Results

function show({ code, stdout, stderr, ms }) {
  log.textContent = stderr.trim();
  const summary = stderr.match(/^Status: (.*)$/m)?.[1];
  const value = stderr.match(/^Objective value: (.*)$/m)?.[1];
  const time = ms ? ` · ${Math.round(ms)} ms` : "";
  if (code === 0) setStatus(`${summary ?? "Done"}${value ? ` · objective ${value}` : ""}${time}`);
  else setStatus(`${summary ?? (code === -1 ? "Stopped" : "Failed")}${time}`, true);
  renderOutputs(stdout);
}

/// The JSON lines of `mica run --jsonl`, grouped by output in order.
function parseOutputs(stdout) {
  const groups = new Map();
  for (const line of stdout.split("\n")) {
    if (!line.trim()) continue;
    const { relation, ...row } = JSON.parse(line);
    if (!groups.has(relation)) groups.set(relation, { columns: Object.keys(row), rows: [] });
    groups.get(relation).rows.push(row);
  }
  return groups;
}

function renderOutputs(stdout) {
  const groups = parseOutputs(stdout);
  if (groups.size === 0) {
    outputs.innerHTML = `<p class="empty">No output rows.</p>`;
    return;
  }
  outputs.replaceChildren(...[...groups].map(([name, table]) => renderTable(name, table)));
}

function renderTable(name, { columns, rows }) {
  const section = document.createElement("section");
  section.className = "output";
  const head = document.createElement("div");
  head.className = "output-head";
  const title = document.createElement("h2");
  title.textContent = name;
  const count = document.createElement("span");
  count.className = "rows";
  count.textContent = `${rows.length} row${rows.length === 1 ? "" : "s"}`;
  const copy = button("Copy CSV", () => navigator.clipboard.writeText(csv(columns, rows)).then(() => flash(copy, "Copied")));
  const save = button("Download", () => download(`${name.replaceAll("::", ".")}.csv`, csv(columns, rows)));
  head.append(title, count, copy, save);
  const table = document.createElement("table");
  table.className = "rows";
  const header = table.createTHead().insertRow();
  for (const column of columns) {
    const th = header.appendChild(document.createElement("th"));
    th.textContent = column;
    if (typeof rows[0]?.[column] === "number") th.className = "number";
  }
  const body = table.createTBody();
  for (const row of rows) {
    const tr = body.insertRow();
    for (const column of columns) {
      const cell = tr.insertCell();
      cell.textContent = String(row[column]);
      if (typeof row[column] === "number") cell.className = "number";
    }
  }
  const wrap = document.createElement("div");
  wrap.className = "table-wrap";
  wrap.append(table);
  section.append(head, wrap);
  return section;
}

function button(label, onClick) {
  const element = document.createElement("button");
  element.type = "button";
  element.textContent = label;
  element.addEventListener("click", onClick);
  return element;
}

function flash(element, text) {
  const before = element.textContent;
  element.textContent = text;
  setTimeout(() => (element.textContent = before), 1200);
}

function csv(columns, rows) {
  const field = (value) => {
    const text = String(value);
    return /[",\n\r]/.test(text) ? `"${text.replaceAll('"', '""')}"` : text;
  };
  return [columns.map(field).join(","), ...rows.map((row) => columns.map((c) => field(row[c])).join(","))].join("\n") + "\n";
}

function download(name, text) {
  const link = document.createElement("a");
  link.href = URL.createObjectURL(new Blob([text], { type: "text/csv" }));
  link.download = name;
  link.click();
  URL.revokeObjectURL(link.href);
}

// Examples and sharing

const encoder = new TextEncoder();
const decoder = new TextDecoder();
const toBase64 = (text) => btoa(String.fromCharCode(...encoder.encode(text))).replaceAll("+", "-").replaceAll("/", "_").replace(/=+$/, "");
const fromBase64 = (text) => decoder.decode(Uint8Array.from(atob(text.replaceAll("-", "+").replaceAll("_", "/")), (c) => c.charCodeAt(0)));

async function loadExamples() {
  exampleSelect.append(new Option("First model", ""));
  const names = await fetch(new URL("examples/index.json", import.meta.url)).then((r) => r.json()).catch(() => []);
  for (const name of names) exampleSelect.append(new Option(name.replaceAll("_", " "), name));
}

exampleSelect.addEventListener("change", async () => {
  const name = exampleSelect.value;
  const text = name ? await fetch(new URL(`examples/${name}.mica`, import.meta.url)).then((r) => r.text()) : first;
  resetObjectives();
  setSource(text);
  outputs.replaceChildren();
  log.textContent = "";
  setStatus("Ready.");
});

$("share").addEventListener("click", () => {
  const url = `${location.origin}${location.pathname}#model=${toBase64(source.value)}`;
  history.replaceState(null, "", url);
  navigator.clipboard.writeText(url).then(() => flash($("share"), "Link copied"));
});

runButton.addEventListener("click", run);
$("format").addEventListener("click", format);

const shared = location.hash.match(/^#model=(.*)$/)?.[1];
setSource(shared ? fromBase64(shared) : localStorage.getItem("mica-playground-source") ?? first);
loadExamples();
startWorker();
setStatus("Ready: Run or Ctrl+Enter.");
