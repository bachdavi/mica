// Mica syntax highlighting for the playground's editor. It follows the
// tree-sitter grammar's highlight queries (editors/tree-sitter-mica) with the
// class names Zine gives the docs' code blocks, so both share highlight.css:
// a token stream with a little context (heads, binders, `use` paths) instead
// of a parse tree.

const keywords = new Set([
  "def", "var", "require", "expect", "minimize", "maximize", "output", "insert", "remove", "update",
  "entity", "as", "module", "use", "exists", "forall", "in", "for", "where", "else", "and", "or",
  "implies", "not", "key",
]);
// Declarations whose next name is what they declare.
const declaring = new Set(["def", "var", "require", "expect", "minimize", "maximize", "output", "insert", "remove", "update"]);

const token = new RegExp([
  String.raw`(?<comment>\/\/[^\n]*)`,
  String.raw`(?<string>"(?:[^"\\\n]|\\.)*"?)`,
  String.raw`(?<number>\d+(?:\.\d+(?:[eE][+-]?\d+)?|[eE][+-]?\d+)|\d(?:_?\d)*)`,
  String.raw`(?<name>[A-Za-z_][A-Za-z0-9_]*)`,
  String.raw`(?<delimiter>::|[,;:])`,
  String.raw`(?<operator>->|\.\.|!=|<=|>=|[=<>+\-*/%.@])`,
  String.raw`(?<bracket>[()[\]{}])`,
  String.raw`(?<space>\s+)`,
  String.raw`(?<other>.)`,
].join("|"), "gy");

const escapes = { "&": "&amp;", "<": "&lt;", ">": "&gt;" };
const escape = (text) => text.replace(/[&<>]/g, (c) => escapes[c]);

/// `source` as HTML with a span per highlighted token.
export function highlight(source) {
  const tokens = [];
  token.lastIndex = 0;
  let match;
  while ((match = token.exec(source)) !== null) {
    const [kind] = Object.entries(match.groups).find(([, text]) => text !== undefined);
    tokens.push({ kind, text: match[0], cls: kind === "comment" ? "comment" : null });
  }
  const code = tokens.filter((t) => t.kind !== "space" && t.kind !== "comment");
  // Context, by significant token.
  let declares = null; // the keyword whose name comes next
  let head = 0; // depth of parentheses in a declaration's head
  let binder = false; // between `exists`/`forall` and its `in`, `where` or `{`
  let path = false; // a `use` path, to its `;`, or a `module` name
  let moduleBody = false; // the module name is a block's (`module a::b {`), not a file's
  let domain = false; // the relation name after `in`
  let typeNext = false; // after `entity`
  // Bracket depths at which a quantifier's header (to its body's `{`) began:
  // an aggregate there is parenthesized, so `name {` opens the body.
  const headers = [];
  let depth = 0;
  for (const [i, t] of code.entries()) {
    const before = code[i - 1];
    const after = code[i + 1];
    switch (t.kind) {
      case "string": t.cls = "string"; break;
      case "number": t.cls = "number"; break;
      case "delimiter": t.cls = "punctuation_delimiter"; break;
      case "bracket": t.cls = "punctuation_bracket"; break;
      case "operator":
        if (t.text === "@") t.cls = "function";
        // `(i, ..)`: the rest of a call's or a head's columns.
        else if (t.text === ".." && (before?.text === "(" || before?.text === ",") && (after?.text === ")" || after?.text === ",")) t.cls = "punctuation_special";
        else t.cls = "operator";
        break;
      case "name": {
        const text = t.text;
        if (text === "true" || text === "false") t.cls = "constant";
        else if (keywords.has(text)) t.cls = "keyword";
        else if (path) t.cls = moduleBody ? "type" : null;
        else if (typeNext) t.cls = "type";
        else if (declares) t.cls = after?.text === "::" ? null : "function";
        else if (before?.text === ":" || before?.text === "as") t.cls = "type";
        else if (after?.text === ":") t.cls = "variable_parameter";
        else if (head > 0 && (before?.text === "(" || before?.text === "," || before?.text === "key")) t.cls = "variable_parameter";
        else if (binder || domain) t.cls = null;
        else if (before?.text === "." && before.kind === "operator") t.cls = "property";
        else if (after?.text === "(" || after?.text === "[") t.cls = "function_call";
        else if (after?.text === "{") t.cls = headers.at(-1) === depth ? null : "function_builtin";
        else if (before?.text === "::" && after?.text !== "::") t.cls = "function_call";
        break;
      }
    }
    // Update the context for the next token.
    if (t.kind === "name" && keywords.has(t.text)) {
      if (declaring.has(t.text)) declares = t.text;
      if (t.text === "entity") typeNext = true;
      if (t.text === "use" || t.text === "module") path = true;
      if (t.text === "use") moduleBody = false;
      if (t.text === "module") moduleBody = code.slice(i + 1).find((n) => n.text === "{" || n.text === ";")?.text === "{";
      if (t.text === "exists" || t.text === "forall") {
        binder = true;
        headers.push(depth);
      }
      if (t.text === "in" || t.text === "where") binder = false;
      domain = t.text === "in";
    } else if (t.kind === "name") {
      if (after?.text !== "::") {
        // A declaration's name ends here; its head may follow.
        if (declares && (after?.text === "(" || after?.text === "->")) head = -1;
        declares = null;
        typeNext = false;
      }
    } else if (t.text === "(" && head !== 0) {
      head = head < 0 ? 1 : head + 1;
    } else if (t.text === ")" && head > 0) {
      head -= 1;
      // `var x(...) -> (...)`: the decision's columns are a head too.
      if (head === 0 && after?.text === "->") head = -1;
    } else if (t.text === "->" && head < 0) {
      // Waiting for the `(` of the decision's columns.
    } else if (t.text === "{" || t.text === ";") {
      head = 0;
      binder = false;
      // A `use` path's braces list names; a module's body ends its name.
      if (t.text === ";" || before?.text !== "::") path = false;
    }
    if (t.text !== "::" && t.kind !== "name") domain = false;
    if (t.kind === "bracket") {
      if (t.text === "{" && headers.at(-1) === depth) headers.pop();
      depth += "([{".includes(t.text) ? 1 : -1;
    }
  }
  return tokens.map(({ cls, text }) => (cls ? `<span class="${cls}">${escape(text)}</span>` : escape(text))).join("");
}
