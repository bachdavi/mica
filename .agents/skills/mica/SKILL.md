---
name: mica
description: Use when writing, checking, solving or debugging a Mica LP/MIP model, explaining a decision or infeasibility, or comparing saved runs and what-if scenarios. Covers inline, DuckDB and CSV data, HiGHS and Gurobi, mica query and mica explain.
---

# Mica

Use the installed `mica` command. Read `mica docs` before writing a model;
it gives a complete production plan and the syntax for this version.
Consult `mica docs --full` for specific rules and `mica <command> --help`
for flags. The examples below extend the quick reference's `source` and
`plan` modules.

## Start from the question

- For an existing solution, find its ID with `mica runs`. Use `mica query`
  for tables and `mica explain` for one decision, requirement or expression.
  Both default to the latest published run, which may differ from the last
  attempt. Pin `--run <id>` when investigating a particular result.
- For a new model, identify the decisions, what distinguishes one decision
  from another, their units, the hard limits and the objective. Clarify
  ambiguous trade-offs before choosing penalties or relaxing requirements.
- Inspect the existing project and `mica config`. In a new directory,
  `mica init` creates `src/model.mica` and `mica.zon`. For a stand-alone
  example, `mica run model.mica` prints outputs but saves no run.

## Establish the domains first

For each table, decide whether it is a set, a keyed lookup or an entity.
Write down which keys must exist independently of the available rows.
For example, a product still needs a demand constraint if no machine
can make it.

- `define item { 1; 2; 3 }` is a set. `define price(i: i64) -> (v: f64)`
  promises at most one value per key. In `define` and `choose`, `i: i64`
  constrains the type; rows or the body must bind `i`. `i in item`
  supplies the keys and requires exactly one result per item, with no
  extras. Use all typed keys or all `in` bindings in a keyed head.
- `entity Plant(id: string) { capacity: f64 }` makes plant keys a type.
  Supply rows with `define Plant { ("A", 40.0) }`. A head `p: Plant`
  only specifies the key type; the body or data supplies values. Use
  `p in Plant` for all plants. Read `p.capacity`; use `s as Plant`
  for checked conversion, `s in Plant` to filter. Keep composite keys whole
  (`j: Op`, `start[j]`) and use fields for their parts.
- Choose `(p, m) in recipe` for sparse pairs. `p in product, m in machine`
  requests all combinations. Avoid constructing a dense product to filter
  it later when a relation already lists valid combinations.
- Add `expect` checks for input assumptions. A data-only model can run
  and print outputs before you introduce any decisions.

### External inputs

Register sources under `.external` in `mica.zon`. Bind columns by position
in a typed definition. Include one `_` for each skipped column.

```zig
.external = .{
    .duckdb = .{ .{ .name = "inputs", .path = "data/inputs.duckdb" } },
    .csv = .{ .{ .name = "demand", .path = "data/demand.csv" } },  // header row required
},
```

```mica
define machine(m: string) -> (hours: f64) { @"duckdb://inputs.machines"(m, _, hours) }
define demand(p: string) -> (units: f64) { @"csv://demand"(p, units) }
```

- DuckDB files are opened read-only; `duckdb://table` works when there is one
  database, `duckdb://db.schema.table` names a schema. Column types: `INTEGER`
  → `i32` (or any wider type, e.g. `i64` or `f64`), `BIGINT` → `i64`, `DOUBLE`
  → `f64`, `VARCHAR` → `string`, `BOOLEAN` → `bool`. `DECIMAL`, dates, and NULLs
  are rejected: prepare such columns in the database first.
- CSV cells are parsed as the declared type; a bad cell fails the run with
  file, line, and column. So do a file without a header line and a line that
  repeats an earlier one (it would count once). Name the variables after the
  columns they read: one named after another column of the source is an error.
- Integer data never mixes with decision values (always `f64`): read numeric
  columns as `f64`, or convert with `as`: `i as f64 * x[k]` converts only `i`.
- `.mica/mica.db` stores the model, input columns and results for each
  published run. `mica query --run <id>` reads that snapshot even after
  `mica clean --artifacts` removes logs and exported files.

## Translate the model into Mica

Use the same few forms throughout:

| Need | Write |
|---|---|
| Bind names | `forall m in machine`, `exists m { (p, m, _) in recipe }`, `for p, m where (p, m, _) in recipe` |
| Mix explicit and inferred names | `exists p in demand, m { (p, m, _) in recipe }` binds `m` in the body. `forall` needs its names bound by `in` or `where`. |
| Match a row | `(p, m, rate) in recipe`; `(p, m) in recipe` for keys alone |
| Compute a value | `recipe[p, m] * make[p, m]`; brackets require keys. Read a scalar by name, e.g. `peak` for `choose peak -> continuous;` |
| Derive a set | `define busy(m: string) { machine[m] > 30.0 }` |
| Derive a keyed value | `define hours(m in machine) -> f64 { machine[m] }` or `-> (h: f64) { h = machine[m] }` |
| Share within a block | `let rate = recipe[p, m];`, `let ok = (j, m) in eligible;`, `let live = { i for i in item where stock[i] > 0 };` |

Use Boolean expressions directly in conditions, return values, function
arguments and output fields. Supply the domain for both true and false
results: `define available(i in item) -> bool { i in stock }`. Keep
decision-dependent tests as constraints until solved. When `flag[i]` is
missing, `flag[i] = true` is false and `not flag[i]` is true. Group a
test inside a comparison: `b = (i in stock)`. A module `let` is a
constant. Local bindings apply where used. Do not shadow outer names.
Keep signature types explicit. Each use of an unannotated `let` literal
takes its type from context. Use `let x: Machine = "test";` to read `x.hours`
directly when `Machine` has a string key.

### Choose a relation or a function

- Use `define` for rows you need to enumerate or look up. Every definition
  must bind its own columns. `define cost(i in item) -> f64 { double(price[i]) }`
  gives `cost[i]` for each item.
- In expressions, reserve parentheses after a name for functions. Match
  relations with `in`, giving either all keys or all columns. Use `_` for
  each ignored column. Name a condition with `define ready -> bool { _ in item }`.
- Use `function double(x: f64) -> f64 { 2 * x }` for a computation whose
  caller supplies the inputs. A function returns at most one scalar. Bind
  it with `y = double(x)`. Even a function reading a finite table cannot
  enumerate `x`. Calls can nest (`std::math::sqrt(double(x))`) but cannot recurse.
- For a partial function, end a guarded body with a named result assignment:
  `function positive(x: i64) -> (v: i64) { x > 0 and v = x }`.
  Use `positive(n) orelse 0` when the guard may fail.

### Choose results and constrain them

1. **Numeric quantity:** `choose make((p, m) in recipe) -> (units: continuous) { units >= 0 }`.
   `integer` and `continuous` are otherwise unbounded; `binary` is 0/1.
   All read as `f64`. Put individual `=`, `<=`, `>=` bounds against data
   in `choose`. With typed keys, a missing bound row can drop the decision.
   With exact keys it fails coverage. To retain every item without requiring
   a cap, use `choose qty(i in item) -> (v: integer) { v >= 0 and v <= cap[i] orelse unbounded }`.
2. **Assignment:** `choose assigned(j in Job) -> (m: Machine) { (j, m) in eligible }`.
   Use `-> Machine;` if all machines qualify. An empty candidate set makes
   an exact job infeasible; a typed `j: Job` would omit it. Multiple entity
   results select a tuple jointly. Filter a sum with `assigned[j] = m`
   or price the choice with `assigned[j].rate`.
3. **Shared limits:** `require capacity { forall m in machine { ... } }`.
   Use one leading `forall` chain per requirement. Its data bindings identify
   instances; the body constrains unknowns. Select from the complete domain
   and join sparse matches inside the aggregate. A missing required read in
   the body can make an instance impossible.
4. **Objective:** minimize or maximize one numeric term. Without an objective
   Mica solves for feasibility. Select among several with `.objective`
   in `mica.zon` or a profile.

Project runs offer a compatible saved assignment as a solver hint by
default. Use `.warm_start = false` in `mica.zon` or a profile to disable
the hint. Each run still solves and verifies its own result.

### Review the mathematics before running

- Import aggregates in each file (`use std::{sum, count};`). `module data;`
  loads `data.mica` beside the root; import its names with `use data::{a, b};`.
- Check what counts once. `sum { make[p, m] for m }` groups by outer `p`;
  bind `p` outside. Keep decision keys visible. A comprehension deduplicates
  projected rows: project the key too when equal values must both count.
- Check missing data. Inferred `for i` uses existing reads. When `in` or
  `where` supplies every binding, each needs a contribution. Use
  `sum { price[i] orelse 0 for i in item }` only if missing means zero.
  `sum` and `count` give zero for empty groups; other aggregates need
  `orelse` after the braces. Guard invalid arithmetic with `if`, not `orelse`.
- Keep the solver model linear. Multiply unknowns by data, never by each
  other. HiGHS needs finite bounds for logical alternatives; Gurobi can
  use native indicators without them. Strict comparisons
  and `!=` on unknowns require integral expressions. Definitions used
  only after solving can test and multiply solved values.
- For a large constraint family, see *Lazy requirements* in `mica docs --full`.
  Compute violations from `solution::<decision>::value` and constrain
  the original decisions. Cuts persist: each must be valid for all intended
  solutions, and every invalid solution must trigger a violation.

## Check, run and verify

1. Declare outputs with keys and units. Inside the quick reference's `plan`:

```mica
// In the plan module of the model in `mica docs`.
use solution;

output made { for (p, m) in make where make[p, m] > 0.0 { p, m, units: make[p, m] } }
output hours { h: totalHours }
output tight { for m where (m, "binding") in solution::plan::capacity::status { m } }
```

2. Format changed files with `mica fmt`, then use `mica check` to catch
   syntax, type, schema and planning errors without solving.
3. Solve the project with `mica run`. Use the same `--profile` for both
   commands. Passing a file bypasses the project and saves no snapshot.
   Capture the run ID, status and objective from stderr; stdout carries
   outputs. For slow runs, inspect phase timings and `spans.jsonl` for
   unexpectedly large joins.
4. Check expected instance counts and an independently computed total.
   Use post-solve `expect` for properties the solution should exhibit
   without forcing them. Exit 0 can mean a feasible solution at a limit;
   check status, bound and gap before claiming optimality.

## Querying a run

`mica query` evaluates Mica over a saved run (the latest, or `--run <id>`):

- `model::` is the run's model with every decision at its saved value and each
  objective as a one-value relation; data relations and the model's outputs
  are there too.
- `solution::` holds the solve results and diagnostics; a query names it
  without the `use solution;` a model file needs.

Start broad, then narrow:

```sh
mica query </dev/null                      # overview only; on a terminal opens query>
mica query --list plan:: solution::       # restrict the catalog to these prefixes
mica query --describe solution::plan::capacity::status
mica query plan::make solution::plan::capacity::status  # whole relations (model:: optional)
mica query 'for p, m, u where (p, m, u) in model::plan::make and u > 0.0 { p, m, u }'
mica query --file report.mica --jsonl     # one or more outputs from a file
```

Pass a scalar, formula or `for` projection directly. A report can declare
multiple `output` blocks. `--jsonl` gives one JSON object
per row; `--csv` prints a single table.

The relations you need most (`--list` has all, with columns):

| Relation | Use |
|---|---|
| `solution::status`, `objective`, `(name, value) in metric` | outcome, objective value, bound, gap, solve time |
| `(keys..., s) in solution::<requirement>::status` | `"binding"`, `"slack"`, `"violated"` per instance |
| `solution::<requirement>::slack` / `comparison` | how far from the limit; activity and bounds per comparison |
| `(objective, keys..., v) in solution::<decision>::contribution` | objective coefficient × value per decision |
| `solution::<requirement>::shadowPrice`, `<decision>::reducedCost` | LP sensitivity (optimal LPs only, not MIPs) |
| `(name, failures) in solution::checks`, `invalidDecision` | the saved assignment re-checked against the model |
| `solution::violations`, `solution::verificationFailures` | violated requirement instances vs. individual primal failures beyond tolerance |
| `solution::indicators`, `solution::solverWarnings` | controlling binaries and alternatives; captured solver warnings by round |
| `(line, text) in solution::diagnosis` | why an infeasible run is infeasible, with sources and next steps |
| `solution::<requirement>::inConflict`, `solution::certificate` | the conflicting instances and the LP proof |
| `solution::iis` | a minimal conflicting set; computed on request, up to 10 s |
| `solution::disconnected`, `constant`, `emptyRequirement` | structural smells: decisions the objective cannot depend on, rows without decisions |
| `solution::domainChange` | with `--baseline <run>`, instances added or removed |

**Check input data with `query` over `model::`**, not by reading the source
files: it uses the model's own names, types, and filters, reads the run's
snapshot, and works on infeasible runs.

```mica
// Recipes that cannot produce one unit within their machine's hours.
output result { for p, m, rate, hours where (p, m, rate) in model::source::recipe and (m, hours) in model::source::machine and rate > hours { p, m, rate, hours } }
```

## Diagnose and explain

In a terminal, bare `mica query` opens a stateful editor. Submit `define`,
`let` or `use` with Enter, then enter a table name, expression, formula or
`for ... { ... }` projection directly. `:show` lists session definitions
and `:reset` clears them. Scripts can pass a quoted expression or projection
with or without `--expr`; use `--file` for programs with explicit outputs.
Text tables are previews. Use `--csv` or `--jsonl` for full results.

For `/explain` or `$explain` followed by a question or target, follow the
companion workflow printed by `mica skill explain`. Install it with
`mica skill explain --install --agent claude` (or `opencode` for `/explain`,
`codex` for `$explain`; add `--local` for the current directory). Drive one long-lived
`mica explain --run ID --jsonl` process per investigation. Write a target
and newline, flush, then read one JSON reply. Correct an `error` reply in
the same session. This keeps the snapshot and indexes warm across questions.

Use module-qualified names from the saved run. If a short name matches several
declarations, check their definitions before choosing one. Inspect a
requirement directly with `explain` or query its `solution::<requirement>::status` table.

```sh
mica explain 'plan::make["widget", "B"]'  # value, bounds, objective and constraints
mica explain 'plan::capacity["A"]'        # activity, slack and contributing decisions
mica explain 'plan::make["gizmo", "B"]'   # absent: check which domain test failed
```

Distinguish an absent decision, a zero assignment and a run without a
solution. Use `--view grouped` for totals by decision and `--view source`
for the original calculations. Source queries can repeat expensive joins.
In a terminal, `mica explain` offers Tab completion, Ctrl-R history search
and `:help`. For scripts, pipe one target per line into `mica explain --jsonl`.

A binding row alone does not prove why the solver picked a value. To test
one change, `mica explain 'plan::make["widget", "A"] <= 9.0' --resolve`
solves a separate alternative. Check both statuses and bounds. In the
quick reference, one widget moves to B and the optimum rises from 55 to 56
hours. The saved assignment stays intact.

For an infeasible run, start with `mica explain infeasibility`:

1. `mica query solution::diagnosis` says which requirements and bounds
   conflict, with source excerpts. `solution::iis` narrows a large certificate.
2. Check the data behind those requirements under `model::` (above); data
   errors are the most common cause.
3. Check `solution::constant` for contradictions such as a missing required
   row or an empty sum below demand. Check `solution::emptyRequirement`
   for requirements that selected no instances and therefore constrain nothing.
4. If the data and model are right, the requirements genuinely conflict.
   **Decide with the user what may give**, then soften those requirements in a
   copy of the model (a nonnegative slack decision in the comparison, penalized
   in the objective; "Soft requirements" in `mica docs --full`) and
   run it to see how much each must give.

LP shadow prices describe local sensitivity; don't use them for MIPs. Assignment checks verify
feasibility, not optimality. Report the run ID, status, objective, relevant
decisions with keys and units, and the evidence behind the explanation.

## Compare scenarios

Add a root file through a profile so the base model stays reproducible:

```mica
// src/what_if.mica
module what_if {
    use plan::make;
    require fewerWidgetsOnA { make["widget", "A"] <= 9.0 }
}
```

```sh
# mica.zon: .profiles = .{ .{ .name = "what_if", .include = .{"src/what_if.mica"} } },
mica run --profile what_if
mica query --baseline <base-run-id> solution::domainChange  # instances added/removed
mica explain --baseline <base-run-id> plan::totalHours     # compare objectives
```

To take B offline, remove its recipes as well as the machine. Otherwise
`make` still has keys for B but `capacity` no longer limits it. With the
revised demand below, A needs 38 of its 40 hours.

```mica
// src/machine_down.mica
module machine_down {
    use source::{demand, machine, recipe};

    remove machine(m, _) { m = "B" }
    remove recipe(_, m, _) { m = "B" }
    update demand(p, u) { p = "gizmo" and u = 1.0 }
    update demand(p, u) { p != "gizmo" and u = 1.1 * demand[p] }
}
```

List every column in order. `update` changes existing rows by key (`_`
preserves a value), `remove` drops matching rows (`_` matches anything)
and `insert` adds complete rows. Changes read the original relation; other consumers
see the changed rows. Change inputs to affect a recursive computation.
Switch whole files through the profile's `.external` settings. A query
reuses the saved decisions, so solve the scenario before comparing costs
and assignments. `domainChange` reports added and removed instances only.
