---
name: mica
description: Use mica to model LP/MIP optimization problems in Mica over inline, DuckDB, or CSV data, solve them with HiGHS or Gurobi, and report and explain results, surprising solutions, or infeasibility with outputs and `mica query`. Use for any task that writes, runs, debugs, compares, or explains a Mica model.
---

# Mica

`mica` compiles a relational optimization model written in Mica, grounds
it over its data, solves it, and saves every run so it can be queried in Mica
afterwards. Use the installed `mica` command.

**Read the language reference before writing Mica**; the syntax is strict and
differs from SQL, Python, and other modeling languages:

```sh
mica docs          # quick reference: complete model, syntax, traps, commands
mica docs --full   # full reference; look things up here when unsure
mica <command> --help    # every command and option; config --help lists every setting
```

Examples below use the complete model of the quick reference (`source::machine`,
`source::recipe`, `source::demand`, all keyed; `plan::make(p, m, units)`,
`plan::capacity` per `m`, `plan::meetDemand` per `p`, `plan::totalHours`).

## Workflow

1. **Understand the problem**: decisions and their keys, requirements,
   objective, units, and which data feeds each. Ask the user when the intent is
   unclear (what may be violated, how objectives trade off).
2. **Set up the project**: `mica init` writes `src/model.mica` (a small
   working model) and a commented `mica.zon`. Every command works from any
   subdirectory (the project is the nearest directory with `mica.zon`).
3. **Connect data** (below), then write the model. Split large models across
   files: `module data;` makes `data.mica` (beside the root file) the
   module `data`.
4. **Declare outputs** for what the user wants to see (below), so every run
   prints them.
5. **`mica build`** until it reports `Ready`: it parses, analyzes, reads the
   external sources' schemas, plans exactly as `build run` would, and checks
   the outputs, without solving.
6. **`mica build run`** solves and prints the outputs; **`mica query`**
   answers further questions without solving again. Iterate with what-if
   runs rather than editing the base model.

## Data

Small tables are literal rows in the model, with a head naming the columns
(`def machine(key m: string, hours: f64) { ("A", 40.0); ("B", 20.0) }`).
`key` marks the columns that identify a row: a second row with the same key
fails the run (catching duplicate CSV rows), `update` can change rows by
key, and the keys make the table readable: `machine[m]` is its hours, `m in
machine` ranges over its keys. Mark keys on data tables whenever they have
one.
External data is listed under `.external` in `mica.zon` and read positionally,
one term or `_` per source column; column types come from the head:

```zig
.external = .{
    .duckdb = .{ .{ .name = "inputs", .path = "data/inputs.duckdb" } },
    .csv = .{ .{ .name = "demand", .path = "data/demand.csv" } },  // header row required
},
```

```mica
def machine(key m: string, hours: f64) { @"duckdb://inputs.machines"(m, _, hours) }
def demand(key p: string, units: f64) { @"csv://demand"(p, units) }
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
  columns as `f64`, or convert with `as`: `i as f64`.
- Each run snapshots the columns it read into the run's `inputs.db`, so queries
  of old runs see the data as it was.
- An entity is a keyed relation whose key is also a type:
  `entity Plant { key id: string, region: string, capacity: f64 }`, rows from
  `def Plant { ... }` or `def Plant(id, region, capacity) { @"csv://plants"(id, region, capacity) }`
  (an entity's definitions take their types from it).
  `p: Plant` accepts plant keys and literals only, never other entities' keys
  or columns stated as `string`, so mixed-up arguments are type errors.
  `p.capacity` reads a field (a join on the key); `s as Plant` converts a
  string to a plant key and checks it: values in `Plant` columns of data, and
  values cast with `as`, that are no plant key are errors. Filter with `s in Plant` where a value may be no key.
  A head parameter `p: Plant` of a `def`, `var` or `output` ranges over plant
  keys: write `def big(p: Plant) { p.capacity > 100.0 }`, not `p in Plant
  and ...`. Expectations of each row go in the entity after its fields,
  which are in scope: `entity Plant { key id: string, capacity: f64, expect
  positive { capacity > 0.0 } }` reports `expectation Plant::positive fails
  for Plant "..."`.
  Several key fields make a composite key (`entity Op { key order: Order, key
  step: i64, ... }`): declare a variable of it with `j: Op` or `in` (`forall j
  in Op`), pass it whole (`start[j]`), read parts as fields (`j.step`), build
  one with `(o, s) as Op`.
  A dot reads only a field the entity declares, from a key whose type is
  known at the dot (a head type, an `in`, or a field holding a key), and
  chains while the field holds a key (`s.plant.region`). A relation keyed
  by an entity, such as `var make(p: Plant)`, is read with brackets:
  `make[p]`, not `p.make`. On a plain value or a read's number a dot is an
  error. Rows with several named values that you
  read one by one are usually things: make them an entity.

## Modeling rules that matter most

The quick reference lists all traps; the ones that cause most mistakes:

- **Bounds belong in the `var` body** (`units >= 0.0 and units <= cap[k]`):
  they become solver variable bounds. Decisions are free by default. The body
  selects the keys from its data, as a `def` body selects its rows, so a key
  whose `cap` row is missing gets no decision unless the read has a default
  (`cap[k] else 0.0`).
- **Read values with brackets**: `make[p, m]`, `machine[m]` is the
  value of the row with these keys, for a decision, a relation with `key`
  columns, or an entity. A relation without keys (one column, a keyless
  decision `var peak -> (hours: continuous);`, an objective) is read by its name
  alone: `peak`, `plan::totalHours`, and has at most one row (a second row
  fails the run, as a duplicate key does). A read joins the formula around
  it, so a missing row makes that formula false; `cost[l] else 0.0` gives a
  default. Brackets read one value column; a relation with several is read
  by a call (`route(w, s, cost, cap)`). A read
  ranges its keys like a call (`def big(m: string) { machine[m] > 30.0 }`). A
  call (`make(p, m, u)`) lists every column and names the value with a
  variable; use it for relations without keys. `std` functions read the same
  way: `std::math::sqrt[x]`.
- **Aggregates are terms, brought into scope per file**: `use std::{sum,
  count};` (or `std::sum { ... }`) in every file that uses them; `use` follows Rust (`use std::sum;`, `use source::{a, b};`, `use std::math::sqrt as root;`);
  `sum { recipe[p, m] * make[p, m] for p, m }`. The
  rows the value reads range the `for` variables, so do not repeat them: a
  key without a row contributes nothing. Give a domain with `in` where the
  value has a default or reads nothing (`sum { cost[k] else 0.0 for k in
  item }`, `count { for k in item }`), and filter with `where` (`sum {
  load[d] for d where d >= first }`). `forall` and `exists` take the same
  `x in rel where filter`, with names only; as a formula, `in` takes terms
  like a call (`k + 1 in rel`, `(a, 1) in rel`). Each assignment of the `for` variables contributes once, so
  list the variables that tell rows apart; the other variables are the
  groups. Range each group outside the aggregate over a domain (an entity,
  a relation's keys, a call of every column): every member gets a result.
  A group bound only by a projection (`ship(_, f)`) is an error. Empty
  groups sum and count to 0; `min`, `max`, `avg` and the statistics require
  `else` after the braces (`min { ... } else 0.0`), and `sum`/`count` take
  none; an `else` inside them is a field's or read's. With `in` or a
  ranging `where`, each read of the value needs its row, or a run reports
  it: give it a default (`cost[k] else 0.0`) or drop the domain. In the `where` of a `forall` or
  `exists`, parenthesize an aggregate: `forall d in Depot where (sum { ... })
  > 0.0 { ... }`.
- **Optional values**: `cost[l] else 0.0` reads 0 where `cost` has no row
  for `l`, instead of dropping `l`. Use it when combining totals or data that
  exist only for some keys, so a conjunction does not lose rows. A
  constraint may default a decision's read too, with `=` as with `<=`:
  `(make[p] else 0.0) + inflow[p] = demand[p] else 0.0`.
- **A requirement states its instances, then its constraint**:
  `require capacity { forall m in machine { sum { ... } <= machine[m] } }`,
  `forall (p, m) in recipe { ... }` over several keys, `forall c in Customer
  { ... }` over an entity, or `forall m, cap where machine(m, cap) and cap >
  0.0 { ... }` with any formula. A requirement has no head. The selecting part
  (the `in` range or the `where` filter) names the instances and their keys:
  one instance per distinct binding of the `forall` variables that satisfies
  it. It reads data and the keys of decisions (`(p, m) in make`), never
  decision values; its variables are in scope in the body. The body is the
  constraint and must read a decision. Data read in the body does not select:
  a missing row there (`demand[p]` without one), or a key without a matching
  decision, makes a false instance that the run reports (a constant
  contradiction), usually a data problem worth seeing. So select from the
  complete source relation (every store with a demand) and put a join that
  may have no rows (its eligible routes) in the body's aggregate. `forall`s
  nest in one chain, a requirement has one such chain, and with none
  (`require total { ... }`) it has exactly one instance. A field read `p.f`
  or a read `r[k]` requires the row in the comparison that reads it, so
  `not r[k] > 5.0` holds for a `k` without a row, unlike `r[k] <= 5.0`.
- **Data validation is an `expect`**, a formula that must be true: `expect
  positiveHours { forall m in machine { machine[m] > 0.0 } }`. The run fails
  naming the failing rows (`m = "B"`).
- **Expectations of the solution** are an `expect` that reads decisions or
  `solution::` relations: checked after solving, at solved values, and
  reported like failing data (`expect solved { solution::status("optimal") }`,
  `expect fewHeavy { forall k where take[k] > 0.5 { weight[k] <= 3.0 } }`).
  The file needs `use solution;` to read `solution::` relations: the run's
  results are no part of the model.
  Use them for properties a model should produce without being told, rather
  than adding a requirement that forces them.
- **Lazy requirements** state a constraint family too large to list (the
  subtours of a tour, the violated pairs among millions) by the instances a
  solution violates. A `def` may read the latest solution between solves:
  `def next(i: City, j: City) { solution::tsp::go::value[i, j] > 0.5 }`
  (the solved values of decision `tsp::go` by its keys; also
  `solution::round`, `solution::objective`, `solution::status`), and a
  requirement that reads such a def, in its selecting part or body, is lazy:
  `require connected { forall t in subtour { sum { go[i, j] for i, j where
  leaves(t, i, j) } >= 1 } }`. After each solve it adds the
  instances that solution selects, each grounded with that solution, and the
  run solves again until a solve adds no new constraint row. Instances keep
  their rows, so every instance must be valid for the problem meant, and the
  selecting part must find a violated one whenever the solution is wrong.
  A decision's keys, objectives and changes cannot read the results, and a
  lazy instance is one conjunction (no `or`). `mica docs --full` has the
  complete travelling salesman model ("Lazy requirements").
- **Linear only**: no products or division of decisions. In a requirement's
  body, `or`/`not`/`implies` over decision comparisons become binary decisions
  (big-M): the decisions involved need finite bounds, and strict comparisons
  or `!=` (also from negation) need integer decisions. Bounds by a largest, smallest or absolute
  value are written directly: `require r { peak >= max { load[m] for m } }` (one constraint per `m`; only keys after `for`),
  `<= min { ... }`, and `dev[k] >= std::math::abs[a[k] - b[k]]`.
- **Partial operations** (division by zero, overflow, inexact conversions) drop
  the row and `build run` reports them as errors, in outputs
  and `mica query` too; guard them (`c != 0.0 and r = l / c`).
- **Literal tables are what their rows say**: in a table without a head, `35`
  is an integer and `35.0` a real, whatever reads it. Write data that meets
  decision values with a decimal point.
- **Aggregates list the keys of decision values**: `sum { usage[i] for i }`, or with a call `sum { x for i, x where
  usage(i, x) }`, not `usage(_, x)`. A `var` bound's limit is one per key, and a
  recursive rule that computes a value holds it to a range or relation outside
  the recursion (`i = j + 1 and day(i)`, not `i < 10`); a path sum may stay
  open beside such a step column (`h = h0 + 1 and hop(h) and c = c0 + w`).
- **No shadowing of variables**: `exists` and an aggregate's `for` cannot
  declare a name an enclosing scope has (e.g. a head parameter); pick another
  name. A variable may have a relation's name (`for week in week`): in its
  scope the name is the variable, and `week[]` or `week(x)` reach the
  relation. An undeclared name that names a unary relation reads it.
- **Reserved words** are never names: `def var require expect minimize maximize
  output module use entity insert remove update key as and or not
  implies exists forall in for where else true false`, type names (`i64`,
  `string`, `continuous`, ...), `std` and `_`; `solution` (the run's results)
  is no top-level name.
- Several objectives need `.objective = "plan::name"` (or a profile per
  objective); there is no weighting. No objective solves for feasibility.

`mica fmt` formats the project's files (or the files given; `--stdin` formats
standard input to standard output); `--add-types` adds inferred head
parameter types.

## Running

`mica build run [--profile <name>]` prints the run ID, status, objective value,
and, for MIPs, best bound and gap on standard error, then every output on
standard output (so `mica build run > outputs.txt` keeps only the outputs;
for one as CSV, `mica query --csv <output>`). Exit status: 0 for an
optimal solution or a feasible one at a solver limit, 1 for no feasible
solution or another failure (infeasible runs are still saved and can be
evaluated), 2 for invalid arguments or configuration. Models with parse or
analysis errors are not saved. A model without decisions (only data,
expectations and outputs) runs too: it checks the data and prints the
outputs, so add no placeholder `var`.

Settings in `mica.zon` (`mica config` shows the effective ones,
`mica config --help` describes each):

- `.solver = .highs` (default) or `.gurobi` (needs a licensed install via
  `GUROBI_HOME`). `.solver_options = .{"time_limit=60", "mip_rel_gap=0.01"}`
  for HiGHS, `"TimeLimit=60"`, `"MIPGap=0.01"` for Gurobi.
- Partial operations, failing expectations and unknown entity keys are
  always errors.
- Every result is checked against the full model.
- `.progress = true` draws live progress. Every run also writes `spans.jsonl`
  in its run directory as it goes: `tail -f` it to see what a long run is doing.
- `.profiles = .{ .{ .name = "quick", .solver_options = .{"time_limit=5"} } }`
  override any setting; select with `--profile quick`.
- `.keep_runs = 20` deletes older runs after each run.
- `.max_rounds = 50` limits the solves of a run with lazy requirements, which
  is solved again while they add constraint rows; reaching it fails the run.

Runs live in `.mica/runs/<run-id>/`. `mica runs` lists them (ID, UTC
start, profile, status, objective, time, model files; `--status`, `--profile`
filter, `--jsonl` prints the saved metadata as JSON lines), `mica runs <id|latest>` shows one (settings, files),
`mica clean [--failed] [--keep <n>]` deletes them (`--failed` includes
`stopped` runs, whose process was killed before finishing). Do not edit run
directories; everything in them is read with `mica query`.

## Outputs

`output name(columns...) { predicate }` declares a result table. After the
last solve, `mica build run` prints each output and saves it as
`.mica/runs/<run-id>/outputs/<name>.csv`. Inside an output, decisions read
as their solved values, so definitions computed from them and objectives are
numbers, and `use solution;` brings in the `solution::` relations (below):

```mica
// In the plan module of the model in `mica docs`.
use solution;

output made(p, m, units) { make(p, m, units) and units > 0.0 }
output hours(h) { totalHours(h) }
output tight(m) { solution::plan::capacity::status(m, "binding") }
```

Nothing in the model may call an output; put shared logic in a `def`. Head
types are optional except for columns read directly from external data.
Outputs run whatever the outcome; without a solution, decisions have no rows
but `solution::status` and `solution::diagnosis` do.

## Querying a run

`mica query` evaluates Mica over a saved run (the latest, or `--run <id>`):

- `model::` is the run's model with every decision at its saved value and each
  objective as a one-value relation; data relations and the model's outputs
  are there too.
- `solution::` holds the solve results and diagnostics; a query names it
  without the `use solution;` a model file needs.

Start broad, then narrow:

```sh
mica query                                 # status, objective, counts, next steps
mica query --list [plan:: solution::]      # every relation: typed columns, rows, meaning, why empty
mica query --describe solution::plan::capacity::status
mica query plan::make solution::plan::capacity::status  # whole relations (model:: optional)
mica query --expr 'output result(p: string, m: string, u: f64) { model::plan::make(p, m, u) and u > 0.0 }'
mica query --file report.mica --jsonl     # one or more outputs from a file
```

Expressions declare one or more outputs and may use any Mica except
decisions and requirements. `--jsonl` gives one JSON object
per row; `--csv` prints a single table.

The relations you need most (`--list` has all, with columns):

| Relation | Use |
|---|---|
| `solution::status`, `objective`, `metric(name, value)` | outcome, objective value, bound, gap, solve time |
| `solution::<requirement>::status(keys..., s)` | `"binding"`, `"slack"`, `"violated"` per instance |
| `solution::<requirement>::slack` / `comparison` | how far from the limit; activity and bounds per comparison |
| `solution::<decision>::contribution(objective, keys..., v)` | objective coefficient × value per decision |
| `solution::<requirement>::shadowPrice`, `<decision>::reducedCost` | LP sensitivity (optimal LPs only, not MIPs) |
| `solution::checks(name, failures)`, `invalidDecision` | the saved assignment re-checked against the model |
| `solution::diagnosis(line, text)` | why an infeasible run is infeasible, with sources and next steps |
| `solution::<requirement>::inConflict`, `solution::certificate` | the conflicting instances and the LP proof |
| `solution::iis` | a minimal conflicting set; computed on request, up to 10 s |
| `solution::disconnected`, `constant`, `emptyRequirement` | structural smells: decisions the objective cannot depend on, rows without decisions |
| `solution::domainChange` | with `--baseline <run>`, instances added or removed |

**Check input data with `query` over `model::`**, not by reading the source
files: it uses the model's own names, types, and filters, reads the run's
snapshot, and works on infeasible runs.

```mica
// Recipes that cannot produce one unit within their machine's hours.
output result(p: string, m: string, rate: f64, hours: f64) {
    model::source::recipe(p, m, rate) and model::source::machine(m, hours) and rate > hours
}
```

## Infeasible models

`build run` diagnoses an infeasible model once (bound propagation, then an LP
certificate summed per declaration) and `mica query` points to it:

1. `mica query solution::diagnosis` says which requirements and bounds
   conflict, with source excerpts. `solution::iis` narrows a large certificate.
2. Check the data behind those requirements under `model::` (above); data
   errors are the most common cause.
3. Check `solution::constant` and `emptyRequirement`: false instances show
   up there. An instance is false when its body reads a data row or a
   decision key that does not exist; the run also warns about each while
   grounding. Fix the data, or leave the instance out in the selecting part
   if it should not exist.
4. If the data and model are right, the requirements genuinely conflict.
   **Decide with the user what may give**, then soften those requirements in a
   copy of the model (a nonnegative slack decision in the comparison, penalized
   in the objective; "Soft requirements" in `mica docs --full`) and
   run it to see how much each must give.

## Explaining and testing a solution

- Report decisions with their keys and units, requirements by name and status,
  and the objective with `solution::status`: a solution at a time limit is
  feasible, not proven optimal (see `mip_gap` in `solution::metric`).
- `contribution` explains where the objective comes from; `status` and `slack`
  show which requirements drive the solution; shadow prices (LPs) say what
  relaxing one is worth.
- `solution::checks` confirms feasibility and the objective value; it does not
  prove optimality.
- Missing constraints show up in `solution::disconnected`; `mica query` counts
  each requirement's instances, one per binding its selecting part selects.

**What-ifs are runs.** Put a change in its own root file that declares a
module of its own, add it with a profile, run, and compare:

```mica
// src/what_if.mica
module what_if {
    use plan::make;
    require fewerWidgetsOnA { make["widget", "A"] <= 9.0 }
}
```

```sh
# mica.zon: .profiles = .{ .{ .name = "what_if", .include = .{"src/what_if.mica"} } },
mica build run --profile what_if
mica query --baseline <base-run-id> solution::domainChange  # instances added/removed
mica query --run <base-run-id> model::plan::totalHours      # compare objectives
```

Every file names every declaration of the model. To change a relation, a
what-if declares `update`, `remove` and `insert`, naming the
relation like a call (qualified or by `use`); heads need no types:

```mica
// src/machine_down.mica
module machine_down {
    use source::{demand, machine};

    remove machine(m, _) { m = "B" }
    update demand(p, u) { p = "gizmo" and u = 2.0 }
    update demand(p, u) { p != "gizmo" and u = 1.1 * demand[p] }
}
```

`update` replaces rows by key (`def demand(key p: string, units: f64)`):
key columns pick the row, `_` keeps a value, and it never adds rows. A
change's body reads the relation it changes unchanged, so changes can be
relative (`old`). The model sees the changed rows everywhere it reads the
relation. A derived relation changes after its fixed point: everything that
reads it sees the change, but its own (recursive) rules do not, so to have a
change flow through a computation, change its input. Decisions, requirements
and objectives cannot change; a change's body may read any relation, but not
what is computed from the relation it changes, nor
decisions. Changes in a `mica query` expression reuse the run's saved decisions, so run a
what-if to see their effect on the solution. To swap whole input files, point
a profile's `.external.duckdb` or `.external.csv` at other files.
