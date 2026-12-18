# Mica quick reference

Run `mica init`, replace `src/model.mica` with the model below, then run
`mica run`. See `mica docs --full` for the language reference.
In the browser playground, select **Production plan** and press **Run**.
Use a local project for saved runs and external data.

## Reading a model

| Form | Meaning | Use it in |
|---|---|---|
| `recipe` | Domain of product-machine keys | `in` |
| `(p, m) in recipe` | Match a key pair | Binders, rules, filters, Boolean values |
| `recipe[p, m]` | Term: hours per unit | Arithmetic, comparisons, objectives, outputs |
| `(p, m, r) in recipe` | Match a full row | Binders, rules, filters, Boolean values |
| `std::math::ceil(recipe[p, m])` | Function call returning a value | Anywhere a term fits |
| `recipe[p, m] > 0` | Boolean comparison | Conditions, arguments, results, output fields |

## A complete model

Minimize hours while meeting demand. Only listed recipes get decisions.
Machine A can make either product; B can only make widgets.

```mica
module source {
    // `machine[m]` reads the hours available on machine m.
    define machine(m: string) -> (hours: f64) { ("A", 40.0); ("B", 20.0) }
    define recipe(p: string, m: string) -> (rate: f64) {
        ("widget", "A", 2.0); ("widget", "B", 3.0); ("gizmo", "A", 5.0)
    }
    define demand(p: string) -> (units: f64) { ("widget", 15.0); ("gizmo", 4.0) }
}
module plan {
    use source::{demand, machine, recipe};
    use std::sum;
    // One decision per recipe: `(p, m) in recipe` binds its keys.
    choose make((p, m) in recipe) -> (units: continuous) { units >= 0.0 }
    require capacity {
        forall m in machine {
            sum { recipe[p, m] * make[p, m] for p } <= machine[m]
        }
    }
    require meetDemand {
        forall p in demand {
            sum { make[p, m] for m } >= demand[p]
        }
    }
    minimize totalHours { sum { recipe[p, m] * make[p, m] for p, m } }
    // Printed by `mica run` after the solve, decisions at their values.
    output production { for (p, m) in recipe where make[p, m] > 0.0 { p, m, units: make[p, m] } }
}
```

The minimum is **55 hours**. A makes 4 gizmos and 10 widgets in 40 hours.
B makes the other 5 widgets in 15 hours. Inspect the result:

```sh
mica query plan::production
mica explain 'plan::capacity["A"]'
mica explain 'plan::make["gizmo", "B"]'  # absent: no recipe, not a zero assignment
```

## Heads and bodies

| Declaration | Body |
|---|---|
| `define item { 1; 2; 3 }` | Literal rows; `0..3` gives 0, 1, 2 |
| `define live(i: i64) { i in item and stock[i] > 0 }` | Formula selecting a set |
| `define cost(i: i64) -> f64 { price[i] * 2 }` | Term computing a value |
| `function double(x: f64) -> f64 { 2 * x }` | Caller supplies inputs: `double(price[i])`. Every `define` must bind its own columns. |
| `define cost(i in item) -> (v: f64) { v = price[i] * 2 }` | Formula binding a named value for every item |
| `choose useIt(i in item) -> binary;` | No further restrictions |
| `choose qty(i in item) -> (v: integer) { v >= 0 }` | Formula selecting keys and bounding values |
| `expect valid { forall i in item { price[i] > 0 } }` | Check data or a solved result |
| `require limit { forall i in item { qty[i] <= cap[i] } }` | Constrain unknowns |
| `maximize profit { std::sum { price[i] * qty[i] for i } }` | One numeric term |
| `output plan { for i in item { i, units: qty[i] } }` | Project solved rows; omit `for` for a summary |

- A `function` takes typed inputs and returns at most one scalar. Bind its
  result with `y = double(x)`; the call cannot bind `x`. Calls can nest
  but cannot recurse. A guard can leave the result absent:
  `function positive(x: i64) -> (v: i64) { x > 0 and v = x }`.
  Use `positive(n) orelse 0` to supply a fallback.
- On a relation, `->` means at most one result row per key. In `define`
  and `choose`, `i: T` gives a type, not values. Rows or the body must
  bind `i`. `i in item` supplies the keys and requires one result per
  item, with no extras. Use all typed keys or all `in` bindings.
  Plain sets have no bracket lookup.
- Match either every key or every column. For `r` with two keys and one
  value, `(a, b) in r` matches keys, `(a, b, v) in r` matches a row,
  and `(a, _, _) in r` ignores the last two columns. A set needs all columns.
  `r[a, b].cost` selects a named result. Use `define ready -> bool { _ in item }` as `ready`.
  Read a scalar (`define fee -> f64 { 2 }`) by name. Brackets require a
  key. Write `choose peak -> continuous;` and read `peak`.
- `entity Plant(id: string) { capacity: f64 }` declares a key type.
  `define Plant { ("A", 40.0) }` supplies rows. `p: Plant` only specifies
  the key type. `p in Plant` in a keyed head requires every plant.
  `p.capacity` reads a field, `s as Plant` checks a key, `s in Plant` filters.
  Pass composite keys whole (`start[j]`); build one with `(o, s) as Op`.
  For a two-part key, `(o, s) in start` matches keys; `(_, _, v) in start`
  matches rows with result `v`.

## Bindings and expressions

- `for`, `exists`, `forall`: use `i in item`, `(p, m) in recipe`,
  `p in product, m in machine` (all pairs), optionally `where formula`,
  or `p, m, r where (p, m, r) in recipe`. Bind names only; membership in a
  formula accepts terms like `i + 1 in item`. Never shadow outer variables.
- `exists` can bind some or all names from its body:
  `exists p in product, m { (p, m, _) in recipe }`. `forall` needs `in` or
  `where`. On an empty domain `exists` is false, `forall` true.
  A missing read in the body can falsify `forall`; in the filter it
  excludes the binding.
- `and` joins, `or` unions, `not` tests absence, `a implies b` means
  `not a or b`. Bind names positively outside `not`. Conditions also yield
  Boolean values: `function positive(x: i64) -> bool { x > 0 }`,
  `define available(i in item) -> bool { i in stock }`. A missing read
  stays missing; `flag[i] = true` yields `false` if the read is missing.
- Each use of `let n = 2;` can take a different numeric type that represents
  `2` exactly. An annotation fixes one type for all uses:
  `let x: Machine = "test";` lets you read `x.hours` directly.
- Module `let scale: f64 = 2;` is constant. In a block, put local bindings
  before the final term, formula or fields. `let r = route[w, s];` names
  a record; `let (cost, cap) = route[w, s];` unpacks it. Reads apply only
  where used. `let ok = (j, m) in eligible;` can filter rows or supply a
  Boolean value for bound inputs. Group nested tests: `b = (i in stock)`.
- `let live = { i for i in item where stock[i] > 0 };` builds a domain
  for `i in live`. Projection drops missing values and collapses equal rows.
  Keep identifiers to preserve distinct rows. Inner locals can also serve
  the filter: `{ let v = price[i]; i, v for i where v > 0 }`.
- `price[i] orelse 0` defaults an absent row. Bind `i` elsewhere.
  This covers missing nested reads and computed locals too.
  `not active[i]` includes missing rows; `active[i] = false` does not.
  Parenthesize arithmetic after defaults: `(fee orelse 2) * 3`.
  Guard errors separately: `if n = 0 { 0 } else { 12 / n }`.
- Types: `u8 u32 u64 u128 i32 i64 f32 f64 string bool`. Use `5.0` for
  real data. Numeric casts are exact: `n as f64 * x[i]`. Integer division
  truncates toward zero. Precedence: field and `as`, `orelse`, unary `-`,
  `* / %`, `+ -`, `= != < <= > >= in`, `not`, `and`, `or`, `implies`.

## Aggregates

Import per file (`use std::{sum, count};`) or qualify (`std::sum`).
One contribution per distinct `for` binding; outer variables are groups.
Bind groups outside the sum with a full domain, not a projection like `(_, g) in r`.

| Expression | Meaning |
|---|---|
| `sum { price[i] for i }` | Only existing prices |
| `sum { price[i] for i in item }` | Every item needs a price |
| `sum { price[i] orelse 0 for i in item }` | Missing prices contribute zero |
| `count { for i in item where price[i] > 0 }` | Number of matches (`u64`) |
| `min { price[i] for i } orelse 0` | Default for an empty group |

If `in` or `where` supplies all bindings, each survivor needs a value.
`sum` and `count` give zero on empty groups. `min max avg median stddev`,
`argmin`/`argmax` (result, criterion), `quantile` (value, probability)
and `stringAgg` (text, separator) need an outer default.

## Modeling choices

- Numeric `binary` (0/1), `integer` and `continuous` all read as `f64`.
  The last two are free by default. Put bounds in `choose`:

```mica
choose amount -> (v: continuous) { v >= 0.0 and v <= 10.0 }
choose fixed -> (v: integer) { v = 3 }
choose shipment(w: string, s: string) -> (pallets: integer) {
    (w, s) in routeCapacity and pallets >= 0 and pallets <= routeCapacity[w, s]
}
```

  With `i: i64`, `v <= cap[i]` selects keys with caps. With `i in item`,
  a missing cap fails coverage. `v <= cap[i] orelse unbounded` keeps
  every item and skips only the missing upper bound.
  Shared limits belong in `require`.
- `choose assigned(j in Job) -> Machine;` selects one per job.
  `-> (m: Machine) { (j, m) in eligible }` restricts candidates. No candidate
  means infeasible for `j in Job`, omitted for `j: Job`. Multiple entity
  results are selected together. Use `assigned[j].rate` or filter a sum
  with `assigned[j] = m`.
- Select requirement instances from complete data. Keep optional joins
  inside the sum. One leading `forall` chain per requirement; no chain
  means one instance. Keys are data, including decision keys.
- Before solving, use linear terms: data times decisions, never products
  of unknowns. `or`, `not`, `implies` over decision comparisons need
  finite bounds with HiGHS; Gurobi can use native indicators.
  Strict comparisons and `!=` need integral expressions.
  As a whole constraint use `peak >= max { load[m] for m }` or `<= min`
  without an empty-group default. `dev >= std::math::abs(a - b)` also works.
- No objective means feasibility; select one of several with `.objective`.
  After solving, definitions used only for reporting can filter and multiply
  solved values. Import `use solution;` for diagnostics in a model.
- Recurse with positive membership over finite data. For cuts between solves,
  read `solution::<decision>::value` in a definition used by a requirement.
  See *Lazy requirements* in `mica docs --full`.

## Files and data

`module data;` loads `data.mica` beside the root. Import `use data::item;`,
`use super::item;` or `use std::math::sqrt as root;`. Call `root(x)`.
External tables are positional: `@"csv://demand"(p, units)` or
`@"duckdb://inputs.machines"(m, _, hours)`. Declare column types in a
`define` head. CSV needs a header.
Set `.columns = .{ "item", "qty" }` in a CSV entry for named lookup.
Use `.optional = true` with named columns for absent files or
`.skip_nulls = true` to omit rows with unquoted empty inputs.

## Project

`mica.zon` in the project directory (the nearest parent holding it) holds
every run setting; `mica config` shows them, `mica config --help`
describes them:

```zig
.{
    .model = "src/model.mica",   // root file; `module data;` adds src/data.mica
    .external = .{
        .duckdb = .{ .{ .name = "inputs", .path = "inputs.duckdb" } },  // @"duckdb://inputs.table"(...)
        .csv = .{ .{ .name = "demand", .path = "demand.csv" } },        // @"csv://demand"(...)
    },
    .objective = "plan::totalHours", // needed with several objectives
    .solver = .highs,             // or .gurobi
    .warm_start = true, // default: offer a compatible saved assignment, then solve again
    .solver_options = .{"time_limit=60"},
    .solver_files = .{ .model = .lp, .solution = true },  // runs always keep the log
    .keep_runs = 50,              // retain 50 finished runs; compact after pruning
    .max_rounds = 50,             // most solves of a run with lazy requirements
    .profiles = .{ .{ .name = "quick", .solver_options = .{"time_limit=5"} } },
}
```

## Run a model

```sh
mica fmt                        # format the project; --check only checks
mica check                      # check without solving
mica run                        # solve and save; outputs on stdout, summary on stderr
mica run --profile quick        # use a profile from mica.zon
mica run model.mica             # standalone file; ignores mica.zon and saves nothing
mica runs                       # run IDs, statuses and objectives
```

## Inspect a saved run

Use `query` for tables and `explain` for one value or condition. Both use
the latest published run unless you pass `--run <id>`. Both accept `--jsonl`.
Keep module paths (`plan::make`); a missing prefix can trigger a suggestion.

```sh
mica query                              # overview, then query> on a terminal
# At query>: define days { 1; 2; 3 } then enter days or std::sum { d for d in days }
# Or enter a formula or projection: 2 in days   |   for d in days { d, square: d * d }
# :show lists definitions; :reset clears them. :help lists keys.
mica query --list plan::                # discover relations
mica query --describe plan::make        # columns, definition and sample rows
mica query --csv plan::make             # export one table
mica explain                            # Tab completes, Ctrl-R searches, :help lists keys
mica explain --jsonl                    # one reply per target; keep stdin open to reuse indexes
mica skill explain                      # /explain workflow for agents
mica explain 'plan::make["widget", "A"]'
mica explain plan::totalHours --view source
mica explain infeasibility              # inspect the saved conflict
mica query solution::violations         # one row per violated requirement instance
mica query solution::verificationFailures  # individual primal checks beyond tolerance
mica query solution::solverWarnings     # captured during the solve
mica query --csv solution::indicators   # controlling binaries and alternatives
mica skill explain --install            # /explain in Claude Code; --local for this directory
mica skill explain --install --agent opencode  # /explain; --agent codex installs $explain
```

Quote a formula or `for` projection directly (`--expr` is optional).
An `optimal` solver status can coexist with a verification failure. Compare
the number of `solution::verificationFailures` rows to `verification_violations`
in `solution::metric`. Several checks can fail for one requirement instance.
Explain the keyed requirement to see its controlling binaries, or a binary
to see which requirements it controls.

Text tables are previews; `--csv` and `--jsonl` export full results.
Use `mica query --file report.mica` for programs with named outputs.

```sh
mica query 'for p, m, u where (p, m, u) in model::plan::make and u > 0.0 { p, m, u }'
```

To **solve again** with one extra condition, use
`mica explain 'plan::make["widget", "A"] <= 9.0' --resolve`. This leaves the
saved run intact. For changes to input data, see *What-ifs* in `mica docs --full`.
