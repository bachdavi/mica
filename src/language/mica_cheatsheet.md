# Mica quick reference

Short guide for writing and debugging models. Full language reference:
`mica docs --full`.

## A complete model

```mica
module source {
    // `key`: one row per machine. `machine[m]` reads its hours, and
    // `update` changes rows by key.
    def machine(key m: string, hours: f64) { ("A", 40.0); ("B", 20.0) }
    def recipe(key p: string, key m: string, rate: f64) {
        ("widget", "A", 2.0); ("widget", "B", 3.0); ("gizmo", "A", 5.0)
    }
    def demand(key p: string, units: f64) { ("widget", 15.0); ("gizmo", 4.0) }
    // From a DuckDB database listed in mica.zon as "inputs" instead:
    // def machine(key m: string, hours: f64) { @"duckdb://inputs.machines"(m, hours) }
}
module plan {
    use source::{demand, machine, recipe};
    use std::sum;
    // One decision per recipe: `(p, m) in recipe` binds its keys.
    var make(p: string, m: string) -> (units: continuous) { (p, m) in recipe and units >= 0.0 }
    // One instance per machine: `forall` selects the instances, and its
    // variable `m` is their key. The braces hold the constraint. The sum
    // ranges over every `p` that has the rows its value reads.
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
    // Printed by `mica build run` after the solve, decisions at their values.
    output production(p, m, units) { (p, m) in recipe and units = make[p, m] and units > 0.0 }
}
```

## Declare bounds in `var`

**Put lower/upper bounds and fixed values in the `var` body.** This is the
standard, efficient way to bound a decision: bounds go directly to the solver's
variable-bound APIs, avoiding extra constraint rows and coefficients.

```mica
var amount -> (v: continuous) { v >= 0.0 and v <= 10.0 }
var fixed -> (v: integer) { v = 3 }
var shipment(w: string, s: string) -> (pallets: integer) {
    (w, s) in routeCapacity and pallets >= 0 and pallets <= routeCapacity[w, s]
}
```

Use `=`, `>=`, or `<=` between a decision column and a numeric data expression;
bounds can be joined with `and` and nested in `exists`, not under `or`. The
body selects the keys from its data, as a `def` body selects its rows: a key
without a `routeCapacity` row gets no decision; keep it with a default
(`routeCapacity[w, s] else 10.0`) or bound it in a `require`. Integer and continuous
decisions are free by default; binary decisions have implicit bounds 0/1.
Use `require` for relationships between decisions and limits on sums, such as
shared capacity, rather than for individual variable bounds.

## Syntax

- Naming: entities `UpperCamel`, relations (`def`, `var`, `require`, ...)
  and `std` functions `lowerCamel`, variables and fields `snake_case`.
- Reserved, never names: `def var require expect minimize maximize output
  module use entity insert remove update key as and or not implies
  exists forall in for where else true false`, the type names (`u8` ...
  `bool`, `binary`, `integer`, `continuous`), `std`, `super` and `_`; `solution`
  (the run's results) is no top-level name. Every other word is a name.
- A variable may have the name of a relation: in its scope the name is the
  variable, and the relation stays reachable as `day[]` or `day(x)`
  (`def day(day: i64) { day in 0..7 }`, `for week in week`). Variables never
  shadow variables. An undeclared name that names a unary relation reads it.
- `def name(col: type, ...) { predicate }` derives a relation. Every head
  parameter states its type (`u8`, `u32`, `u64`, `u128`, `i32`, `i64`, `f32`,
  `f64`, `string`, `bool`) and must be bound by the body (data, ranges,
  equalities, or calls). `mica fmt --add-types` adds inferred types.
- `output name(col, ...) { predicate }` reports the solution: `mica build
  run` prints it after the last solve and saves `outputs/<name>.csv` in the
  run directory. Decisions read as their solved values, so columns
  computed from them and objectives are numbers; `use solution;` brings in the `solution::` relations.
  Nothing calls an output (share logic through a `def`), and its head may
  omit types: `output busy(m, u) { make(_, m, u) and u > 10.0 }`.
  `mica build` checks outputs before anything is solved.
- A value column computed from decisions is an `f64`, known only after the
  solve: `def sent(w: string, total: f64) { w in warehouse and total = sum { ship[w, s] for s } }`. Analysis
  infers which columns these are; before the solve they are not data, so
  they cannot be keys or select rows.
- Literal tables: `def name { (1, "a"); (2, "b") }`, `def item { 1; 2; 3 }`,
  `def week { 0..7 }` (half-open: 0 to 6). Without a head columns are
  positional, so wrap them in a named def; a head names, types and keys them:
  `def price(key item: i64, cost: f64) { (1, 5.0); (2, 7.5) }`.
  `def name { ("x", 1.0) }` adds a row to `name`.
- External data lists every source column by position, a term or `_`; column
  types come from the head (or other uses of the term):
  `@"duckdb://db.table"(id, _, cost)` (`db` optional with one
  database) or `@"csv://name"(store, qty)`, with each source
  listed under `.external` in `mica.zon`.
- Decisions: `var name(key: type, ...) -> (v: binary|integer|continuous, ...) { key domain and bounds }`;
  a keyless decision has no parentheses and needs no body: `var x -> (v: continuous);`.
- Reading a value: `make[p, m]` is the value of the row with these keys, a
  term. It works for a decision (its keys are the columns before `->`), a
  relation with `key` columns, and an entity. Without keys the brackets
  select by the leading columns: with `def price(item: string, cost: f64)`,
  `price[i]` is the cost, and the run checks that each `i` has at most one
  row, like a key. With no columns to select by (one column, a keyless
  decision, an objective) the name alone reads it: `total`, `plan::cost`
  (`total[]` is the same; `mica fmt` writes `total`).
  Without a row there is no value, and the formula around it
  does not hold; `cost[k] else 0.0` gives a default. Brackets read one
  value column: a relation with several (`route(w, s, cost, cap)`) is read
  by a call, or its rows are an entity. A read ranges its keys like a call:
  `def big(m: string) { machine[m] > 30.0 }` has the machines that pass. The
  call form lists every column and binds variables: `make(p, m, u)`.
- A dot reads a field the entity declares, from a key of an entity whose
  type is known at the dot (head type, `in`, or a field or read holding a
  key): `p.capacity`, `owner[k].region`. It chains while the field holds a
  key (`s.plant.region`). A relation keyed by an entity is read with
  brackets: with `var make(p: Plant)`, `make[p]`, never `p.make`.
- `require name { forall k in data { constraint } }` constrains decisions
  once per selected `k`: `forall k in rel` ranges over the keys of `rel`
  (`forall (p, m) in recipe` for several) or over every column of a relation
  without keys; `forall k, c where formula { ... }` selects with any
  formula, and `forall k in rel where formula { ... }` filters a domain.
  Neither has a head. Without `forall`, `require name { constraint }`
  is one instance.
  `expect name { forall x in rel { ... } }` states a formula that must
  hold: of data, checked before solving, or reading decisions or
  `solution::` relations (`use solution;`), checked after it at solved values; `minimize`/`maximize name { value }` has no head: its
  body is its value, a term such as `sum { ... }` or `cost + penalty`;
  it must ground to exactly one value.
- Logic: `and`, `or`, `not`, `a implies b` (`not a or b`), `exists v, w {
  ... }`, `forall x in rel { ... }`, `forall v, w where formula { ... }`.
  `forall`, `exists` and an aggregate's `for` name their variables the same
  way: `x, y`, or `x in rel` / `(a, b) in rel` for a domain, then an optional
  `where formula` that filters. A `forall` states its domain (`in` or
  `where`); the body of an `exists` and the value of an aggregate range theirs.
  `x in rel` and `(a, b) in rel` are formulas too: the keys of `rel`, or
  every column of a unary relation, a range (`d in 0..7`) or a relation
  without keys. As a formula, `in` takes terms like a call: `k + 1 in rel`,
  `(a, 1) in rel`; a binder takes names only.
  Comparisons `= != < <= > >=`; arithmetic `+ - * /` and `%` (integer
  remainder, with the dividend's sign). `_` is "any value" in a call argument:
  `recipe(p, _, _)`, `not recipe(p, _, _)`. `..` stands for all columns the
  other arguments leave over: `recipe(p, ..)`, `route(w, .., cap)`.
- Modules `module n { ... }`, qualified names `n::rel`, `use`
  `use n::{a, b};` (or one name, `use n::a;`). A file is a module:
  `module data;` adds `data.mica` (beside a root file; for `x.mica`, in
  directory `x`) as `data`. A module sees its own declarations and its
  file's `use`, not those of the modules around it: `use super::item;`
  (the module around), `use data::item;` (from the top level), `use top;`.
  A path names any declaration; a module belongs to one file. `//` comments.
- Builtins are relations whose last argument is the value, read like any
  other: `std::math::sqrt[x]`,
  `std::string::concat[a, b]`, `std::date::parseDate[text]`, or as a call,
  `std::math::sqrt(x, y)`; `std::string::contains(text, fragment)` is a
  test. `std::math` also has
  `round`, `ceil`, `abs`, `min`, `pow`, `sin`, `asin`; `std::string` `trim`,
  `lower`, `splitPart`; dates are `i64` day numbers. `as` converts text
  and bools too: `"12" as i64`, `n as string`, `b as f64` (1 or 0).
- Aggregates are terms, `name { value for binder } [else d]`,
  from `std`: bring them into scope in each file that reads them,
  `use std::{sum, count};`, or qualify them,
  `std::sum { ... }`. `t = sum { value for x, y }`, also `min`,
  `max`, `avg`, and `count { for x in rel }`. The reads of the value range the
  `for` variables: `sum { recipe[p, m] * make[p, m] for p }` adds every `p`
  that has both rows. `for x in rel` gives a domain instead (needed where the
  value has a default: `sum { cost[k] else 0.0 for k in item }`), and `where`
  filters: `sum { load[d] for d where d >= first and d <= last }`. Over a
  domain from `in` or `where`, every read of the value needs its row: a run
  reports a missing one (`cost[k] else 0.0` says what it is worth). For data only:
  `argmin { item, cost for ... }`, `argmax`, `median`, `quantile { x, 0.9 for
  ... }`, `stddev`, `stringAgg { name, ", " for ... }`. Each assignment of the
  `for` variables contributes once; the other variables are the groups, each
  ranged outside by a domain (`fac(f) and q = sum { ... }`, an entity head
  `f: Facility`, `forall f in fac`): one result per member, empty ones
  included. An empty group sums and counts to 0; `min`, `max`, `avg` and the
  statistics require `else d` after the braces for it, and `sum` and `count`
  take none. A group bound only by a call with an open key column
  (`ship(_, f)`) is an error: name the domain. In the `where`
  of a `forall` or `exists`, `{` opens the body, so an aggregate there is
  parenthesized: `forall d in Depot where (sum { demand[c] for c where
  serves(d, c) }) > 0.0 { ... }`.
- A read or a call argument can have a default: `fixedCost[l] else 0.0` (or
  `fixedCost(l, c else 0.0)`) is the row's value where `fixedCost` has a row
  for `l`, else 0 (for optional data and for decision-dependent totals
  defined only for some keys). The keys must be bound around it, as under
  `not`.

## Traps

1. **Types are strict.** `3.0` is `f64`; an integer literal such as `3` is `i64`
   unless it is used as a real. A literal table without a head is what its
   rows say: write `35.0`, not `35`, for data that meets decision values. Decision values
   are `f64`, and typed integer data (DuckDB integer columns) never mixes with
   reals: convert it with `as`, `i as f64`, before combining it with
   decisions. Inside arithmetic a cast takes parentheses, `(cap as f64) * x[k]`;
   `cap as f64 * x[k]` is a syntax error. `as`
   converts between numeric types exactly: `2.5 as i64` has no value and fails
   the run, so round first (`std::math::round[x] as i64`).
2. **Aggregates add one contribution per assignment of the `for` variables.**
   `sum { cost for cost where price(_, cost) }` over costs 5, 5, 8 gives 13, not
   18: list what tells rows apart, `sum { price[item] for item }`. The other
   variables are the groups: range each over a domain outside the aggregate,
   as in the model above (an entity, a relation's keys, a call of every
   column), never over the values a projection such as `ship(_, f)` happens
   to have. `min`, `max` and `avg` need `else` for an empty group.
3. **Aggregates need a conjunctive scope**: not inside `not`, `or`, or `forall`.
   They are brought into scope like any name, per file: `use std::sum;`
   in one file does not serve another.
4. **No implicit nonnegativity.** Integer and continuous decisions are free by default.
   Declare bounds in the `var` body (see above), not separate requirements.
5. **Linear only**: no decision × decision or division by a decision. Data-only
   arithmetic is fine. In a requirement's body, `or`, `not` and `implies` over
   comparisons of decision values become binary decisions (big-M): every
   decision they constrain needs finite bounds, and a strict comparison or
   `!=` (also from negating `<=` or `=`) needs integer decisions:
   `open[w] >= 1 or ship[w] <= 0.0`, `forall w in site { open[w] >= 1 implies
   level <= 5 }`, `n != 4`. An `implies` antecedent that reads decision
   values constrains instead of selecting instances.
   Bounds by a largest, smallest or absolute value are linear from one side:
   `require r { forall ... { peak >= max { load[m] for m } } }`
   (and `<= min { ... }`) is one constraint per element, as a requirement's
   whole constraint with only keys after `for`; `dev[k] >= std::math::abs[a[k]
   - b[k]]`, `x >= std::math::max[a, b]` and `x <= std::math::min[a, b]` work
   anywhere.
6. **Requirement instances.** A requirement states its instances, then its
   constraint: `forall m in machine { ... }`, `forall (p, m) in recipe { ...
   }`, or `forall m, cap where machine(m, cap) and cap > 0.0 { ... }`.
   There is one instance per distinct binding of the `forall` variables (the
   keys) that satisfies this selecting part. It reads data and the keys of
   decisions (`(p, m) in make`), never decision values, and its variables are
   in scope in the body. The body is the constraint and must read a decision.
   Data read in the body does not select: a missing row there (`demand[p]`
   without a row, or a key without a matching decision) makes a false
   instance, which the run reports as a constant contradiction, usually a
   data problem worth seeing. So select from the complete source relation
   (e.g. `forall p in demand`) and put joins that may have no rows in the
   body's aggregate. `forall`s nest in one chain (`cond implies` between
   them narrows the selection); a requirement has one such chain, and with
   none exactly one instance. To validate data, use an expectation, a formula
   that must be true: `expect name { forall k in data { data[k] > 0.0 } }`. The
   quantified variables name the rows a run reports as failing. A model of
   only data, expectations and outputs runs too, with no `var`. An
   expectation that reads decisions or `solution::` relations is checked
   after solving, at solved values: `expect solved { solution::status("optimal") }`
   (in a file with `use solution;`: the run's results are no part of the model),
   `expect light { forall k where take[k] > 0.5 { weight[k] <= 3.0 } }`.
   **Lazy requirements** state a family too large to list by the instances a
   solution violates. A `def` may read the latest solution,
   `def next(i: City, j: City) { solution::tsp::go::value[i, j] > 0.5 }` (also
   `solution::round`, `objective`, `status`; with `use solution;`), and a
   requirement that reads such a def, in its selecting part or body
   (`forall t in subtour { ... }`), is lazy: after each solve it adds the
   instances the solution selects, grounded with that solution, and the run
   solves again until a solve adds no new constraint row (at most
   `.max_rounds` solves, default 50). Instances keep their rows; a decision's
   keys, objectives and changes cannot read the results. `mica docs --full`
   has a travelling salesman model.
7. **Several objectives** need `.objective = "plan::name"` in `mica.zon`;
   there is no weighting. No objective solves for feasibility.
8. **`not` and `forall`** need their variables bound by the surrounding formula;
   recursion through negation and recursion over decisions are unsupported,
   and a recursive rule that computes a value from its own rows must hold it
   to a relation or range outside the recursion (`n(j) and i = j + 1 and
   day(i)`; `i < 10` is not enough). A sum along paths may stay open beside
   such a step column (`h = h0 + 1 and hop(h) and c = c0 + w`).
   **No shadowing**: a name declared in an enclosing scope (head parameter,
   outer `exists`) cannot be declared again by `exists` or an aggregate's `for`.
9. **Partial operations** (overflow, division by zero, non-finite floats,
   inexact conversions) have no tuple: `build run` reports an error at the
   operation, in outputs and `mica query` too. Guard with a conjunct, e.g. `c != 0.0 and r = l / c`.
10. **CSV files** need a header line and no repeated lines (both are errors),
   and a variable named after another column of its source is an error: list
   the terms in the source's column order.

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
    .objective = "plan::cost",    // needed with several objectives
    .solver = .highs,             // or .gurobi
    .solver_options = .{"time_limit=60"},
    .solver_files = .{ .model = .lp, .solution = true },  // runs always keep the log
    .keep_runs = 50,              // delete older runs after each run
    .max_rounds = 50,             // most solves of a run with lazy requirements
    .profiles = .{ .{ .name = "quick", .solver_options = .{"time_limit=5"} } },
}
```

## Commands

```sh
mica init                       # src/model.mica and a commented mica.zon
mica build [--profile quick]    # model and output errors, without solving
mica build run                  # solve mica.zon's model, print its outputs
mica build run --profile quick  # apply a named profile from mica.zon
mica run model.mica             # solve one file without mica.zon; saves no run
mica run --jsonl model.mica     # its outputs as JSON lines, one object per row
mica config [--profile quick]   # effective settings
mica runs [--status failed]     # saved runs: ID, time, profile, status, objective, model
mica runs latest                # one run: settings, solver options, files
mica runs --jsonl               # one JSON object (saved metadata) per run
mica clean [--failed] [--keep 10]   # delete saved runs
mica query                      # overview of the latest run with next steps
mica query --list [plan::]      # every relation: typed columns, row count, meaning
mica query --describe plan::make          # meaning, rows, definition, first rows
mica query plan::make solution::diagnosis # print whole relations by name
mica query solution::diagnosis  # why an infeasible run is infeasible, next steps
mica query solution::iis        # minimal conflicting set (on request; stops after 10 s)
mica query --baseline <run> solution::domainChange  # instances added/removed since <run>
mica query --expr 'output result(p: string, m: string, u: f64) { model::plan::make(p, m, u) and u > 0.0 }'
mica fmt [--check]              # the project's model and its file modules
mica fmt a.mica b.mica          # these files; --stdin formats stdin to stdout
```

`query` answers questions the outputs do not, without solving again: the
saved model is under `model::` with decisions at their saved values (its
outputs too, e.g. `model::plan::production`), and results under `solution::` (no `use` needed in a query), e.g.
`solution::plan::capacity::status(m, s)` ("binding", "slack", "violated"),
`solution::plan::capacity::inConflict(m)`, `solution::certificate(name, keys, bound, limit, multiplier)`,
`solution::diagnosis(line, text)`, `solution::metric(name,
value)`, structure (`disconnected`, `constant`) and `checks`; `--list` has
them all. Names may omit `model::`.
`--expr`/`--file` declare one or more outputs. `--jsonl` for
machine-readable rows, `--csv` for a single table.

## Debugging recipe

1. **Model errors**: `mica build` (and `build run`) report them with the
   source underlined.
2. **Infeasible**: `build run` diagnoses it once (bound propagation, then an LP
   certificate that sums conflicting bounds per declaration);
   `mica query solution::diagnosis` explains it. Check the data behind it
   with `query` over `model::` data relations (not the source files), e.g.
   `output result(p: string, m: string, r: f64, h: f64) { model::source::recipe(p, m, r) and h = model::source::machine[m] and r > h }`.
   To see what would have to give, soften requirements in a copy of the model:
   add a nonnegative slack decision to the comparison (`made + unmet[p] >= demand[p]`)
   and penalize it in the objective (`total = cost + 1000 * shortfall`).
3. **Surprising solution**: output decision values, `solution::<decision>::contribution`
   (objective terms) and requirement `status`. Test a hypothesis with a what-if
   file that a profile adds with `.include = .{"src/what_if.mica"}`, e.g.
   `module what_if { use plan::make; require fewerWidgetsOnA { make["widget", "A"] <= 9.0 } }`,
   then compare objectives and `--baseline <run> solution::domainChange`.
   To change a relation, the what-if updates, removes and inserts rows of it,
   e.g. `update source::demand(p, u) { u = 1.1 * source::demand[p] }`
   (by key; a change reads the relation unchanged),
   `remove source::machine(m, _) { m = "B" }` and
   `insert source::demand { ("bolt", 6.0) }`. A derived relation changes after
   its fixed point: what reads it sees the change, its own rules do not.
   With entities (`entity Plant { key id: string, capacity: f64 }`), `p.capacity`
   reads a field and `s as Plant` converts a string to a plant key, checked: a
   string that is no plant key is reported (use `s in Plant` to filter). A
   head parameter `p: Plant` (of `def`, `var`, `output`) ranges over plant
   keys, so `def big(p: Plant) { p.capacity > 100.0 }` needs no `p in Plant`.
   Expectations of each row may follow the fields, which are in scope:
   `entity Plant { key id: string, capacity: f64, expect positive { capacity > 0.0 } }`. An
   entity with several key fields (`entity Op { key order: Order, key step: i64 }`)
   has keys of several columns: `j: Op` or `forall j in Op` declares one, it
   passes whole (`start[j]`), and `(o, s) as Op` builds one.
4. **Missing constraints**: `solution::disconnected` (decisions the objective
   cannot depend on), the instance counts of `mica query` (one instance per
   binding a requirement's selecting part selects), and `--baseline` for
   domain changes between runs.
