# Mica language reference

Mica describes relational data and optimization problems. Definitions derive
relations; decisions introduce unknown values; requirements constrain them;
objectives select what to minimize or maximize; outputs report the solution.

This reference ships with the installed binary. Print it with
`mica docs --full`; `mica docs` prints the short quick
reference. Commands below assume `mica` is on PATH.

## A complete first model

Run `mica init`, then replace `src/model.mica` with:

```mica
use std::sum;

def item { 0..3 }
var amount(k: i64) -> (value: integer) { item(k) and value >= 2 }

minimize total { sum { amount[k] for k } }

output amounts(k, value) { k in item and value = amount[k] }
```

```sh
mica build        # check the model without solving it
mica build run    # solve it and print its outputs
```

There are three integer decisions, each optimally 2, with objective 6; the
run prints them as the `amounts` table (see "Outputs").
The lower bound belongs in the `var` body: it is passed directly as a solver
variable bound, without creating a separate constraint row.
Each run prints an ID and saves artifacts under `.mica/runs/<run-id>` in
the project directory (see "Project settings"): `results.db`, `inputs.db` (a
snapshot of the input tables the model reads), `model.mica`, `metadata.json`,
the solver options that differ from the defaults in `solver.options`, and the
solver log (`highs.log`, or `gurobi.log` with Gurobi). Metadata records the
input databases and CSV files by name and absolute path. Models with parse, analysis, or
objective errors are reported without saving a run; later failures are saved,
possibly without results. `mica build` reports those errors without
solving; `--profile <name>` applies a profile as `build run` would.
`mica runs` lists saved runs (ID, start time in UTC, profile,
status, objective, elapsed time, model files), oldest first, so the latest is
last; `--status` and `--profile` filter it, and `mica runs <id|latest>`
shows one run's settings, outcome, and files; `--jsonl` prints one JSON
object (the saved metadata) per run. A run in progress is `running`; one
whose process ended without finishing it (killed or crashed) is `stopped`.
`mica clean` deletes all runs, `--failed` the failed and stopped ones, and
`--keep <n>` all but the newest n.
`mica query` explores the latest run without solving again (see "Querying
a saved run"); `--run <id|path>` selects another run or results database. Its assignment checks validate a saved
assignment and its diagnosis explains infeasibility; neither proves optimality.

## Project settings

`mica build` and `mica build run` read their settings from `mica.zon`, found in the current
directory or the nearest parent: that directory is the project directory, so
commands work from any subdirectory. Paths in `mica.zon` are relative to it.
`mica init` writes
a commented starter. Without `mica.zon`, `mica build run` solves `src/model.mica` with
HiGHS and no external data. `mica config [--profile <name>]` prints the
effective settings, and `mica config --help` describes each one.

```zig
.{
    .name = "shipping",
    .model = "src/model.mica",
    .external = .{
        .duckdb = .{
            .{ .name = "inputs", .path = "data/inputs.duckdb" },
            .{ .name = "costs", .path = "data/costs.duckdb" },
        },
        .csv = .{ .{ .name = "demand", .path = "data/demand.csv" } },
    },
    .objective = "plan::shippingCost",
    .solver = .highs, // or .gurobi
    .solver_options = .{"time_limit=60"},
    .solver_files = .{ .model = .lp, .solution = true },
    .keep_runs = 50,
    .profiles = .{
        .{ .name = "quick", .solver_options = .{"time_limit=5"} },
        .{ .name = "what_if", .include = .{"src/what_if.mica"} },
    },
}
```

- `name`, `description` (optional): identify the problem in run summaries and
  saved run metadata.
- `mica_version` (optional): the mica version that created the project;
  `mica init` writes it.
- `model` (default `src/model.mica`): the root file of the model; the files
  it names with `module data;` are part of it (see "Model files and
  modules"). `include`: more root files, such as a what-if.
- `external`: every external source the model reads (see "External data"):
  `duckdb` lists DuckDB databases, opened read-only, and `csv` CSV files.
- `objective`: the objective to solve, fully qualified; required when the
  model has several.
- `solver`: `.gurobi` solves with an installed, licensed Gurobi (found through
  `GUROBI_HOME` or the default install directory) instead of HiGHS.
- `solver_options`: backend options as `name=value`, applied in order, e.g.
  `time_limit=60` or `mip_rel_gap=0.01` for HiGHS, `TimeLimit=60` or
  `MIPGap=0.01` for Gurobi. A feasible solution found at such a limit still
  exits 0.
- `solver_files`: besides the log, also save the model as the solver received
  it (`.mps` or `.lp`, as `highs.lp` etc.) and the solver's solution file
  (`highs.sol`).
- `keep_runs` (default `null`, keep all): after each run, delete the oldest
  runs beyond this many.
- `max_rounds` (default 50): the most solves of one run. A model with lazy
  requirements is solved again while they add constraint rows (see *Lazy
  requirements*); a run that still adds rows after this many solves fails.
- `progress` (default `false`): draw live progress on standard error while
  `mica build run` and `mica query` work. Every run records its progress
  regardless, as JSON lines in `spans.jsonl` in its run directory
  (`query_spans.jsonl` for evaluations), one begin and one end event per step, so `tail -f` shows what a
  long run is doing.
- `profiles`: named overrides, selected with `mica build run --profile quick`.
  Each may set `description`, `model`, `include` (replacing the list),
  `external` (each of `duckdb` and `csv`
  replacing its list), `objective`, `solver`, `solver_options` (appended to
  the base options when the solver is unchanged), `solver_files`,
  `keep_runs`, `max_rounds`, and `progress`.

## Model files and modules

A model may span several files, and each file is a module, as a module is
in Rust. `module data;` makes the file `data.mica` the module `data`:
beside a root file (`src/model.mica` names `src/data.mica`), and for the file
`x.mica` in the directory `x` (`src/data.mica` names `src/data/inputs.mica`,
the module `data::inputs`). Inside a module block the file is in that
module's directory: `module plan { module extra; }` is
`src/plan/extra.mica`. The model is its root file and every file named this
way; each file is named once, so the files form a tree.

```mica
// src/model.mica
module data;                 // src/data.mica: the module data

module plan {
    use data::item;
    // ...
}
```

```mica
// src/data.mica: its declarations are data::item, ...
def item { 1; 2; 3 }
```

- A module sees its own declarations, its child modules among them, and
  what its file brings in with `use`; the declarations of the modules
  around it are not in scope. Inside `data::inputs`, `item` alone is an
  error: write `use super::item;` (or `use data::item;`).
- A path names any declaration of the model, so files may read each other.
  `super::` steps out to the module around the current one (`super::super::`
  two), a path whose first segment is a child module or a name brought in
  by `use` starts there, and any other path starts at the top level
  (`data::item`, `window`).
- `use` serves its own file (`use data::item;` in `model.mica` does not
  reach `data.mica`), the modules written in it included.
- A module belongs to one file: the file's own module is declared only
  there, so `module data { ... }` or `def data::x` elsewhere is an error.
  A relation's definitions, literal rows included, are therefore in one
  file.

A what-if is a root file of its own that a profile adds with `include` (see
"What-ifs"). The run saves all files combined as `model.mica`: each after a
`// file: <path>` line, a file's text inside its module
(`module data { // file: src/data.mica`); diagnostics and source excerpts
name the original file and line.

## Syntax and scalar types

- `//` starts a line comment.
- Names are case-sensitive. Module qualification uses `::`.
- Keywords are reserved and never names (of relations, variables, columns, or
  modules): `def var require expect minimize maximize output module
  use entity insert remove update key as and or not implies exists
  forall in for where else true false`. Neither are the type names `u8 u32
  u64 u128 i32 i64 f32 f64 string bool binary integer continuous`, `std`, `super`, or `_`.
  `solution`, the run's results, is no top-level name (of a declaration or a
  module), and `use` brings in nothing else as `solution`.
  Every other word is a name, wherever it stands.
- A variable (head parameter, decision column, `forall`/`exists`/`for`
  variable) may have the name of a relation. Within its scope the name means
  the variable, and the relation stays reachable with brackets or a call
  (`day[]`, `day(x)`); outside it, the name alone reads the relation (see
  *Reading a value*). So `def day(day: i64) { day in 0..7 }`,
  `for week in week` and `count = count { ... }` are valid. A name that no
  scope declares but that names a unary relation reads that relation, rather
  than failing as an undeclared variable.
- By convention entities are UpperCamelCase (`Plant`), relations declared
  with `def`, `var`, `require`, `expect`, `minimize`, `maximize`, and `output`
  are lowerCamelCase (`meetDemand`), as are standard library functions
  (`std::string::startsWith`), and variables, head parameters, and entity fields
  are snake_case (`max_units`). Modules are lowercase.
- Integer literals such as `3` take any numeric type that represents them
  exactly and default to `i64`; decimal literals such as `3.0` default to
  `f64` and may be `f32`. An `_` may group digits in either, between two
  digits: `10_000`, `12_906_400.0`. Strings use double quotes, e.g. `"Harbor"`; Boolean
  values are `true` and `false`.
- Scalar types are `u8`, `u32`, `u64`, `u128`, `i32`, `i64`, `f32`, `f64`,
  `string`, and `bool`. Types are inferred from literals, external references,
  builtins, and decision declarations. Head parameters must state their type,
  e.g. `def edge(a: u64, b: u64, w: f64) { ... }`; a column computed from
  decisions is an `f64` (see *Columns computed from decisions*); quantified (`exists`,
  `forall`) variables are inferred. Nothing calls an output, `insert`, or
  `remove` (see *Outputs* and *What-ifs*), so their heads may omit types:
  `output large(k, v) { amount(k, v) and v > 2.0 }`.
- Arithmetic uses `+`, `-`, `*`, `/`, `%` and parentheses. Multiplication,
  division and remainder bind more tightly than addition/subtraction. Integer
  division truncates toward zero; it is not a way to obtain a real result. `%`
  is the matching integer remainder, with the dividend's sign (`-7 % 3 = -1`),
  so `a = (a / b) * b + a % b`; it takes integers only. Integers are checked and floats stay
  finite; see *Partial operations* below for overflow and division by zero.
- Comparisons are `=`, `!=`, `<`, `<=`, `>`, `>=`. Equality is a relational
  condition, not an imperative assignment. Scalar arithmetic/comparisons require
  compatible types; integer and real values are not implicitly coerced:
  convert with `as` (see *Converting values*).
- Logic uses `and`, `or`, and `not`; use parentheses for explicit grouping.
- Mathematical and conversion builtins are relational calls with an output
  argument, **not** scalar functions nested inside arithmetic.

### Converting values

`x as T` converts the value `x` to the scalar type `T`, e.g. integer data
to the `f64` that decisions are (see *Decisions*):

```mica
def capacity { ("north", 40); ("south", 25) }
var ship(p: string) -> (amount: continuous) { capacity(p, _) and amount >= 0 }
require limit {
    forall p, c where capacity(p, c) { ship[p] <= c as f64 }
}
maximize shipped { std::sum { ship[p] for p where capacity(p, _) } }
```

A cast is a whole term: on a side of a comparison, as an argument, or
alone. Inside arithmetic, under `-`, or as an `else` default it needs
parentheses, so what it converts is plain: `(c as f64) * x[p]` converts
`c`, `(a + b) as f64` the sum, `-(x as f64)` and `(-x) as u64` differ.
`c as f64 * x[p]` is a syntax error. A field may follow a cast,
`(o, 2) as Op.due`.

A conversion keeps the value or has none: it does not round, guess or
pick a format. Between `u8`, `u32`, `u64`, `u128`, `i32`, `i64`, `f32`, and
`f64` it is **exact**:

| Conversion | Valid when |
|---|---|
| integer → integer | Within the target range |
| float → integer | Finite, integral, and within the target range |
| integer → float | Exactly representable in the target |
| `f64 → f32` | Exactly representable as an `f32` |
| Same numeric type | Identity (floating input must be finite) |

A value the target does not represent has no result (*Partial
operations*); `mica build run` reports an error with the cast's source
location and the number of rows. `1.5 as i64` has none: round explicitly
first, `std::math::round[x] as i64`. `9007199254740993 as f64` has none
because it would lose precision; some larger even integers, such as
9007199254740994, remain exactly representable. Only data converts, not
values computed from decisions.

Text and bools convert too:

| Conversion | Result |
|---|---|
| `x as string` | The value as text: `3`, `-0.25`, `true`; a number's text has the fewest digits that read back as it, without an exponent |
| text `as` an integer type | The integer written with an optional sign, `_` between digits, and a `0x`, `0o` or `0b` prefix for hexadecimal, octal or binary, within the range: `"-12" as i64`, `"1_000" as i64`, `"0x1F" as u8`; not `"3.0"`, `"1e3"` or `"1,000"` |
| text `as f32` or `as f64` | The number written with an optional sign, point, exponent and `_` between digits, or in hexadecimal (`"0x1.8p3"`), rounded to the nearest value: `"2.5e1" as f64`; not `"inf"`, `"nan"` or out of range |
| text `as bool` | `"true"` or `"false"` in any case |
| a bool as a number | `1` for `true`, `0` for `false` |
| a number `as bool` | `false` for 0, `true` for 1; other numbers have none |

Text with surrounding spaces converts to nothing: `trim` it first
(`std::string`). So `(x as string) as T` gives back `x` of type `T`. As for
numbers, text that spells no value of the type has no result and the run
reports it.
`as` to an entity makes a key (see *Entities*); `p as string` reads the key
of an entity with a `string` key as text.

## Relations and finite domains

`def name(column: type, ...) { body }` defines a relation. Every head
parameter states its type, e.g. `def edge(a: u64, b: u64, w: f64)`;
`mica fmt --add-types` adds the inferred types to an older model. Head parameters are the
exported columns. Explicit `exists` variables are local to their scope, and
so are the `for` variables of an aggregate. A variable cannot shadow another: a
name declared in an enclosing scope (a head parameter, an outer `exists`, a
decision column) cannot be declared again inside it, so `exists p { ... }` or
`sum { u for p, u where ... }` in a definition whose head has `p` is an error.
Separate scopes side by side may reuse a name. A variable may take the name
of a relation, which it then hides in its scope (see *Syntax and scalar
types*). Data
tables such as `worker` and `eligible` below are literal rows, described after
this example.

```mica
def worker { 1; 2; 3 }
// (w, task)
def eligible {
    (1, 101);
    (2, 101);
    (3, 102)
}
def available(w: i64, task: i64) {
    worker(w) and eligible(w, task)
}
def eligibleWorker(w: i64) {
    exists task { eligible(w, task) }
}
def idle(w: i64) { worker(w) and not eligible(w, _) }
```

`w in worker` says the same as `worker(w)`, and `(w, task) in eligible` as
`eligible(w, task)`: `in` binds every column of a relation, or a range (`d in
0..7`). For a relation with keys it binds the keys alone, whatever the other
columns hold (see *Keys*). Its left side takes terms, as a call's arguments
do: `w + 1 in worker`, `(w, 3) in eligible`; it binds like a comparison, so
`not w + 1 in worker` negates the membership. A quantifier's or an aggregate's
`in` declares variables instead and takes names only.

`_` as a relation or table argument matches any value. Each `_` is a fresh
variable quantified around its own call, so `eligible(w, _)` means
`exists task { eligible(w, task) }` and `not eligible(w, _)` means no task at
all. `_` cannot be a head parameter, a quantified variable, or appear in
comparisons and arithmetic.

`..` as an argument stands for all columns the other arguments leave over,
each a `_`: with `route(w, s, cost, cap)`, `route(w, ..)` is
`route(w, _, _, _)` and `route(w, .., cap)` is `route(w, _, _, cap)`. A call
has at most one `..`, anywhere among its arguments, and it may stand for no
column. It works in calls of relations, in table references, and in `remove`
and `update` heads (`remove route(w, s, ..) { ... }`), not in `insert` heads
or calls of `std` functions.

A nonempty definition body is a predicate or literal rows. Small data tables
are written as literal rows; rows are separated by semicolons (a trailing one
is allowed), single-column rows need no parentheses, and a range is a row of
integers:

```mica
def price(item: i64, cost: f64) {
    (1, 5.0);
    (2, 7.5);
    (3, 8.0);
}
def item { 1; 2; 3 }
def week { 0..7 }
```

Rows contain literals only, all rows must have the same arity, and each column
needs one type. With a head, the head names and types the columns; without
one, arity and types come from the rows, and columns are positional (shown as
`k0`, `k1`, ... in `mica query --list`). Such a table's numeric columns are what
its rows say, whatever reads them: a column with a decimal literal (`35.0`)
holds reals, one of integer literals (`35`) integers, never reals. So data
that meets decision values is written with a decimal point, and using an
integer column as a real is a type error at the use. Only the width is
inferred (`i64` and `f64` unless a use needs `u8`, `f32`, ...). A row definition is one more clause of
its relation, so `def item { 4 }` adds a row to an existing `item`.
`def name { }` is an error (no arity); larger data belongs in a CSV file or
DuckDB (see "External data").
`def index(i: i64) { i in 0..3 }` enumerates the half-open range 0, 1, 2.
Literals also work in calls, comparisons, and arithmetic. Scalar expressions
cannot stand alone as predicates, and predicates cannot be scalar operands.
Minus is always a separate token: `-1` and `- 1` have the same meaning.
Quantifiers use braces only. Brackets after a relation's name select a row
by its leading columns or keys (`cost[w, s]`, see *Reading a value*); named
scalars are a relation read by name:
`def param(key name: string, value: f64) { ("rate", 0.02) }`, `param["rate"]`.

### Keys

`key` before head parameters marks the columns that identify a row: the
relation has at most one row per value of them. A key may span several
columns:

```mica
def route(key from: string, key to: string, cost: f64) {
    ("north", "berlin", 4.0);
    ("north", "hamburg", 2.0);
    ("south", "berlin", 3.0)
}
```

Two different rows with the same key fail the run, naming the relation, how
many keys have several rows, and one of them, so conflicting rows in a CSV
file do not go unnoticed (a literal row repeated exactly is one row: relations
are sets; a CSV line repeated exactly is an error, see "External data"). Every keyed relation is checked, even one nothing reads. Every head of a relation
that marks keys marks the same columns. Keys are marked on `def` heads (and
entities, below), and they make rows changeable by key with `update` (see
*Changing relations*).

Keys also say how a relation is read. `route["north", "berlin"]` is the cost
of that row (see *Reading a value*; a relation without keys is read by its
leading columns), and `(from, to) in route` ranges over
its keys: `forall (from, to) in route { ... }`, or as a formula in a body. A
decision's keys are the columns before its `->`, and an entity's its key
field, so `in` and brackets work on them as well.

### Entities

An entity is a relation with key fields, and the type of its keys:

```mica
module source {
    entity Plant { key id: string, region: string, capacity: f64 }
    entity Store { key id: string, demand: f64 }

    def Plant { ("north", "hh", 120.0); ("south", "by", 90.0) }
    def Store { ("berlin", 70.0); ("hamburg", 50.0) }
    def route(key p: Plant, key s: Store, cost: f64) {
        ("north", "berlin", 4.0);
        ("south", "hamburg", 3.0)
    }
}
```

- `Plant` is the relation `Plant(id, region, capacity)`, keyed by `id`.
  Definitions of `Plant` (literal rows, CSV, DuckDB) add its rows; without
  any, it is empty. Its fields name its columns and give their types, so its
  definitions need no head types:
  `def Plant(id, region, capacity) { @"csv://plants"(id, region, capacity) }`.
- `Plant` is also a type: `p: Plant` is a plant's key, a `string` that only
  plant keys and literals can be. A column stated as `string` never takes
  plant keys, and plant keys and store keys never mix, so swapping the
  arguments of `route(p, s, _)` is a type error. An entity's own definitions
  may state its key's scalar type (`def Plant(id: string, ...)`).
- A head parameter typed by an entity ranges over its keys: `def big(p:
  Plant) { p.capacity > 100.0 }` means `p in Plant and p.capacity > 100.0`,
  and the same holds in the heads of `var` and `output`. So `p` needs no
  other range, and a body that binds it otherwise keeps only plant keys.
  Rows of data are the exception: literal rows, a body reading external
  data, and the entity's own definitions keep every value, and a run reports
  those that are no key (below).
- `p.capacity` reads a field of the plant with key `p`. It joins `Plant`:
  `stock <= p.capacity` means `exists c { Plant(p, _, c) and stock <= c }`,
  quantified around the comparison or call containing it, as a read is. So
  a field requires its row where it is read and nowhere else:
  `not (p.capacity > 5.0)` holds for a `p` without a row, as
  `not Plant(p, _, _)` does, and in `s = "west" or p.capacity > 100.0` only
  the second branch needs the row.
  For a default instead, write `p.capacity else 0.0`: the field where `p` has
  a row, else 0. The default binds as tightly as the field, so
  `p.capacity else 0.0 > 5.0` compares the defaulted capacity, also at the
  end of an aggregate's body (`min { c for p where site(p) and c =
  p.capacity else 0.0 } else 0.0` reads 0 for a site without a row), as
  an aggregate's own default follows its braces. Fields typed by
  another entity chain: `s.plant.region`. The key field reads the key as
  its stated scalar type, without a join: `p.id` is `p as string`.
- A dot reads only from a key of an entity, so a dot always means an entity:
  which one is the value's type, known where the dot stands (from a head
  type, an `in` before it, or a field or read whose value is a key). On any
  other value, such as a `string` or a read's number (`price[k].cost`), a
  dot is an error.
- A dot reads only the fields the entity declares. A relation keyed by the
  entity, such as `var make(p: Plant)` or `def load(key p: Plant, l: f64)`,
  is read with brackets, `make[p]`, so a dot is always a column of the
  entity's own rows.
- `s as Plant` gives a `string` the type `Plant`, checking that it is a
  plant key: a value that is not a key of `Plant` has no result, like a
  division by zero (*Partial operations*), and a run reports it, e.g.
  `1 value cast to 'source::Plant' is not a key of it, e.g. "nrth"`, as an
  error. Conditions in the same conjunction guard the
  cast, so `kind = "plant" and p = id as Plant` reports only plant rows;
  one that reads the cast's result does not. Use `as` where a value must be
  a key, such as a column holding keys of different entities, told apart
  by another column. Where a value may not be a key, test it with `in`
  instead: `p in Plant` holds for keys only and reports nothing. In a
  definition of `Plant`'s own rows, `as Plant` makes keys and is not
  checked. `p as string` is the reverse and always holds; a key of one
  entity never converts to another's directly (`p as string as Store`).
  A cast of a value already of type `Plant` is the value itself.
- A plant key is any value of the key's type: the type tells kinds of keys
  apart, and a run checks that the keys exist. Values in a `Plant` column of
  data (literal rows or external data) that are not keys of `Plant` fail the
  run, e.g. `2 values in column 1 of 'route' are not keys of 'source::Plant',
  e.g. "nort"`. A literal compared for
  equality with a plant key, or passed as one, that is no plant key gets a
  warning, such as `p = "nort"`: it matches nothing.
- The type is checked and then erased: plant keys are strings at run time,
  in outputs and in saved runs.
- An entity type is named like a relation from the current module: in the
  entity's module, brought into scope with `use source::Plant;`, or by its
  path, `p: source::Plant` or `s as source::Plant`.

An entity may state expectations of its rows after its fields, with the
fields in scope as variables:

```mica
entity Machine {
    key id: string,
    cpu: f64,
    memory: f64,
    expect positiveCpu { cpu > 0.0 }
    expect enoughMemory { memory >= cpu }
}
```

`expect positiveCpu { cpu > 0.0 }` is the expectation `forall id in Machine {
exists cpu, memory { Machine(id, cpu, memory) and cpu > 0.0 } }` of the
entity's module (*Expectations*): it has an instance per key and reports a
failing one by its key, `expectation Machine::positiveCpu fails for Machine
"m3"`. Its body is any expectation's formula and may quantify over other
rows, or read decisions to be checked after solving.

#### Composite keys

An entity may have several key fields, listed one after another. A key is
then the tuple of their values, and a variable of the entity is one key:

```mica
module shop {
    entity Order { key id: string, due: f64 }
    entity Op { key order: Order, key step: i64, hours: f64 }

    def Order { ("A17", 6.0) }
    def Op { ("A17", 1, 3.0); ("A17", 2, 1.5) }
    def next(key j: Op, n: Op) { n.order = j.order and n.step = j.step + 1 }
    def first(j: Op) { j in Op and not exists i in Op { i < j and i.order = j.order } }
    def ends(j: Op, at: f64) { exists n in Op { (j, n) in next and at = j.hours + n.hours } }
}
```

- `j: Op` in a head is one parameter of two columns, `j.order` and
  `j.step` (the names outputs show). Rows and external data give them one
  by one: a row of `next` has four values.
- A variable holds a key when its head states it (`j: Op`, which also
  ranges it over the keys of `Op`) or `in` ranges it over keys of `Op`:
  `forall j in Op`, `exists (i, k) in pair`, `for j in next`. Any other variable is one value, and passing it where a
  key belongs is an arity error.
- A key passes whole: `start[j]`, `next(j, n)`, `j in next`; `_` stands for
  a whole key where the arguments are fewer than the columns, as in
  `next(j, _)`. A key of another entity in its place is a type error.
- `j.order` and `j.step` are its parts, read without a join; `j.hours`
  reads its row; `j.order.due` chains.
- `j = k` compares every part, `j != k` holds when one differs, and `<`,
  `<=`, `>`, `>=` order keys by their parts in turn.
- `(o, s) in Op` binds the parts separately; `(o, s) as Op` builds a key
  from them, checked like any cast. A key never converts to another
  entity's.
- `next[j]` reads a key when the value of `next` is one.
- A field holds a key of an entity with one key field; a field cannot hold
  a key of an entity with a composite key.
- Values in data that are not keys fail the run as for one key, e.g.
  `1 value in columns 1 to 2 of 'window' is not a key of 'Op', e.g.
  ("B04", 3)`.

### Relational semantics

Relations have **set semantics**: duplicate tuples do not count as extra rows.
`and` joins on shared variables; unrelated variables form a Cartesian product.
`or` unions satisfying tuples. Existential quantification projects away local
variables. Multiple definitions of the same relation contribute a union.

Conjunctions are declarative, not statement sequences: the planner can reorder
them to bind inputs before using them. A constraint such as `x > 0` alone does
not enumerate an infinite numeric domain. Exported variables must be finitely
bound by data, ranges, equalities, or calls whose inputs can be supplied.

`not` tests absence of matching witnesses. Its free variables must already have
a finite domain from the surrounding positive formula:

```mica
def worker { 1; 2; 3 }
def absent { 2 }
def present(w: i64) { worker(w) and not absent(w) }
```

### Defaults for missing rows

`and` keeps only keys that every call has a row for. A call argument written
`v else d` takes the call's value where the call has a row for its other
arguments, and `d` where it has none, so the key is kept:

```mica
def site { "a"; "b"; "c" }
// (site, cost); "b" has no row
def fixedRaw {
    ("a", 10.0);
    ("c", 3.0)
}
def fixed(s: string, c: f64) { site(s) and fixedRaw(s, c else 0.0) }
```

`fixed` has a row for each site, 0 for `b`. The call means
`fixedRaw(s, c) or (not fixedRaw(s, _) and c = 0.0)`: its other arguments
must be bound around it, as under `not`, and the value before `else` is a
variable. Several arguments can have defaults; they apply together. Defaults
also combine decision-dependent totals that exist only for some keys, e.g.
`exists a, b { base(p, a) and extra(p, b else 0.0) and t = a + b }` keeps the
periods without an `extra` row (see *Columns computed from decisions*).

### Partial operations

An operation without a result — integer overflow, division (or `%`) by zero, a
non-finite float, an inexact conversion, an aggregate total out of range — is
a relation without that tuple: the row that needs the value is not in the
result, a comparison with that value does not hold (so its negation does),
and a requirement whose body needs it is not satisfied.

```mica
def cap { (1, 8.0); (2, 0.0) }
def load { (1, 4.0); (2, 3.0) }
def ratio(i: i64, r: f64) { exists l, c { load(i, l) and cap(i, c) and r = l / c } }   // only i = 1
def safe(i: i64, r: f64) { exists l, c { load(i, l) and cap(i, c) and c != 0.0 and r = l / c } }
```

`mica build run` reports an error at each operation that had no result for
some rows, with the count and relation, so missing rows are never silent.
Outputs and `mica query` report them the same way: the tables are still
printed, without those rows, and the command fails. A condition in the same
conjunction guards an operation wherever it is written: `safe` causes no
error. A condition that reads the value (or
a value computed from it) does not guard it, even where it fails only because
the value is missing: `r = l / c and (big(r) or small(r))` is an error for `c = 0.0`.
Where only such a condition supplies what the operation reads, its calls
still limit the rows: in `((a(x) and z > 1) or b(x)) and z = 6 / x` the
division is computed for the `x` of `a` and `b`, and is an error if one is 0.
Both branches of `or` and every witness of `exists` are evaluated, so
`c = 0.0 or l / c > 1.0` is an error.

Universal quantification ranges over a unary finite relation, over the keys
of an entity, or over the rows a `where` formula selects:

```mica
def worker { 1; 2 }
def trained { 1; 2 }
def shift { (1, 8.0); (2, 6.5) }
def ready() { forall w in worker {trained(w)} }
def short() { forall w, hours where shift(w, hours) { hours <= 8.0 } }
```

With an entity `Job`, `forall j in Job { j.cpu > 0.0 }` ranges over its keys;
so do `exists j in Job { ... }` and `j in Job`.

`forall`, `exists` and the `for` of an aggregate name their variables the same
way, with one binder:

- `x, y`: the variables alone.
- `x in rel`, or `(a, b) in rel` for several: the variables with their
  domain, the keys or columns of `rel` as for the formula `in`.
- `where formula` after either: a filter, as in `forall w in worker where
  w > 1 { trained(w) }` or `exists (w, hours) in shift where hours > 7.0 {
  trained(w) }`.

What ranges variables that have no `in` differs, as the three mean different
things. A `forall` states its domain, so `forall x { ... }` is an error:
its body is a claim about the instances, not a source of them. The body of
an `exists` ranges its variables, and the value of an aggregate does (see
*Aggregates*), each with what it calls and reads.

Pure-data recursion is supported where the planner can schedule it; recursive
definitions involving decisions and recursion through negation are
unsupported. Recursion ends because its rules only recombine values that
exist. A recursive rule that computes a head column from its own rows makes
new values instead, and need not end, so the same rule must hold each such
column to a relation or range outside the recursion: with `def day { 0..10 }`,
`def n(i: i64) { exists j { n(j) and i = j + 1 and day(i) } }` counts to 9,
and without `day(i)` it is an error. A comparison such as `i < 10` is not
enough. A computed column may stay open when the rounds are counted: the
relation calls only itself, once per recursive rule, and every recursive rule
steps one held column by a positive constant in one direction. So
`dist(m, h0, c0) and edge(m, n, w) and h = h0 + 1 and hop(h) and c = c0 + w`
sums weights along paths of at most as many hops as `hop` allows. For example, a positive transitive closure can be written as:

```mica
// (a, b)
def edge {
    (1, 2);
    (2, 3)
}
def reachable(a: i64,b: i64) { edge(a,b) }
def reachable(a: i64,b: i64) {
    exists c { reachable(a,c) and edge(c,b) }
}
```

## Modules and `use`

```mica
module source {
    def item { 0..3 }
}
module plan {
    use source::item;
    use std::math::{floor, sqrt};
    def rounded(k: i64, n: f64) {
        item(k) and exists r { sqrt(k, r) and floor(r, n) }
    }
}
```

`use` follows Rust: a path brings its last segment into scope
(`use source::item;`, `use std::sum;`), `as` renames it
(`use std::math::sqrt as root;`), and braces group several paths under
one prefix, nested if needed (`use std::{count, sum, math::floor};`). A
path may end in a module, whose members are then named through it
(`use std::math;` reads `math::sqrt`); a path of one segment brings in a
top-level declaration (`use window;`). `mica fmt` sorts the names in
braces and drops braces around a single path. Qualified calls such as
`source::item(k)` or `std::math::sqrt(k,r)` work without `use`. The run's results are no
declarations of the model, so no path reaches them without one:
`use solution;` reads `solution::status`, and `use solution::status;`
reads `status`, in outputs and in expectations, the declarations that hold
after solving. A definition reads a few of them between the solves of a run
(see *Lazy requirements*). A `use` serves the file it is written in (in the module it is
written in, and those nested there), never another file. A module nested in another cannot be named like a top-level one:
inside `plan`, `def data::item { ... }` would declare `plan::data::item` and
hide the module `data`, so it is an error. Rows are added to a relation in
its own module. Use qualified objective names, e.g. `.objective = "plan::shippingCost"`.

## External data

Every external source a model reads is listed under `external` in
`mica.zon`, each with a name and a path: DuckDB databases under `duckdb`,
opened read-only, and CSV files under `csv`. A reference names its source
with a scheme, `@"duckdb://<database>.<table>"` (or
`<database>.<schema>.<table>`) or `@"csv://<name>"`, and lists the source's
columns **by position**, one argument per column: a term reads the column,
and a bare `_` skips it. `..` skips all columns the other arguments leave
over, so `@"csv://orders"(id, qty, ..)` reads the first two columns of a
source with any number of columns; columns after a `..` count from the end.
A column takes the type of its term, usually a head
parameter, so the reference itself states no types.

```mica
def worker(w: string, hours: f64) {
    @"duckdb://inputs.workers"(w, _, hours)
}
def rate(w: string, cost: f64) {
    @"duckdb://costs.finance.rates"(w, cost)
}
def demand(store: string, units: i64) {
    @"csv://demand"(store, _, units)
}
```

The reference must list exactly as many columns as the source has; column
names do not matter. A term is a variable or a literal, so
`@"csv://demand"(s, _, 0)` keeps rows whose third column is 0. A column read
into an `exists` variable gets its type from how the variable is used, e.g.
`exists u { @"csv://demand"(s, _, u) and u > 0.0 }`; a CSV column whose type
nothing determines is an error, while a DuckDB column reads as its own type.
Analysis checks every reference against its source, so a model that reads
external data needs it configured to check or run. Each run snapshots the
columns it reads into `inputs.db`; `mica query` reads only those.

With exactly one database, `duckdb://table` and `duckdb://schema.table` read
from it too; with several, every reference names its database. A DuckDB
column reads as its own type or one that holds every value of it (e.g.
`INTEGER` as `i32`, `i64`, or `f64`): `TINYINT`, `SMALLINT`, and `INTEGER` are
`i32`, `BIGINT` `i64`, `UTINYINT` `u8`, `USMALLINT` and `UINTEGER` `u32`,
`UBIGINT` `u64`, `UHUGEINT` `u128`, `FLOAT` `f32`, `DOUBLE` `f64`, `VARCHAR`
`string`, and `BOOLEAN` `bool`. Types such as `DECIMAL`, dates, nested values,
and `HUGEINT` are not currently scalar inputs; prepare supported columns
explicitly. NULL and non-finite source values are rejected, not silently
treated as zero or omitted. So is a table with rows that repeat another
exactly: relations are sets, so the repeats would count once. Give such
rows a column that tells them apart, or read a view that combines them.

A CSV file starts with a header row; every later row has as many fields.
Fields are separated by commas; double quotes enclose fields with commas,
line breaks, or `""` (a quote). Blank lines are skipped. Each read cell is
parsed as its declared type: integers and floats in decimal (finite),
booleans as `true` or `false` (any case), strings as UTF-8. Spaces and tabs
around an unquoted field are not part of it (`A, B` holds the key `B`); quote
a field to keep them. Numbers and booleans must not be empty. A cell that does
not parse fails the run, naming the file, line, and column. So do two mistakes
that would otherwise change results silently: a first line that reads as data
(a file without a header would lose that row), and a line that repeats an
earlier one (relations are sets, so it would count once; add a column that
tells such rows apart, e.g. a line number).

References are positional, but the source's column names are checked against
the variables: a variable named after another column of its source (`store`
reading the column named `qty` while another column is named `store`) is an
error, since the columns are then in a different order than the reference
assumes. Names compare without case and separators.

## Decisions

```mica
// (w, s)
def route {
    (1, 101);
    (1, 102);
    (2, 101)
}
var used(w: i64,s: i64) -> (selected: binary) { route(w,s) }
var shipment(w: i64,s: i64) -> (pallets: integer) { route(w,s) and pallets >= 0 }
var makespan -> (time: continuous) { time >= 0.0 }
```

Keys appear in the first parameter list; named, typed decision values appear
in a separate list after `->`. A decision without keys has no parameter list:
`var makespan -> (time: continuous)` (`var makespan() -> ...` is a syntax error:
a decision without keys has no parentheses). A `def` without columns, a
condition, keeps them: `def ready() { ... }`.
Each decision must have its own type annotation;
suffix types and arrows inside the key list are not supported. `shipment[w, s]`
reads the value for a key (see *Reading a value*); a call lists all its
columns, e.g. `shipment(w,s,pallets)`.

- `binary`: integer-valued 0 or 1; arithmetic type `f64`.
- `integer`: integer-valued, free lower/upper bounds unless constrained; type `f64`.
- `continuous`: real-valued, free lower/upper bounds unless constrained; type `f64`.

All decisions are real-valued in arithmetic, so binary, integer, and continuous
decisions can appear together with real coefficients. Integrality is a solver
property of each variable. Integer-typed data still requires an explicit
conversion when combined with decisions: `(cap as f64) * x[k]` (see
*Converting values*).

There is one variable per declaration, distinct key tuple, and decision-column
ordinal. A declaration can have several decision columns:

```mica
def worker { 1; 2 }
var staffing(w: i64) -> (overtime: integer, enabled: binary) { worker(w) and overtime >= 0 }
```

### Variable bounds: declare them in `var`

**Declare individual variable bounds in the `var` body, rather than in separate
requirements.** This is the standard, efficient way to express lower bounds,
upper bounds, and fixed values. They are passed directly as variable bounds to
the HiGHS and Gurobi APIs, avoiding extra constraint rows and matrix coefficients
during grounding and solving.

Use `=`, `<=`, or `>=`, with constants or data-dependent limits:

```mica
var shipment(w: string, s: string) -> (pallets: integer) {
    (w, s) in routeCapacity and pallets >= 1 and pallets <= routeCapacity[w, s]
}
var makespan -> (time: continuous) { time >= 0.0 }
var fixed -> (value: integer) { value = 3 }
```

Either side may name the decision; the other must be a numeric data expression.
Bounds may be joined with `and` and nested in `exists`, but not placed under
`or` or `not` (an error). The bounds of a key intersect, including the
implicit binary bounds. Contradictory bounds make the model infeasible. A
bound's limit must be one per key: with two rows of `cap` for `k`,
`v <= cap[k]` says `v` is below one of them, which is no
bound, so the run fails as it does for a requirement. Mark the data's `key`,
or say which applies: `k in item and v <= min { l for l where cap(k, l) } else 0.0`.
The body of a `var` selects its keys from its data, as a `def` body selects
its rows: data calls bind keys, and every part that reads no decision narrows
them. So `cap[k] > 0.0` declares decisions only for keys
with positive capacity, and a bound `v <= cap[k]` drops
keys without a `cap` row. To keep those keys, give the read a default
(`v <= cap[k] else 5.0`) or put their bound in a `require`. A requirement is
different: it states its instances apart from its constraint (see
*Requirements and objectives*). A bound whose value
has no result (`v <= 10.0 / c` where `c = 0`) is a partial operation (see
*Partial operations*). Use `require` for comparisons between decisions or
limits on aggregates (such as capacity shared across several shipments).
Domain keys must be concrete data. Their scalar types survive into saved results.

### Reading a value

`name[keys]` is the value of the row of `name` with these keys, a term:

```mica
use std::sum;

def route(key w: i64, key s: i64, cap: f64) { (1, 101, 8.0); (2, 101, 4.0) }
def cost(key w: i64, key s: i64, c: f64) { (1, 101, 2.5); (2, 101, 3.0) }
def demand(key s: i64, units: f64) { (101, 6.0) }
def fee(f: f64) { f = 1.5 }
var shipment(w: i64, s: i64) -> (pallets: continuous) {
    (w, s) in route and pallets >= 0.0 and pallets <= route[w, s]
}
require meet {
    forall s in demand { sum { shipment[w, s] for w } >= demand[s] }
}
minimize spend { fee + sum { cost[w, s] * shipment[w, s] for w, s } }
```

- The brackets take one term per column they select by, in order, and the
  column they leave is the value: exactly one, or the columns of one key of
  an entity with a composite key (`next[j]`). `r(...)` tests a row with every
  column. Which columns they select by:
  - With keys (the columns before `->` of a decision, the `key` columns of a
    relation, the key of an entity), the brackets give every key. A relation
    whose `key` columns lead may go on with the columns after them:
    with `def r(key a: i64, b: i64, c: f64)`, `r[a, b]` is `c`. A decision's
    columns after its keys are decisions and select no row.
  - Without keys, the brackets select by the leading columns, as many as they
    hold: with `def price(item: string, cost: f64)`, `price[i]` is the cost of
    `i`. The run checks that these columns select at most one row, as for a
    key: `'price' has several rows with ("a") in its first column, but
    `price[...]` reads its value by them, which needs at most one row`. The
    check holds whatever the read selects, like a key's.
  - No brackets, or `[]`, select by no column: a relation without keys has
    one value, read by its name alone (`fee`, `plan::total`; `mica fmt`
    writes `fee[]` as `fee`), and the run fails when it has several rows
    (`def fee { 1.5; 2.0 }`). A bare name of a relation with keys is an error
    (``'machine' has 1 key column: read its value with `machine[...]` ``),
    and an entity's name is no value.

  So every read has at most one value. To combine the rows of a relation,
  call it: `exists a, b { x(a) and y(b) and t = a + b }`. A `_` in the
  brackets is an error: a read has one value, and a call with `_` takes any
  row (`cost(w, _, c)`). Marking `key` columns is still worth it: they
  are checked even where nothing reads them, state the data's shape at its
  head, and make rows changeable with `update`.
- The read is the value of the column left (`demand[s]`, `shipment[w, s]`).
  A relation with several value columns has no read (``'route' has several
  value columns (cost, cap), and brackets read one value; bind them with a
  call, `route(w, s, cost, cap)` ``): call it, or make its rows an entity
  whose fields a dot reads. A dot after a read reads a field of the entity
  the value is a key of (`owner[k].region`); after any other read it is an
  error.
- A read joins the comparison or call that reads it, like a call that
  binds a fresh variable: `demand[s] > 5.0` is `exists d { demand(s, d) and
  d > 5.0 }`. So without a row there is no value and that comparison does
  not hold, and its negation does: `not demand[s] > 5.0` holds for an `s`
  without a row (it is `not exists d { ... }`), which `demand[s] <= 5.0`
  does not. So `not`, `or` and `implies` follow the usual laws: `a implies
  b` is `not a or b`, and `not (a and b)` is `not a or not b`. Like that
  call, a read ranges its keys: `def large(s: string) { demand[s] > 5.0 }`
  has the stores that pass, and `sum { shipment[w, s] for w }` adds the
  shipments that exist. Under `not` it ranges nothing, as a call does: bind
  `s` around it (`s in store and not demand[s] > 5.0`).
- `demand[s] else 0.0` is the value where the row exists, else the default.
  It has a value for every `s`, so it ranges nothing: bind `s` around it
  (`s in store and d = demand[s] else 0.0`, `for s in store`).
- The call form, `demand(s, d)`, names the value with a variable and reads
  any rows (`for w, s, c where cost(w, s, c)`). `(w, s) in route` ranges
  over keys alone.
- A read of the relation a recursive rule defines is not allowed (a read
  needs the relation complete, like `not`); call it.
- `std` functions are read the same way, their inputs in the brackets:
  `std::math::sqrt[x]`, `std::string::length[s]`.

### Columns computed from decisions

A column computed from decisions is an `f64` like any other in its head, but
until the solve it is an affine expression over decision variables, not a
number. Analysis infers which columns these are:

```mica
use std::sum;

def route(key w: i64, key s: i64, cost: f64) { (1, 101, 2.5); (1, 102, 4.0); (2, 101, 3.0) }
def demand(key s: i64, units: f64) { (101, 6.0); (102, 2.0) }
var shipment(w: i64, s: i64) -> (pallets: continuous) { (w, s) in route and pallets >= 0.0 }
def received(key s: i64, total: f64) {
    s in demand and total = sum { shipment[w, s] for w }
}
require meet { forall s in demand { received[s] >= demand[s] } }
minimize cost { sum { route[w, s] * shipment[w, s] for w, s } }
```

- Such a column is an `f64`, whatever the kind of the decisions it reads
  (`binary`, `integer`, `continuous`). Only value columns of `def` heads can be
  computed from decisions; keys, including every `var` key and the keys of a
  requirement's instances, are data. An objective has no head: its one column, `value`, is
  computed from decisions. Decision columns keep their
  `binary`/`integer`/`continuous` declaration.
- Declaring such a column with another type is a type error:
  `incompatible scalar types: i64 and f64; a decision value is an f64, and so
  is a column computed from one: ...`.
- Before the solve such a column is not data. Use it in arithmetic, in a `require`, or in
  an objective; it cannot be a key, select rows, or be matched against another
  value (see *Requirements and objectives* and *Solver support*).
- A helper whose head its body does not bind, such as
  `def double(a: f64, b: f64) { b = 2.0 * a }`, is expanded at each call and
  may receive data or decision values.
- After the solve every column is data: queries read `model::received(s,
  total)` with the solved values.

## Requirements and objectives

`require name { ... }` creates named constraints on decisions. A requirement
first says which instances it has, then what each instance must satisfy.
`minimize name { value }` and `maximize name { value }` create objectives. An
objective is one number, so it has no head and its body is that value: a
term, usually an aggregate, as in `minimize hours { sum { ... } }` below. Where
the value combines several relations, it reads each by name:

```mica
use std::sum;

def price(key k: i64, c: f64) { (1, 2.0); (2, 3.0) }
var buy(k: i64) -> (x: integer) { k in price and x >= 1 }
def spend(t: f64) { t = sum { price[k] * buy[k] for k } }
def units(t: f64) { t = sum { buy[k] for k } }
minimize weighted { spend + 0.5 * units }
```

An objective takes no `for` or `where`: a value that needs a formula is a
`def` of one column, read by its name. Read back, an objective is a
relation of one column, `value`.

```mica
use std::sum;

def machine(key m: string, hours: f64) { ("A", 40.0); ("B", 20.0) }
def recipe(key p: string, key m: string, rate: f64) {
    ("widget", "A", 2.0); ("widget", "B", 3.0); ("gizmo", "A", 5.0)
}
def demand(key p: string, units: f64) { ("widget", 15.0); ("gizmo", 4.0) }
var make(p: string, m: string) -> (units: continuous) { (p, m) in recipe and units >= 0.0 }

require capacity {
    forall m in machine {
        sum { recipe[p, m] * make[p, m] for p } <= machine[m]
    }
}
require meetDemand {
    forall p, need where demand(p, need) and need > 0.0 {
        sum { make[p, m] for m } >= need
    }
}
require total { sum { make[p, m] for p, m } <= 25.0 }
minimize hours { sum { recipe[p, m] * make[p, m] for p, m } }
```

`capacity` has one instance per machine, with the key `m`. `meetDemand` has
one instance per row of `demand` with a positive need, with the keys `p` and
`need`. `total` has exactly one instance and no keys.

The **selecting part** names the instances and their keys. It is a `forall`,
written in one of two ways (either may end in a filter, `forall x in rel
where formula { body }`):

- `forall x in rel { body }`: `x` ranges over the keys of `rel` (an entity,
  a decision, a relation with a `key` column), or over a one-column relation
  or a range. With several keys the variables stand in parentheses: `forall
  (p, m) in recipe { ... }`. A relation without keys binds every column,
  `forall (a, b) in pair { ... }`.
- `forall x, y where formula { body }`: the `forall` variables are the keys,
  in order, and `formula` selects their values.

A requirement or an expectation has no head: `require name(k: string) { ... }` is an
error.

A requirement has one instance per distinct binding of its keys that
satisfies the selecting part.

The selecting part reads data, and must give every key a finite range, as a
`def` body does for its head. It never reads decision values; one that reads
the solution of the run, through a definition of the run's results, makes
its requirement lazy (see *Lazy requirements*). It may range
over the keys of a decision by calling it with `_` in every decision column:
`forall p, m where make(p, m, _) { exists u { make(p, m, u) and u <= 12.0 } }`
has one instance per key of `make`, as has `forall (p, m) in make { make[p,
m] <= 12.0 }`.

The **body** (inside the braces of the `forall`) is the constraint. It must
read a decision; to validate data, write an `expect`. Variables bound in the
selecting part are in scope in the body, so `meetDemand` uses `need` without
reading `demand` again, and `capacity` reads `machine[m]` for its key. A
variable the `forall` binds is part of the instance's key, so `meetDemand`'s
instances are named by `p` and `need`; range over the keys alone (`forall p
in demand`) for instances named by `p`.

Data read in the body does not select. An instance whose body reads a row
that does not exist is a false instance: no assignment satisfies it, the run
warns that the model is infeasible before solving, and `solution::diagnosis`
reports the instance as a constant contradiction. This is usually a data
problem worth seeing: a machine without a capacity row, or a key without a
matching decision. To leave instances out on purpose, say so in the selecting
part (`forall m, cap where machine(m, cap) and cap > 0.0 { ... }`); to give
missing data a value, give the read a default (`limit[m] else 0.0`).

`forall`s may nest in one chain, and the keys are their variables in order:
`forall m in machine { forall h where shift(m, h) { ... } }` has the keys `m`
and `h`. A condition before a nested `forall`, or before the constraint,
narrows the selection: `forall m in machine { machine[m] > 0.0 implies ...
}` has no instance for a machine without hours. A requirement has one chain:
`forall ... { ... } and forall ... { ... }` is an error, so declare two
requirements. A requirement with no chain, such as `total`, has exactly one
instance.

A run warns about a requirement whose selecting part selects no instance at
all, since it then constrains nothing.

### Expectations

`expect name { formula }` states a formula that must be true: about the
data, or about the solution. To say it of each row, quantify: `forall` names
the rows the expectation is about (its instances) and its body is what each
must satisfy.

```mica
def machine(key m: string, hours: f64) { ("A", 40.0); ("B", 20.0) }
def rate(key p: string, r: f64) { ("widget", 2.0); ("refund", -1.0) }

expect positiveCapacity { forall m in machine { machine[m] > 0.0 } }
expect knownRate { forall p, r where rate(p, r) and p != "refund" { r >= 0.0 } }
expect anyMachine { exists m { m in machine } }
```

An expectation of each row of an entity can also stand in the entity, with
its fields as variables (*Entities*).

A model needs no decisions: one of only data, expectations and outputs runs
as any other, checks its expectations and prints its outputs, so checking
data takes no stand-in `var`. Only a `require` needs decisions to constrain.

A requirement states its instances with the same `forall`; its body
constrains decisions, while an expectation constrains nothing: it holds or
the run reports it. `a implies b` is `not a or b`. Leading a `forall`'s body
it narrows the instances instead, which holds for the same data (in a
requirement, an antecedent that reads decision values is part of the
constraint instead, see *Logic over decisions*): `forall m, h where
machine(m, h) { h < 24.0 implies h > 0.0 }` has an instance for each machine
under 24 hours, and every variable the `forall`s quantify names the
instance. An expectation that joins several formulas with `and` is checked
formula by formula, each with its own instances: `forall m, h where
machine(m, h) { h > 0.0 } and forall p, r where rate(p, r) { r >= 0.0 }`
reports the failing machines and the failing rates. So is a body that a
`forall` chain ends with `and`: `forall m, h where machine(m, h) { h > 0.0
and h < 24.0 }` reports each failing machine at the comparison it fails. A
`forall` anywhere else
in the formula (under `or`, `not` or `exists`) is only true or false.

The instances are listed, so the ranges, filters and antecedents must give
every quantified variable a finite range, as a `def` body does for its head:
`forall x where x > 5 { ... }` is an error, `forall x where p(x) and x > 5
{ ... }` is not.

An expectation of data is checked before solving. A run reports the failing
instances (with `("B", 0.0)` instead: `expectation positiveCapacity fails for
m = "B"`) as errors and stops before solving; an expectation that quantifies nothing just fails. When what an
instance checks is a comparison, the report also shows what it compared:
each side that is neither a literal nor a quantified variable, evaluated
at the instance. With instances that is a table of the first five failing
ones, their keys and then those sides (`-` where a side has no value,
such as a read without a row); without, it follows the message:
`expectation enough fails: sum { c for p, c where plant(p, c) } is 40`. An operation
without a result (`1 / x` at `x = 0`) fails the comparison that reads it, so
the instance fails too, and is reported with the operation. Keys (duplicate
keys) and entity-typed data columns (values that are not keys of their
entity) are checked the same way.

#### Expectations after solving

An expectation that reads a decision, directly or through a `def`, or a
`solution` relation (*Querying a saved run*) states what the solution must
satisfy. It is checked after the last solve, with the outputs: as in an
output, every decision reads as its solved value, so the formula is about
numbers. It may select its instances by solved values, multiply decisions or
take their median, which a requirement may not. The `solution` relations are
the run's results, no part of the model: `use solution;` brings them into
the file.

```mica
use solution;
use std::sum;

def item(key k: i64, value: f64, weight: f64) { (1, 4.0, 2.0); (2, 3.0, 2.0); (3, 5.0, 3.0) }
var take(k: i64) -> (x: binary) { item(k, _, _) }
def weight(w: f64) { w = sum { x * wt for k, x, wt where take(k, x) and item(k, _, wt) } }
require limit { weight <= 5.0 }
maximize value { sum { x * v for k, x, v where take(k, x) and item(k, v, _) } }

expect solved { solution::status("optimal") }
expect worthIt { exists v { solution::objective(v) and v >= 8.0 } }
expect light { weight <= 5.0 }
expect takenAreLight { forall k where take[k] > 0.5 { exists w { item(k, _, w) and w <= 3.0 } } }
```

`mica build` analyzes them with the outputs, before anything is solved, and
counts them (`5 expectations (4 after solving)`). A failing instance after
solving is reported like one before (`expectation takenAreLight fails for
k = 3`), as an error that makes the run fail; the run's results are saved either way. A run without a saved
assignment (infeasible, failed, a time limit without a solution) has no
decision values: the expectations that read them are not checked, and a note
names them, while those of `solution` relations alone are, so `solved` above
reports an infeasible run. An objective is read as `solution::objective`,
not by its name.

Requirement names and keys identify instances in the `solution` relations
(`solution::<requirement>::status`, `inConflict`, and the others).
Predicates on decision values are not ordinary data filters: their affine constraints are
collected into constraint sets and imposed by requirement roots.

An objective must ground to exactly one scalar. With several objectives,
`mica build run` requires `.objective = "module::name"` in `mica.zon` (or a
profile); it does not combine priorities
or weights. With no objective it solves for feasibility.

Select a requirement's instances from the complete source relation. For
example, a store with no eligible shipping route must still have a demand
constraint: write `forall s in demand { ... }` and put the
join with the routes in the body, inside the aggregate that sums the
shipments. Selecting from the route matches instead would leave such a store
without a constraint.

### Lazy requirements

Some requirements have too many instances to state: a round trip through
every city may not close before it has seen all of them, which is one
constraint per subset of the cities. A solution violates only a few of them,
and those are easy to find. A lazy requirement states such a family by the
instances a solution selects: it reads the run's results, and the model is
solved again with the instances it adds until a solve adds none.

```mica
module data {
    entity City { key id: string, x: f64, y: f64 }
    def City {
        ("a", 0.0, 0.0); ("b", 1.0, 0.0); ("c", 0.0, 1.0);
        ("d", 9.0, 9.0); ("e", 10.0, 9.0); ("f", 9.0, 10.0)
    }
    def dist(key i: City, key j: City, blocks: f64) {
        i != j and blocks = std::math::abs[i.x - j.x] + std::math::abs[i.y - j.y]
    }
}

module tsp {
    use data::{City, dist};
    use solution;
    use std::sum;

    var go(i: City, j: City) -> (taken: binary) { (i, j) in dist }
    require leave { forall i in City { sum { go[i, j] for j } = 1 } }
    require enter { forall j in City { sum { go[i, j] for i } = 1 } }
    minimize length { sum { dist[i, j] * go[i, j] for i, j } }

    // The arcs of the latest solution: no rows before the first solve.
    def next(i: City, j: City) { solution::tsp::go::value[i, j] > 0.5 }
    def linked(i: City, j: City) { next(i, j) }
    def linked(i: City, j: City) { exists k { linked(i, k) and next(k, j) } }
    // A cycle is named by its least city.
    def tour(key i: City, t: City) {
        linked(i, t) and not exists j { linked(i, j) and j < t }
    }
    // The arcs that leave cycle `t`: from a city on it to one that is not.
    def leaves(t: City, i: City, j: City) {
        tour(i, t) and (i, j) in dist and not tour(j, t)
    }
    // The cycles that miss a city: none once the solution is one tour.
    def subtour(t: City) { leaves(t, _, _) }

    require connected {
        forall t in subtour {
            sum { go[i, j] for i, j where leaves(t, i, j) } >= 1
        }
    }

    expect oneTour { not subtour(_) }
    output route(i, j) { go[i, j] > 0.5 }
}
```

The first solve has only `leave` and `enter`, and its cheapest solution is
two cycles of three cities. `subtour` then holds both, so `connected` gets
two instances, each requiring an arc out of its cycle, and the run solves
again. The second solution is one tour, of length 40, so nothing is added
and the run ends. It prints one line per solve that added rows (`Solve 1:
lazy requirements add 2 constraint rows`) and the number of solves with the
status (`Solves: 2`).

- Between solves a model reads four relations of the run's results:
  `solution::<decision>::value(keys..., columns...)`, the solved values of a
  decision, read by its keys (`solution::tsp::go::value[i, j]`);
  `solution::round(n)`, the number of solves so far; `solution::objective(value)`
  and `solution::status(status)`, of the latest solve. A file reads them
  through `use solution;`. Before the first solve they have no rows. The
  run's other results exist after the last solve only, for outputs and
  expectations.
- A definition that reads them, itself or through other definitions, is
  computed from the latest solution and evaluated again after every solve:
  `next`, `linked`, `tour`, `leaves` and `subtour` above. It is data like any other,
  with recursion, negation and aggregates. A decision's name in a definition
  still means the decision, an affine value until the solve: the solved
  value between solves is `solution::<decision>::value`.
- A requirement that reads such a definition, in its selecting part or in
  its body, is lazy. After each solve its selecting part selects instances,
  and each body is grounded with the results of that solve: the `leaves` in
  the sum above are those of the solve that selected the instance. An
  instance keeps its rows, and one selected again under the same key gets
  the new rows as well: all of them must hold. Nothing is ever removed.
  `mica build` counts these requirements (`3 requirements (1 lazy)`).
- The run ends at its fixed point: a solve whose solution makes the lazy
  requirements produce no constraint row the model does not already have.
  Rows are compared by what they state, so selecting an instance that
  already holds adds it once and then ends the run.
- Every solve is a whole solve of the model so far, and `solver_options`
  such as a time limit apply to each. `max_rounds` in `mica.zon` (default
  50) limits the solves: a run that still adds rows then fails, as its last
  solution does not satisfy them. A solve without a solution (infeasible,
  unbounded, a limit) ends the run with that outcome.
- What is stated before the first solve cannot read the results: the keys
  of a decision, an objective, and a change (`insert`, `remove`, `update`)
  are errors there. Read them in a definition and a requirement.
- An instance of a lazy requirement is one conjunction of comparisons. `or`,
  `implies` and `not` over decision values in its body fail the run when an
  instance is added.
- Whether the result solves the intended problem is the model's
  responsibility: every instance the requirement can add must hold for the
  solutions that are meant, and it must select a violated one whenever the
  solution is not meant. Then the last solution is an optimum of the
  intended problem. An expectation after solving can state what the fixed
  point must satisfy (`oneTour`).
- After the run the instances are those of any requirement:
  `solution::tsp::connected::status(t, status)`, and
  `solution::tsp::connected::comparison` lists every row of an instance.
  Outputs and `mica query` evaluate the definitions over the last solution,
  where `subtour` is empty.

### Solver support

The solver backends (HiGHS, Gurobi) accept affine LP/MIP expressions, constant
coefficients, conjunctions, equality, and non-strict inequalities; `or`,
`not` and `implies` over these in a requirement's body become binary
decisions (*Logic over decisions*). General decision products, division by
decisions, strict inequalities of continuous decisions, conditional
objectives, and decision-dependent nonlinear math are unsupported.
Data-only math can compute coefficients before solving. A read's default is no
such disjunction: whether the row exists is data, also for a decision's keys,
so `(make[p] else 0.0) + inflow[p] = demand[p] else 0.0` is one constraint per
instance, with `=` as with `<=` and `>=`.

A bound by the largest, the smallest, or the absolute value of decision
values is linear from one side, and written directly:

```mica
use std::math::abs;
use std::{max, sum};

def machine(key m: string, target: f64) { ("A", 4.0); ("B", 2.0) }
var load(m: string) -> (hours: continuous) { m in machine and hours >= 1.0 }
var peak -> (hours: continuous);
var off(m: string) -> (amount: continuous) { m in machine }
require highest { peak >= max { load[m] for m } }
require deviation { forall m in machine { off[m] >= abs[load[m] - machine[m]] } }
minimize spread { peak + sum { off[m] for m } }
```

- As the whole constraint of a requirement, `x >= max { value for k }` is
  one constraint `x >= value` per element, and `x <= min { ... }` likewise.
  The `for` variables join the instance keys (here `highest` has one instance
  per `m`), and what ranges them is the selecting part: the keys the value
  reads, or the aggregate's `in` and `where`. So list only keys after `for` and
  read decision values in the value. With no
  element there is no instance. The other direction (`x <= max { ... }`), an
  equation, and a max inside a larger formula are not linear and are errors.
- `x >= std::math::abs[e]` is `x >= e and x >= -e`, `x >= std::math::max[a,
  b]` is `x >= a and x >= b`, and `x <= std::math::min[a, b]` is `x <= a and
  x <= b`, wherever they stand. Minimizing `x` (or what it bounds) makes the
  bound tight.

#### Logic over decisions

A requirement's body may combine comparisons of decision values with `or`,
`not` and `implies`, and an `exists` may have several witnesses (a decision
close to one of several levels). Each instance then holds when one of its
alternatives does:

```mica
use std::sum;

def job(key j: string, dur: f64) { ("cut", 3.0); ("weld", 2.0); ("paint", 4.0) }
def site(key w: string, cap: f64) { ("north", 10.0); ("south", 8.0) }
var start(j: string) -> (s: continuous) { j in job and s >= 0.0 and s <= 50.0 }
var open(w: string) -> (o: binary) { w in site }
var ship(w: string) -> (q: continuous) { w in site and q >= 0.0 and q <= site[w] }
var level -> (n: integer) { n >= 0 and n <= 10 }
// One job after the other, either way round.
require apart {
    forall i, j where i in job and j in job and i < j {
        start[i] + job[i] <= start[j] or start[j] + job[j] <= start[i]
    }
}
// No shipping from a closed site.
require link { forall w in site { open[w] >= 1 or ship[w] <= 0.0 } }
// A decision antecedent: part of the constraint, not of the selection.
require gate { forall w in site { open[w] >= 1 implies level <= 5 } }
require skip { level != 4 and not (level > 8) }
minimize cost { sum { start[j] for j } + sum { open[w] for w } - level }
```

The solver gets one binary indicator per alternative and a row that one of
them is on; each row of an alternative is relaxed by a big-M term that
switches it off when its indicator is off. An alternative that fixes one
binary decision (`open[w] >= 1`) uses that decision as its indicator. `M` is
how far the row can be violated within the decisions' bounds (tightened by
what the other requirements imply), so:

- every decision an alternative constrains needs finite bounds, declared in
  its `var` or implied by other requirements; otherwise grounding fails with
  an unbounded alternative. A run warns when `M` exceeds 10^6, where the
  relaxation gets weak and numerically fragile; tighter bounds help.
- negation complements comparisons (`not (x <= c)` is `x > c`, `not (x =
  c)` is `x != c`), and a strict comparison or `!=` is exact only over
  integer decisions with integral coefficients, where `x < c` is `x <= c -
  1`. Over continuous decisions it is an error: state the other side with a
  margin, e.g. `x >= c + 0.01`.
- rows every alternative shares are stated once, duplicate alternatives and
  alternatives that contain another are dropped, and an alternative the
  bounds already imply makes its instance hold.

Gurobi also gets alternatives with a large `M` as indicator constraints,
which hold exactly when the indicator is on. `mica query` checks a saved
solution against the alternatives as stated, not only their relaxed rows.
Objectives and aggregate contributions still cannot depend on comparisons of
decision values, and a `def` cannot compare them: put the logic in the
requirement's body.

AIR rejects unsupported decision-dependent arithmetic and Boolean operations.
The planner also checks relational eligibility, and grounding validates witness
agreement where source schemas cannot prove uniqueness. Unsupported models
report an error; there is no general expression-graph fallback.

Grounding produces a sparse solver model: one column per decision value and
one row per grounded comparison. Repeated coefficients are combined and zero
coefficients are removed. Constraint constants move into row bounds; objectives
retain their offsets. Names, source mappings, and typed keys are kept beside
the matrix and saved with the run.

Infeasibility reports retain requirement names, keys, and source information.

## Outputs

`output name(column, ...) { predicate }` declares what a run reports. After the
last solve finishes, `mica build run` evaluates every output, prints each as a
table titled with its full name, and saves it as
`.mica/runs/<run-id>/outputs/<name>.csv` (`::` becomes `.` in the file name).

Inside an output, every decision reads as its solved value, an ordinary `f64`,
so the model's definitions apply directly: a column computed from decisions
is a number, and an objective a one-value relation. `use solution;` brings
in the `solution` relations (see *Querying a saved run*), the run's results.

```mica
use std::sum;

def item { (1, 2.0); (2, 3.0); (3, 4.0) }
var take(k: i64) -> (x: binary) { item(k, _) }
def weight(w: f64) { w = sum { x for k, x where take(k, x) } }
require limit { exists w { weight(w) and w <= 2.0 } }
maximize value { sum { c * x for k, c, x where item(k, c) and take(k, x) } }

module report {
    use solution;
    use super::{item, take, value, weight};
    output taken(k, earned) { exists c { take(k, 1.0) and item(k, c) and earned = c } }
    output totals(weight, value) { weight(weight) and value(value) }
    output status(s) { solution::status(s) }
}
```

- Outputs are results: nothing in the model calls them. Move a shared part
  into a `def`. `mica query` may read them, e.g. `mica query report::taken`.
- Head types are optional; an output reading external data directly states
  the types of those columns, e.g. `output named(k: i64, name: string) { ... }`.
- Outputs are evaluated whatever the outcome. Without a saved assignment
  (infeasible, failed, time limit without a solution) decisions have no rows,
  while `solution::status`, `solution::diagnosis`, and
  `solution::<requirement>::inConflict` explain why.
- `mica build` checks outputs with the rest of the model, before any data is
  solved, so a mistake in an output never costs a solve.
- A run snapshots the input tables its outputs read along with those its
  model reads, so `mica query` over the run sees the same data.

## Standard library

### `std::math`

Every builtin is a relation whose last argument is its output, which must be
a variable in a call. Read as a term, its inputs stand in brackets and the
output is the value: `std::math::sqrt[x]` in place of `exists y {
std::math::sqrt(x, y) and ... y ... }`, `pi`, `max[a, b]`. The tables list
the call form. These take one input of any numeric type; their output is
`f64`:

| Relation | Meaning |
|---|---|
| `sin(x,y)`, `cos(x,y)`, `tan(x,y)` | Trigonometry; x in radians |
| `asin(x,y)`, `acos(x,y)`, `atan(x,y)` | Inverse trigonometry; result in radians |
| `sqrt(x,y)` | Square root |
| `exp(x,y)`, `ln(x,y)`, `log10(x,y)` | Exponential, natural and base-10 logarithm |
| `floor(x,y)`, `ceil(x,y)` | Round down, round up |
| `round(x,y)` | Round to the nearest integer; halves away from zero |
| `trunc(x,y)` | Round toward zero |
| `degreesToRadians(x,y)`, `radiansToDegrees(x,y)` | Angle conversion |
| `pi(y)` | Bind y to pi |

These take several inputs:

| Relation | Meaning |
|---|---|
| `abs(x,y)` | Absolute value; same type as x |
| `min(a,b,y)`, `max(a,b,y)` | The smaller or larger of a and b (numbers or strings of one type) |
| `pow(x,e,y)` | x to the power e; `f64` |
| `atan2(a,b,y)` | Angle of the point (b, a) in radians; `f64` |

Results remain real-valued: `round(2.5,y)` binds `y` to `3.0`, not to an
`i64`; convert with `as i64` (*Converting values*). An input outside the domain or a
non-finite result has no output (*Partial operations*): `sqrt(-1.0, y)` holds
for no `y` and `abs` of the least `i64` has none. Composite formulas are written
from these, as the great-circle distance below (the haversine formula).

```mica
def roundedDistance(cost: i64) {
    cost = std::math::round[std::math::sqrt[10.0]] as i64
}
// (depot, latitude, longitude)
def depot {
    ("paris", 48.8566, 2.3522);
    ("london", 51.5074, -0.1278)
}
use std::math::{sin, cos, asin, sqrt, pi};
// Great-circle distance in km of points in degrees (Earth radius 6371 km).
def greatCircle(la: f64, oa: f64, lb: f64, ob: f64, km: f64) {
    depot(_, la, oa) and depot(_, lb, ob) and
    exists h {
        h = sin[(lb - la) * pi / 360.0] * sin[(lb - la) * pi / 360.0] +
            cos[la * pi / 180.0] * cos[lb * pi / 180.0] *
            sin[(ob - oa) * pi / 360.0] * sin[(ob - oa) * pi / 360.0] and
        km = 2.0 * 6371.0 * asin[sqrt[h]]
    }
}
def roadKm(a: string, b: string, km: f64) {
    exists la, oa, lb, ob, direct {
        depot(a, la, oa) and depot(b, lb, ob) and a != b and
        greatCircle(la, oa, lb, ob, direct) and km = 1.3 * direct
    }
}
```

Rounded distances remain real-valued and can be multiplied directly by binary
decisions. This complete model has objective 3:

```mica
use std::math::{floor, sqrt};
def cost(c: f64) {
    exists distance {
        sqrt(10.0, distance) and floor(distance+0.5, c)
    }
}
var used -> (selected: binary);
require choose { used = 1 }
minimize total { cost * used }
```

### Aggregates

An aggregate is a term, `name { value for binder } [else default]`.
The aggregates are `sum`, `count`, `min`, `max`, `avg`, `argmin`, `argmax`,
`median`, `quantile`, `stddev` and `stringAgg`, in the module
`std`. Like any other name, a file brings the ones it reads into scope,
`use std::{sum, count};` (at the top level or in a
module), or writes them qualified, `std::sum { ... }`. A
`use` serves its own file only. Without one, `sum { ... }` is an error:
`the aggregate 'sum' is not in scope`, with the help ``Add `use
std::sum;` ``.

`sum { value for x, y }` is the sum of `value` over
every assignment of `x, y` that has a value: the rows the value reads range
the `for` variables, so `sum { recipe[p, m] * make[p, m] for p }` adds every
`p` with both rows, and a `p` without one contributes nothing. The `for`
takes the binder of the quantifiers:

- `for x in rel` (or `for (a, b) in rel`) gives the variables a domain. A
  value that reads nothing with them needs it, as does a read with a
  default, which has a value everywhere: `count { for k in item }`,
  `sum { cost[k] else 0.0 for k in item }`.
- `where body` filters, or ranges the variables with any formula:
  `sum { load[d] for d where d >= first and d <= last }`,
  `sum { cost for item, cost where price(item, cost) }` (the call names the
  value of a relation without keys).

A domain the binder states is the domain: where `in`, or a `where` that
ranges every `for` variable, gives one, each read of the value (`cost[k]`)
must have its row for every assignment. A missing row would leave its
contribution out of the total unnoticed, so a run reports it, with the count
and an example key, as an error:

```mica
use std::sum;

def item { 1; 2; 3 }
def cost(key k: i64, c: f64) { (1, 5.0); (2, 4.0) }
def total(t: f64) { t = sum { cost[k] else 0.0 for k in item } }
def priced(t: f64) { t = sum { cost[k] for k } }
```

Without `else`, `total` fails the run: `cost` has no row for item 3. Say
what the missing row is worth (`total` is 9 with 3 counting 0), or leave the
domain out so the rows the value reads range it (`priced`, also 9). A read
in the `where` filter is a condition, not a contribution: a missing row
there only fails the condition.

`count { for x, y where body }` counts the assignments. A `for` variable that
nothing ranges is an error. Each distinct assignment of the `for`
variables contributes once. A variable whose value depends on a decision does
not tell contributions apart: the data variables that select it determine it.
So every key of a call that reads a decision value inside an aggregate is a
constant, a group, or listed after `for`: `sum { x for i, x where usage(i, x) }`,
not `sum { x for x where usage(_, x) }`, which is an error (a hidden key would
merge the values of its rows).

In the `where` filter of a `forall` or `exists`, `{` opens the quantifier's
body, so `name {` there is no aggregate: parenthesize one,
`forall d in Depot where (sum { demand[c] for c where serves(d, c) }) > 0.0 { ... }`.
Everywhere else (the body, brackets, call arguments, an aggregate's own
filter) aggregates need no parentheses.

| Aggregate | Result |
|---|---|
| `sum { value for ... }` | Sum; same numeric type as value |
| `count { for ... }` | Number of assignments; `u64` |
| `min { value for ... }` | Minimum; same numeric type |
| `max { value for ... }` | Maximum; same numeric type |
| `avg { value for ... }` | Average; `f64` |

```mica
use std::{count, sum};

// (item, cost)
def price {
    (1, 5);
    (2, 5);
    (3, 8)
}
def total(t: i64) {
    t = sum { cost for item, cost where price(item, cost) }
}
def itemCount(n: u64) {
    n = count { for item where price(item, _) }
}
```

The total is 18: items 1 and 2 cost the same, but they are different
assignments of `item, cost`. To add each distinct cost once, leave the item
out: `sum { cost for cost where price(_, cost) }` is 13.

Variables the value or the body reads that are not listed after `for` are
its groups: one result per binding the formula around the aggregate
supplies, so every member of the domain they range has one, also one
without contributions. A group without contributions sums and counts to 0.
Every other aggregate gives it a value with `else`, which it requires: the
minimum, maximum or average of nothing is whatever the model says it is.

```mica
use std::{min, sum};

def price { (1, 5); (2, 5); (3, 8) }
// (item, tag)
def tag {
    (1, "a");
    (3, "a");
    (2, "b")
}
def tags(g: string) { g = "a" or g = "b" or g = "c" }
def cheapest(g: string, c: i64) {
    tags(g) and c = min { cost for item, cost where tag(item, g) and price(item, cost) } else 0
}
def total(g: string, t: i64) {
    tags(g) and t = sum { cost for item, cost where tag(item, g) and price(item, cost) }
}
```

`cheapest` is 5 for `a` and `b`, and 0 for `c`, which has no items; `total`
is 13, 5 and 0. A `min` without `else` is an error (`min of a group without
contributions has no value: give it one with else`), and so is `else` on a
`sum` or `count`. The `else` follows the braces, as a read's follows its
brackets, and binds as tightly: `min { ... } else 0 + 1` adds 1 to the
defaulted minimum. An `else` inside the braces belongs to the field or read
before it, a default per contribution: `min { c for s, c where site(s) and
c = cap[s] else 0 } else 0` reads 0 for a site without a `cap` row. A
contribution without a result (a division by zero, see *Partial
operations*) is none, so a group of only such contributions takes the
`else`.

The groups come from a domain around the aggregate: an entity (a head
parameter `g: Tag`, `forall g in Tag`), the keys of a relation (`(o, d) in
route`), or a call of every column of a relation (`tags(g)`, `node(n)`),
filtered as the model likes (`forall n in node where n != source`). A group
variable that nothing around the aggregate binds is an error, and so is one
that only a projection binds: a call with a key column left open, by `_` or
by a variable it hides.

With the data above, `tag(_, g) and t = sum { ... }` is an error:
`tag(_, g)` gives `g` only the tags some row happens to have, so a tag
without items would have no total rather than 0, and a filter added to the
sum later would leave stale groups behind. Name the domain instead
(`tags(g)`). A relation that marks its keys
(`def tag(key item: i64, g: string)`) can be ranged by them with the other
columns open: `tag(item, _)` is no projection.

An aggregate is computed around the innermost comparison or call that reads it,
and `x = sum { ... }` defines `x`. Where a call already binds `x` to a decision
value (`total(t) and t = sum { ... }` with `t` a decision or a column
computed from decisions), the equation compares the two, as a requirement's constraint.
`count` is a `u64` whatever reads it: declare its column `u64`, or convert it:
`n = count { for k in item } as i64`. Aggregates cannot appear under `not`, `or`, or
`forall`. A total out of range (integer overflow, a non-finite float) has no
value, so its group has no row.

#### Statistics

These aggregates summarize data; no decision may reach their arguments. Like
`min`, each needs an `else` for a group without contributions.

| Aggregate | Result |
|---|---|
| `argmin { result, criterion for ... }` | `result` of the contribution with the least `criterion` (ties: the least `result`); type of `result` |
| `argmax { result, criterion for ... }` | `result` of the contribution with the greatest `criterion` (ties: the least `result`) |
| `median { value for ... }` | Median; `f64` |
| `quantile { value, p for ... }` | Quantile `p`, a constant in [0, 1], interpolated linearly between ranks; `f64` |
| `stddev { value for ... }` | Sample standard deviation (divisor n - 1); `f64`; none for one contribution |
| `stringAgg { value, separator for ... }` | The string values in ascending order joined by the constant `separator` |

`median`, `quantile` and `stddev` compute in `f64`, over the values in
ascending order, so the result does not depend on the order of the data. Each contribution
counts once, as for `sum`: a value shared by two assignments counts twice.

```mica
use std::{argmin, median, stringAgg};

// (lane, carrier, cost)
def quote {
    ("north", "fast", 7.0);
    ("north", "cheap", 5.0);
    ("south", "fast", 6.0);
    ("south", "slow", 6.0)
}
def lane { "north"; "south" }
def summary(l: string, best: string, typical: f64, carriers: string) {
    lane(l) and
    best = argmin { c, cost for c, cost where quote(l, c, cost) } else "" and
    typical = median { cost for c, cost where quote(l, c, cost) } else 0.0 and
    carriers = stringAgg { c, ", " for c where quote(l, c, _) } else ""
}
```

`best` is `cheap` for `north`, and `fast` for `south`, where `fast` and
`slow` tie and `fast` is the lesser. A rank needs no aggregate of its own:
`r = count { for o where lane(o) and o < l } + 1` numbers lanes in order, and
`min { o for o where lane(o) and o > l } else ""` is the next one.

### `std::string`

These are two-input predicates, not calls with an output argument:

| Relation | Meaning |
|---|---|
| `contains(text, fragment)` | Text contains fragment |
| `startsWith(text, prefix)` | Text starts with prefix |
| `endsWith(text, suffix)` | Text ends with suffix |
| `like(text, pattern)` | SQL LIKE matching (`%` any sequence, `_` one character) |

These compute a value into their last argument. Lengths and positions count
characters (Unicode code points) from 0:

| Relation | Meaning |
|---|---|
| `length(text, n)` | Number of characters; `i64` |
| `lower(text, s)`, `upper(text, s)` | ASCII letters in lower or upper case |
| `trim(text, s)` | Without leading and trailing ASCII whitespace |
| `concat(a, b, ..., s)` | Two or more strings joined |
| `substring(text, start, count, s)` | `count` characters from `start`, fewer at the end; none if `start` is past the end |
| `replace(text, from, to, s)` | Every occurrence of `from` replaced by `to` |
| `splitPart(text, separator, i, s)` | Part `i` of `text` split at `separator`; none past the last part |

Text converts to and from numbers and bools with `as`, `text as i64` and
`n as string` (*Converting values*).

```mica
use std::string::{lower, splitPart, trim};
// (id, text)
def label {
    (1, "North depot");
    (2, "South depot")
}
def northern(id: i64) {
    exists text { label(id,text) and std::string::startsWith(text,"North") }
}
// (row, raw code, raw quantity)
def raw {
    (1, " DC-North ", "12");
    (2, "dc-south", "n/a")
}
def cleaned(row: i64, region: string, quantity: i64) {
    exists code, text, trimmed {
        raw(row, code, text) and trim(code, trimmed) and
        exists low { lower(trimmed, low) and splitPart(low, "-", 1, region) } and
        quantity = text as i64
    }
}
```

`cleaned` has a row for 1 only: `"n/a"` is not a number, so row 2 has no
quantity (*Partial operations*).

### `std::date`

A date is an `i64` day number: days since 1970-01-01, for years 1 to 9999.
Day numbers add and compare as integers (`d + 7`, `d1 - d0`, `d < cutoff`).

| Relation | Meaning |
|---|---|
| `parseDate(text, d)` | The date written `YYYY-MM-DD`; none for an invalid date |
| `formatDate(d, text)` | The date as `YYYY-MM-DD` |
| `makeDate(year, month, day, d)` | The date of a year, month and day |
| `year(d, y)`, `month(d, m)`, `day(d, n)` | Calendar parts |
| `weekday(d, w)` | ISO weekday: 1 for Monday to 7 for Sunday |
| `dayOfYear(d, n)` | 1 to 366 |
| `isoWeek(d, w)`, `isoYear(d, y)` | ISO 8601 week (1 to 53) and the year it belongs to |

```mica
use std::date::{isoWeek, parseDate, weekday};
// (order, placed)
def orderDate {
    (1, "2026-11-27");
    (2, "2026-11-30")
}
def weekly(order: i64, week: i64, weekend: bool) {
    exists text, d, w {
        orderDate(order, text) and parseDate(text, d) and
        isoWeek(d, week) and weekday(d, w) and
        ((w >= 6 and weekend = true) or (w < 6 and weekend = false))
    }
}
```

## Diagnostics

```sh
mica build               # parse, analyze, and plan with the project settings
mica fmt --check         # the project's model and its file modules
mica fmt a.mica b.mica   # these files; --stdin formats stdin to stdout
```

`mica build` and `mica build run` report parser, analyzer, and catalog
errors and a missing or ambiguous objective before solving; `mica build`
stops there. While
grounding it reports operations without a result for some rows as errors
(*Partial operations*) and warns about requirement instances
that hold for no assignment, such as a bound on an empty sum or a body that
reads a data row that does not exist: those make the model infeasible before
solving. For investigating mica itself,
`mica build --dump air` prints the analyzed IR and `--dump plan` the
relational plan.

Parser, analyzer, and catalog diagnostics show source excerpts and underlined
tokens, with terminal color when available (`NO_COLOR` disables color).
Standard output carries only command data: the output tables of
`mica build run`, and what `mica query` prints (tables, `--csv`, `--jsonl`).
The run summary (run ID, status, objective) and diagnostics go to standard
error, so `mica build run | grep ...` and `mica query --csv plan::make > make.csv`
see data alone. A reader that stops early (`| head`) does not fail a run.

Saved artifacts contain typed variable keys, affine rows and coefficients, named
roots, solver outcome, primal assignments when available, and source provenance.
Everything about a saved run is read with `mica query`.

### Querying a saved run

The model's outputs answer the questions known in advance; `mica query`
answers the rest without solving again. It evaluates Mica over a saved run
with the same rules as outputs, but the run's model is in scope under the
`model` module: `model::plan::make`, `model::source::machine`, and the
model's own outputs, such as `model::report::taken`. Solve results live under
`solution`, which a query names without `use solution;`: there both are
top-level modules. Declare one or more outputs; parameter names become column
headers. Expression names never collide with the model's, but expressions may
not declare anything into `model` or `solution`, and may not declare decisions
or requirements.

```sh
mica query                             # overview: status, objective, counts, next steps
mica query --list [prefix...]          # every relation: typed columns, row count, meaning
mica query --describe amount           # one relation: meaning, rows, definition, first rows
mica query amount solution::diagnosis  # print whole relations by name
mica query --expr 'output result(k: i64, v: f64) { model::amount(k, v) and v > 2.0 }'
mica query --run <run-id> --jsonl --file report.mica
```

```mica
// Over a run of the complete model in the quick reference (`mica docs`).
// Declared in the model itself (after `use solution;`, and without
// `model::`), these would print with every run.
use std::sum;

def made(p: string, units: f64) {
    p in model::source::demand and
    units = sum { u for m, u where model::plan::make(p, m, u) }
}
output large(p: string, units: f64) { made(p, units) and units > 10.0 }
output binding(m: string) { solution::plan::capacity::status(m, "binding") }
output hours(h: f64) { model::plan::totalHours(h) }
```

Relation names on the command line may omit `model::`. `--list` prints each
relation's typed columns, row count, and meaning, and says why an empty relation
is empty (e.g. no saved assignment, no LP duals); `--list plan::` filters by
prefix, and `--jsonl` gives structured output. In the `solution` relations below,
`<requirement>` and `<decision>` are model names without the `model::` prefix,
e.g. `solution::plan::capacity::status`, and `keys...` are the declaration's own
parameters.

| Relation | Meaning |
|---|---|
| `solution::status(status)` | Solver status, e.g. `"optimal"`, `"infeasible"`. |
| `solution::objective(value)` | Saved value of the selected objective; no row if none. |
| `solution::round(round)` | Number of solves of the run: 1, or more when lazy requirements added instances between them. |
| `solution::metric(name, value)` | Recorded solver metrics: `best_bound`, `mip_gap`, `solve_seconds`, `grounding_seconds` (wall time to ground the model, summed over the solves of lazy requirements), `simplex_iterations`, `ipm_iterations`, `crossover_iterations`, `pdlp_iterations`, `mip_nodes`; the final check `verification_violations` (rows, bounds and integrality violated beyond the assignment-check tolerances) and, for LPs, `verification_dual_violations` (only those available). |
| `solution::<requirement>::status(keys..., status)` | `"violated"`, `"binding"`, or `"slack"` per instance, with the assignment-check tolerances (absolute 1e-6, relative 1e-9); violated wins over binding. |
| `solution::<requirement>::slack(keys..., slack)` | Tightest normalized slack over the instance's comparisons; negative when violated, about 0 for satisfied equalities. |
| `solution::<requirement>::comparison(keys..., index, activity, bound, limit)` | Each grounded comparison of the instance (`index` from 0): its activity and one row per finite bound (`bound` is `"lower"` or `"upper"`), in normalized units. |
| `solution::<requirement>::shadowPrice(keys..., price)` | LP dual of the instance's comparison, for instances with exactly one comparison. |
| `solution::<requirement>::term(keys..., index, kind, decision, decisionKeys, column, coefficient)` | The terms of each grounded comparison (`index` as in `comparison`): `coefficient` times the decision column `column` of the instance of `decision` whose keys are written in `decisionKeys` (e.g. `"A", 3`). `kind` is `"decision"`, or `"indicator"` for the binary that switches an alternative of an `or`, `implies` or `not` on; an indicator carries the requirement's own name and keys. Needs no solution. |
| `solution::<requirement>::limit(keys..., index, bound, limit)` | The finite bounds of each grounded comparison as the solver has them, one row per bound (`"lower"` or `"upper"`). Needs no solution. |
| `solution::<decision>::value(keys..., columns...)` | Saved value of each decision column, as `model::<decision>`; the name a model reads between solves (*Lazy requirements*). |
| `solution::<decision>::bound(keys..., column, bound, limit)` | The finite bounds of each decision column in the solver model, one row per bound. |
| `solution::<decision>::reducedCost(keys..., columns...)` | LP reduced cost of each decision column. |
| `solution::<decision>::contribution(objective, keys..., columns...)` | Objective coefficient times saved value of each decision column, per objective name. |
| `solution::<requirement>::inConflict(keys...)` | Instance takes part in the diagnosed conflict. |
| `solution::certificate(name, keys, bound, limit, multiplier)` | The LP infeasibility proof: each comparison bound with its weight; the weighted sum of these comparisons is a contradiction. |
| `solution::diagnosis(line, text)` | The infeasibility diagnosis as text: the derivation or certificate, source excerpts, and next steps. |
| `solution::iis(kind, name, keys, bound)` | A minimal conflicting set of the LP relaxation: requirement comparison bounds and decision bounds (`kind` is `"requirement"` or `"decision"`). Computed only when queried; the reduction stops after 10 s with a note. |
| `solution::checks(name, failures)` | Assignment checks of a run with a saved assignment, the same checks that verify every solve: `decisions` (bounds, integrality), `requirements` (violated instances), `objective` (recomputed value differs from the saved one). |
| `solution::invalidDecision(name, keys, column, value, problem)` | Decision values outside their bounds or not integral (`problem` is `"bounds"` or `"integrality"`; integrality within 1e-5). |
| `solution::disconnected(name, keys, column)` | Decision columns the solve cannot depend on: no constraint path to the selected objective (so also every column in no comparison and no objective), or, for feasibility models, in no comparison (computed when queried). |
| `solution::constant(name, keys, satisfied)` | Grounded comparisons without decisions, and whether they hold. |
| `solution::emptyRequirement(name, keys)` | Requirement instances without comparisons. |
| `solution::source(name, kind, line, text)` | First source line of every declaration in the saved model. |
| `solution::domainChange(change, kind, name, keys, column)` | With `--baseline <run>`: decision columns, requirement instances, and objectives `"added"` or `"removed"` since that run, matched by kind, name, typed keys, and decision column (0 for requirements and objectives). |

#### Checking input data

The model's data relations are available too, so check input data here rather
than in the source files: join, filter, negate, and aggregate them under `model::`, with the model's own names
and types. They work on infeasible runs, where they often find several data
problems while a conflict diagnosis reports one.

```mica
// The model's input relations, e.g.
//   def source::machine(m: string, hours: f64)               { @"duckdb://machines"(m, hours) }
//   def source::recipe(p: string, m: string, rate: f64)      { @"duckdb://recipes"(p, m, rate) }
//   def source::demand(p: string, units: f64)                { @"csv://demand"(p, units) }

use std::{min, sum};

// Recipes that cannot produce even one unit on their machine.
output tooSlow(product: string, machine: string, rate: f64, hours: f64) {
    model::source::recipe(product, machine, rate) and
    model::source::machine(machine, hours) and rate > hours
}
// Demand that no recipe can serve.
output noRecipe(product: string, units: f64) {
    model::source::demand(product, units) and not model::source::recipe(product, _, _)
}
// Hours needed at each product's fastest rate versus hours available.
def fastest(p: string, rate: f64) { p in model::source::demand and rate = min { r for m, r where model::source::recipe(p, m, r) } else 0.0 }
def needed(p: string, hours: f64) { exists units, rate { model::source::demand(p, units) and fastest(p, rate) and hours = units * rate } }
output totals(needed: f64, available: f64) {
    needed = sum { h for p, h where needed(p, h) } and
    available = sum { h for m, h where model::source::machine(m, h) }
}
```

#### Common questions

Whole relations need no Mica: `mica query amount`,
`mica query solution::plan::capacity::status`, `mica query solution::diagnosis`. For filters, joins, and aggregates pass outputs to
`mica query --expr '...'`, or declare them in the model (there after `use solution;`):

The `amount` queries use the first model in this reference; `plan::capacity`
queries use the complete model in the quick reference.

| Question | Expression |
|---|---|
| Nonzero decisions | `output result(k: i64, value: f64) { model::amount(k, value) and value > 0.0 }` |
| Instance counts of one requirement by status | `output result(status: string, n: u64) { (status = "violated" or status = "binding" or status = "slack") and n = std::count { for k where solution::plan::capacity::status(k, status) } }` |
| Violated instances of one requirement | `output result(k: string, slack: f64) { solution::plan::capacity::status(k, "violated") and solution::plan::capacity::slack(k, slack) }` |
| Binding instances of one requirement | `output result(k: string) { solution::plan::capacity::status(k, "binding") }` |
| Per-comparison activity and bounds | `output result(k: string, i: i64, activity: f64, bound: string, limit: f64) { solution::plan::capacity::comparison(k, i, activity, bound, limit) }` |
| Objective contributions | `output result(k: i64, c: f64) { solution::amount::contribution("total", k, c) }` |
| LP shadow prices / reduced costs | `output result(k: string, p: f64) { solution::plan::capacity::shadowPrice(k, p) }`, `solution::plan::make::reducedCost(p, m, r)` |

`_` is handy for unused columns: `solution::plan::capacity::comparison(k, _, activity, _, _)`.
Counts across all requirements (violated, binding, slack) are in the overview
`mica query` prints and in `solution::checks`.
Status and slack relations have no rows without a saved assignment; LP
relations have no rows for MIPs or runs without saved duals. Conflict
relations have rows only for infeasible runs. Requirements themselves are not
relations after solving; use their `solution` relations. Outputs and `mica
query` read the run's snapshot of its input tables (`inputs.db`), not the input
database as it is now. `--jsonl` prints one object per row; `--csv` a single table.

### What-ifs

A what-if is another run: put the change in its own file, add it to the model
with a profile, and compare with the original run.

```mica
// src/what_if.mica: at most 9 widgets on machine A (the quick reference's model).
module what_if {
    use plan::make;
    require fewerWidgetsOnA { exists u { make("widget", "A", u) and u <= 9.0 } }
}
```

The file is a root file beside the model: its declarations are top-level, and
it names the model's (`plan::make`). Its requirement is
`what_if::fewerWidgetsOnA`, with no keys and so exactly one instance; a what-if objective is selected like any other, e.g.
`.objective = "what_if::cost"` in its profile.

```zig
// mica.zon
.profiles = .{ .{ .name = "what_if", .include = .{"src/what_if.mica"} } },
```

```sh
mica build run --profile what_if
mica query --baseline <original-run-id> solution::domainChange
mica query --run <original-run-id> model::plan::totalHours
```

#### Changing relations

A what-if changes the model's relations with `insert`, `remove` and `update`
declarations, named after the relation they change:

```mica
// src/what_if.mica: machine B is down, gizmo demand drops to 1, and every
// demand of more than 5 grows by 10% (the quick reference's model).
module what_if {
    use source::{demand, machine, recipe};

    remove machine(m, _) { m = "B" }
    remove recipe(_, m, _) { m = "B" }
    update demand(p, q) { p = "gizmo" and q = 1.0 }
    update demand(p, q) { exists old { demand(p, old) and old > 5.0 and q = 1.1 * old } }
}
```

- `update` replaces rows of a relation with a key (see *Keys*): its head
  lists the relation's columns, key columns pick the row, `_` keeps a
  column's value (`..` keeps the columns it stands for:
  `update route(w, s, .., cap)` changes only `cap`), and the body gives the
  others. It only replaces rows the
  relation has; it never adds one. Two updates giving a key different rows
  fail the run like any duplicate key.
- `remove` removes the rows of the relation its body matches, and `insert`
  adds rows. To replace a row of a relation without a key, remove it and
  insert the new one.
- A `remove` or `update` that matches no row of its relation changes nothing
  (a misspelled key, usually): a run warns at the declaration.
- The changed relation becomes `(rows \ removed \ updated) ∪ updates ∪
  inserts`, and every reference to it, in the model too, sees the change.
- The body of a change reads the relation it changes unchanged, so changes
  may be relative to the current rows (`old` above). It may read any other
  relation, aggregates included, and sees other changed relations with their
  changes, but not what is computed from the relation it changes, nor
  decisions. Nothing can call a change.
- The name is resolved like a call: a qualified name or one brought in by `use`.
  Columns and types come from that relation: heads need no types, and `_` in
  a `remove` or `update` head matches any value.
- A change applies after the relation's fixed point: its own rules read it
  unchanged, every other declaration reads it changed. So changing a derived
  relation changes what reads it, but not how it is computed: removing
  `reach(1, 3)` from a transitive closure keeps `reach(1, 4)`, and inserting
  `reach(9, 1)` does not add `reach(9, 2)`. To have a change flow through a
  computation, change the relation it is computed from (`edge`). A change to
  a recursive relation gets a warning saying so.
- Decisions, requirements, objectives and outputs cannot change.
- Several declarations, in one file or several, may change the same relation;
  all of them apply.
- An expression for `mica query` may declare them too: it then evaluates the
  saved model over the changed relations, with the decisions at the values the
  run saved.

To replace whole input files instead, a profile that sets `.external.csv` (or
`.external.duckdb`) to other files replaces that list, and the model reads them
unchanged. `--baseline` fills `solution::domainChange` with the decision
columns, requirement instances, and objectives added or removed since the
baseline, matched by kind, qualified name, typed keys, and decision column, not
by run-local IDs. A renamed declaration is reported as removed and added. This
compares membership, not coefficients.

### Structure and assignment checks

`disconnected` lists decision columns with no constraint path to the selected
objective (algebraic, not a proof of causal influence), which includes those
in no comparison and no objective; for feasibility models it lists the
columns in no comparison; `constant` lists comparisons without
decisions; `emptyRequirement` lists requirement instances without comparisons.
These are structural facts, not modelling errors, and are available on
infeasible runs.

The overview `mica query` prints is the place to confirm that a requirement
has the instances you expect: its count per declaration is the number of
distinct key bindings the requirement's selecting part selects. A false entry of `constant` is a false
instance, for example one whose body reads a data row that does not exist.

`solution::checks` recomputes a saved assignment: decision values outside their
bounds, non-integral, or missing (`decisions`, detailed in
`solution::invalidDecision`), violated requirement instances
(`requirements`), and a recomputed selected objective that differs from the
saved one (`objective`). A requirement instance is binding if any of its
comparisons is binding; violations take precedence.

### Solver results and sensitivity

`solution::status` is the solver status; a feasible incumbent after a limit is
distinguished from solver-reported optimality within tolerances.
`solution::metric` has the best bound, relative MIP gap (a fraction), solver
time (excluding compilation, grounding, and saving), grounding time, and
iteration and node counts, only those available. Optimal continuous-LP runs also save shadow prices
per comparison and reduced costs per decision, with HiGHS's minimize/maximize
sign convention. Shadow prices refer to normalized row bounds, not arbitrary
source-data changes; they are local sensitivities, and allowable ranges are not
computed. Integer and mixed-integer solves have no duals.

### Infeasibility diagnosis

When a solve is infeasible, `mica build run` diagnoses it once and saves the result; only
cheap, bounded steps run:

1. **Constant contradictions**: comparisons without decisions that are false,
   and instances whose body reads a data row or a decision key that does not
   exist. The run already warns about these while grounding.
2. **Bound propagation**: decision bounds are propagated through requirements,
   rounding integer and binary decisions, and each reduction is reported against
   its named requirement, e.g. a binary forced to 0 because its coefficient
   exceeds the row's limit. Milliseconds even on large models.
3. **LP certificate**: if propagation proves nothing, one solve of the LP
   relaxation (up to 10 s) yields a Farkas certificate: weights for
   comparisons whose weighted sum is a contradiction. The diagnosis sums it
   per declaration, e.g. "`demand` [lower]: 2000 instances, bounds sum to 2000,
   needed at least; `supply` [upper]: 100 instances, bounds sum to 1000,
   allowed at most", which usually points straight at the data to check.
   `solution::certificate` lists every comparison and weight. The certificate
   is a proof, not necessarily a minimal conflict.

If the LP relaxation is feasible, only integrality makes the model infeasible;
the diagnosis says so and stops. `solution::<requirement>::inConflict` holds the
instances found by whichever step succeeded, and `solution::diagnosis` renders
the derivation, source excerpts, and next steps.

A certificate can be large. `mica query solution::iis` reduces the LP
relaxation's conflict to an irreducible subset on request; it re-solves the LP
per candidate and stops after 10 s with the subset found so far, which is then
not necessarily irreducible.

Finding a repair is a modelling decision, so it is not automatic: soften the
requirements that may give (next section) and run the softened model as a
what-if.

### Soft requirements

A requirement becomes soft with a nonnegative slack decision that absorbs the
violation and is penalized in the objective. Copy the model and change the
requirement, here `meetDemand` in the complete model of the quick reference
(`mica docs`), inside its `plan` module:

```mica
var unmet(p: string) -> (units: continuous) { p in demand and units >= 0.0 }
require meetDemand {
    forall p in demand {
        sum { make[p, m] for m } + unmet[p] >= demand[p]
    }
}
def hours(t: f64) {
    t = sum { recipe[p, m] * make[p, m] for p, m }
}
def shortfall(t: f64) { t = sum { unmet[p] for p } }
minimize hoursWithShortfall { hours + 1000.0 * shortfall }
```

The softened model replaces the objective `totalHours`, because an objective
cannot be called; `hours` computes the same sum as a relation. The weight (here
1000 per unit) says how much worse a unit of unmet demand is than an hour of
machine time; soften several requirements with different weights to
rank what may give. `mica query model::plan::unmet` then shows how far
each instance falls short, and `--baseline` compares the softened run's
instances with the original.
