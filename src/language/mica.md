# Mica language reference

A Mica model describes sets of rows called **relations**. Use `define` for
rows you know or can derive and `choose` for values the solver must find.
Both give you relations. You can use the same notation to look up a price,
constrain a quantity and report the quantity the solver chose.

## The building blocks

Consider a table of prices, one per item. A **binding** assigns values to
names, for example `i = 2`. Three building blocks let you describe which
bindings to consider and what to compute for each one.

| Building block | Example | Where it goes |
|---|---|---|
| **Domain**: a finite set of rows | `item`, `0..3`, `{ i for i in item where price[i] > 5 }` | After `in` |
| **Binder**: introduces local names | `i in item where price[i] > 5` | After `for`, `exists` or `forall` |
| **Expression**: computes a value or tests a condition | `price[i] * 2`, `price[i] > 5 and i in item` | In definitions, function arguments, filters, constraints and output fields |

We call an expression used for its value a **term** and one used as a
condition a **formula**. The same expression can do both.

`(i, v) in price` is **membership**: a formula matching a whole row. `price[i]`
is a **read**: a term giving the value for a key. `i in price` uses only
the keys. The same `in` introduces a name in `forall i in price { ... }`
and tests an existing expression in `i + 1 in price`. A **function call**
such as `std::math::round(price[i])` computes a value from its arguments.
Only functions take parentheses in expressions. Name a condition with
`define ready -> bool { 1 in item }` and use it as `ready`.

Declarations put those pieces together:

| To ... | Use | What goes inside |
|---|---|---|
| Name something locally | `let` | A term, formula or domain; at module scope, a constant term only |
| Describe known rows | `define` | Literal rows, a formula, or a term for an unnamed result |
| Compute a scalar from caller-supplied inputs | `function` | A term, or a guarded assignment to a named result |
| Introduce unknown values | `choose` | Optional formula restricting keys, bounds or candidates |
| Constrain a solution | `require` | Formula involving decisions |
| Check data or a result | `expect` | Formula that should hold without constraining the solver |
| Rank solutions | `minimize`, `maximize` | One numeric term |
| Report results | `output` | Optional `for` binder and named terms |

### A complete first model

`mica version` prints the Mica version and short Git commit (`unknown` for
builds without Git metadata). Run `mica init`, then replace `src/model.mica` with:

```mica
use std::sum;

define item { 0..3 }
choose amount(k in item) -> (value: integer) { value >= 2 }

minimize total { sum { amount[k] for k } }

output amounts { for k in item { k, value: amount[k] } }
```

```sh
mica check    # validate the project without solving it
mica run      # solve, print outputs and save the run
```

`0..3` gives `item` the rows 0, 1 and 2. The head `k in item` asks for
one integer per item. The formula `value >= 2` bounds each integer.
`sum` comes from the standard library; its `for k` takes the keys from
`amount[k]`. Minimizing the sum gives 6. The output binds `k` again,
this time to print three rows with columns `k` and `value`, each value 2.

Use `mica query amounts` to print the saved rows or `mica explain 'amount[1]'`
to inspect one decision. Passing a file to `mica run model.mica` instead
ignores project settings and saves nothing. `mica docs` prints the quick
reference; `mica docs --full` prints this guide.

In the playground, select **First model** and press **Run** (Ctrl+Enter).
The browser runs one file with HiGHS. Edit a bound and run it again to see
the output and log change. Use a local project for external files, saved
runs, `query` and `explain`. **Share** puts the model text in the link.

## Relations and definitions

### Literal rows

Separate rows with semicolons. Parentheses group columns of a row. A
range `lo..hi` includes `lo` and excludes `hi`; the endpoints are integer
literals. A head names and types the columns (`i64` for whole numbers,
`f64` for real numbers, `string` for text and `bool` for truth values):

```mica
define item { 1; 2; 3 }
define price(i: i64) -> (cost: i64) { (1, 5); (2, 8) }
define expensive(i: i64) { i in item and price[i] > 5 }
define doubled(i: i64) -> i64 { price[i] * 2 }
define premium(i: i64) -> (v: i64) { (i, v) in price and v > 5 }
define ready -> bool { _ in expensive }
expect check { ready and 2 in expensive and doubled[1] = 10 and not 3 in expensive }
```

Rows have the same number and types of columns. Without a head, columns
are positional (`k0`, `k1`, ... in queries); `5` gives integer data and
`5.0` real data, regardless of later uses. Give an empty table a typed
head, e.g. `define closed(i: i64) { }`. Additional definitions contribute
a union: `define item { 4 }` adds a row. Identical rows count once.

### Keys

The **head** is the part before the braces. Choose it by how you want to
use the relation:

| Head | Body besides literal rows | How to use it |
|---|---|---|
| `define expensive(i: i64)` | Formula selecting rows | `i in expensive` |
| `define ready -> bool` | Boolean expression | `ready` |
| `define doubled(i: i64) -> i64` | Term computing one result | `doubled[i]` |
| `define price(i: i64) -> (cost: i64)` | Formula binding the named result | `price[i]` or `(i, cost) in price` |
| `define fee -> f64` | Term with no keys | `fee` |

`->` promises **at most one** result row per distinct combination of
the columns before it, the key. Two different results for the same key
fail the run even if nothing reads them. A scalar has the empty key, so
it too may be absent. A set without `->` has no lookup by a prefix of its
columns. A unary set is still a set, not a scalar.

### Reading a value

Supply all key columns in brackets. With several result columns, select
one by name, name the record or unpack the results in order:

```mica
let multiplier = 3.0;
define route(w: string, s: string) -> (cost: f64, capacity: f64) {
    ("A", "X", 2.5, 4.0);
    ("B", "X", 1.0, 8.0)
}
define charge(w: string, s: string) -> f64 {
    let (cost, capacity) = route[w, s];
    cost * capacity * multiplier
}
output charges {
    for (w, s) in route {
        let r = route[w, s];
        warehouse: w, s, price: r.cost, total: charge[w, s],
    }
}
```

`let` gives a name to a value. In `charge` it names both results at once;
in `charges` it names the record. `route[w, s].cost` selects just the cost.
The test `(w, s, cost, capacity) in route` matches all four columns. Use
`(w, s) in route` for the keys alone. To match any route from `w`, write
`(w, _, _, _) in route`. Each `_` ignores one argument independently and is
local to that test. It is not a term or a name you can bind.

### Exact key domains

In a `define` or `choose` head, `i: i64` constrains the type of `i`.
The rows or body must supply its values. This holds even for an entity
type: `p: Product` doesn't enumerate products. By contrast, `p in Product`
in a keyed head supplies the keys and requires **exactly one** result
for each, with no extras.

```mica
define product { "tea"; "coffee" }
define price(p in product) -> f64 { ("tea", 2.0); ("coffee", 3.0) }
define route { ("north", "A"); ("south", "B") }
define shippingCost((w, s) in route) -> f64 { 5.0 }
define demand(p in product, d in 1..4) -> i64 { 10 * d }
choose production(p in product) -> (x: continuous) { x >= 0.0 }
```

`price` has the same obligations as a `p: string` definition with two
expectations: `forall p in product { p in price }` (`price::complete`)
and `forall p in price { p in product }` (`price::withinDomain`).
An unexpected input row fails the check rather than disappearing.
An ordinary typed head allows missing keys. The compiler skips checks
it can prove redundant, for example when every key gets a constant.

The domain supplies keys the body leaves free. A tuple ranges over
existing combinations, so `shippingCost` has two rows. Separate binders
form a Cartesian product, so `demand` has six. Use `in` for every key
in an exact head. The same rules apply to `choose`: missing bound data
that drops a decision fails the check before solving. With default
bounds, `choose selected(p in product) -> binary;` suffices.

## Domains and binders

A domain can be a relation, a range, or a comprehension that builds a
set of rows. A set supplies all its columns. A keyed definition, decision or entity
supplies either its keys or a full row, depending on the number of names.
For example, `(i, v) in price` binds both the key and the price.

| Binder | Meaning |
|---|---|
| `i in item` | Each item |
| `(w, s) in route` | Each existing pair |
| `w in warehouse, s in store` | Every combination |
| `i in item where price[i] > 5` | Items passing a filter |
| `i, v where (i, v) in price and v > 5` | Bind both columns and filter |
| `i` | Infer values from the surrounding construct where allowed |

Binders declare **names**, never expressions. An exact head uses only
`in` bindings. Inside a formula the left side of `in` may instead contain
terms, e.g. `(w, 3) in route`.

| Construct | Where the names get their values |
|---|---|
| `forall i in item { P }` | `in` or `where` must supply the domain before testing `P` |
| `exists i { P }` | The body can also supply values |
| `std::sum { price[i] for i }` | Reads in the contribution can supply keys |
| `{ price[i] for i }` | Reads in the projected terms can supply keys |
| `output prices { for i in item { i } }` | Use `in` or `where` to select rows; the fields label the result |

Names are local to their binder. A head declares its columns for the
whole body. A `for` in an aggregate or comprehension also scopes over
the terms and local bindings *before* it. Nested scopes can use outer
names but cannot redeclare them. Sibling scopes can reuse names.

Every variable you enumerate needs a finite source. Positive membership,
a read or equality to a known value can provide one.
`i > 0`, `not i in closed` and `price[i] orelse 0` cannot: each could hold
or produce a value for arbitrarily many keys.

## Expressions

### Building terms

Start with a literal, variable, constant or read. Combine terms with
arithmetic, `as` conversions, field selection, `if`, defaults and
aggregates. Call scalar functions with parentheses: `std::math::sqrt(x)`
is a term, while `root = std::math::sqrt(x)` binds the result in a formula.

### Functions and relations

A `function` computes at most one scalar from typed inputs supplied by
the caller. Use `define` instead when you need a set of rows you can
iterate over. A definition must supply its own finite range of keys.

```mica
entity Product(id: string) { price: f64 }
define Product { ("tea", 12.0); ("coffee", 8.0) }

// The field read supplies products; the comparison keeps only tea.
define premium(p: Product) { p.price >= 10.0 }

// The caller supplies p. Only premium products get a discount.
function discount(p: Product) -> (v: f64) {
    p in premium and v = 2.0
}
function net(price: f64, saving: f64) -> f64 {
    std::math::max(0.0, price - saving)
}

// The domain supplies every product, including those without a discount.
define offer(p in Product) -> f64 { net(p.price, discount(p) orelse 0.0) }
output offers { for p in offer { p, original: p.price, final: offer[p], discounted: p in premium } }
```

`net` returns the value of its body. `discount` names its result so it
can guard the assignment `v = 2.0`. Tea costs 10.0 after the discount.
For coffee the guard fails, so `orelse 0.0` supplies zero and coffee
still costs 8.0. A missing lookup can also leave a function without a
value. `orelse` doesn't catch arithmetic or conversion errors.

Call a function with parentheses, even with no inputs:
`function fee() -> f64 { 2.0 }` is called as `fee()`.
Bind a result with `v = net(12.0, 2.0)`.
Calls expand in place and may nest, but cannot recurse. Even a function
that reads a finite table cannot enumerate its inputs. Use `for p in offer`
to visit the keys and `offer[p]` to read the result.

### Conditional expressions

`if condition { a } else { b }` takes a formula and two terms of compatible
types. Only the selected branch supplies a value or reports an error for
that binding. A missing value in that branch doesn't select the other one.
Use `if n = 0 { 0 } else { 12 / n }` to guard division. When constructing
the optimization problem, the condition must be known before solving.

### Combining formulas

```mica
define worker { 1; 2; 3 }
// (w, task)
define eligible {
    (1, 101);
    (2, 101);
    (3, 102)
}
define available(w: i64, task: i64) {
    w in worker and (w, task) in eligible
}
define eligibleWorker(w: i64) {
    exists task { (w, task) in eligible }
}
define idle(w: i64) { w in worker and not (w, _) in eligible }
```

- `and` joins on shared variables. Independent variables form a Cartesian
  product. Conditions can be reordered: `=` states equality, not assignment.
- `or` takes the union of matches. `a implies b` means `not a or b`.
- `not` tests absence. Bind its free variables outside it. `not (w, _) in eligible`
  means there is no task for `w`, because the wildcard belongs to the membership test.
- `exists` looks for at least one match, hiding its local variables.
  Mix ranged and inferred bindings: `exists w in worker, t { (w, t) in eligible }`.
  Tuple membership accepts wildcards: `(w, _) in eligible`.
  `forall` checks every binding. On an empty domain `exists` is false
  and `forall` true.

`forall i in item { price[i] > 0 }` fails for an item without a price.
`forall i in price { price[i] > 0 }` checks only priced items. Moving a
condition from the body into `where` changes what you are checking.

### Boolean conditions

A `bool` value in a condition means `value = true`. For example, `where
p.active` selects products whose `active` field is true. A missing read
doesn't satisfy the condition, so `not active[i]` includes missing rows
while `active[i] = false` requires an explicit `false`.

Comparisons, membership, quantifiers and logical expressions also produce
Boolean values. For each input binding the result is `true` if the condition
matches and `false` otherwise. A plain read still returns no value if missing.

```mica
define item { 1; 2; 3 }
define active(i: i64) -> bool { (1, true); (2, false) }
define selected(i: i64) { i in item and active[i] }          // 1
define excluded(i: i64) { i in item and not active[i] }      // 2, 3
define disabled(i: i64) { i in item and active[i] = false }  // 2
define enabled(i in item) -> bool { active[i] = true }
function positive(x: i64) -> bool { x > 0 }
output flags { for i in item { i, enabled: enabled[i], selected: i in selected, valid: positive(i) } }
```

`i in selected` can enumerate `i` in a rule. To compute a Boolean for
each item, supply the domain separately, as in `enabled` above. Group
nested comparisons: `b = (i in selected)`. Before solving, only data can
produce a Boolean value. Write conditions on decisions directly in
`require`, or name them there with `let`. Outputs can test solved values.

### Defaults for missing rows

A read joins the comparison or membership test that uses it. `price[i] > 5` means
`exists v { (i, v) in price and v > 5 }`. Without a row, that comparison
fails and its negation holds. `price[i] <= 5` still needs a row.

The same rule applies to Boolean reads. If `flag[i]` is missing, both
`flag[i] = true` and `flag[i] = false` are false, while `not flag[i]` is
true. Use `flag[i] orelse false` to supply a Boolean value for that row.

Use `fee orelse 0.0` for a scalar or `cost[k] orelse 0.0` for a keyed read.
Group arithmetic after `orelse`: `(cost[k] orelse 2) * 3` triples either
value; `cost[k] orelse (2 * 3)` uses 6 only for missing rows. The ungrouped
`cost[k] orelse 2 * 3` is an error. In `f(fee orelse 0.0)` the function receives the defaulted value.

The default applies only where the row is absent. A missing argument
also makes a read absent: `num[raw[k]] orelse 1.0` covers either missing
row. In `cost[k] orelse
backup[k]`, `backup` needs no row for keys already in `cost`. If neither
has a row, the result is absent. Likewise, an aggregate default applies
only to empty groups. An error computing the original value is still an
error. A separate `define` has its own domain and checks, even if a branch
reads only some of its rows.

To keep every site even when a cost is missing, bind the site first and
supply a default for its keyed read:

```mica
define site { "a"; "b"; "c" }
define fixedRaw(s: string) -> f64 { ("a", 10.0); ("c", 3.0) }
define fixed(s in site) -> f64 { fixedRaw[s] orelse 0.0 }
```

For an unkeyed set of pairs, use `(s, c) in costs or (not (s, _) in costs and c = 0.0)`
with `s` bound outside the disjunction.

## Naming things with `let`

`let` introduces an immutable name. At module scope it is a compile-time
scalar constant built from literals, arithmetic, scalar casts and other
constants. Inside a block it can also bind data or decision expressions.
Bindings end in `;` and cannot shadow an enclosing variable. The final
expression has no semicolon. When `let` names a literal without a type,
each use takes its type from context, just as if you wrote the literal
there. This works at module scope and inside a block. An annotation fixes
the type for every use. Computed expressions have one type: a module
constant is evaluated at declaration, while a local expression can take
its type from its uses.

```mica
let size = 2;
define countItems -> u32 { size }
define price -> f64 { size * 1.5 }
function twice(n: u8) -> u8 { n + n }
expect check {
    let n = 2;
    twice(n) = 4 and n * price = 6 and countItems = size
}
```

```mica
entity Machine(id: u32);
define Machine { 1; 2 }
function capacity(m: Machine) -> f64 { if m = 1 { 10 } else { 20 } }
define half -> f64 {
    let first = 1;
    let scale = 1 / 2;
    capacity(first) * scale
}
expect check { half = 5 }
```

Here `first` is a `Machine` key and `scale` uses `f64` division. Without
a context that selects a type, an integer literal defaults to `i64`.

An entity annotation gives a literal its key type immediately, so you can
read fields without a cast. An unknown literal key can trigger a warning.
Use `as Machine` in a rule for a checked conversion that fails on an unknown
key. In a literal row, `"test"` and `"test" as Machine`
both work when the column is declared `Machine`:

```mica
entity Machine(id: string) { hours: f64 }
define Machine { ("test", 8); ("idle", 0) }
define active(m: Machine, hours: f64) { ("test" as Machine, 8) }
define shift -> f64 {
    let x: Machine = "test";
    x.hours
}
expect check { shift = 8 and ("test", 8) in active }
```

Put local bindings at the start of a rule, decision, objective, requirement,
expectation, quantifier body or `if` branch, or before the terms of an
aggregate, comprehension or output projection. Its reads apply where the name is
used, just as if you had written the expression there. An unused local
is type-checked but does not filter rows or cause runtime errors.

```mica
define item { 1; 2 }
define regular(i: i64) -> i64 { (1, 10) }
define special(i: i64) -> i64 { (2, 7) }
define price(i in item) -> i64 {
    let normal = regular[i];
    let sale = special[i];
    if i = 2 { sale } else { normal }
}
```

Item 1 needs only `regular[1]`, and item 2 needs only `special[2]`.
`sale orelse normal` would also work here: the default attaches to the
lookup named by `sale`. To require a row regardless of which branch uses
its value, put the membership test in the surrounding condition.

A computed local can also take a default: `let x = price[i] * 2; x orelse 0`.
Chain conditions with `if a { 1 } else if b { 2 } else { 3 }`.
You can select a named result even when it is the only one (`price[i].v`).
To reuse a whole row, declare the result fields and forward a read in
the same order:

```mica
define raw(i: i64) -> (cost: i64, qty: i64) { (2, 3, 4) }
define offer(i in 1..2) -> (cost: i64, qty: i64) { raw[i + 1] }
output quote { cost: offer[1].cost, qty: offer[1].qty }
```

### Local formulas

Use the name without parentheses. Its variables must be in scope at the
`let`. When used as a condition, the expression can
bind those variables to rows when used, just as it would inline.

```mica
define edge { (1, 2); (2, 3); (4, 5) }
define twoSteps(x: i64, z: i64) {
    exists y {
        let first = (x, y) in edge;
        let second = (y, z) in edge;
        first and second
    }
}
expect connected { (1, 3) in twoSteps and not (1, 5) in twoSteps }
```

Both formulas use the same `y`. A variable quantified *inside* a formula
is private to it. To pass different arguments at each use, use `define`.
With `x` and `y` bound, `first` also works as a Boolean value.

### Local domains

`let name = { expressions for bindings };` names a **set of rows**.
Comprehensions and aggregates use the same `for` rules. Reads in the
expressions can range the variables, `in` states a domain, and `where`
can range or filter them. Every variable needs a finite range: `{ p for p }`
has none. Local `let` bindings can use the `for` variables and enclosing
bindings, and can be used in the projection and `where` filter.
The expressions before `for`
give the columns, in order. A missing projected value produces no row;
equal rows appear only once. Use `in` for binding or membership:
`p in available` or `(p, n) in rows`. You can put the comprehension
directly after `in`. You can also name a range (`let days = 1..8;`)
or a relation's domain (`let products = Product;`). A bare scalar still
names its value. Domains take a single untyped name.

```mica
define price(p: i64) -> i64 { (1, 5); (2, 5); (3, 2) }
define distinctPrices -> u64 {
    let prices = { price[p] for p };
    std::count { for n in prices }
}
define expensiveTotal -> i64 {
    let rows = {
        let cost = price[p];
        let expensive = cost > 3;
        p, cost for p where expensive
    };
    std::sum { n for (product, n) in rows }
}
expect prices { distinctPrices = 2 and expensiveTotal = 10 }
```

`prices` contains 5 and 2. `rows` keeps the product key, so both prices
of 5 contribute to `expensiveTotal`. A comprehension projects a set;
an aggregate reduces contributions. This matters for missing rows too:
`{ price[i] for i in item }` omits missing prices, whereas a sum over
`i in item` requires a contribution for each item.

## Aggregates

An aggregate is a term. Import it in each file (`use std::{sum, count};`)
or qualify it (`std::sum`). Read `sum { value for bindings }` as one
contribution per distinct binding, then a sum within each group.

| Aggregate | Result |
|---|---|
| `sum { value for ... }` | Sum; same numeric type as value |
| `count { for ... }` | Number of assignments; `u64` |
| `min { value for ... }` | Minimum; same numeric type |
| `max { value for ... }` | Maximum; same numeric type |
| `avg { value for ... }` | Average; `f64` |

`sum` and `count` give zero for an empty group and take no default.
Other aggregates require `orelse` **after** the braces for empty groups.
See *Statistics* for `argmin`, `argmax`, `median`, `quantile`, `stddev`
and `stringAgg`.

### Inferred and explicit contributions

Think of the aggregate as defining a keyed relation of contributions and
then reducing it. Within each group the `for` variables are its keys; the
expression supplies the value. If `in` or `where` ranges every `for`
variable, the resulting domain is exact, just like `in` in a `define` head.
Every binding that passes the filter must yield a contribution. A run
reports missing bindings with a count and an example key:

```mica
use std::sum;

define item { 1; 2; 3 }
define cost(k: i64) -> (c: f64) { (1, 5.0); (2, 4.0) }
define total -> (t: f64) { t = sum { cost[k] orelse 0.0 for k in item } }
define priced(t: f64) { t = sum { cost[k] for k } }
```

Without `orelse`, `total` fails the run: `cost` has no row for item 3. Say
what the missing row is worth (`total` is 9 with 3 counting 0), or leave the
domain out so the rows the value reads range it (`priced`, also 9). A read
in the `where` filter is a condition, not a contribution: a missing row
there only fails the condition.

The check is on the whole contribution. For example, in
`sum { if k = 3 { extra[k] } else { cost[k] } for k in item }`,
only item 3 needs a row in `extra`, and only the other items need a row
in `cost`. Two bindings needing the same missing row are two missing
contributions. Several missing reads for one binding count once.

### What counts as one contribution?

```mica
use std::{count, sum};

// (item, cost)
define price {
    (1, 5);
    (2, 5);
    (3, 8)
}
define total(t: i64) {
    t = sum { cost for item, cost where (item, cost) in price }
}
define itemCount(n: u64) {
    n = count { for item where (item, _) in price }
}
```

The total is 18: items 1 and 2 cost the same, but they are different
assignments of `item, cost`. To add each distinct cost once, leave the item
out: `sum { cost for cost where (_, cost) in price }` is 13.

When reading a decision, keep its keys visible as constants, outer names
or `for` variables. Use `sum { usage[i] for i }` or
`sum { x for i, x where (i, x) in usage }`. Hiding `i` in `(_, x) in usage`
would leave an unknown value to distinguish contributions.

### Groups and nested aggregates

Names from outside the aggregate identify groups. Bind them outside
with an entity, a relation's keys or a full row. That way even a group
with no matching contributions gets a result.

```mica
use std::{min, sum};

define price { (1, 5); (2, 5); (3, 8) }
// (item, tag)
define tag {
    (1, "a");
    (3, "a");
    (2, "b")
}
define tags(g: string) { g = "a" or g = "b" or g = "c" }
define cheapest(g: string, c: i64) {
    g in tags and c = min { cost for item, cost where (item, g) in tag and (item, cost) in price } orelse 0
}
define total(g: string, t: i64) {
    g in tags and t = sum { cost for item, cost where (item, g) in tag and (item, cost) in price }
}
```

`cheapest` is 5 for `a` and `b`, and 0 for `c`, which has no items; `total`
is 13, 5 and 0. In `min { cap[s] orelse 0 for s in site } orelse 0`,
the inner default covers a missing capacity and the outer one an empty
group. An error such as division by zero
still fails the run.

With the data above, `(_, g) in tag and t = sum { ... }` is an error:
`(_, g) in tag` gives `g` only the tags some row happens to have, so a tag
without items would have no total rather than 0, and a filter added to the
sum later would leave stale groups behind. Name the domain instead
(`g in tags`). A relation that marks its keys
(`define tag(item: i64) -> (g: string)`) can be ranged by them with the other
columns open: `(item, _) in tag` is no projection.

Aggregates can appear in `if`, `where`, quantified formulas and other
aggregates. Each inner aggregate sees the outer binding:

```mica
define days { 1; 2; 3 }
define remaining -> i64 {
    let work = { d for d in days where d > 1 };
    std::sum { std::sum { j for j in work where j > i } for i in work }
}
expect lastDay { remaining = 3 }
expect ordered {
    forall i in days {
        i = 3 or not std::count { for j in days where j > i } = 0
    }
}
```

The inner sums for days 2 and 3 are 3 and 0. A total out of range
(integer overflow, a non-finite float) has no
value, so its group has no row.

## Entities

An entity declares a keyed relation and gives its keys a distinct type.
Use one when mixing up two identifiers would be a mistake.

```mica
module source {
    entity Plant(id: string) { region: string, capacity: f64 }
    entity Store(id: string) { demand: f64 }

    define Plant { ("north", "hh", 120.0); ("south", "by", 90.0) }
    define Store { ("berlin", 70.0); ("hamburg", 50.0) }
    define route(p: Plant, s: Store) -> (cost: f64) {
        ("north", "berlin", 4.0);
        ("south", "hamburg", 3.0)
    }
}
```

- `Plant` has columns `id`, `region` and `capacity`. Supply rows with
  `define Plant { ... }` or `define Plant(id, region, capacity) { @"csv://plants"(id, region, capacity) }`.
  The declaration supplies the types. Without rows the entity is empty.
- `p: Plant` in a head constrains `p` to be a plant key. Like `p: u64`,
  it supplies no values. In `define big(p: Plant) { p.capacity > 100.0 }`
  the field read supplies the keys and the comparison selects a subset.
  Use `p in Plant` in a keyed head to supply all plant keys and require
  full coverage, e.g. `define fee(p in Plant) -> f64 { 5.0 }`. `Plant` and
  `Store` are distinct even though both use strings.
- `p.id` gives the underlying key; `p.capacity` reads the row. The key
  type must be known at the dot, for example from a head or `in` binder.
  Chain fields through keys (`s.plant.region`). Read a separate relation
  keyed by a plant with brackets (`load[p]`).
- Entity columns in literal or external data must contain real keys.
  `s as Plant` checks a conversion and fails the run for unknown keys.
  To filter instead, use `s in Plant`. `p as string` recovers the scalar.
  A literal used to match an unknown key matches nothing and can produce
  a warning.

Put row checks after the fields. Each field is in scope, and failures
identify the entity and key:

```mica
entity Machine(id: string) {
    cpu: f64,
    memory: f64,
    expect positiveCpu { cpu > 0.0 }
    expect enoughMemory { memory >= cpu }
}
```

### Composite keys

An entity may have several key fields, listed one after another. A key is
then the tuple of their values, and a variable of the entity is one key:

```mica
module shop {
    entity Order(id: string) { due: f64 }
    entity Op(order: Order, step: i64) { hours: f64 }

    define Order { ("A17", 6.0) }
    define Op { ("A17", 1, 3.0); ("A17", 2, 1.5) }
    define next(j: Op) -> (n: Op) { j in Op and n in Op and n.order = j.order and n.step = j.step + 1 }
    define first(j: Op) { j in Op and not exists i in Op { i < j and i.order = j.order } }
    define ends(j: Op, at: f64) { exists n in Op { (j, n) in next and at = j.hours + n.hours } }
}
```

- `j: Op` in a head is one parameter of two columns, `j.order` and
  `j.step` (the names outputs show). Rows and external data give them one
  by one: a row of `next` has four values.
- A variable holds a key when its head states its type (`j: Op`) or
  `in` ranges it over keys of `Op`:
  `forall j in Op`, `exists (i, k) in pair`, `for j in next`. A bare
  aggregate binder can also infer a composite key from a keyed read
  in its value, as in `sum { cost[j] for j }`. Otherwise a variable is one value, and passing it where a
  key belongs is an arity error.
- A key passes whole: `start[j]`, `(j, n) in next`, `j in next`. In
  `(j, _) in next`, `_` stands for the second whole key. A key of another
  entity in its place is a type error.
- With a two-part key and one result, `start[o, s]` reads the value and
  `(o, s) in start` tests the key. `(_, s) in start` matches any first
  part. To match a result, write `(_, _, v) in start` or use an explicit
  whole key, `(j, v) in start`. When the two forms have the same number
  of arguments, the individual key parts take precedence.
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

### Example: computing a value per entity

The module constant sets a multiplier. `factor` computes a value per
product; the aggregate names each adjusted price locally. The total is
`2 * 12 + 4 = 28`.

```mica
use std::sum;
let scale: f64 = 2;
entity Product(id: string) { price: f64 }
define Product { ("A", 12.0); ("B", 4.0) }
function factor(p: Product) -> f64 {
    if p.price > 10 { scale } else { 1 }
}
define total -> f64 {
    sum {
        let adjusted = factor(p) * p.price;
        adjusted for p in Product
    }
}
output summary { total }
```

## Decisions

`choose` has the same key conventions as `define`. The difference is
who supplies the result: a definition derives it, while a decision gives
the solver a choice. Omit the body with `;` when the head suffices.
Name the result to refer to it in the body, which is a formula even
when there is just one result.

### Numeric decisions

```mica
// (w, s)
define route {
    (1, 101);
    (1, 102);
    (2, 101)
}
choose used(w: i64,s: i64) -> (selected: binary) { (w,s) in route }
choose shipment(w: i64,s: i64) -> (pallets: integer) { (w,s) in route and pallets >= 0 }
choose makespan -> (time: continuous) { time >= 0.0 }
```

- `binary`: integer-valued 0 or 1; arithmetic type `f64`.
- `integer`: integer-valued, free lower/upper bounds unless constrained; type `f64`.
- `continuous`: real-valued, free lower/upper bounds unless constrained; type `f64`.

Numeric decisions are real-valued in arithmetic, so binary, integer, and continuous
decisions can appear together with real coefficients. Integrality is a solver
property of each variable. Integer-typed data still requires an explicit
conversion when combined with decisions: `(cap as f64) * x[k]` (see
*Converting values*).

There is one variable per declaration, distinct key tuple, and decision-column
ordinal. A declaration can have several decision columns:

```mica
define worker { 1; 2 }
choose staffing(w: i64) -> (overtime: integer, enabled: binary) { w in worker and overtime >= 0 }
```

### Variable bounds

Give individual variables bounds directly in `choose`. The solver gets
variable bounds rather than extra constraint rows. Use `require` to relate
decisions or limit a sum. Here `routeCapacity` maps a pair of strings
to an `f64`:

```mica
choose shipment(w: string, s: string) -> (pallets: integer) {
    (w, s) in routeCapacity and pallets >= 1 and pallets <= routeCapacity[w, s]
}
choose makespan -> (time: continuous) { time >= 0.0 }
choose fixed -> (value: integer) { value = 3 }
```

Either side may name the decision; the other must be a numeric data expression.
Bounds may be joined with `and` and nested in `exists`, but not placed under
`or` or `not` (an error). The bounds of a key intersect, including the
implicit binary bounds. Contradictory bounds make the model infeasible. A
limit must be unique for each key. Use a keyed table or aggregate several
limits explicitly. The keys of other decisions are data; their unknown
values cannot select keys.

With a typed head, data in the body selects keys as it does in a rule.
Even `pallets <= routeCapacity[w, s]` needs a matching capacity row.
With an exact head, losing a required key fails the domain check. To keep
a key with missing data, supply a meaningful default. In a `choose`
inequality, `v <= cap[i] orelse unbounded` omits just this upper bound
when `cap[i]` is absent. The same works for lower bounds. Bind `i`
independently, for example with `i in item` in the head.

```mica
define item { 1; 2 }
define cap(i: i64) -> f64 { (1, 5.0) }
choose qty(i in item) -> (v: integer) {
    v >= 1 and v <= cap[i] orelse unbounded
}
minimize total { std::sum { qty[i] for i in item } }
output quantities { for i in item { i, units: qty[i] } }
```

Item 1 has bounds 1 through 5. Item 2 has just the lower bound of 1.
Both appear in the output. Replacing `unbounded` with `0` would give
item 2 conflicting bounds.

### Choosing an entity

`choose assigned(j in Job) -> Machine;` chooses exactly one machine per job.
Name the result to restrict the candidates with data, for example
`choose assigned(j in Job) -> (m: Machine) { (j, m) in eligible }`.

```mica
entity Job(id: string) { hours: f64 }
define Job { ("A", 4.0); ("B", 3.0); ("C", 5.0) }
entity Machine(id: string) { capacity: f64, rate: f64 }
define Machine { ("M1", 8.0, 10.0); ("M2", 8.0, 15.0) }
choose assigned(j in Job) -> Machine;
define load(m in Machine) -> f64 {
    std::sum { j.hours for j in Job where assigned[j] = m }
}
require capacity { forall m in Machine { load[m] <= m.capacity } }
minimize cost { std::sum { assigned[j].rate * j.hours for j in Job } }
output plan { for j in Job { j, machine: assigned[j] } }
```

Jobs B and C fill M1 and A goes to M2, for a cost of 140.
`(j, m) in assigned` tests the same selection as `assigned[j] = m`.
The solver uses one binary per admissible tuple. A sum filtered by that
selection weights the contribution by its binary; an inadmissible pair
contributes nothing. A selected `f64` field such as `assigned[j].rate`
is a weighted sum of candidate rates. After solving, `assigned` is an
ordinary keyed relation. Saved queries can read `model::assigned` or
`solution::assigned::value`; both return the selected rows.

With `j in Job`, a job with no candidates makes the model infeasible.
With `j: Job`, only jobs with candidates have a row. A keyless choice
selects one tuple overall. Entity keys can be composite. Multiple entity
results, as in `choose schedule(j in Job) -> (m: Machine, d: Day) {
(m, d) in available }`, select one admissible pair together. Read its fields
as `schedule[j].m` and `schedule[j].d`. Keep numeric decisions in a
separate declaration. Candidate membership must be known before solving.

### Columns computed from decisions

A column computed from decisions is an `f64` like any other in its head, but
until the solve it is an affine expression over decision variables, not a
number. Analysis infers which columns these are:

```mica
use std::sum;

define route(w: i64, s: i64) -> (cost: f64) { (1, 101, 2.5); (1, 102, 4.0); (2, 101, 3.0) }
define demand(s: i64) -> (units: f64) { (101, 6.0); (102, 2.0) }
choose shipment(w: i64, s: i64) -> (pallets: continuous) { (w, s) in route and pallets >= 0.0 }
define received(s: i64) -> (total: f64) {
    s in demand and total = sum { shipment[w, s] for w }
}
require meet { forall s in demand { received[s] >= demand[s] } }
minimize cost { sum { route[w, s] * shipment[w, s] for w, s } }
```

`received[s]` is a sum of unknowns. It can feed another linear expression,
a constraint or an objective. It cannot select keys or filter rows during
model construction. A helper with an input supplied by its caller, such as
`function double(a: f64) -> f64 { 2.0 * a }`, expands at the
call with either data or a decision expression.

## Requirements and objectives

`require` states what must hold. `minimize` or `maximize` gives a single
numeric term to optimize. None has a parameter list.

```mica
use std::sum;

define machine(m: string) -> (hours: f64) { ("A", 40.0); ("B", 20.0) }
define recipe(p: string, m: string) -> (rate: f64) {
    ("widget", "A", 2.0); ("widget", "B", 3.0); ("gizmo", "A", 5.0)
}
define demand(p: string) -> (units: f64) { ("widget", 15.0); ("gizmo", 4.0) }
choose make(p: string, m: string) -> (units: continuous) { (p, m) in recipe and units >= 0.0 }

require capacity {
    forall m in machine {
        sum { recipe[p, m] * make[p, m] for p } <= machine[m]
    }
}
require meetDemand {
    forall p, need where (p, need) in demand and need > 0.0 {
        sum { make[p, m] for m } >= need
    }
}
require total { sum { make[p, m] for p, m } <= 25.0 }
minimize hours { sum { recipe[p, m] * make[p, m] for p, m } }
```

`capacity` has one instance per machine, with the key `m`. `meetDemand` has
one instance per row of `demand` with a positive need, with the keys `p` and
`need`. `total` has exactly one instance and no keys.

### Selecting instances

The leading `forall` binders select **instances**. Every distinct binding
is a key, in declaration order. `forall p in demand` would identify
instances by product alone. With no `forall` the requirement has one
instance. A run warns when a binder selects none.

Selection uses data, including decision keys (`(p, m) in make`). The
body must constrain a decision. A missing read there makes its comparison
false; it cannot silently remove an instance. A false instance with no
decisions left is a constant contradiction.

Select a requirement's instances from the complete source relation. For
example, a store with no eligible shipping route must still have a demand
constraint: write `forall s in demand { ... }` and put the
join with the routes in the body, inside the aggregate that sums the
shipments. Selecting from the route matches instead would leave such a store
without a constraint.

Nest `forall` in a single chain. A leading data condition with `implies`
narrows the selection; an antecedent involving unknowns belongs to the
constraint. Use separate requirements for independent chains.

### Choosing an objective

Use a scalar definition for a calculation that needs a formula. Combine
terms explicitly to give them weights:

```mica
use std::sum;

define price(k: i64) -> (c: f64) { (1, 2.0); (2, 3.0) }
choose buy(k: i64) -> (x: integer) { k in price and x >= 1 }
define spend -> (t: f64) { t = sum { price[k] * buy[k] for k } }
define units -> (t: f64) { t = sum { buy[k] for k } }
minimize weighted { spend + 0.5 * units }
```

An objective must ground to exactly one scalar. With several objectives,
select one with `.objective = "module::name"` in `mica.zon` or a profile.
`mica run --objective module::name` overrides that choice for one solve.
Mica does not combine objectives. With none, it solves for feasibility.

## Expectations

`expect` checks a formula and reports failures. It never changes what
the solver may choose. A model with only data, checks and outputs runs
without a decision.

```mica
define machine(m: string) -> (hours: f64) { ("A", 40.0); ("B", 20.0) }
define rate(p: string) -> (r: f64) { ("widget", 2.0); ("refund", -1.0) }

expect positiveCapacity { forall m in machine { machine[m] > 0.0 } }
expect knownRate { forall p, r where (p, r) in rate and p != "refund" { r >= 0.0 } }
expect anyMachine { exists m { m in machine } }
```

Data checks run before solving. Leading `forall` bindings identify failing
instances. Conjuncts can have independent chains, and reports show failing
keys and compared values (`-` for absence). A quantifier inside `not`,
`or` or `exists` contributes only the truth of the enclosing formula.

### Expectations after solving

An expectation that reads a decision, directly or through a `define`, or a
`solution` relation (*Querying a saved run*) states what the solution must
satisfy. It is checked after the last solve, with the outputs: as in an
output, every decision reads as its solved value, so the formula is about
numbers. It may select its instances by solved values, multiply decisions or
take their median, which a requirement may not. The `solution` relations are
the run's results, no part of the model: `use solution;` brings them into
the file.

Mica follows uses through definitions. A helper used only by outputs,
saved queries or expectations after solving can compute with solved values.
For example, `twice` below is linear and can also feed the objective.
`square` can be evaluated after solving, but using it in the objective
would require multiplying two unknowns.

```mica
define item { 1; 2 }
choose x(i in item) -> (v: continuous) { v >= 2.0 }
define twice(i in item) -> f64 { 2.0 * x[i] }
minimize cost { std::sum { twice[i] for i in item } }
define square(i in item) -> f64 { twice[i] * twice[i] }
define active(i: i64) { i in item and square[i] > 0.0 }
expect both { std::count { for i in active } = 2 }
```

```mica
use solution;
use std::sum;

define item(k: i64) -> (value: f64, weight: f64) { (1, 4.0, 2.0); (2, 3.0, 2.0); (3, 5.0, 3.0) }
choose take(k: i64) -> (x: binary) { (k, _, _) in item }
define weight -> (w: f64) { w = sum { x * wt for k, x, wt where (k, x) in take and (k, _, wt) in item } }
require limit { weight <= 5.0 }
maximize value { sum { x * v for k, x, v where (k, x) in take and (k, v, _) in item } }

expect solved { "optimal" in solution::status }
expect worthIt { exists v { v in solution::objective and v >= 8.0 } }
expect light { weight <= 5.0 }
expect takenAreLight { forall k where take[k] > 0.5 { exists w { (k, _, w) in item and w <= 3.0 } } }
```

`mica check` analyzes them with the outputs, before anything is solved, and
counts them (`5 expectations (4 after solving)`). A failing instance after
solving is reported like one before (`expectation takenAreLight fails for
k = 3`), as an error that makes the run fail; the run's results are saved either way. A run without a saved
assignment (infeasible, failed, a time limit without a solution) has no
decision values: the expectations that read them are not checked, and a note
names them, while those of `solution` relations alone are, so `solved` above
reports an infeasible run. An objective is read as `solution::objective`,
not by its name.

## Outputs

`output name { for bindings { label: expression, ... } }` declares a table.
The `for` uses the same domains and filter as a quantifier. Omit it for a
single summary. Bind intermediate expressions with `let` before the columns.
Column types are inferred. `x,` means `x: x,`; a label never binds a variable. After the
last solve finishes, `mica run` evaluates every output, prints each as a
table titled with its full name, and saves it as
`.mica/runs/<run-id>/outputs/<name>.csv` (`::` becomes `.` in the file name).

In an output, numeric decisions read as `f64` values, entity choices as
selected keys and objectives as scalars. Import `solution` for run results.

```mica
use std::sum;

define item { (1, 2.0); (2, 3.0); (3, 4.0) }
choose take(k: i64) -> (x: binary) { (k, _) in item }
define weight -> (w: f64) { w = sum { x for k, x where (k, x) in take } }
require limit { exists w { w in weight and w <= 2.0 } }
maximize value { sum { c * x for k, c, x where (k, c) in item and (k, x) in take } }

module report {
    use solution;
    use super::{item, take, value, weight};
    output taken { for k, c where (k, 1.0) in take and (k, c) in item { k, earned: c } }
    output totals { weight, value }
    output status { s: solution::status }
}
```

- Outputs are results: nothing in the model calls them. Move a shared part
  into a `define`. `mica query` may read them, e.g. `mica query report::taken`.
- For external data, declare the column types in a `define` and project from it.
- Outputs are evaluated whatever the outcome. Without a saved assignment
  (infeasible, failed, time limit without a solution) decisions have no rows,
  while `solution::status`, `solution::diagnosis`, and
  `solution::<requirement>::inConflict` explain why.
- `mica check` checks outputs with the rest of the model, before any data is
  solved, so a mistake in an output never costs a solve.
- A run snapshots the input tables its outputs read along with those its
  model reads, so `mica query` over the run sees the same data.

## Solver support

The solver backends (HiGHS, Gurobi) accept affine LP/MIP expressions, constant
coefficients, conjunctions, equality, and non-strict inequalities; `or`,
`not` and `implies` over these in a requirement's body become binary
decisions (*Logic over decisions*). General decision products, division by
decisions, strict inequalities of continuous decisions, conditional
objectives, and decision-dependent nonlinear math are unsupported.
Data-only math can compute coefficients before solving. A read's default is no
such disjunction: whether the row exists is data, also for a decision's keys,
so `(make[p] orelse 0.0) + inflow[p] = demand[p] orelse 0.0` is one constraint per
instance, with `=` as with `<=` and `>=`.

A bound by the largest, the smallest, or the absolute value of decision
values is linear from one side, and written directly:

```mica
use std::math::abs;
use std::{max, sum};

define machine(m: string) -> (target: f64) { ("A", 4.0); ("B", 2.0) }
choose load(m: string) -> (hours: continuous) { m in machine and hours >= 1.0 }
choose peak -> (hours: continuous);
choose off(m: string) -> (amount: continuous) { m in machine }
require highest { peak >= max { load[m] for m } }
require deviation { forall m in machine { off[m] >= abs(load[m] - machine[m]) } }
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
- `x >= std::math::abs(e)` is `x >= e and x >= -e`, `x >= std::math::max(a,
  b)` is `x >= a and x >= b`, and `x <= std::math::min(a, b)` is `x <= a and
  x <= b`, wherever they stand. Minimizing `x` (or what it bounds) makes the
  bound tight.

### Logic over decisions

A requirement's body may combine comparisons of decision values with `or`,
`not` and `implies`, and an `exists` may have several witnesses (a decision
close to one of several levels). Each instance then holds when one of its
alternatives does:

```mica
use std::sum;

define job(j: string) -> (dur: f64) { ("cut", 3.0); ("weld", 2.0); ("paint", 4.0) }
define site(w: string) -> (cap: f64) { ("north", 10.0); ("south", 8.0) }
choose start(j: string) -> (s: continuous) { j in job and s >= 0.0 and s <= 50.0 }
choose open(w: string) -> (o: binary) { w in site }
choose ship(w: string) -> (q: continuous) { w in site and q >= 0.0 and q <= site[w] }
choose level -> (n: integer) { n >= 0 and n <= 10 }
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

### Controlling binaries

This playground example charges a fixed cost to open a depot. The demand
can also be met by an expensive courier. At three units, opening the depot
costs less. Change `demand` to `1.0` and the cheapest solution uses the courier.

```mica
let demand: f64 = 3.0;
expect validDemand { demand >= 0.0 }
choose opened -> binary;
choose shipped -> (units: continuous) { units >= 0.0 and units <= 10.0 }
choose courier -> (units: continuous) { units >= 0.0 }
require link { opened >= 1 or shipped <= 0.0 }
require service { shipped + courier >= demand }
minimize cost { 5.0 * opened + shipped + 4.0 * courier }
output dispatch { opened, shipped, courier, used: shipped > 0.0 }
```

After `mica run` in a project, try `mica explain link` and `mica explain opened`.
At `opened = 1` the first alternative holds and the zero-shipment limit
is inactive. The positive shipment does not violate `link`. Use
`mica query solution::indicators` to see both alternatives together.

In general the solver gets one binary indicator per alternative and a row that one of
them is on; each row of an alternative is relaxed by a big-M term that
switches it off when its indicator is off. An alternative that fixes one
binary decision (`open[w] >= 1`) uses that decision as its indicator.
With two alternatives, if the other does not mention that binary,
its opposite value activates the other alternative directly. `M` is
how far the row can be violated within the decisions' bounds (tightened by
what the other requirements imply), so:

- HiGHS needs finite bounds on the relevant sides, declared in `choose`
  or implied by other requirements. Gurobi uses native indicators for
  unbounded sides and for `M` at least 1,000, without a redundant linear
  row. A run warns when a linear `M` exceeds 10^6, where the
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

Keep logic about unknown numeric values in requirement bodies. After
solving, definitions can compare solved values like any other data.

## Recursion

### Recursive definitions

Start with known rows, then add rows using positive membership in the same
relation. Repeat until no new row appears. Here `reachable` starts with
the two edges and adds `(1, 3)`:

```mica
// (a, b)
define edge {
    (1, 2);
    (2, 3)
}
define reachable(a: i64,b: i64) { (a,b) in edge }
define reachable(a: i64,b: i64) {
    exists c { (a,c) in reachable and (c,b) in edge }
}
```

Use membership, not a bracket read, for the recursive step. Reads, negation
and aggregates need a completed relation. Don't recurse through unknown
decisions. If a step creates new values, restrict the computed column to
a relation or range outside the recursion. For example,
with `define day { 0..10 }` and `define n { 0 }`,
`define n(i: i64) { exists j { j in n and i = j + 1 and i in day } }` counts to 9,
and without `i in day` it is an error. A comparison such as `i < 10` is not
enough. A computed column may stay open when the rounds are counted: the
relation matches itself once per recursive rule, with no mutual recursion, and each rule
steps one held column by a positive constant in one direction. So
`(m, h0, c0) in dist and (m, n, w) in edge and h = h0 + 1 and h in hop and c = c0 + w`
sums weights along paths bounded by the `hop` domain.

### Lazy requirements

The traveling salesman problem has two kinds of recursion. Within a
solution, follow the selected arcs to find cycles. Across solutions,
add constraints to rule out short cycles and solve again. This avoids
listing a constraint for every proper nonempty subset of cities.

`leave` and `enter` give each city one successor and one predecessor.
That permits several disjoint cycles. `next` reads the latest solution,
`linked` computes reachability, and `tour` names each cycle by its least
city. For every incomplete cycle, `connected` requires at least one arc
to leave it. Notice the distinction between `solution::tsp::go::value`
(the last answer) and `go` (the variables in the next solve).

```mica
module data {
    entity City(id: string) { x: f64, y: f64 }
    define City {
        ("a", 0.0, 0.0); ("b", 1.0, 0.0); ("c", 0.0, 1.0);
        ("d", 9.0, 9.0); ("e", 10.0, 9.0); ("f", 9.0, 10.0)
    }
    define dist(i: City, j: City) -> (blocks: f64) {
        i != j and blocks = std::math::abs(i.x - j.x) + std::math::abs(i.y - j.y)
    }
}

module tsp {
    use data::{City, dist};
    use solution;
    use std::sum;

    choose go(i: City, j: City) -> (taken: binary) { (i, j) in dist }
    require leave { forall i in City { sum { go[i, j] for j } = 1 } }
    require enter { forall j in City { sum { go[i, j] for i } = 1 } }
    minimize length { sum { dist[i, j] * go[i, j] for i, j } }

    // The arcs of the latest solution: no rows before the first solve.
    define next(i: City, j: City) { solution::tsp::go::value[i, j] > 0.5 }
    define linked(i: City, j: City) { (i, j) in next }
    define linked(i: City, j: City) { exists k { (i, k) in linked and (k, j) in next } }
    // A cycle is named by its least city.
    define tour(i: City) -> (t: City) {
        (i, t) in linked and not exists j { (i, j) in linked and j < t }
    }
    // The arcs that leave cycle `t`: from a city on it to one that is not.
    define leaves(t: City, i: City, j: City) {
        (i, t) in tour and (i, j) in dist and not (j, t) in tour
    }
    // The cycles that miss a city: none once the solution is one tour.
    define subtour(t: City) { (t, _, _) in leaves }

    require connected {
        forall t in subtour {
            sum { go[i, j] for i, j where (t, i, j) in leaves } >= 1
        }
    }

    expect oneTour { not _ in subtour }
    output route { for (i, j) in go where go[i, j] > 0.5 { i, j } }
}
```

The first solve has only `leave` and `enter`, and its cheapest solution is
two cycles of three cities. `subtour` then holds both, so `connected` gets
two instances, each requiring an arc out of its cycle, and the run solves
again. The second solution is one tour, of length 40, so nothing is added
and the run ends. It prints one line per solve that added rows (`Solve 1:
lazy requirements add 2 constraint rows`) and the number of solves with the
status (`Solves: 2`).

Between solves, `use solution;` exposes `solution::<decision>::value`,
`solution::round`, `solution::objective` and `solution::status`. All are
empty before the first solve. Definitions reading them are recomputed
each round. Other result relations are available only after solving.

- A requirement is lazy when its selection or body reads such a definition.
  Each instance uses that round's data. All generated constraint rows stay,
  even when the same key later generates different rows.
- Stop when a solve adds no new row. Solver limits apply per solve.
  A solve without a solution ends the run. Reaching `max_rounds` (default
  50) while still adding rows fails the run.
- Decision domains, objectives and changes cannot depend on results.
  A lazy instance must be a conjunction of comparisons, without `or`,
  `not` or `implies` over decisions.
- Every added constraint must hold for every valid tour, and every invalid
  solution must expose a violation. Check the final result independently
  with `expect`. The final `subtour` is empty; query
  `solution::tsp::connected::comparison` to see the accumulated rows.

## Syntax and scalar types

- `//` starts a line comment.
- Names are case-sensitive. Module qualification uses `::`.
- Keywords are reserved and never names (of relations, variables, columns, or
  modules): `define function choose require expect minimize maximize output module
  use entity insert remove update as and or not implies exists
  forall in for where let if else orelse true false`. Neither are the type names `u8 u32
  u64 u128 i32 i64 f32 f64 string bool binary integer continuous`, `std`, `super`, or `_`.
  `solution`, the run's results, is no top-level name (of a declaration or a
  module), and `use` brings in nothing else as `solution`.
  Every other word is a name, wherever it stands.
- A variable (head parameter, decision column, `forall`/`exists`/`for`
  variable) may have the name of a relation. Within its scope the name means
  the variable, and membership such as `x in day` still names the relation.
  So `define day(day: i64) { day in 0..7 }`, `for week in week` and
  `count = count { ... }` are valid. A bare name can read a scalar
  declared with `->`; a unary set still needs `in`. When a variable shadows
  a scalar, qualify the scalar (`plan::total`) or rename the variable.
  Brackets require at least one key. Write `choose peak -> continuous;`
  and read `peak`. Only functions take an empty argument list, as in `fee()`.
- By convention entities are UpperCamelCase (`Plant`), relations declared
  with `define`, `choose`, `require`, `expect`, `minimize`, `maximize`, and `output`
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
  builtins, and decision declarations. Function inputs require types.
  Definition heads require types or `in` domains unless an entity or
  change target supplies the types. Binder
  variables and output columns have inferred types.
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
- A minus sign on a numeric literal belongs to that literal: `-3 as string`
  converts the value `-3`, just as in a literal row.
- Precedence, tightest first: fields and `as`, read defaults (`orelse`),
  unary `-`, `* / %`, `+ -`, comparisons and `in`, `not`, `and`, `or`, `implies`.
  Comparisons do not chain. `implies` and `orelse` group to the right.
  Write `not (cost[k] > 5)` to show the whole comparison is negated.

### Converting values

`x as T` converts the value `x` to the scalar type `T`, e.g. integer data
to the `f64` that decisions are (see *Decisions*):

```mica
define capacity { ("north", 40); ("south", 25) }
choose ship(p: string) -> (amount: continuous) { (p, _) in capacity and amount >= 0 }
require limit {
    forall p, c where (p, c) in capacity { ship[p] <= c as f64 }
}
maximize shipped { std::sum { ship[p] for p where (p, _) in capacity } }
```

A cast binds before arithmetic: `c as f64 * x[p]` converts only `c`,
while `(a + b) as f64` converts the sum. `-x as f64` means `-(x as f64)`;
write `(-x) as f64` to negate first. A field may follow a cast,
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
operations*); `mica run` reports an error with the cast's source
location and the number of rows. `1.5 as i64` has none: round explicitly
first, `std::math::round(x) as i64`. `9007199254740993 as f64` has none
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

### Partial operations

An operation without a result — integer overflow, division (or `%`) by zero, a
non-finite float, an inexact conversion, an aggregate total out of range — is
a relation without that tuple: the row that needs the value is not in the
result, a comparison with that value does not hold (so its negation does),
and a requirement whose body needs it is not satisfied.

```mica
define cap { (1, 8.0); (2, 0.0) }
define load { (1, 4.0); (2, 3.0) }
define ratio(i: i64, r: f64) { exists l, c { (i, l) in load and (i, c) in cap and r = l / c } }   // only i = 1
define safe(i: i64, r: f64) { exists l, c { (i, l) in load and (i, c) in cap and c != 0.0 and r = l / c } }
```

`mica run` reports an error at each operation that had no result for
some rows, with the count and relation, so missing rows are never silent.
Outputs and `mica query` report them the same way: the tables are still
printed, without those rows, and the command fails. A condition in the same
conjunction guards an operation wherever it is written: `safe` causes no
error. A condition that reads the value (or
a value computed from it) does not guard it, even where it fails only because
the value is missing: `r = l / c and (r in big or r in small)` is an error for `c = 0.0`.
Where only such a condition supplies what the operation reads, its membership tests
still limit the rows: in `((x in a and z > 1) or x in b) and z = 6 / x` the
division is computed for the `x` of `a` and `b`, and is an error if one is 0.
Both branches of `or` and every witness of `exists` are evaluated, so
`c = 0.0 or l / c > 1.0` is an error.

## Standard library

### `std::math`

Use scalar calls such as `std::math::sqrt(x)` and `std::math::pi()`.
These functions return `f64` and accept any numeric input type:

| Function | Meaning |
|---|---|
| `sin(x)`, `cos(x)`, `tan(x)` | Trigonometry; x in radians |
| `asin(x)`, `acos(x)`, `atan(x)` | Inverse trigonometry; result in radians |
| `sqrt(x)` | Square root |
| `exp(x)`, `ln(x)`, `log10(x)` | Exponential, natural and base-10 logarithm |
| `floor(x)`, `ceil(x)` | Round down, round up |
| `round(x)` | Round to the nearest integer; halves away from zero |
| `trunc(x)` | Round toward zero |
| `degreesToRadians(x)`, `radiansToDegrees(x)` | Angle conversion |
| `pi()` | The constant π |

Other numeric functions:

| Function | Meaning |
|---|---|
| `abs(x)` | Absolute value; same type as x |
| `min(a,b)`, `max(a,b)` | The smaller or larger of a and b (numbers or strings of one type) |
| `pow(x,e)` | x to the power e; `f64` |
| `atan2(a,b)` | Angle of the point (b, a) in radians; `f64` |

Results remain real-valued: `y = round(2.5)` binds `y` to `3.0`, not to an
`i64`; convert with `as i64` (*Converting values*). An input outside the domain or a
non-finite result has no output (*Partial operations*): `y = sqrt(-1.0)` holds
for no `y` and `abs` of the least `i64` has none. Composite formulas are written
from these, as the great-circle distance below (the haversine formula).

```mica
define roundedDistance(cost: i64) {
    cost = std::math::round(std::math::sqrt(10.0)) as i64
}
// (depot, latitude, longitude)
define depot {
    ("paris", 48.8566, 2.3522);
    ("london", 51.5074, -0.1278)
}
use std::math::{sin, cos, asin, sqrt, pi};
// Great-circle distance in km of points in degrees (Earth radius 6371 km).
define greatCircle(la: f64, oa: f64, lb: f64, ob: f64, km: f64) {
    (_, la, oa) in depot and (_, lb, ob) in depot and
    exists h {
        h = sin((lb - la) * pi() / 360.0) * sin((lb - la) * pi() / 360.0) +
            cos(la * pi() / 180.0) * cos(lb * pi() / 180.0) *
            sin((ob - oa) * pi() / 360.0) * sin((ob - oa) * pi() / 360.0) and
        km = 2.0 * 6371.0 * asin(sqrt(h))
    }
}
define roadKm(a: string, b: string, km: f64) {
    exists la, oa, lb, ob, direct {
        (a, la, oa) in depot and (b, lb, ob) in depot and a != b and
        (la, oa, lb, ob, direct) in greatCircle and km = 1.3 * direct
    }
}
```

Rounded distances remain real-valued and can be multiplied directly by binary
decisions. This complete model has objective 3:

```mica
use std::math::{floor, sqrt};
define cost -> (c: f64) {
    exists distance {
        distance = sqrt(10.0) and c = floor(distance+0.5)
    }
}
choose used -> (selected: binary);
require take { used = 1 }
minimize total { cost * used }
```

### Statistics

These aggregates summarize data; no decision may reach their arguments. Like
`min`, each needs an `orelse` for a group without contributions.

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
define quote {
    ("north", "fast", 7.0);
    ("north", "cheap", 5.0);
    ("south", "fast", 6.0);
    ("south", "slow", 6.0)
}
define lane { "north"; "south" }
define summary(l: string, best: string, typical: f64, carriers: string) {
    l in lane and
    best = argmin { c, cost for c, cost where (l, c, cost) in quote } orelse "" and
    typical = median { cost for c, cost where (l, c, cost) in quote } orelse 0.0 and
    carriers = stringAgg { c, ", " for c where (l, c, _) in quote } orelse ""
}
```

`best` is `cheap` for `north`, and `fast` for `south`, where `fast` and
`slow` tie and `fast` is the lesser. A rank needs no aggregate of its own:
`r = count { for o where o in lane and o < l } + 1` numbers lanes in order, and
`min { o for o where o in lane and o > l } orelse ""` is the next one.

### `std::string`

These functions take two inputs and return a `bool`. Use them as conditions
or values, for example `let urgent = std::string::contains(label, "rush");`.

| Function | Meaning |
|---|---|
| `contains(text, fragment)` | Text contains fragment |
| `startsWith(text, prefix)` | Text starts with prefix |
| `endsWith(text, suffix)` | Text ends with suffix |
| `like(text, pattern)` | SQL LIKE matching (`%` any sequence, `_` one character) |

The following functions work with strings. Lengths and positions count
characters (Unicode code points) from 0:

| Function | Meaning |
|---|---|
| `length(text)` | Number of characters; `i64` |
| `lower(text)`, `upper(text)` | ASCII letters in lower or upper case |
| `trim(text)` | Without leading and trailing ASCII whitespace |
| `concat(a, b, ...)` | Two or more strings joined |
| `substring(text, start, count)` | `count` characters from `start`, fewer at the end; none if `start` is past the end |
| `replace(text, from, to)` | Every occurrence of `from` replaced by `to` |
| `splitPart(text, separator, i)` | Part `i` of `text` split at `separator`; none past the last part |

Text converts to and from numbers and bools with `as`, `text as i64` and
`n as string` (*Converting values*).

```mica
use std::string::{lower, splitPart, trim};
// (id, text)
define label {
    (1, "North depot");
    (2, "South depot")
}
define northern(id: i64) {
    exists text { (id, text) in label and std::string::startsWith(text,"North") }
}
// (row, raw code, raw quantity)
define raw {
    (1, " DC-North ", "12");
    (2, "dc-south", "n/a")
}
define cleaned(row: i64, region: string, quantity: i64) {
    exists code, text, trimmed {
        (row, code, text) in raw and trimmed = trim(code) and
        exists low { low = lower(trimmed) and region = splitPart(low, "-", 1) } and
        quantity = text as i64
    }
}
```

`cleaned` has a row for 1 only: `"n/a"` is not a number, so row 2 has no
quantity (*Partial operations*).

### `std::date`

A date is an `i64` day number: days since 1970-01-01, for years 1 to 9999.
Day numbers add and compare as integers (`d + 7`, `d1 - d0`, `d < cutoff`).

| Function | Meaning |
|---|---|
| `parseDate(text)` | `YYYY-MM-DD` (month and day may omit leading zeros), optionally followed by a space or `T` and `HH:MM:SS` with optional fractional seconds and `Z`. Keeps the written date. |
| `formatDate(d)` | The date as `YYYY-MM-DD` |
| `makeDate(year, month, day)` | The date of a year, month and day |
| `year(d)`, `month(d)`, `d in day` | Calendar parts |
| `weekday(d)` | ISO weekday: 1 for Monday to 7 for Sunday |
| `dayOfYear(d)` | 1 to 366 |
| `isoWeek(d)`, `isoYear(d)` | ISO 8601 week (1 to 53) and the year it belongs to |

```mica
use std::date::{isoWeek, parseDate, weekday};
// (order, placed)
define orderDate {
    (1, "2026-11-27");
    (2, "2026-11-30")
}
define weekly(order: i64, week: i64, weekend: bool) {
    exists text, d, w {
        (order, text) in orderDate and d = parseDate(text) and
        week = isoWeek(d) and w = weekday(d) and
        ((w >= 6 and weekend = true) or (w < 6 and weekend = false))
    }
}
```

## Modules and `use`

```mica
module source {
    define item { 0..3 }
}
module plan {
    use source::item;
    use std::math::{floor, sqrt};
    define rounded(k: i64, n: f64) {
        k in item and exists r { r = sqrt(k) and n = floor(r) }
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
braces and drops braces around a single path. Qualified names such as
`k in source::item` or `r = std::math::sqrt(k)` work without `use`.

In a model, import run results explicitly: `use solution;` makes
`solution::status` available, while `use solution::status;` imports `status`.
Outputs and expectations can read the final results. Definitions can read
a subset between solves (see *Lazy requirements*).

A `use` applies to its module and nested modules in the same file.
A nested module cannot share a name with a top-level module:
inside `plan`, `define data::item { ... }` would declare `plan::data::item` and
hide the module `data`, so it is an error. Rows are added to a relation in
its own module. Use qualified objective names, e.g. `.objective = "plan::shippingCost"`.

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
define item { 1; 2; 3 }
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
  there, so `module data { ... }` or `define data::x` elsewhere is an error.
  A relation's definitions, literal rows included, are therefore in one
  file.

A what-if is a root file of its own that a profile adds with `include` (see
"What-ifs"). The run saves all files combined as `model.mica`: each after a
`// file: <path>` line, a file's text inside its module
(`module data { // file: src/data.mica`); diagnostics and source excerpts
name the original file and line.

## External data

Every external source a model reads is listed under `external` in
`mica.zon`, each with a name and a path: DuckDB databases under `duckdb`,
opened read-only, and CSV files under `csv`. A reference names its source
with a scheme, `@"duckdb://<database>.<table>"` (or
`<database>.<schema>.<table>`) or `@"csv://<name>"`, and lists the source's
columns **by position**, one argument per column: a term reads the column,
and a bare `_` skips it. For example, `@"csv://orders"(id, qty, _, _)`
reads the first two columns of a four-column source.
A column takes the type of its term, usually a head
parameter, so the reference itself states no types.

```mica
define worker(w: string, hours: f64) {
    @"duckdb://inputs.workers"(w, _, hours)
}
define rate(w: string, cost: f64) {
    @"duckdb://costs.finance.rates"(w, cost)
}
define demand(store: string, units: i64) {
    @"csv://demand"(store, _, units)
}
```

The arguments must cover every source column.
Names do not determine position. A literal filters rows:
`@"csv://demand"(s, _, 0)` keeps rows whose third column is 0. A column read
into an `exists` variable gets its type from how the variable is used, e.g.
`exists u { @"csv://demand"(s, _, u) and u > 0.0 }`; a CSV column whose type
nothing determines is an error, while a DuckDB column reads as its own type.
Analysis checks every reference against its source, so a model that reads
external data needs it configured to check or run. Each run snapshots the
columns it reads into `.mica/mica.db`; `mica query` reads only those.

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

For varying headers, set `.columns = .{ "store", "qty" }` on a CSV entry
in `mica.zon`. Arguments then follow this list, matching headers by exact
name. Extra file columns are ignored. With `.columns`, `.optional = true`
treats a missing file as an empty table, and `.missing_as_empty = true`
substitutes empty cells for missing columns. `.skip_nulls = true` omits
rows with an unquoted empty or missing cell in a column read by that
reference. A quoted `""` remains a string; `_` skips a column entirely.

By default references are positional, but the source's column names are checked against
the variables: a variable named after another column of its source (`store`
reading the column named `qty` while another column is named `store`) is an
error, since the columns are then in a different order than the reference
assumes. Names compare without case and separators.

## Project settings

`mica check` and `mica run` read their settings from `mica.zon`, found in the current
directory or the nearest parent: that directory is the project directory, so
commands work from any subdirectory. Paths in `mica.zon` are relative to it.
`mica init` writes a commented starter. Without `mica.zon`, `mica run` solves `src/model.mica` with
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
- `modules`: map a fully qualified module name to a shared file relative
  to the project, e.g. `.modules = .{ .{ .name = "data", .path = "../common/data.mica" } }`.
  Keep `module data;` in the model.
- `allow_empty_requirements`: names such as `.{ "plan::optionalCap" }`
  suppress the no-instances warning just for those requirements.
- `external`: every external source the model reads (see "External data"):
  `duckdb` lists DuckDB databases, opened read-only, and `csv` CSV files.
- `objective`: the objective to solve, fully qualified; required when the
  model has several.
- `solver`: `.gurobi` solves with an installed, licensed Gurobi (found through
  `GUROBI_HOME` or the default install directory) instead of HiGHS.
- `warm_start` (default `true`): offer a recent saved primal assignment
  as a hint when the ordered variables match, even after a constraint or
  objective edit. The solver can reject the hint. Mica still solves,
  verifies and saves a fresh result; tied optima can differ. In-memory
  runs and models with lazy requirements skip this step. Set
  `.warm_start = false` for a cold solve without disabling relation reuse.
- `solver_options`: backend options as `name=value`, applied in order, e.g.
  `time_limit=60` or `mip_rel_gap=0.01` for HiGHS, `TimeLimit=60` or
  `MIPGap=0.01` for Gurobi. A feasible solution found at such a limit still
  exits 0.
- `solver_files`: besides the log, also save the model as the solver received
  it (`.mps` or `.lp`, as `highs.lp` etc.) and the solver's solution file
  (`highs.sol`).
- `keep_runs` (default `null`, keep all): after each run, delete the oldest
  runs beyond this many. After deleting runs, Mica compacts the database by
  copying live snapshots into a temporary file and replacing the original.
  Shared blocks are copied once. If another writer is active, compaction
  waits until a later cleanup.
- `max_rounds` (default 50): the most solves of one run. A model with lazy
  requirements is solved again while they add constraint rows (see *Lazy
  requirements*); a run that still adds rows after this many solves fails.
- `progress` (default `false`): draw live progress on standard error while
  `mica run` and `mica query` work. Every run records its progress
  regardless, as JSON lines in `spans.jsonl` in its run directory
  (`query_spans.jsonl` for evaluations), one begin and one end event per step, so `tail -f` shows what a
  long run is doing. Stage spans report final row counts; rule spans count
  batches and rows before deduplication. Join spans include input bounds
  when known and actual build, probe and output row counts.
- `profiles`: named overrides, selected with `mica run --profile quick`.
  Each may set `description`, `model`, `include` (replacing the list),
  `external` (each of `duckdb` and `csv`
  replacing its list), `objective`, `solver`, `warm_start`, `solver_options` (appended to
  the base options when the solver is unchanged), `solver_files`,
  `keep_runs`, `max_rounds`, and `progress`.

## Saved runs

A project run reserves a numeric ID. The project database
`.mica/mica.db` stores an immutable snapshot of the model, inputs, settings,
results and diagnosis. Unchanged inputs and derived relations can share data
blocks across snapshots. Reuse checks the highest published ID at run start
and the seven preceding IDs, skipping missing snapshots. Each run writes its own solver results. The
snapshot becomes queryable after solving, even for
an infeasible model or if an output subsequently fails. Concurrent runs can
finish out of order; the highest published ID is the default for queries.

Standard error reports compilation, grounding, solver and (when applicable)
post-solve query time, including output formatting and expectation checks.
Before each solve, Mica reports variable counts by type, constraint rows and
nonzero coefficients in the grounded matrix. It also flags slow evaluation
stages and large cross products (at least a million potential pairs).
Input bounds can overestimate the work when filters remove rows.

`.mica/runs/<run-id>` holds artifacts: `metadata.json`, outputs, progress
spans, solver options in `solver.options`, and the solver log (`highs.log`,
or `gurobi.log` with Gurobi). Metadata records the
input databases and CSV files by name and absolute path. Models with parse, analysis, or
objective errors are reported without saving a run; later failures are saved,
possibly without results. `mica check` reports those errors without
solving; `--profile <name>` applies a profile as `run` would.
`mica runs` lists saved runs (ID, start time in UTC, profile,
status, objective, elapsed time, model files), oldest first, so the latest is
last; `--status` and `--profile` filter it, and `mica runs <id|latest>`
shows one run's settings, outcome, and files; `--jsonl` prints one JSON
object (the saved metadata) per run. A run in progress is `running`; one
whose process ended without finishing it (killed or crashed) is `stopped`.

For a published run, `mica runs <id>` also reports reused relations, bytes
and skipped evaluation stages. `mica runs --relations [id|latest]` lists
each persisted relation's rows, bytes and version (the ID that originally
wrote it, even if that run was later removed). It defaults to the latest
published snapshot. When the model, input snapshot and indicator policy
match the previous run, Mica can reuse the grounded solver model. It still
solves again. Lazy requirements need fresh grounding state, and DuckDB
inputs are read again to check for changes.

`mica runs --storage` scans all published catalogs. Logical bytes count each
reference, unique bytes count each physical block once, and shared bytes
are the subset of unique bytes referenced more than once. File size equals
unique data plus live metadata (including models and indexes) plus
unreferenced space. The latter includes padding, obsolete indexes, removed
data and pending writes, so it is not necessarily reclaimable. Both reports
accept `--jsonl` (one object per relation or one storage report).

`mica clean` removes finished runs, `--failed` the failed and stopped ones,
and `--keep <n>` all but the newest n finished runs. Add `--artifacts` to
remove only run directories and keep published snapshots queryable.
After deleting runs, `mica clean` compacts the database unless another
writer is active. `--artifacts` skips compaction.

`mica query` and `mica explain` use the **latest published snapshot**. This
can differ from the last attempt in `mica runs`. Pass `--run <id>` to select
a run or `--run <path>` to read the latest snapshot of another project database.

## Diagnostics

```sh
mica check               # parse, analyze, and plan with the project settings
mica fmt --check         # the project's model and its file modules
mica fmt a.mica b.mica   # these files; --stdin formats stdin to stdout
```

`mica check` checks syntax, types, data schemas and the choice of objective.
`mica run` also grounds the model against the data. It reports undefined
operations as errors (*Partial operations*) and warns about requirements that
no assignment can satisfy. For example, a selected `forall` instance whose
body needs a missing row makes the model infeasible. To inspect the compiler,
`mica check --dump air` prints the analyzed IR and `--dump plan` the
relational plan.

Parser, analyzer, and catalog diagnostics show source excerpts and underlined
tokens, with terminal color when available (`NO_COLOR` disables color).
Standard output carries only command data: the output tables of
`mica run` (tables or `--jsonl`) and `mica query` (tables, `--csv`, `--jsonl`).
The run summary (run ID, status, objective) and diagnostics go to standard
error, so `mica run | grep ...` and `mica query --csv plan::make > make.csv`
see data alone. A reader that stops early (`| head`) does not fail a run.

Start with `mica query` for status, objective and counts. Use `mica explain`
to inspect one decision, requirement or calculation. Use `mica query` to
compare many rows or compute a new report.

On a terminal, `mica query` shows the overview and opens `query>`. Enter
submits a complete declaration or expression. Unfinished input continues
on the next line. For example, enter each of these in turn:

```
query> define days { 1; 2; 3 }
Defined days.
query> days
query> 4
query> 2 in days
query> for d in days where d > 1 { d, square: d * d }
query> std::sum { d for d in days }
query> output r { status: solution::status }
```

The first line checks and remembers `days`. Entering `days` prints its rows.
Literals, arithmetic and formulas return a single `value` column. The `for`
projection prints two rows with columns `d` and `square`; the sum returns 6.
None of these needs an `output` declaration at the prompt.

Definitions are lazy. Redefining a name checks the
whole session, so a failed edit keeps the previous definitions. Paste
multiple rules for one name together. An explicit `output` program can
read session definitions, but its own declarations last for that query only.

Use `:show` to inspect session definitions and `:reset` to clear them.
`:list [prefix]`, `:describe NAME` and `:overview` explore the session and
saved run. Tab completes names, Ctrl-R recalls input, Ctrl-C cancels it,
and Ctrl-D or `:quit` exits. Redirecting stdin or stdout gives just the
overview. In scripts, pass a quoted expression directly to `mica query`.

### Explaining a saved run

**Why does machine B make five widgets when A is faster?** Run the complete
model from `mica docs` with `mica run`. Use the names from the model,
including module paths. Quote expressions in the shell.

If you forget a module, `mica explain capacity` suggests `plan::capacity`.
It lists matching declarations rather than choosing one for you. Requirements
are constraints, not tables: use `mica explain plan::capacity` to inspect
the family or `mica query solution::plan::capacity::status` for a table of
statuses.

```sh
mica explain 'plan::make["widget", "B"]'
mica explain 'plan::capacity["A"]'
mica explain 'plan::make["gizmo", "B"]'
```

B spends 15 hours on five widgets. A uses all 40 hours: four gizmos at
five hours each and ten widgets at two hours each. The third command shows
why the gizmos cannot move to B: `("gizmo", "B") in source::recipe` is false.
There is **no decision** for that pair. A decision assigned zero would still
have bounds and could participate in constraints.

For a requirement, brackets select an instance by its `forall` keys.
Activity, bounds, slack and coefficients describe the normalized solver row,
which can differ from the source expression. Without a saved assignment,
values and slack are unavailable. For an infeasible run, start with
`mica explain infeasibility` to inspect the saved conflict and any proof.

#### Inspect a calculation

```sh
mica explain plan::totalHours                 # largest individual terms
mica explain plan::totalHours --view grouped  # totals by decision declaration
mica explain plan::totalHours --view source   # bindings of the original sum
```

All three describe the same 55 hours. The default ranks solver terms by
absolute contribution, or by coefficient magnitude without an assignment.
Runs also cache some named linear calculations with solver-rounded coefficients.
The source view evaluates the saved expressions and can show operands,
aggregate bindings and membership tests. It can repeat large joins, and
rounding can make the last digits differ.

For several questions, run `mica explain` without a target. The session
reuses the snapshot and indexes. Enter expressions without shell quotes.
Press Tab to complete a short name like `capacity` to `plan::capacity`.
If several names match, Tab lists them. Enter continues an unfinished
expression, and pasted blocks wait for Enter. Ctrl-C cancels the draft.
Use Up/Down or Ctrl-R to recall questions from `~/.mica/explain.history`.
Type `:help` for editing keys and `quit` or Ctrl-D to finish.

Pipes and `--jsonl` read one target per line (up to 16,383 bytes) without
the editor or history. For an agent, keep `mica explain --run ID --jsonl`
open. Write one target and a newline, flush, then read one JSON line before
choosing the next target. Each nonblank question gets a flushed reply with
`run`, `target` and either `nodes` or `error`. An oversized line has a null
target. Errors leave the session open. `quit` and EOF close it without a reply.
`mica skill` prints the modeling workflow. `mica skill explain` prints the
saved-run workflow and a Python example. Both accept the same install flags.
`mica skill explain --install` installs or updates `/explain` for Claude Code.
Use `--agent opencode` for the OpenCode skill and slash command or
`--agent codex` for the `$explain` skill. Add `--local` to install in the
current directory instead of your home directory.

Explain a binary decision to see which requirements it controls. Explain a
requirement instance to see each switch, its activation value and the comparison
before any big-M relaxation. Use `--depth 3` to follow both steps from a binary.

Module-level `let` constants are scalar targets. `mica explain` evaluates
their value; `mica query` shows it as a one-row table.

`--limit N` bounds each collection (default 10, range 1..100); `--depth N`
bounds expansion (default 2, range 0..16). Each run displays at most 100
nodes. These limits bound output, not evaluation time.

#### Test an alternative

A binding constraint alone does not show the cost of changing a decision.
What if A could make at most nine widgets?

```sh
mica explain 'plan::make["widget", "A"] <= 9.0' --resolve
```

The saved assignment fails the condition. The new optimum moves one widget
from A to B, increasing the minimum from 55 to 56 hours. Without `--resolve`,
`explain` only checks the condition against the saved assignment.

`--resolve` takes one condition on the command line and leaves the saved run
intact. It uses the saved backend with default options. Simple numeric bounds
can reuse the matrix; general conditions and lazy requirements need a new
grounding against saved inputs. Check both statuses and bounds before calling
an objective difference a change in the optimum.

To compare two **saved** runs instead, use `--baseline <id>` without
`--resolve`. It shows both explanations and the difference when both
top-level values are numeric.

### Querying a saved run

Pass a relation name to print a table. A single quoted expression or `for`
projection works with or without `--expr`. For a report with helper
definitions or several tables, use `--file` with explicit `output`
declarations. Inside a query, `model::`
contains the saved model, inputs, decisions and outputs. `solution::` contains
solver results and needs no import. You can define helpers, but cannot add
decisions, requirements or declarations to either reserved module.

```sh
mica query --list plan::
mica query --describe plan::make
mica query plan::production solution::plan::capacity::status
mica query 'for p, m, u where (p, m, u) in model::plan::make and u > 5.0 { p, m, u }'
mica query --expr '"optimal" in solution::status'
mica query --jsonl --file report.mica
```

```mica
// Over a run of the complete model in the quick reference (`mica docs`).
// Declared in the model itself (after `use solution;`, and without
// `model::`), these would print with every run.
use std::sum;

define made(p: string, units: f64) {
    p in model::source::demand and
    units = sum { u for m, u where (p, m, u) in model::plan::make }
}
output large { for p, units where (p, units) in made and units > 10.0 { p, units } }
output binding { for m where (m, "binding") in solution::plan::capacity::status { m } }
output hours { h: model::plan::totalHours }
```

Text tables with more than 20 rows show the first and last five and the
total row count. Above 10 columns, only the first and last four are shown.
Long cells are shortened. Use `--csv` for a complete table or `--jsonl`
for complete rows across tables. An unnamed expression or projection has
the JSONL relation name `result`.

Relation names on the command line may omit `model::`. `--list` prints each
relation's typed columns, row count, and meaning, and says why an empty relation
is empty (e.g. no saved assignment, no LP duals); `--list plan::` filters by
prefix, and `--jsonl` gives structured output. In the `solution` relations below,
`<requirement>` and `<decision>` are model names without the `model::` prefix,
e.g. `solution::plan::capacity::status`, and `keys...` are the declaration's own
parameters.

| Relation | Meaning |
|---|---|
| `status in solution::status` | Solver status, e.g. `"optimal"`, `"infeasible"`. |
| `value in solution::objective` | Saved value of the selected objective; no row if none. |
| `round in solution::round` | Number of solves of the run: 1, or more when lazy requirements added instances between them. |
| `(name, value) in solution::metric` | Recorded metrics: `best_bound`, `mip_gap`, `solve_seconds`, `grounding_seconds` (wall time to ground the model across all rounds), `simplex_iterations`, `ipm_iterations`, `crossover_iterations`, `pdlp_iterations`, `mip_nodes`, `solver_warnings`, `solver_warnings_dropped`, `verification_violations` (rows, bounds, integrality and disjunctions) and `verification_dual_violations` for LPs. Only available metrics appear. |
| `(keys..., status) in solution::<requirement>::status` | `"violated"`, `"binding"`, or `"slack"` per instance, with the assignment-check tolerances (absolute 1e-6, relative 1e-9); violated wins over binding. |
| `(keys..., slack) in solution::<requirement>::slack` | Tightest normalized slack over the instance's comparisons; negative when violated, about 0 for satisfied equalities. |
| `(keys..., index, activity, bound, limit) in solution::<requirement>::comparison` | Each grounded comparison of the instance (`index` from 0): its activity and one row per finite bound (`bound` is `"lower"` or `"upper"`), in normalized units. |
| `(keys..., price) in solution::<requirement>::shadowPrice` | LP dual of the instance's comparison, for instances with exactly one comparison. |
| `(keys..., index, kind, decision, decisionKeys, column, coefficient) in solution::<requirement>::term` | The terms of each grounded comparison (`index` as in `comparison`): `coefficient` times the decision column `column` of the instance of `decision` whose keys are written in `decisionKeys` (e.g. `"A", 3`). `kind` is `"decision"`, or `"indicator"` for the binary that switches an alternative of an `or`, `implies` or `not` on; an indicator carries the requirement's own name and keys. Needs no solution. |
| `(keys..., index, bound, limit) in solution::<requirement>::limit` | The finite bounds of each grounded comparison as the solver has them, one row per bound (`"lower"` or `"upper"`). Needs no solution. |
| `(keys..., columns...) in solution::<decision>::value` | Saved value of each decision column, as `model::<decision>`; the name a model reads between solves (*Lazy requirements*). |
| `(keys..., column, bound, limit) in solution::<decision>::bound` | The finite bounds of each decision column in the solver model, one row per bound. |
| `(keys..., columns...) in solution::<decision>::reducedCost` | LP reduced cost of each decision column. |
| `(objective, keys..., columns...) in solution::<decision>::contribution` | Objective coefficient times saved value of each decision column, per objective name. |
| `keys... in solution::<requirement>::inConflict` | Instance takes part in the diagnosed conflict. For a requirement without keys, read `solution::<requirement>::inConflict` as a Boolean scalar. |
| `(name, keys, bound, limit, multiplier) in solution::certificate` | The LP infeasibility proof: each comparison bound with its weight; the weighted sum of these comparisons is a contradiction. |
| `(line, text) in solution::diagnosis` | The infeasibility diagnosis as text: the derivation or certificate, source excerpts, and next steps. |
| `(kind, name, keys, bound) in solution::iis` | A minimal conflicting set of the LP relaxation: requirement comparison bounds and decision bounds (`kind` is `"requirement"` or `"decision"`). Computed only when queried; the reduction stops after 10 s with a note. |
| `(name, failures) in solution::checks` | Assignment checks of a run with a saved assignment, the same checks that verify every solve: `decisions` (bounds, integrality), `requirements` (violated instances), `objective` (recomputed value differs from the saved one). |
| `(name, keys, column, value, problem) in solution::invalidDecision` | Decision values outside their bounds or not integral (`problem` is `"bounds"` or `"integrality"`; integrality within 1e-5). |
| `(name, keys, slack) in solution::violations` | One row per violated requirement instance, with signed slack. |
| `(id, kind, name, keys, index, excess) in solution::verificationFailures` | One row per primal failure beyond tolerance. Zero-based `index` identifies a matrix column (`lower_bound`, `upper_bound`, `integrality`), matrix row (`constraint`) or root (`alternative`). |
| `(requirement, keys, alternative, column, origin, controller, controllerKeys, activeWhen, value, active, excess) in solution::indicators` | One row per logical alternative. `column` identifies its binary (`decision` or generated `indicator`); `activeWhen` is true for activation at 1. `active` uses the 0.5 threshold. `excess` tests the original branch even if inactive. |
| `(id, round, category, message, occurrences) in solution::solverWarnings` | Solver messages captured by callback, grouped by solve round and message. Available even without an assignment. |
| `(name, keys, column) in solution::disconnected` | Decision columns the solve cannot depend on: no constraint path to the selected objective (so also every column in no comparison and no objective), or, for feasibility models, in no comparison (computed when queried). |
| `(name, keys, satisfied) in solution::constant` | Grounded comparisons without decisions, and whether they hold. |
| `(name, keys) in solution::emptyRequirement` | Requirement instances without comparisons. |
| `(name, kind, line, text) in solution::source` | First source line of every declaration in the saved model. |
| `(change, kind, name, keys, column) in solution::domainChange` | With `--baseline <run>`: decision columns, requirement instances, and objectives `"added"` or `"removed"` since that run, matched by kind, name, typed keys, and decision column (0 for requirements and objectives). |

#### Checking input data

The model's data relations are available too, so check input data here rather
than in the source files: join, filter, negate, and aggregate them under `model::`, with the model's own names
and types. They work on infeasible runs, where they often find several data
problems while a conflict diagnosis reports one.

```mica
// The model's input relations, e.g.
//   define source::machine(m: string, hours: f64)               { @"duckdb://machines"(m, hours) }
//   define source::recipe(p: string, m: string, rate: f64)      { @"duckdb://recipes"(p, m, rate) }
//   define source::demand(p: string, units: f64)                { @"csv://demand"(p, units) }

use std::{min, sum};

// Recipes that cannot produce even one unit on their machine.
output tooSlow { for product, machine, rate, hours where (product, machine, rate) in model::source::recipe and (machine, hours) in model::source::machine and rate > hours { product, machine, rate, hours } }
// Demand that no recipe can serve.
output noRecipe { for product, units where (product, units) in model::source::demand and not (product, _, _) in model::source::recipe { product, units } }
// Hours needed at each product's fastest rate versus hours available.
define fastest(p: string, rate: f64) { p in model::source::demand and rate = min { r for m, r where (p, m, r) in model::source::recipe } orelse 0.0 }
define needed(p: string, hours: f64) { exists units, rate { (p, units) in model::source::demand and (p, rate) in fastest and hours = units * rate } }
output totals {
    needed: sum { h for p, h where (p, h) in needed },
    available: sum { h for m, h where (m, h) in model::source::machine }
}
```

#### Common questions

Whole relations need no Mica: `mica query amount`,
`mica query solution::plan::capacity::status`, `mica query solution::diagnosis`.
For filters, joins, and aggregates, enter a projection at `query>` or
quote it as `mica query 'for ... { ... }'`.

The `amount` queries use the first model in this reference; `plan::capacity`
queries use the complete model in the quick reference.

| Question | Expression |
|---|---|
| Nonzero decisions | `for k, value where (k, value) in model::amount and value > 0.0 { k, value }` |
| Number of failed primal checks | `std::count { for id where (id, _, _, _, _, _) in solution::verificationFailures }` |
| Violated instances across all requirements | `for (name, keys, slack) in solution::violations { name, keys, slack }` |
| Instance counts of one requirement by status | `for status where status = "violated" or status = "binding" or status = "slack" { status, n: std::count { for k where (k, status) in solution::plan::capacity::status } }` |
| Violated instances of one requirement | `for k, slack where (k, "violated") in solution::plan::capacity::status and (k, slack) in solution::plan::capacity::slack { k, slack }` |
| Binding instances of one requirement | `for k where (k, "binding") in solution::plan::capacity::status { k }` |
| Per-comparison activity and bounds | `for k, i, activity, bound, limit where (k, i, activity, bound, limit) in solution::plan::capacity::comparison { k, i, activity, bound, limit }` |
| Objective contributions | `for k, c where ("total", k, c) in solution::amount::contribution { k, c }` |
| LP shadow prices / reduced costs | `for k, p where (k, p) in solution::plan::capacity::shadowPrice { k, p }`, `(p, m, r) in solution::plan::make::reducedCost` |

`_` is handy for unused columns: `(k, _, activity, _, _) in solution::plan::capacity::comparison`.
The `mica query` overview counts violated, binding and slack instances.
`solution::checks` counts failures only, grouping them by what was checked.
Status and slack relations have no rows without a saved assignment; LP
relations have no rows for MIPs or runs without saved duals. Conflict
relations have rows only for infeasible runs. Requirements themselves are not
relations after solving; use their `solution` relations. Outputs and `mica
query` read the run's snapshot of its input tables in `.mica/mica.db`, not the input
database as it is now. `--jsonl` prints one object per row; `--csv` a single table.

### What-ifs

To save a scenario or change input data, put the change in its own file and
include it through a profile. Here is the nine-widget alternative as a saved run:

```mica
// src/what_if.mica: at most 9 widgets on machine A (the quick reference's model).
module what_if {
    use plan::make;
    require fewerWidgetsOnA { make["widget", "A"] <= 9.0 }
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
mica run --profile what_if
mica query --baseline <original-run-id> solution::domainChange
mica explain --baseline <original-run-id> plan::totalHours
```

#### Changing relations

`insert`, `remove` and `update` take their types and keys from the target.
The target must be a relation. A module `let` is a constant. A scalar
has an empty key: `update fee { 3.0 }` replaces its one row if present.
Write literal rows or list **all columns in order** as in a full row, without
`->`. A formula body can use local bindings, membership and field reads:

```mica
define route(w: string, s: string) -> (cost: f64, cap: f64) {
    ("A", "X", 2.0, 10.0); ("B", "X", 3.0, 5.0)
}
remove route(w, _, _, _) { w = "B" }
update route(w, s, _, cap) {
    let old = route[w, s].cap;
    (w, s) in route and w = "A" and cap = old + 2.0
}
insert route { ("A", "Y", 4.0, 8.0) }
expect changed { ("A", "X", 2.0, 12.0) in route and not ("B", _, _, _) in route and ("A", "Y") in route }
```

The `_` arguments in `remove` match any values. In `update`, `_` keeps
the cost for the specified key. `insert` must supply every value.
Here is a scenario for the quick reference's production plan:

```mica
// src/what_if.mica: machine B is down, gizmo demand drops to 1, and every
// demand of more than 5 grows by 10% (the quick reference's model).
module what_if {
    use source::{demand, machine, recipe};

    remove machine(m, _) { m = "B" }
    remove recipe(_, m, _) { m = "B" }
    update demand(p, q) { p = "gizmo" and q = 1.0 }
    update demand(p, q) { exists old { (p, old) in demand and old > 5.0 and q = 1.1 * old } }
}
```

- `update` replaces rows of a relation with a key (see *Keys*): its head
  lists the relation's columns, key columns pick the row, `_` keeps a
  column's value, and the body gives the others. It only replaces rows the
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
  decisions. Read the changed relation by its own name.
- Name the target with a qualified path or a name brought in by `use`.
  Columns and types come from that relation: heads need no types, and `_` in
  a `remove` or `update` head matches any value.
- A change applies after the relation's fixed point: its own rules read it
  unchanged, every other declaration reads it changed. So changing a derived
  relation changes what reads it, but not how it is computed: removing
  `(1, 3) in reach` from a transitive closure keeps `(1, 4) in reach`, and inserting
  `(9, 1) in reach` does not add `(9, 2) in reach`. To have a change flow through a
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

The run prints the backend's status separately from verification. If checks
fail, the solution line warns and reports the failures even if the backend
reported `optimal`.

`solution::checks` recomputes a saved assignment: decision values outside their
bounds, non-integral, or missing (`decisions`, detailed in
`solution::invalidDecision`), violated requirement instances
(`requirements`), and a recomputed selected objective that differs from the
saved one (`objective`). A requirement instance is binding if any of its
comparisons is binding; violations take precedence.

`mica query solution::violations` lists the affected instances. For the exact
count in `verification_violations`, use `mica query solution::verificationFailures`.
One instance may fail several rows and also fail the check that at least one
alternative holds as stated. Inactive native rows are skipped. A decision can
fail both bounds and integrality. Objective and dual checks are separate.

Solver warnings alone do not establish a violation. `solver_warnings` counts
all occurrences, including drops. Mica keeps up to 64 distinct round/message
pairs of at most 1024 bytes each. `solver_warnings_dropped` records any
overflow or invalid text. Older snapshots without `solver_warnings` have no
capture record. Querying a snapshot does not read solver logs.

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

When a solve is infeasible, `mica run` diagnoses it once and saves the result; only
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
choose unmet(p: string) -> (units: continuous) { p in demand and units >= 0.0 }
require meetDemand {
    forall p in demand {
        sum { make[p, m] for m } + unmet[p] >= demand[p]
    }
}
define hours -> (t: f64) {
    t = sum { recipe[p, m] * make[p, m] for p, m }
}
define shortfall -> (t: f64) { t = sum { unmet[p] for p } }
minimize hoursWithShortfall { hours + 1000.0 * shortfall }
```

The softened model replaces the objective `totalHours`, because an objective
cannot be read in the model; `hours` computes the same sum as a scalar. The weight (here
1000 per unit) says how much worse a unit of unmet demand is than an hour of
machine time; soften several requirements with different weights to
rank what may give. `mica query model::plan::unmet` then shows how far
each instance falls short, and `--baseline` compares the softened run's
instances with the original.
