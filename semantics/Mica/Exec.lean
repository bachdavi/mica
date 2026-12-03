import Mica.Statistics

/-!
# Executable semantics (data fragment)

A computable reading of `Mica.Reach` for decision-free relations over finite
tables, used as a test oracle. Values are `Value`s; a valuation is partial
(`none`: undefined, or not bound). Formulas evaluate to three values `K`,
following `Tru`/`Fls` clause by clause, except that quantifiers range over
finite *candidates* instead of all values:

* `exists x { φ }` and the locals of an aggregate try every value `x` takes
  in a call of `φ` (any column holding `x`), every value of a definition
  `x = e` in `φ`, every value an aggregate with result `x` may take, and
  undefinedness;
* a rule's free variables are enumerated the same way, in an order where a
  defined variable follows the variables of its expression.

For range-restricted (`safe`) formulas every other value makes the body
false, so the candidates decide the quantifier (`Mica.ExecCorrect`).
Aggregates are decided exactly, float totals by `nearestBits`.

Lifetimes: everything is persistent (no mutation); tables are lists.
-/

namespace Mica.Exec

inductive K where
  | t | f | u
  deriving DecidableEq, Repr, Inhabited

def K.and : K → K → K
  | .f, _ | _, .f => .f
  | .t, .t => .t
  | _, _ => .u

def K.or : K → K → K
  | .t, _ | _, .t => .t
  | .f, .f => .f
  | _, _ => .u

def K.not : K → K
  | .t => .f
  | .f => .t
  | .u => .u

abbrev DEnv := Var → Option Value
abbrev Tables := Rel → List (List Value)

def upd (ν : DEnv) (x : Var) (v : Option Value) : DEnv := fun y => if y = x then v else ν y

def evalTermD (ν : DEnv) : Term → Option Value
  | .var x => ν x
  | .const v => some v
  | .bin op a b => do binop op (← evalTermD ν a) (← evalTermD ν b)
  | .app f a => do fn f (← evalTermD ν a)
  | .test t a b => do strTest t (← evalTermD ν a) (← evalTermD ν b)

def evalArgD (ν : DEnv) : Arg → Option Value
  | .var x => ν x
  | .const v => some v

/-! ## Aggregates -/

def ratAbs (q : Rat) : Rat := if q < 0 then -q else q

/-- `FloatInRange`: `q` rounds to a finite float of format `t`. -/
def floatInRange (t : FloatTy) (q : Rat) : Bool :=
  decide (ratAbs q < (2 : Rat) ^ (t.emax + 1) - (2 : Rat) ^ (t.emax - t.mantissa - 1))

def contributionValueD (c : List Value) : Option Rat := c.getLast?.bind Value.toRat

def totalIsD (ty : AggTy) (q : Rat) (s : Value) : Bool :=
  match ty with
  | .data (.int t) => q.den == 1 && checkInt t q.num == some s
  | .data (.float t) => floatInRange t q && (nearestBits t q).map (Value.float t) == some s
  | _ => false

def totalDefinedD (ty : AggTy) (q : Rat) : Bool :=
  match ty with
  | .data (.int t) => (checkInt t q.num).isSome
  | .data (.float t) => floatInRange t q
  | _ => true

def totalD (C : List (List Value)) : Rat := (C.map fun c => (contributionValueD c).getD 0).sum

def extremumD (ord : Ordering) (C : List (List Value)) (s : Value) : Bool :=
  C.any (fun c => c.getLast? == some s) &&
    C.all fun c => match c.getLast? with
      | some w => compareValues w s != some ord
      | none => false

def numericD (a : Agg) (C : List (List Value)) : Bool :=
  !a.kind.numeric || C.all fun c => (contributionValueD c).isSome

/-- `AggDefined` over distinct contributions. -/
def aggDefinedD (a : Agg) (C : List (List Value)) : Bool :=
  numericD a C && match a.kind with
    | .sum => totalDefinedD a.ty (totalD C)
    | .avg => C.isEmpty || totalDefinedD a.ty (totalD C / C.length)
    | .stat s => statDefinedD s C
    | .count | .min | .max => true

/-- `AggRel` over distinct contributions. -/
def aggRelD (a : Agg) (C : List (List Value)) (s : Value) : Bool :=
  numericD a C && match a.kind with
    | .count => s == .u64 C.length
    | .sum => totalIsD a.ty (totalD C) s
    | .avg => !C.isEmpty && totalIsD a.ty (totalD C / C.length) s
    | .min => extremumD .lt C s
    | .max => extremumD .gt C s
    | .stat st => statRelD st C s

/-- The value of an aggregate, if any. -/
def aggValueD (a : Agg) (C : List (List Value)) : Option Value :=
  if !numericD a C then none else
  let total (q : Rat) : Option Value := match a.ty with
    | .data (.int t) => if q.den = 1 then checkInt t q.num else none
    | .data (.float t) => if floatInRange t q then (nearestBits t q).map (.float t) else none
    | _ => none
  let lasts := C.filterMap List.getLast?
  let pick (ord : Ordering) := lasts.find? fun v => lasts.all fun w => compareValues w v != some ord
  match a.kind with
  | .count => some (.u64 C.length)
  | .sum => total (totalD C)
  | .avg => if C.isEmpty then none else total (totalD C / C.length)
  | .min => pick .lt
  | .max => pick .gt
  | .stat s => statValueD s C

/-! ## Formulas -/

/-- Values `x` takes in a call of `φ` (any position, any polarity). -/
def atomVals (T : Tables) (x : Var) : Formula → List Value
  | .atom r args =>
    (args.zipIdx.filterMap fun (a, i) => if a = .var x then some i else none).flatMap fun i =>
      (T r).filterMap (·[i]?)
  | .and φ ψ | .or φ ψ => atomVals T x φ ++ atomVals T x ψ
  | .not φ | .ex _ φ | .reduce _ φ _ => atomVals T x φ
  | _ => []

/-- Variables the defined variable `x` depends on, if `φ` defines `x` (by
`bind` or as an aggregate result). -/
def dependencies (x : Var) : Formula → Option (List Var)
  | .bind y e => if y = x then some e.vars else none
  | .and φ ψ | .or φ ψ => (dependencies x φ).orElse fun _ => dependencies x ψ
  | .not φ | .ex _ φ => dependencies x φ
  | .reduce locals body aggs => (aggs.find? (·.result = x)).map fun a => outer locals body a
  | _ => none

/-- Order `vars` so that a variable defined by `bind` or an aggregate follows
the variables it reads. -/
def order (vars : List Var) (φ : Formula) : List Var :=
  go vars.length [] vars
where
  go : Nat → List Var → List Var → List Var
    | 0, done, rest => done ++ rest
    | fuel + 1, done, rest =>
      match rest.find? fun x => match dependencies x φ with
          | some deps => deps.all fun y => y = x || y ∉ rest
          | none => true with
      | some x => go fuel (done ++ [x]) (rest.erase x)
      | none => done ++ rest

/-- `l` without repeats (the last occurrence of each element stays). -/
def uniq [DecidableEq α] : List α → List α
  | [] => []
  | a :: l => if a ∈ uniq l then uniq l else a :: uniq l

/-- Every sublist of `l`. -/
def subsets : List α → List (List α)
  | [] => [[]]
  | a :: l => subsets l ++ (subsets l).map (a :: ·)

/-- Distinct defined argument tuples of the members among `envs` where
`body` holds. -/
def contributions (envs : List DEnv) (body : DEnv → Bool) (a : Agg) : List (List Value) :=
  uniq (envs.filterMap fun ν' => if body ν' then a.args.mapM (evalTermD ν') else none)

/-- The contribution lists an aggregate may range over: the true members'
`TC`, plus any of the further contributions of members that are not false
(undefined members, in or out). Decision 1 (`m = false`) has no undefined
members, so only `TC`. -/
def possible (defs : List DEnv) (body : DEnv → K) (a : Agg) : List (List (List Value)) :=
  let TC := contributions defs (body · == .t) a
  let PC := contributions defs (body · != .f) a
  (subsets (PC.filter (· ∉ TC))).map (TC ++ ·)

/-- Aggregate `a` at `ν`, given every group member `all` (locals possibly
undefined), the members with defined locals `defs`, and the body's truth
`body`. Three-valued when `m` (`Tru`/`Fls` of `Mica.Reach`); decision 1
otherwise: undefined contributions are absent and an undefined total is no
value. -/
def aggK (m : Bool) (locals : List Var) (φ : Formula) (a : Agg) (ν : DEnv) (all defs : List DEnv)
    (body : DEnv → K) : K :=
  let TC := contributions defs (body · == .t) a
  if !m then
    match ν a.result with
    | some s => if aggRelD a TC s then .t else .f
    | none => .f
  else
  let outerDefined := (outer locals φ a).all fun y => (ν y).isSome
  if !outerDefined then (if (ν a.result).isNone then .u else .f) else
  let membersDefined := all.all fun ν' => match body ν' with
    | .t => (a.args.mapM (evalTermD ν')).isSome
    | .f => true
    | .u => false
  match ν a.result with
  | some s =>
    if membersDefined && aggDefinedD a TC && aggRelD a TC s then .t
    else if (possible defs body a).any (aggRelD a · s) then .u else .f
  | none => if membersDefined && aggDefinedD a TC then .f else .u

/-- Values aggregate `a` may take over the contribution lists `Cs`: its
value, or one of a contribution's last two values (an extremum, an
`@argmin`'s result). -/
def aggCands (a : Agg) (Cs : List (List (List Value))) : List Value :=
  Cs.flatMap fun C => (aggValueD a C).toList ++ (C.filterMap List.getLast? ++
    C.filterMap fun c => (last2 c).map (·.1))

mutual

/-- Truth of `φ` at `ν`: three-valued (`Tru`/`Fls`) when `m`, decision 1
(`Sat`, never `u`) otherwise. -/
def k3 (m : Bool) (T : Tables) : Formula → DEnv → K
  | .tt, _ => .t
  | .atom r args, ν =>
    match args.mapM (evalArgD ν) with
    | some t => if (T r).contains t then .t else .f
    | none => .f
  | .bind x e, ν =>
    match evalTermD ν e, ν x with
    | some u, some w => if u = w then .t else .f
    | none, none => if m then .u else .f
    | _, _ => .f
  | .cmp op a b, ν =>
    match evalTermD ν a, evalTermD ν b with
    | some u, some w =>
      match compareValues u w with
      | some o => if op.holds o then .t else .f
      | none => if m then .u else .f
    | _, _ => if m then .u else .f
  | .and φ ψ, ν => (k3 m T φ ν).and (k3 m T ψ ν)
  | .or φ ψ, ν =>
    let l := k3 m T φ ν
    let r := k3 m T ψ ν
    if l == .u || r == .u then .u else l.or r
  | .not φ, ν => (k3 m T φ ν).not
  | .ex x φ, ν =>
    -- A variable that does not occur is witnessed by any value.
    if !φ.free.contains x then k3 m T φ ν else
    let cs := (vals m T x φ ν).eraseDups
    if !m then (if cs.any fun v => k3 m T φ (upd ν x (some v)) == .t then .t else .f)
    else
      let ks := (none :: cs.map some).map fun v => k3 m T φ (upd ν x v)
      if ks.all (· == .f) then .f else if ks.any (· == .u) then .u else .t
  | .reduce locals body aggs, ν =>
    let vars := order locals body
    let all := assignments m T vars body true ν
    let defs := assignments m T vars body false ν
    aggs.foldl (fun acc a => acc.and (aggK m locals body a ν all defs fun ν' => k3 m T body ν')) .t
termination_by φ _ => (sizeOf φ, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; simp +arith)

/-- Values `x` may take in `φ` at `ν`: in calls, as the value of a
definition `x = e`, as a value an aggregate with result `x` may take. A
definition may read variables quantified around it inside `φ`; those are
enumerated over their own candidates (and undefinedness). -/
def vals (m : Bool) (T : Tables) (x : Var) : Formula → DEnv → List Value
  | .atom r args, _ => atomVals T x (.atom r args)
  | .bind y e, ν => if y = x then (evalTermD ν e).toList else []
  | .and φ ψ, ν | .or φ ψ, ν => vals m T x φ ν ++ vals m T x ψ ν
  | .not φ, ν => vals m T x φ ν
  | .ex y φ, ν =>
    if y = x then [] else
    let cs := (vals m T y φ ν).eraseDups
    (none :: cs.map some).flatMap fun v => vals m T x φ (upd ν y v)
  | .reduce locals body aggs, ν =>
    let defs := assignments m T (order locals body) body false ν
    atomVals T x body ++ aggs.flatMap fun a =>
      if a.result = x then aggCands a (possible defs (fun ν' => k3 m T body ν') a) else []
  | _, _ => []
termination_by φ _ => (sizeOf φ, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; simp +arith)

/-- Every assignment of `vars` over their candidates (and undefinedness when
`undefined` is set), extending `ν`. -/
def assignments (m : Bool) (T : Tables) : List Var → Formula → Bool → DEnv → List DEnv
  | [], _, _, ν => [ν]
  | x :: rest, φ, undefined, ν =>
    let cs := (vals m T x φ ν).eraseDups.map some
    (if undefined then none :: cs else cs).flatMap fun v => assignments m T rest φ undefined (upd ν x v)
termination_by vars φ _ _ => (sizeOf φ, vars.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; simp +arith)

end

/-- Candidate values of `x` in `φ` at `ν`. -/
def cands (m : Bool) (T : Tables) (x : Var) (φ : Formula) (ν : DEnv) : List Value :=
  (vals m T x φ ν).eraseDups


/-! ## The verified fragment -/

/-- Variables the candidates of `x` in `φ` read (`vals`): the expressions
defining `x` and the groups of aggregates with result `x`. -/
def srcVars (x : Var) : Formula → List Var
  | .bind y e => if y = x then e.vars else []
  | .and φ ψ | .or φ ψ => srcVars x φ ++ srcVars x ψ
  | .not φ => srcVars x φ
  | .ex y φ =>
    if y = x then []
    else if (srcVars x φ).contains y then (srcVars x φ).filter (· ≠ y) ++ srcVars y φ
    else srcVars x φ
  | .reduce locals body aggs => aggs.flatMap fun a => if a.result = x then outer locals body a else []
  | _ => []

/-- `x` is limited in `φ`: wherever `φ` is not false, `x` takes one of its
candidates. A positive call, a definition `x = e` not reading `x`, or an
aggregate result limits `x`; `and` needs one side, `or` both, `not` none
(a double negation, which elaboration uses for anchors, is transparent). -/
def limited (x : Var) : Formula → Bool
  | .atom _ args => args.contains (.var x)
  | .bind y e => y == x && !e.vars.contains x
  | .and φ ψ => limited x φ || limited x ψ
  | .or φ ψ => limited x φ && limited x ψ
  | .ex y φ => y != x && limited x φ &&
    (!(srcVars x φ).contains y || (limited y φ && !(srcVars y φ).contains x))
  | .reduce locals body aggs =>
    !locals.contains x && aggs.any fun a => a.result == x && !(outer locals body a).contains x
  | .not (.not φ) => limited x φ
  | _ => false

/-- Each local, in enumeration order, is limited, and its candidates read
only earlier locals and free variables of the body. -/
def limitedInOrder (body : Formula) : List Var → Bool
  | [] => true
  | x :: rest => limited x body &&
      (srcVars x body).all (fun y => !(x :: rest).contains y && body.free.contains y) &&
      limitedInOrder body rest

/-- Range restriction: every quantified variable (unless vacuous) and
aggregate local is limited. On safe formulas the candidates decide every quantifier, so `k3` is
the specification (`Mica.ExecCorrect`). Aggregates are data-typed and their
results are not read by their own group. -/
def safe : Formula → Bool
  | .and φ ψ | .or φ ψ => safe φ && safe ψ
  | .not φ => safe φ
  | .ex x φ => safe φ &&
    ((limited x φ && (srcVars x φ).all fun y => y != x && φ.free.contains y) || !φ.free.contains x)
  | .reduce locals body aggs =>
    safe body && limitedInOrder body (order locals body) && (order locals body).isPerm locals &&
      aggs.all fun a => a.ty != .symbolic && !locals.contains a.result && !(outer locals body a).contains a.result
  | _ => true

end Mica.Exec
