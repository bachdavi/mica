import Mica.Value

/-!
# Core Mica

The core calculus that surface Mica (and AIR) elaborates into. Surface
features that are sugar have no core counterpart:

* `forall v in r { φ }` is `not (exists v { r(v) and not φ })`, and
  `forall vs where ψ { φ }` is `not (exists vs { ψ and not φ })`; the
  `forall`s and `implies` that lead a `require` or an `expect` state its
  instance domain (`Decl.require`, `Decl.check`, `Mica.Check`). Elsewhere
  `p implies q` means `not p or q`;
* `_` is a fresh variable quantified around its own call;
* ranges, literal rows and several `define`s of one relation are `facts`
  and unions; namespaces and imports are name resolution;
* `let`, `if`, `in`, comprehensions, `r[k]` and `r[k].field` elaborate to
  scoped formulas. The result columns of a keyed relation follow `->`;
  membership projects its keys. A scalar has the empty key;
* `choose` lowers to `Decl.var`. An entity-valued choice uses binary
  decisions on candidate tuples and an exactly-one requirement. `output`
  and `expect` over solved values are evaluated against concrete rows.

Two distinctions are explicit in the core that the surface leaves to the
planner:

* **Binding vs. testing.** `bind x e` *defines* `x` as the value of `e`
  (syntactic identity of values), while `cmp .eq a b` *tests* equality (for
  decision values: equality of their values under an assignment). Elaboration
  turns a surface equality `x = e` into `bind` only when `x` has no positive
  call occurrence in its scope, so `v = 1.0 and x(v)` and `x(v) and v = 1.0`
  elaborate identically (the call binds `v`, the equality tests it).
* **Anchoring.** `reduce` always yields every group its context supplies,
  with `sum`/`count` 0 when it has no contributions. Elaboration rejects a
  group variable the context does not bind, so every group comes from the
  context. An `orelse` of another aggregate is elaborated as
  `(exists locals { body and value } and reduce) or (not exists ... and
  result = default)`.

Well-formedness (checked by elaboration, assumed by the semantics): call
arguments in symbolic columns (decision values, and derived columns that
carry them) are distinct variables; constants and repeated variables there
are rewritten into `cmp .eq` tests.
-/

namespace Mica

abbrev Var := String
abbrev Rel := String

inductive Term where
  | var (x : Var)
  | const (v : Value)
  | bin (op : BinOp) (a b : Term)
  | app (f : Fn) (a : Term)
  | test (t : StrTest) (a b : Term)
  deriving Repr

/-- A call argument. -/
inductive Arg where
  | var (x : Var)
  | const (v : Value)
  deriving DecidableEq, Repr

/-- Statistics of data: no decision reaches their arguments
(`Mica.Statistics`). -/
inductive Stat where
  | argmin | argmax
  /-- Quantile `p`, the bits of an `f64` in [0, 1]; the median is 0.5. -/
  | quantile (p : UInt64)
  | stddev
  | stringAgg (sep : String)
  deriving DecidableEq, Repr

inductive AggKind where
  | sum | count | min | max | avg
  | stat (s : Stat)
  deriving DecidableEq, Repr

/-- The aggregates that read a number from each contribution. -/
def AggKind.numeric : AggKind → Bool
  | .sum | .min | .max | .avg => true
  | .count | .stat _ => false

/-- The result type of an aggregate, fixed by analysis: a data type, or
`symbolic` when contributions may carry decision values. -/
inductive AggTy where
  | data (t : Ty)
  | symbolic
  deriving DecidableEq, Repr

/-- `kind(args..., result)`: contributions are the distinct tuples of
`args`; numeric aggregates use the last one.

Assumption: elaboration passes a reducer's `for` variables as the leading
`args` (the value last), so "distinct tuples of `args`" is mica.md's "each
distinct assignment of the `for` variables". `orelse` defaults (of reducers
and call arguments), entities, and `insert`/`remove`/`update` have no core
counterpart: elaboration lowers them to the formulas here (`Mica.Sugar`
gives them their meaning). -/
structure Agg where
  kind : AggKind
  ty : AggTy
  args : List Term
  result : Var
  deriving Repr

inductive Formula where
  | tt
  | atom (r : Rel) (args : List Arg)
  | bind (x : Var) (e : Term)
  | cmp (op : CmpOp) (a b : Term)
  | and (φ ψ : Formula)
  | or (φ ψ : Formula)
  | not (φ : Formula)
  | ex (x : Var) (φ : Formula)
  /-- Aggregates over the bindings of `body` that vary only in `locals`;
  every other free variable of `body` is fixed by the context (the groups). -/
  | reduce (locals : List Var) (body : Formula) (aggs : List Agg)
  deriving Repr

/-- Integrality of a decision column. -/
inductive DecKind where
  | real | integer | binary
  deriving DecidableEq, Repr

inductive Sense where
  | minimize | maximize
  deriving DecidableEq, Repr

inductive Decl where
  /-- `define r(params) { body }`; several definitions of `r` are a union. -/
  | defn (r : Rel) (params : List Var) (body : Formula)
  /-- Literal rows (ranges expanded). -/
  | facts (r : Rel) (rows : List (List Value))
  /-- `choose r(keys) -> (cols) { body }`: one decision per key tuple of the
  body's instance domain and column; the body's comparisons on the columns
  are bounds. -/
  | var (r : Rel) (keys : List Var) (cols : List (Var × DecKind)) (body : Formula)
  /-- A requirement: a constraint on decisions. Its instances are the
  valuations of `keys` where `dom` holds, and each must satisfy `cond`.
  The domain is stated, as a check's is: the `forall`s and `implies` that
  lead the body (`Mica.Check`). A requirement that quantifies nothing has
  `dom = tt`, the one empty instance. -/
  | require (r : Rel) (keys : List Var) (dom cond : Formula)
  /-- A check: an integrity constraint on data. Its instances are the
  valuations of `keys` where `dom` holds, and each must satisfy `cond`.
  A check that quantifies nothing has `dom = tt`, the one empty instance.
  `Mica.Check` relates this to the check as written (`forall`, `implies`). -/
  | check (r : Rel) (keys : List Var) (dom cond : Formula)
  | objective (sense : Sense) (r : Rel) (result : Var) (body : Formula)
  deriving Repr

structure Program where
  decls : List Decl
  /-- Key columns: a relation declared with key columns holds at most one
  row per key (`Program.KeyViolated`), checked at run time. -/
  keys : List (Rel × List Nat) := []
  deriving Repr

/-! ## Sugar -/

/-- `forall x in r { φ }`. -/
def Formula.all (x : Var) (r : Rel) (φ : Formula) : Formula :=
  .not (.ex x (.and (.atom r [.var x]) (.not φ)))

/-- `exists x₁ … xₙ { φ }`. -/
def Formula.exs (xs : List Var) (φ : Formula) : Formula :=
  xs.foldr .ex φ

/-! ## Syntactic helpers -/

def Term.vars : Term → List Var
  | .var x => [x]
  | .const _ => []
  | .bin _ a b => a.vars ++ b.vars
  | .app _ a => a.vars
  | .test _ a b => a.vars ++ b.vars

/-- Relations a formula calls. -/
def Formula.rels : Formula → List Rel
  | .tt | .bind .. | .cmp .. => []
  | .atom r _ => [r]
  | .and φ ψ | .or φ ψ => φ.rels ++ ψ.rels
  | .not φ | .ex _ φ | .reduce _ φ _ => φ.rels

/-- Free variables, aggregate results included. -/
def Formula.free : Formula → List Var
  | .tt => []
  | .atom _ args => args.filterMap fun | .var x => some x | .const _ => none
  | .bind x e => x :: e.vars
  | .cmp _ a b => a.vars ++ b.vars
  | .and φ ψ | .or φ ψ => φ.free ++ ψ.free
  | .not φ => φ.free
  | .ex x φ => φ.free.filter (· ≠ x)
  | .reduce locals body aggs =>
    (body.free ++ aggs.flatMap fun a => a.args.flatMap Term.vars).filter (· ∉ locals) ++ aggs.map (·.result)

/-- Every variable a reduce reads outside its locals, for aggregate `a`. -/
def outer (locals : List Var) (body : Formula) (a : Agg) : List Var :=
  (body.free ++ a.args.flatMap Term.vars).filter (· ∉ locals)

/-! ## Instance domains and dependencies (see `Mica.Program`) -/

/-- The variables among call arguments. -/
def argVars (args : List Arg) : List Var :=
  args.filterMap fun | .var x => some x | .const _ => none

/-- The number of key columns of `r` if a `var` declaration defines it. -/
def Program.varKeys (P : Program) (r : Rel) : Option Nat :=
  P.decls.findSome? fun
    | .var r' keys _ _ => if r' = r then some keys.length else none
    | _ => none

/-- A combination of comparisons (`and`, `or`, `not`), calling no relation:
in a domain, it is read like a single comparison. -/
def Formula.pureCmp : Formula → Bool
  | .cmp .. => true
  | .and φ ψ | .or φ ψ => φ.pureCmp && ψ.pureCmp
  | .not φ => φ.pureCmp
  | _ => false

/-- `Formula.dom varKeys data keys φ`: the instance domain of `φ` with key
variables `keys`, where `data r` holds for decision-independent relations
and `varKeys r` is the number of key columns of a `var` relation `r`. A call
of a `var` relation binds its key columns: its decision columns are
quantified away (`exists cols { r(keys, cols) }`), since which keys a `var`
relation has does not depend on the decisions. -/
def Formula.dom (varKeys : Rel → Option Nat) (data : Rel → Prop) [DecidablePred data] (keys : List Var) :
    Formula → Option Formula
  | .and φ ψ => do pure (.and (← φ.dom varKeys data keys) (← ψ.dom varKeys data keys))
  | .ex x φ => (φ.dom varKeys data keys).map (.ex x)
  | .atom r args =>
    if data r then some (.atom r args) else
    match varKeys r with
    | some n => some (Formula.exs (argVars (args.drop n)) (.atom r args))
    | none => some .tt
  | .cmp op a b =>
    if ∀ v ∈ a.vars ++ b.vars, v ∈ keys then some (.cmp op a b) else some .tt
  | .bind x e => if ∀ v ∈ x :: e.vars, v ∈ keys then some (.bind x e) else some .tt
  | .or φ ψ =>
    if (Formula.or φ ψ).rels.all (fun r => decide (data r)) ∧ ∀ v ∈ (Formula.or φ ψ).free, v ∈ keys then
      some (.or φ ψ)
    else if (Formula.or φ ψ).pureCmp then some .tt else none
  | .not φ =>
    if φ.rels.all (fun r => decide (data r)) ∧ ∀ v ∈ φ.free, v ∈ keys then some (.not φ) else some .tt
  | .reduce locals body aggs =>
    if body.rels.all (fun r => decide (data r)) ∧ ∀ v ∈ (Formula.reduce locals body aggs).free, v ∈ keys then
      some (.reduce locals body aggs)
    else some .tt
  | .tt => some .tt

/-- Variables a domain binds by calls: their arguments, outside the
`exists` that binds them. -/
def Formula.callVars : Formula → List Var
  | .atom _ args => argVars args
  | .and φ ψ => φ.callVars ++ ψ.callVars
  | .ex x φ => φ.callVars.filter (· ≠ x)
  | _ => []

/-- Variables a domain defines from `bound` ones (`j = k`: an alias). -/
def Formula.aliasVars (bound : List Var) : Formula → List Var
  | .bind x e => if e.vars.all (· ∈ bound) then [x] else []
  | .and φ ψ => φ.aliasVars bound ++ ψ.aliasVars bound
  | .ex x φ => (φ.aliasVars bound).filter (· ≠ x)
  | _ => []

/-- Every key is bound by a call of the domain or an alias of one. -/
def Formula.bindsKeys (keys : List Var) (δ : Formula) : Bool :=
  let bound := δ.callVars
  keys.all fun k => k ∈ bound || k ∈ δ.aliasVars bound

/-- Variables of `φ`'s calls in the positive scope of `and` and `exists` that
hold data: the arguments of decision-independent calls and the key columns
of `var` calls (`varKeys`). Variables are unique, so scopes need no care. -/
def Formula.dataVars (varKeys : Rel → Option Nat) (data : Rel → Prop) [DecidablePred data] : Formula → List Var
  | .atom r args =>
    if data r then argVars args else
    match varKeys r with
    | some n => argVars (args.take n)
    | none => []
  | .and φ ψ => φ.dataVars varKeys data ++ ψ.dataVars varKeys data
  | .ex _ φ => φ.dataVars varKeys data
  | _ => []

/-- Variables `φ` defines from `bound` ones in the positive scope of `and`
and `exists`: `x = e` with every variable of `e` bound, and the results of
an aggregate of data whose outer variables are bound. -/
def Formula.defined (data : Rel → Prop) [DecidablePred data] (bound : List Var) : Formula → List Var
  | .bind x e => if e.vars.all (· ∈ bound) then [x] else []
  | .and φ ψ => φ.defined data bound ++ ψ.defined data bound
  | .ex _ φ => φ.defined data bound
  | .reduce locals body aggs =>
    if body.rels.all (fun r => decide (data r)) &&
        (Formula.reduce locals body aggs).free.all (fun v => v ∈ bound || aggs.any (·.result == v)) then
      aggs.map (·.result)
    else []
  | _ => []

/-- The number of definitions and aggregate results in the positive scope
of `and` and `exists`: a bound on the rounds `closeDefined` needs. -/
def Formula.definitions : Formula → Nat
  | .bind .. => 1
  | .and φ ψ => φ.definitions + ψ.definitions
  | .ex _ φ => φ.definitions
  | .reduce _ _ aggs => aggs.length
  | _ => 0

/-- `bound` closed under `φ.defined` (`n` rounds). -/
def closeDefined (data : Rel → Prop) [DecidablePred data] (φ : Formula) : Nat → List Var → List Var
  | 0, bound => bound
  | n + 1, bound => closeDefined data φ n (bound ++ φ.defined data bound)

/-- The variables whose comparisons and definitions select instances: the
keys, data variables, and variables defined from them, transitively (a
round that defines nothing new is the fixpoint, so one round per definition
suffices). -/
def Formula.selecting (varKeys : Rel → Option Nat) (data : Rel → Prop) [DecidablePred data] (keys : List Var)
    (φ : Formula) : List Var :=
  closeDefined data φ φ.definitions (keys ++ φ.dataVars varKeys data)

/-- A requirement's or decision's instance domain: its data calls,
comparisons and definitions, exactly as in a `def` (calls that share no
variable with the keys included); comparisons on decision values are the
constraints. -/
def Formula.domain (varKeys : Rel → Option Nat) (data : Rel → Prop) [DecidablePred data] (keys : List Var)
    (φ : Formula) : Option Formula :=
  φ.dom varKeys data (φ.selecting varKeys data keys)

/-- The instance domain of a declaration body (decision 3): the
decision-independent calls connected to the keys, and comparisons and
definitions among keys (`Formula.domain` without `var` relations), when they
bind every key, so a key without a matching decision is a false instance;
otherwise the keys of the body's `var` calls bind them too. A call that binds
no key (`r1(1)`, or every call of a keyless requirement) is an assertion. -/
def Formula.instDom (varKeys : Rel → Option Nat) (data : Rel → Prop) [DecidablePred data] (keys : List Var)
    (φ : Formula) : Option Formula :=
  match φ.domain (fun _ => none) data keys with
  | none => none
  | some δ => if δ.bindsKeys keys then some δ else φ.domain varKeys data keys

theorem instDom_spec {varKeys : Rel → Option Nat} {data : Rel → Prop} [DecidablePred data] {keys : List Var}
    {φ δ : Formula} (h : φ.instDom varKeys data keys = some δ) :
    ∃ (vk : Rel → Option Nat), φ.dom vk data (φ.selecting vk data keys) = some δ := by
  unfold Formula.instDom Formula.domain at h
  split at h
  · cases h
  · rename_i δ1 h0
    split at h
    · cases h; exact ⟨_, h0⟩
    · exact ⟨_, h⟩

theorem rels_exs (φ : Formula) : ∀ xs : List Var, (Formula.exs xs φ).rels = φ.rels
  | [] => rfl
  | _ :: xs => by simp only [Formula.exs, List.foldr_cons, Formula.rels]; exact rels_exs φ xs

/-- Relations a declaration defines. -/
def Decl.defines : Decl → Option Rel
  | .defn r .. | .facts r _ | .var r .. => some r
  | _ => none

/-- Relations a declaration's body calls. -/
def Decl.uses : Decl → List Rel
  | .defn _ _ body | .var _ _ _ body | .objective _ _ _ body => body.rels
  | .require _ _ dom cond | .check _ _ dom cond => dom.rels ++ cond.rels
  | .facts .. => []

/-! ## Reached definitions (see `Mica.Reach`) -/

/-- The conjuncts of a formula (nested `and` flattened). -/
def Formula.conjuncts : Formula → List Formula
  | .and φ ψ => φ.conjuncts ++ ψ.conjuncts
  | φ => [φ]

/-- A conjunction of formulas (`tt` for none). -/
def Formula.conj : List Formula → Formula
  | [] => .tt
  | φ :: rest => .and φ (Formula.conj rest)

/-- Variables a conjunct defines from one of `S`: `y` of `y = e` with `e`
reading `S`, an aggregate result whose group or contributions read `S`. -/
def Formula.definedFrom (S : List Var) : Formula → List Var
  -- The value and fallback branches of `orelse` define the same result.
  -- If either depends on S, neither can supply that result as a guard.
  | .or φ ψ | .and φ ψ => φ.definedFrom S ++ ψ.definedFrom S
  | .bind y e => if e.vars.any S.contains then [y] else []
  | .reduce locals body aggs =>
    aggs.filterMap fun a => if (outer locals body a).any S.contains then some a.result else none
  | _ => []

/-- `S` closed under the definitions of `ctx` that read it (`n` rounds). -/
def dependents (ctx : List Formula) : Nat → List Var → List Var
  | 0, S => S
  | n + 1, S => dependents ctx n (S ++ ctx.flatMap (Formula.definedFrom S))

/-- The candidates of a conjunct that reads `S`: its calls, definitions and
aggregates that do not read `S`, through `and`, `or` and `exists`. Comparisons
and negations only select among candidates, and are left out. An evaluator
enumerates them to find the values a definition is computed from, when
nothing that runs before the definition supplies those. -/
def Formula.candidates (S : List Var) : Formula → Formula
  | .and φ ψ => .and (φ.candidates S) (ψ.candidates S)
  | .or φ ψ => .or (φ.candidates S) (ψ.candidates S)
  | .ex x φ => .ex x (φ.candidates S)
  | .atom r args => if (Formula.atom r args).free.any S.contains then .tt else .atom r args
  | .bind x e => if (Formula.bind x e).free.any S.contains then .tt else .bind x e
  | .reduce locals body aggs =>
    if (Formula.reduce locals body aggs).free.any S.contains then .tt else .reduce locals body aggs
  | .tt | .cmp .. | .not _ => .tt

/-- The guards of a definition among the conjuncts `ctx` around it, `xs` being
its variable and the results of the aggregates around it. A conjunct that
reads none of `xs` nor a variable defined from one is a guard: an evaluator
can run it before the definition, and a false one rules the definition out.
Of a conjunct that does read one, its candidates are (`Formula.candidates`):
in `((a(x) and z > 1) or b(x)) and z = x + 1` the definition of `z` is
computed for the `x` of `a` and `b`. -/
def guardOf (ctx : List Formula) (xs : List Var) : Formula :=
  let S := dependents ctx (ctx.length + 1) xs
  Formula.conj (ctx.map fun o => if o.free.any S.contains then o.candidates S else o)

/-- Every definition `x = e` in `φ` with its guards, `ctx` being the conjuncts
around `φ`: the conjuncts of every enclosing `and`, through `exists`, `not`,
both branches of `or`, and aggregate bodies — the places an evaluator reaches
a definition before knowing whether the whole formula holds. -/
def Formula.reachedDefsIn (outs : List Var) : List Formula → Formula → List (Formula × Term)
  | ctx, .and φ ψ => φ.reachedDefsIn outs (ctx ++ ψ.conjuncts) ++ ψ.reachedDefsIn outs (ctx ++ φ.conjuncts)
  | ctx, .bind x e => [(guardOf ctx (x :: outs), e)]
  | ctx, .or φ ψ => φ.reachedDefsIn outs ctx ++ ψ.reachedDefsIn outs ctx
  | ctx, .not φ | ctx, .ex _ φ => φ.reachedDefsIn outs ctx
  | ctx, .reduce _ φ aggs => φ.reachedDefsIn (outs ++ aggs.map (·.result)) ctx
  | _, _ => []

/-- The definitions of `φ` with their guards. -/
def Formula.reachedDefs (φ : Formula) : List (Formula × Term) := φ.reachedDefsIn [] []

/-- The formula whose valuations a reached definition is enumerated over: its
guards, and its expression (so the expression's variables are enumerated). -/
def reachedScope (g : Formula × Term) : Formula := .and g.1 (.cmp .eq g.2 g.2)

theorem conj_rels : ∀ (l : List Formula), ∀ q ∈ (Formula.conj l).rels, ∃ o ∈ l, q ∈ o.rels
  | [], q, h => by simp [Formula.conj, Formula.rels] at h
  | o :: rest, q, h => by
    simp only [Formula.conj, Formula.rels, List.mem_append] at h
    rcases h with h | h
    · exact ⟨o, List.mem_cons_self .., h⟩
    · obtain ⟨o', ho', h'⟩ := conj_rels rest q h
      exact ⟨o', List.mem_cons_of_mem _ ho', h'⟩

theorem conjuncts_rels : ∀ (φ : Formula), ∀ o ∈ φ.conjuncts, ∀ q ∈ o.rels, q ∈ φ.rels
  | .and φ ψ, o, ho, q, hq => by
    simp only [Formula.conjuncts, List.mem_append] at ho
    simp only [Formula.rels, List.mem_append]
    rcases ho with ho | ho
    · exact .inl (conjuncts_rels φ o ho q hq)
    · exact .inr (conjuncts_rels ψ o ho q hq)
  | .tt, o, ho, q, hq | .atom .., o, ho, q, hq | .bind .., o, ho, q, hq | .cmp .., o, ho, q, hq
  | .or .., o, ho, q, hq | .not _, o, ho, q, hq | .ex .., o, ho, q, hq | .reduce .., o, ho, q, hq => by
    simp only [Formula.conjuncts, List.mem_singleton] at ho; subst ho; exact hq

theorem candidates_rels (S : List Var) : ∀ (φ : Formula), ∀ q ∈ (φ.candidates S).rels, q ∈ φ.rels
  | .and φ ψ, q, h => by
    simp only [Formula.candidates, Formula.rels, List.mem_append] at h ⊢
    exact h.imp (candidates_rels S φ q) (candidates_rels S ψ q)
  | .or φ ψ, q, h => by
    simp only [Formula.candidates, Formula.rels, List.mem_append] at h ⊢
    exact h.imp (candidates_rels S φ q) (candidates_rels S ψ q)
  | .ex x φ, q, h => by
    simp only [Formula.candidates, Formula.rels] at h ⊢
    exact candidates_rels S φ q h
  | .atom r args, q, h => by
    simp only [Formula.candidates] at h
    split at h
    · simp [Formula.rels] at h
    · exact h
  | .bind x e, q, h => by
    simp only [Formula.candidates] at h
    split at h
    · simp [Formula.rels] at h
    · exact h
  | .reduce locals body aggs, q, h => by
    simp only [Formula.candidates] at h
    split at h
    · simp [Formula.rels] at h
    · exact h
  | .tt, q, h | .cmp .., q, h | .not _, q, h => by simp [Formula.candidates, Formula.rels] at h

theorem guardOf_rels {ctx : List Formula} {xs : List Var} {q : Rel} (h : q ∈ (guardOf ctx xs).rels) :
    ∃ o ∈ ctx, q ∈ o.rels := by
  obtain ⟨o', ho', hq⟩ := conj_rels _ q h
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ho'
  refine ⟨o, ho, ?_⟩
  split at hq
  · exact candidates_rels _ o q hq
  · exact hq

/-- A reached definition's guards call only relations of the formula and its
context. -/
theorem reachedDefsIn_rels {R : List Rel} : ∀ (φ : Formula) (outs : List Var) (ctx : List Formula),
    (∀ o ∈ ctx, ∀ q ∈ o.rels, q ∈ R) → (∀ q ∈ φ.rels, q ∈ R) →
    ∀ g ∈ φ.reachedDefsIn outs ctx, ∀ q ∈ g.1.rels, q ∈ R
  | .and φ ψ, outs, ctx, hc, hφ, g, hg, q, hq => by
    simp only [Formula.reachedDefsIn, List.mem_append] at hg
    have h1 : ∀ q ∈ φ.rels, q ∈ R := fun q h => hφ q (by simp [Formula.rels, h])
    have h2 : ∀ q ∈ ψ.rels, q ∈ R := fun q h => hφ q (by simp [Formula.rels, h])
    rcases hg with hg | hg
    · refine reachedDefsIn_rels φ outs _ (fun o ho q hq => ?_) h1 g hg q hq
      rcases List.mem_append.mp ho with ho | ho
      · exact hc o ho q hq
      · exact h2 q (conjuncts_rels ψ o ho q hq)
    · refine reachedDefsIn_rels ψ outs _ (fun o ho q hq => ?_) h2 g hg q hq
      rcases List.mem_append.mp ho with ho | ho
      · exact hc o ho q hq
      · exact h1 q (conjuncts_rels φ o ho q hq)
  | .bind x e, outs, ctx, hc, _, g, hg, q, hq => by
    simp only [Formula.reachedDefsIn, List.mem_singleton] at hg; subst hg
    obtain ⟨o, ho, hq⟩ := guardOf_rels hq
    exact hc o ho q hq
  | .or φ ψ, outs, ctx, hc, hφ, g, hg, q, hq => by
    simp only [Formula.reachedDefsIn, List.mem_append] at hg
    rcases hg with hg | hg
    · exact reachedDefsIn_rels φ outs ctx hc (fun q h => hφ q (by simp [Formula.rels, h])) g hg q hq
    · exact reachedDefsIn_rels ψ outs ctx hc (fun q h => hφ q (by simp [Formula.rels, h])) g hg q hq
  | .not φ, outs, ctx, hc, hφ, g, hg, q, hq =>
    reachedDefsIn_rels φ outs ctx hc (fun q h => hφ q (by simpa [Formula.rels] using h)) g hg q hq
  | .ex _ φ, outs, ctx, hc, hφ, g, hg, q, hq =>
    reachedDefsIn_rels φ outs ctx hc (fun q h => hφ q (by simpa [Formula.rels] using h)) g hg q hq
  | .reduce _ φ aggs, outs, ctx, hc, hφ, g, hg, q, hq =>
    reachedDefsIn_rels φ _ ctx hc (fun q h => hφ q (by simpa [Formula.rels] using h)) g hg q hq
  | .tt, _, _, _, _, g, hg, _, _ | .atom .., _, _, _, _, g, hg, _, _ | .cmp .., _, _, _, _, g, hg, _, _ => by
    simp [Formula.reachedDefsIn] at hg

theorem reachedDefs_rels {φ : Formula} {g : Formula × Term} (hg : g ∈ φ.reachedDefs) :
    ∀ q ∈ g.1.rels, q ∈ φ.rels :=
  reachedDefsIn_rels φ [] [] (by simp) (fun _ h => h) g hg

end Mica
