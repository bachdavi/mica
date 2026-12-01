import Neon.Semantics

/-!
# Programs and models

A program over its literal data denotes an optimization problem: a set of
decision variables (one per `var` declaration, key tuple and column), the
assignments `σ` that satisfy every bound, integrality condition and
requirement instance, and an objective value for each such `σ`.

## Instances (decision 3)

A requirement states its instances (`Decl.require`): one per valuation of its
keys where its domain holds, the domain being what its leading `forall`
ranges and `implies` antecedents select, and the condition is what each
instance must satisfy. A domain reads data, and which keys a `var` relation
has (its decision columns quantified away); the condition's comparisons on
decision values are the constraints. Data the condition reads does not
select: an instance of the domain whose condition has no row is a false
instance, under every assignment (`Program.TriviallyFalse`). A `check`
states its domain the same way (`Decl.check`, `Neon.Check`) and reads no
decision.

A `var` declaration has one decision per key tuple of the *instance domain*
of its body, `dom keys body` (`Formula.instDom`): the body's data part, read
as in a `def`: its decision-independent calls (in the positive scope of `and`
and `exists`, not inside `not` or an aggregate), and its comparisons and
definitions on data (`Formula.selecting`: keys, arguments of data calls,
and variables defined from them, transitively, aggregates of data
included), comparisons combined by `and`, `or` and `not` included.
Comparisons on the decision columns are the bounds. When the data calls leave
a key unbound, the body's calls of `var` relations bind it too, by their key
columns only (the decision columns are quantified away): which keys a `var`
relation has depends on the data alone, while derived relations that read
decisions may hold different tuples under different assignments and never
count. An `or` in that scope belongs to the domain when it reads data and
keys only, and is a bound when it combines comparisons only; any other has
no instance domain (unsupported).

Consequences proven in `Neon.Theorems`, `Neon.ExecSymRun` and
`Neon.BigMCorrect`:

* a `var` body implies its domain (`sat_instDom`);
* a requirement's instances are the same under every assignment
  (`Neon.Sym.requirement_instances_indep`, given what the oracle reports);
* the optimal solutions of the big-M program the oracle emits are the
  `Optimal` assignments (`Neon.Sym.optimal_correct`).
-/

namespace Neon

noncomputable section

/-- `r` (transitively) reads a decision relation. -/
inductive DependsOnDecisions (P : Program) : Rel → Prop where
  | var {r keys cols body} : .var r keys cols body ∈ P.decls → DependsOnDecisions P r
  | uses {d r s} : d ∈ P.decls → d.defines = some r → s ∈ d.uses → DependsOnDecisions P s →
      DependsOnDecisions P r

/-- Decision-independent relations. -/
def Program.data (P : Program) (r : Rel) : Prop := ¬ DependsOnDecisions P r

open Classical in
/-- Instance domain of a declaration body in `P`. -/
def Program.dom (P : Program) (keys : List Var) (body : Formula) : Option Formula :=
  body.instDom P.varKeys P.data keys

/-- The variable of column `c` of decision relation `r` at data keys `k`. -/
def decisionValue (r : Rel) (k : List Value) (c : Nat) : SymVal :=
  .affine (0, Finsupp.single ⟨r, k, c⟩ 1)

/-- One derivation step: the tuples every declaration contributes given the
interpretation `I`. A decision relation holds one tuple per data key tuple
of its body's instance domain, with a decision variable per column. -/
def step (σ : Assignment) (P : Program) (I : Interp) : Interp := fun r =>
  {t | ∃ d ∈ P.decls, match d with
    | .defn r' ps body => r' = r ∧ ∃ ν, Sat σ I body ν ∧ t = ps.map ν
    | .facts r' rows => r' = r ∧ ∃ row ∈ rows, t = row.map .data
    | .var r' keys cols body => r' = r ∧ ∃ δ ν k, P.dom keys body = some δ ∧ Sat σ I δ ν ∧
        keys.map ν = k.map .data ∧ t = k.map .data ++ (List.range cols.length).map (decisionValue r k)
    | _ => False}

/-- Least extension of `base` closed under `step` on the relations `R`, other
relations kept: the Knaster–Tarski least pre-fixpoint. -/
def closeOver (σ : Assignment) (P : Program) (R : Set Rel) (base : Interp) : Interp :=
  sInf {J | base ≤ J ∧ (∀ r ∈ R, step σ P J r ⊆ J r) ∧ ∀ r ∉ R, J r = base r}

/-- Stratified semantics: strata are closed in order, each over the result of
the previous ones. -/
def Program.interp (σ : Assignment) (P : Program) (strata : List (Set Rel)) : Interp :=
  strata.foldl (fun I R => closeOver σ P R I) ⊥

/-- Decision variables of `P` under interpretation `I`, with their kind. -/
def Program.decisions (P : Program) (I : Interp) : Set (DecVar × DecKind) :=
  {p | ∃ r keys cols body, .var r keys cols body ∈ P.decls ∧ p.1.rel = r ∧
    (cols.map Prod.snd)[p.1.col]? = some p.2 ∧
    p.1.keys.map .data ++ (List.range cols.length).map (decisionValue r p.1.keys) ∈ I r}

/-- Two distinct tuples of `S` have the key `k` at the columns `cols`. -/
def SharedKey {α : Type} (cols : List Nat) (S : Set (List α)) (k : List (Option α)) : Prop :=
  ∃ t ∈ S, ∃ t' ∈ S, t' ≠ t ∧ cols.map (t'[·]?) = k ∧ cols.map (t[·]?) = k

/-- Relation `r`, declared with key columns, has two rows with the key `k`
(under every assignment: keys are checked on data). A program whose data
violates a key has no model; a run reports the keys. -/
def Program.KeyViolated (P : Program) (strata : List (Set Rel)) (r : Rel) (k : List (Option SymVal)) : Prop :=
  ∃ cols, (r, cols) ∈ P.keys ∧ ∀ σ, SharedKey cols (P.interp σ strata r) k

/-- `σ` satisfies the model of `P`: integrality, every `var` body (bounds)
and every requirement instance (its condition, wherever its domain holds). -/
def Program.Satisfies (P : Program) (strata : List (Set Rel)) (σ : Assignment) : Prop :=
  let I := P.interp σ strata
  (∀ p ∈ P.decisions I, match p.2 with
    | .real => True
    | .integer => ∃ n : ℤ, σ p.1 = n
    | .binary => σ p.1 = 0 ∨ σ p.1 = 1) ∧
  (∀ r keys cols body, .var r keys cols body ∈ P.decls → ∀ δ, P.dom keys body = some δ →
    ∀ ν k, Sat σ I δ ν → keys.map ν = k.map .data →
      Sat σ I body (fun x => match (cols.map Prod.fst).idxOf? x with
        | some c => decisionValue r k c
        | none => ν x)) ∧
  (∀ r keys dom cond, .require r keys dom cond ∈ P.decls →
    ∀ ν, Sat σ I dom ν → Sat σ I cond ν)

/-- The value of objective `r` under `σ`: its body holds for exactly one
result value, whose exact value under `σ` is `q`. -/
def Program.ObjectiveIs (P : Program) (strata : List (Set Rel)) (r : Rel) (σ : Assignment) (q : ℚ) : Prop :=
  ∃ sense result body, .objective sense r result body ∈ P.decls ∧
    ∃ t, (∀ ν, Sat σ (P.interp σ strata) body ν → ν result = t) ∧
      (∃ ν, Sat σ (P.interp σ strata) body ν) ∧ (t.affine?.map (Affine.eval σ) = some q)

/-- `σ` is optimal for objective `r`. -/
def Program.Optimal (P : Program) (strata : List (Set Rel)) (r : Rel) (sense : Sense) (σ : Assignment) : Prop :=
  P.Satisfies strata σ ∧ ∃ q, P.ObjectiveIs strata r σ q ∧
    ∀ σ' q', P.Satisfies strata σ' → P.ObjectiveIs strata r σ' q' →
      match sense with
      | .minimize => q ≤ q'
      | .maximize => q' ≤ q

end

end Neon
