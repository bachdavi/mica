import Mica.Symbolic
import Mica.Statistics
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Finprod

/-!
# Declarative semantics of formulas

`Sat σ I φ ν`: formula `φ` holds for the valuation `ν` of its variables,
given an interpretation `I` of every relation as a set of tuples and an
assignment `σ` of the decision variables.

Valuations are total and quantifiers range over all values: this is the
model-theoretic reading. That the reading is finite and computable for
range-restricted formulas, and that any evaluation order computes it, are
theorems about the evaluator, not part of the definition.

Only comparisons consult `σ`. Calls and `bind` identify values
syntactically, which is what makes aggregate contributions symbolic.

Partial operations are relations (decision 1): a binding that needs an
undefined value does not satisfy its formula, so a comparison with an
undefined side does not hold and its negation does. Where a program reaches
an undefined operation is defined in `Mica.Reach`, as a report that never
changes this meaning.
-/

namespace Mica

noncomputable section

/-- Every relation as a set of tuples. -/
abbrev Interp := Rel → Set (List SymVal)

/-- Bits of a finite float of format `t`, negative zero excluded. -/
def ValidFloat (t : FloatTy) (b : UInt64) : Prop :=
  b.toNat < 2 ^ (t.mantissa + t.exponentBits + 1) ∧
  (b.toNat / 2 ^ t.mantissa) % 2 ^ t.exponentBits ≠ 2 ^ t.exponentBits - 1 ∧
  b.toNat ≠ 2 ^ (t.mantissa + t.exponentBits)

/-- `b` is a float of format `t` nearest to `q`. Aggregates over floats are
specified exactly and rounded once, by `nearestBits` (ties to even); that it
returns a nearest float in this sense is not proven. -/
def NearestFloat (t : FloatTy) (q : ℚ) (b : UInt64) : Prop :=
  ValidFloat t b ∧ ∀ b', ValidFloat t b' → |bitsToRat t b - q| ≤ |bitsToRat t b' - q|

/-- The totals that round to a finite float of format `t`: IEEE round to
nearest overflows at `2^(emax+1) - 2^(emax-mantissa-1)` (`2^1024 - 2^970`
for f64, `2^128 - 2^103` for f32). -/
def FloatInRange (t : FloatTy) (q : ℚ) : Prop :=
  |q| < 2 ^ (t.emax + 1) - 2 ^ (t.emax - t.mantissa - 1)

/-- The numeric value an aggregate takes from one contribution. -/
def contributionValue (c : List SymVal) : Option Affine :=
  c.getLast?.bind SymVal.affine?

/-- `r` is the value of `total` at the aggregate's result type. A total out
of range has no value (decision 1). -/
def TotalIs (ty : AggTy) (total : Affine) (r : SymVal) : Prop :=
  match ty with
  | .symbolic => r = .affine total
  | .data (.int t) => total.2 = 0 ∧ total.1.den = 1 ∧ ∃ v, checkInt t total.1.num = some v ∧ r = .data v
  | .data (.float t) => total.2 = 0 ∧ FloatInRange t total.1 ∧ ∃ b, nearestBits t total.1 = some b ∧ r = .data (.float t b)
  | .data _ => False

/-- Some contribution's value is a decision value. Such an aggregate is
symbolic (its total is an affine form) whatever data type analysis gave it:
elaboration types aggregates by the data type of their values. -/
def Symbolic (C : Set (List SymVal)) : Prop := ∃ c ∈ C, ∃ l, c.getLast? = some (.affine l)

/-- `TotalIs`, symbolic when the contributions are. -/
def TotalIsC (ty : AggTy) (C : Set (List SymVal)) (total : Affine) (r : SymVal) : Prop :=
  (Symbolic C → r = .affine total) ∧ (¬ Symbolic C → TotalIs ty total r)

/-- `r` is the smallest (`ord = .lt`) or largest (`ord = .gt`) last
argument among data contributions. -/
def Extremum (ord : Ordering) (C : Set (List SymVal)) (r : SymVal) : Prop :=
  ∃ v, r = .data v ∧ (∃ c ∈ C, c.getLast? = some (.data v)) ∧
    ∀ c ∈ C, ∃ w, c.getLast? = some (.data w) ∧ compareValues w v ≠ some ord

/-- `r` is the value of statistic `s` over the contribution set `C`: the
contributions are data, and `r` is the statistic of their distinct tuples
(`statRelD`, which does not depend on the order of `L`). -/
def StatRel (s : Stat) (C : Set (List SymVal)) (r : SymVal) : Prop :=
  ∃ L : List (List Value), L.Nodup ∧ C = {c | ∃ l ∈ L, c = l.map .data} ∧
    ∃ v, r = .data v ∧ statRelD s L v = true

/-- `r` is the value of aggregate `a` over the contribution set `C`. An
empty set gives `sum` and `count` 0 and the others no value. -/
def AggRel (a : Agg) (C : Set (List SymVal)) (r : SymVal) : Prop :=
  C.Finite ∧ (a.kind.numeric = true → ∀ c ∈ C, (contributionValue c).isSome) ∧
  match a.kind with
  | .count => r = .data (.u64 C.ncard)
  | .sum => TotalIsC a.ty C (∑ᶠ c ∈ C, (contributionValue c).getD 0) r
  | .avg => C.Nonempty ∧ TotalIsC a.ty C ((C.ncard : ℚ)⁻¹ • ∑ᶠ c ∈ C, (contributionValue c).getD 0) r
  | .min => Extremum .lt C r
  | .max => Extremum .gt C r
  | .stat s => StatRel s C r

def Sat (σ : Assignment) (I : Interp) : Formula → Env → Prop
  | .tt, _ => True
  | .atom r args, ν => args.map (evalArg ν) ∈ I r
  | .bind x e, ν => evalTerm ν e = some (ν x)
  | .cmp op a b, ν => ∃ u w o, evalTerm ν a = some u ∧ evalTerm ν b = some w ∧
      symCompare σ u w = some o ∧ op.holds o = true
  | .and φ ψ, ν => Sat σ I φ ν ∧ Sat σ I ψ ν
  | .or φ ψ, ν => Sat σ I φ ν ∨ Sat σ I ψ ν
  | .not φ, ν => ¬ Sat σ I φ ν
  | .ex x φ, ν => ∃ v, Sat σ I φ (Function.update ν x v)
  | .reduce locals body aggs, ν => ∀ a ∈ aggs, AggRel a
      {c | ∃ ν', (∀ y, y ∉ locals → ν' y = ν y) ∧ Sat σ I body ν' ∧ evalTerms ν' a.args = some c}
      (ν a.result)

/-- The contributions of aggregate `a` in `reduce locals body` at `ν`. -/
def contributions (σ : Assignment) (I : Interp) (locals : List Var) (body : Formula)
    (a : Agg) (ν : Env) : Set (List SymVal) :=
  {c | ∃ ν', (∀ y, y ∉ locals → ν' y = ν y) ∧ Sat σ I body ν' ∧ evalTerms ν' a.args = some c}

theorem sat_reduce {σ I locals body aggs ν} :
    Sat σ I (.reduce locals body aggs) ν ↔
      ∀ a ∈ aggs, AggRel a (contributions σ I locals body a ν) (ν a.result) := Iff.rfl

/-! ## Partial operations are relations (decision 1) -/

/-- A comparison with an undefined side does not hold. -/
theorem not_sat_cmp_of_undefined {σ I op a b ν} (h : evalTerm ν a = none) :
    ¬ Sat σ I (.cmp op a b) ν := by
  rintro ⟨u, w, o, ha, -⟩
  simp [ha] at *

/-- …so its negation does. -/
theorem sat_not_cmp_of_undefined {σ I op a b ν} (h : evalTerm ν a = none) :
    Sat σ I (.not (.cmp op a b)) ν :=
  not_sat_cmp_of_undefined h

/-- A variable defined by an undefined expression has no value. -/
theorem not_sat_bind_of_undefined {σ I x e ν} (h : evalTerm ν e = none) :
    ¬ Sat σ I (.bind x e) ν := by
  simp [Sat, h]

end

end Mica
