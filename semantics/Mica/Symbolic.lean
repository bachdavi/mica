import Mica.Syntax
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Decision values

The semantics is symbolic (decision 2): a decision-dependent value *is* an
exact affine form over decision variables, not the number it takes under some
assignment. Values are compared through an assignment `σ`, but identified
syntactically: two aggregate contributions with different forms are
different contributions even if they coincide under `σ`. Grounding cannot know
that two forms coincide at the solution, so this is the only identity it can
implement.
-/

namespace Mica

/-- One decision variable: declaration, key tuple, column. -/
structure DecVar where
  rel : Rel
  keys : List Value
  col : Nat
  deriving DecidableEq, Repr

/-- `offset + Σ coefficient · variable`, exactly. -/
abbrev Affine := ℚ × (DecVar →₀ ℚ)

/-- Values of decision variables. -/
abbrev Assignment := DecVar → ℚ

noncomputable section

def Affine.eval (σ : Assignment) (a : Affine) : ℚ :=
  a.1 + a.2.sum fun x c => c * σ x

/-- A value in the semantics: data, or an affine form. -/
inductive SymVal where
  | data (v : Value)
  | affine (a : Affine)

/-- The affine form of a numeric value. -/
def SymVal.affine? : SymVal → Option Affine
  | .data v => v.toRat.map fun q => (q, 0)
  | .affine a => some a

/-- Arithmetic; data with data is data arithmetic, anything else is affine
(products, quotients and remainders of decisions have no affine form:
unsupported). -/
def symBin (op : BinOp) : SymVal → SymVal → Option SymVal
  | .data a, .data b => (binop op a b).map .data
  | u, w => do
    let a ← u.affine?
    let b ← w.affine?
    match op with
    | .add => pure (.affine (a + b))
    | .sub => pure (.affine (a - b))
    | .mul =>
      if a.2 = 0 then pure (.affine (a.1 • b))
      else if b.2 = 0 then pure (.affine (b.1 • a)) else none
    | .div => if b.2 = 0 ∧ b.1 ≠ 0 then pure (.affine (b.1⁻¹ • a)) else none
    | .rem => none

/-- Order under `σ`. Data with data uses data order; otherwise both sides
must be numeric and compare by their exact values under `σ`. -/
def symCompare (σ : Assignment) : SymVal → SymVal → Option Ordering
  | .data a, .data b => compareValues a b
  | u, w => do
    let a ← u.affine?
    let b ← w.affine?
    pure (compare (a.eval σ) (b.eval σ))

abbrev Env := Var → SymVal

def evalTerm (ν : Env) : Term → Option SymVal
  | .var x => some (ν x)
  | .const v => some (.data v)
  | .bin op a b => do symBin op (← evalTerm ν a) (← evalTerm ν b)
  | .app f a => do
    match ← evalTerm ν a with
    | .data v => (fn f v).map .data
    | .affine _ => none
  | .test t a b => do
    match ← evalTerm ν a, ← evalTerm ν b with
    | .data u, .data w => (strTest t u w).map .data
    | _, _ => none

def evalArg (ν : Env) : Arg → SymVal
  | .var x => ν x
  | .const v => .data v

def evalTerms (ν : Env) (ts : List Term) : Option (List SymVal) :=
  ts.mapM (evalTerm ν)

end

end Mica
