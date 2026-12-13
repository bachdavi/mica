import Mica.Sugar
import Mica.Reach

/-!
Surface constructs that lower to formulas. Use `Sat` for the rows they
produce and `Tru`/`Fls` for whether a partial operation is reached. Branch
formulas include the reads of locals used there, not every local in scope.
-/

namespace Mica

noncomputable section

variable {σ : Assignment} {I : Interp} {ν : Env} {p yes no : Formula}

/-- Exact data heads check both inclusions on the final relation. Together
with the ordinary key constraint this gives one row per promised key. -/
theorem exact_rows {α : Type} {cols : List Nat} {rows : Set (List α)}
    {domain : Set (List (Option α))} (unique : KeyUnique cols rows) :
    ((∀ k ∈ domain, ∃ t ∈ rows, cols.map (t[·]?) = k) ∧
      (∀ t ∈ rows, cols.map (t[·]?) ∈ domain)) ↔
    ∀ k, k ∈ domain ↔ ∃! t, t ∈ rows ∧ cols.map (t[·]?) = k := by
  have one : ∀ k t, t ∈ rows → cols.map (t[·]?) = k →
      ∃! u, u ∈ rows ∧ cols.map (u[·]?) = k := by
    intro k t ht hk
    refine ⟨t, ⟨ht, hk⟩, ?_⟩
    rintro u ⟨hu, he⟩
    by_contra ne
    exact unique k ⟨t, ht, u, hu, ne, he, hk⟩
  constructor
  · rintro ⟨complete, within⟩ k
    constructor
    · intro hk
      obtain ⟨t, ht, he⟩ := complete k hk
      exact one k t ht he
    · rintro ⟨t, ⟨ht, rfl⟩, _⟩
      exact within t ht
  · intro h
    exact ⟨fun k hk => ((h k).mp hk).exists, fun t ht => (h _).mpr (one _ t ht rfl)⟩

/-- Away from a leading instance chain, implication is ordinary material
implication. In particular a false antecedent supplies no bindings. -/
theorem sat_implies :
    Sat σ I (.or (.not p) yes) ν ↔ (Sat σ I p ν → Sat σ I yes ν) := by
  simp only [Sat]
  tauto

/-- A Boolean lookup used as a predicate tests for a true row. Negating it
also accepts an absent key, unlike matching the literal false. -/
theorem sat_not_bool {r : Rel} {keys : List Arg} :
    Sat σ I (.not (.atom r (keys ++ [.const (.bool true)]))) ν ↔
      keys.map (evalArg ν) ++ [.data (.bool true)] ∉ I r := by
  simp [Sat, evalArg]

/-- The guard partitions bindings, not successful result rows. -/
def Formula.branch (p yes no : Formula) : Formula :=
  .or (.and p yes) (.and (.not p) no)

theorem sat_branch :
    Sat σ I (.branch p yes no) ν ↔
      (Sat σ I p ν → Sat σ I yes ν) ∧ (¬ Sat σ I p ν → Sat σ I no ν) := by
  simp only [Formula.branch, Sat]
  tauto

/-- A missing result in a selected branch does not activate the other one. -/
theorem branch_missing (hp : Sat σ I p ν) (hy : ¬ Sat σ I yes ν) :
    ¬ Sat σ I (.branch p yes no) ν := fun h => hy ((sat_branch.mp h).1 hp)

/-- An undefined operation in the unselected branch does not propagate.
We require the guard itself to be defined. -/
theorem undef_branch (h : ¬ p.Undef σ I (some ∘ ν)) :
    (Formula.branch p yes no).Undef σ I (some ∘ ν) ↔
      (Sat σ I p ν ∧ yes.Undef σ I (some ∘ ν)) ∨
      (¬ Sat σ I p ν ∧ no.Undef σ I (some ∘ ν)) := by
  rw [sat_iff_tru h]
  have disjoint := not_tru_and_fls (σ := σ) (I := I) (φ := p) (ν := ν)
  simp only [Formula.branch, Formula.Undef, Tru, Fls] at h ⊢
  tauto

/-- A comprehension or output projection is a set of projected tuples.
Quantified witnesses remain private. Missing projections supply no tuple
and distinct witnesses for an equal tuple do not duplicate it. -/
def projectRows (σ : Assignment) (I : Interp) (ν : Env) (locals : List Var)
    (body : Formula) (terms : List Term) : Set (List SymVal) :=
  {row | ∃ μ, (∀ x, x ∉ locals → μ x = ν x) ∧ Sat σ I body μ ∧ evalTerms μ terms = some row}

theorem sat_membership {locals : List Var} {body test : Formula}
    {terms : List Term} {row : List SymVal}
    (layout : ∀ μ, (∀ x, x ∉ locals → μ x = ν x) →
      (Sat σ I test μ ↔ evalTerms μ terms = some row)) :
    Sat σ I (Formula.exs locals (.and body test)) ν ↔
      row ∈ projectRows σ I ν locals body terms := by
  rw [sat_exs]
  apply exists_congr
  intro μ
  apply and_congr_right
  intro h
  exact and_congr Iff.rfl (layout μ h)

/-- Aggregation projects the binding keys *along with* the values.
Unlike projecting only the value, equal values at distinct bindings remain
distinct contributions. -/
theorem contributions_project {locals : List Var} {body : Formula} {a : Agg} :
    contributions σ I locals body a ν = projectRows σ I ν locals body a.args := rfl

theorem distinct_contributions {k l v : List SymVal} (h : k ≠ l) :
    k ++ v ≠ l ++ v := fun eq => h (List.append_cancel_right eq)

/-- An explicitly ranged contribution has a coverage obligation for
each group and binding. Report its key once if the entire expression
has no witness, regardless of the number of missing reads. -/
def Formula.missing (domain value : Formula) (hidden : List Var) : Formula :=
  .and domain (.not (Formula.exs hidden value))

theorem sat_missing {domain value : Formula} {hidden : List Var} :
    Sat σ I (.missing domain value hidden) ν ↔
      Sat σ I domain ν ∧ ∀ μ, (∀ x, x ∉ hidden → μ x = ν x) → ¬ Sat σ I value μ := by
  simp [Formula.missing, Sat, sat_exs]

end

end Mica
