import Mica.Program

/-!
An entity-valued `choose` uses one binary column per candidate **tuple**.
For a fixed input key, `rows` enumerates the distinct surviving tuples of
result keys, flattened in declaration order. An explicit domain checks
every input key (even if `rows` is empty); an inferred domain checks only
keys with candidates. A keyless choice checks the single key `[]`.
-/

namespace Mica.Choice

abbrev Tuple := List Value

def bit (r : Rel) (key row : Tuple) : DecVar := ⟨r, key ++ row, 0⟩

variable {σ : Assignment} {r : Rel} {key : Tuple} {rows : List Tuple}

/-- The public view tests the candidate bit against one. -/
def selected (σ : Assignment) (r : Rel) (key : Tuple) (rows : List Tuple) :=
  rows.filter fun row => σ (bit r key row) = 1

theorem mem_selected {row : Tuple} :
    row ∈ selected σ r key rows ↔ row ∈ rows ∧ σ (bit r key row) = 1 := by
  simp [selected]

/-- The binary premise below comes from the core declaration's kind,
not an assumption that the solver has already picked one row. -/
theorem binary_of_model {P : Program} {strata : List (Set Rel)}
    (model : P.Satisfies strata σ)
    (candidates : ∀ t ∈ rows, (bit r key t, .binary) ∈ P.decisions (P.interp σ strata)) :
    ∀ t ∈ rows, σ (bit r key t) = 0 ∨ σ (bit r key t) = 1 :=
  fun t ht => model.1 _ (candidates t ht)

/-- A field or other data expression weighted by candidate bits is the
sum over the public view. No unselected tuple contributes. -/
theorem weighted (f : Tuple → ℚ)
    (binary : ∀ t ∈ rows, σ (bit r key t) = 0 ∨ σ (bit r key t) = 1) :
    (rows.map fun t => σ (bit r key t) * f t).sum =
      ((selected σ r key rows).map f).sum := by
  induction rows with
  | nil => simp [selected]
  | cons t ts ih =>
    have rest := ih fun x hx => binary x (List.mem_cons_of_mem _ hx)
    rcases binary t (by simp) with h | h <;>
      simp [selected, h] at rest ⊢ <;> exact rest

/-- The generated equality `sum { bit ... } = 1` holds exactly when the
view contains a single tuple, including for composite and joint results. -/
theorem exactly_one (binary : ∀ t ∈ rows, σ (bit r key t) = 0 ∨ σ (bit r key t) = 1) :
    (rows.map fun t => σ (bit r key t)).sum = 1 ↔
      ∃ t, selected σ r key rows = [t] := by
  have count := weighted (fun _ => 1) binary
  simp only [mul_one] at count
  rw [count, ← List.length_eq_one_iff]
  simp

/-- The constraint is imposed at every key of the declared domain,
including keys for which the candidate predicate found no tuple. -/
theorem domain_iff (domain : Set Tuple) (candidates : Tuple → List Tuple)
    (binary : ∀ k ∈ domain, ∀ t ∈ candidates k, σ (bit r k t) = 0 ∨ σ (bit r k t) = 1) :
    (∀ k ∈ domain, ((candidates k).map fun t => σ (bit r k t)).sum = 1) ↔
    ∀ k ∈ domain, ∃ t, selected σ r k (candidates k) = [t] := by
  exact forall_congr' fun k => forall_congr' fun hk => exactly_one (binary k hk)

/-- Under the generated constraint, a weighted field read is precisely
the field of the chosen tuple, not a combination of independent results. -/
theorem read_selected (f : Tuple → ℚ)
    (binary : ∀ t ∈ rows, σ (bit r key t) = 0 ∨ σ (bit r key t) = 1)
    (one : (rows.map fun t => σ (bit r key t)).sum = 1) :
    ∃ t ∈ rows, selected σ r key rows = [t] ∧
      (rows.map fun u => σ (bit r key u) * f u).sum = f t := by
  obtain ⟨t, ht⟩ := (exactly_one binary).mp one
  exact ⟨t, (mem_selected.mp (show t ∈ selected σ r key rows by simp [ht])).1,
    ht, by simp [weighted f binary, ht]⟩

end Mica.Choice
