import Mica.Semantics

/-!
# Checks as written

A check's body is a chain of `forall`s and `implies`, then a condition
(`Mica.Check`). `Check.Holds` is what the chain says, read quantifier by
quantifier. Elaboration lowers the chain to an instance domain and a
condition (`Decl.check`): `lower_correct` shows that the check holds exactly
when no instance of the domain fails the condition, so the instances a run
reports as failing are the counterexamples of the check as written.
-/

namespace Mica

noncomputable section

variable {σ : Assignment} {I : Interp}

/-- A check's body. -/
inductive Check where
  /-- `forall xs where filter { body }`; `forall x in r { body }` has the
  filter `r(x)`. -/
  | all (xs : List Var) (filter : Formula) (body : Check)
  /-- `a implies b`. -/
  | implies (a : Formula) (b : Check)
  /-- The condition. -/
  | holds (φ : Formula)

/-- What a check says at `ν` (the head variables of a headed check). -/
def Check.Holds (σ : Assignment) (I : Interp) : Check → Env → Prop
  | .all xs filter body, ν => ∀ ν', (∀ y, y ∉ xs → ν' y = ν y) → Sat σ I filter ν' → body.Holds σ I ν'
  | .implies a b, ν => Sat σ I a ν → b.Holds σ I ν
  | .holds φ, ν => Sat σ I φ ν

/-- The variables the chain quantifies. -/
def Check.vars : Check → List Var
  | .all xs _ body => xs ++ body.vars
  | .implies _ b => b.vars
  | .holds _ => []

/-- The instance domain: the filters and antecedents of the chain. -/
def Check.dom : Check → Formula
  | .all _ filter body => .and filter body.dom
  | .implies a b => .and a b.dom
  | .holds _ => .tt

/-- The condition at the end of the chain. -/
def Check.cond : Check → Formula
  | .all _ _ body => body.cond
  | .implies _ b => b.cond
  | .holds φ => φ

/-- No variable is quantified below a formula that reads it: Mica has no
shadowing, so a filter or antecedent never reads a variable quantified
further in. -/
def Check.Fresh : Check → Prop
  | .all _ filter body => (∀ z ∈ filter.free, z ∉ body.vars) ∧ body.Fresh
  | .implies a b => (∀ z ∈ a.free, z ∉ b.vars) ∧ b.Fresh
  | .holds _ => True

theorem evalTerm_env_congr {ν ν' : Env} : ∀ (t : Term), (∀ z ∈ t.vars, ν z = ν' z) →
    evalTerm ν t = evalTerm ν' t
  | .var x, h => by simp [evalTerm, h x (by simp [Term.vars])]
  | .const _, _ => rfl
  | .bin op a b, h => by
    simp only [evalTerm]
    rw [evalTerm_env_congr a fun z hz => h z (by simp [Term.vars, hz]),
      evalTerm_env_congr b fun z hz => h z (by simp [Term.vars, hz])]
  | .app f a, h => by
    simp only [evalTerm]
    rw [evalTerm_env_congr a fun z hz => h z (by simpa [Term.vars] using hz)]
  | .test t a b, h => by
    simp only [evalTerm]
    rw [evalTerm_env_congr a fun z hz => h z (by simp [Term.vars, hz]),
      evalTerm_env_congr b fun z hz => h z (by simp [Term.vars, hz])]

theorem evalTerms_env_congr {ν ν' : Env} (ts : List Term) (h : ∀ z ∈ ts.flatMap Term.vars, ν z = ν' z) :
    evalTerms ν ts = evalTerms ν' ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalTerms, List.mapM_cons] at ih ⊢
    rw [evalTerm_env_congr t fun z hz => h z (by simp [hz]),
      ih fun z hz => h z (by simp only [List.flatMap_cons, List.mem_append]; exact .inr hz)]

theorem evalArgs_env_congr {ν ν' : Env} (args : List Arg)
    (h : ∀ z ∈ args.filterMap (fun | .var x => some x | .const _ => none), ν z = ν' z) :
    args.map (evalArg ν) = args.map (evalArg ν') := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    have ha : evalArg ν a = evalArg ν' a := by
      cases a with
      | var x => exact h x (by simp)
      | const _ => rfl
    have hs : ∀ z ∈ as.filterMap (fun | .var x => some x | .const _ => none), ν z = ν' z :=
      fun z hz => h z (by cases a <;> simp_all)
    simp only [List.map_cons, ha, ih hs]

/-- Satisfaction reads a valuation only at the formula's free variables. -/
theorem sat_env_congr : ∀ (φ : Formula) {ν ν' : Env}, (∀ z ∈ φ.free, ν z = ν' z) →
    (Sat σ I φ ν ↔ Sat σ I φ ν')
  | .tt, _, _, _ => Iff.rfl
  | .atom r args, ν, ν', h => by
    simp only [Sat]; rw [evalArgs_env_congr args h]
  | .bind x e, ν, ν', h => by
    simp only [Sat]
    rw [evalTerm_env_congr e fun z hz => h z (by simp [Formula.free, hz]), h x (by simp [Formula.free])]
  | .cmp op a b, ν, ν', h => by
    simp only [Sat]
    rw [evalTerm_env_congr a fun z hz => h z (by simp [Formula.free, hz]),
      evalTerm_env_congr b fun z hz => h z (by simp [Formula.free, hz])]
  | .and φ ψ, ν, ν', h => by
    simp only [Sat]
    exact and_congr (sat_env_congr φ fun z hz => h z (by simp [Formula.free, hz]))
      (sat_env_congr ψ fun z hz => h z (by simp [Formula.free, hz]))
  | .or φ ψ, ν, ν', h => by
    simp only [Sat]
    exact or_congr (sat_env_congr φ fun z hz => h z (by simp [Formula.free, hz]))
      (sat_env_congr ψ fun z hz => h z (by simp [Formula.free, hz]))
  | .not φ, ν, ν', h => by
    simp only [Sat]
    exact not_congr (sat_env_congr φ fun z hz => h z (by simpa [Formula.free] using hz))
  | .ex x φ, ν, ν', h => by
    simp only [Sat]
    refine exists_congr fun v => sat_env_congr φ fun z hz => ?_
    by_cases hzx : z = x
    · subst hzx; simp
    · simp only [Function.update, hzx, dite_false]
      exact h z (by simp [Formula.free, hz, hzx])
  | .reduce locals body aggs, ν, ν', h => by
    have key : ∀ {μ μ' : Env}, (∀ z ∈ (Formula.reduce locals body aggs).free, μ z = μ' z) → ∀ a ∈ aggs,
        contributions σ I locals body a μ ⊆ contributions σ I locals body a μ' := by
      intro μ μ' hμ a ha c hc
      obtain ⟨ν1, h1, hs, he⟩ := hc
      have hag : ∀ z, z ∈ body.free ∨ z ∈ a.args.flatMap Term.vars →
          (fun y => if y ∈ locals then ν1 y else μ' y) z = ν1 z := by
        intro z hz
        by_cases hl : z ∈ locals
        · simp [hl]
        · simp only [hl, ite_false]
          rw [h1 z hl]
          refine (hμ z ?_).symm
          simp only [Formula.free, List.mem_append, List.mem_filter, decide_eq_true_eq]
          refine .inl ⟨?_, hl⟩
          rcases hz with hz | hz
          · exact .inl hz
          · exact .inr (List.mem_flatMap.mpr ⟨a, ha, hz⟩)
      refine ⟨fun y => if y ∈ locals then ν1 y else μ' y, fun y hy => by simp [hy], ?_, ?_⟩
      · exact (sat_env_congr body fun z hz => hag z (.inl hz)).mpr hs
      · rw [evalTerms_env_congr a.args fun z hz => hag z (.inr hz)]; exact he
    simp only [sat_reduce]
    refine forall₂_congr fun a ha => ?_
    have hc : contributions σ I locals body a ν = contributions σ I locals body a ν' :=
      Set.Subset.antisymm (key h a ha) (key (fun z hz => (h z hz).symm) a ha)
    rw [hc, h a.result (by simp only [Formula.free, List.mem_append, List.mem_map]; exact .inr ⟨a, ha, rfl⟩)]

/-- A chain says that every valuation of its variables in the domain
satisfies the condition. -/
theorem holds_iff : ∀ (c : Check), c.Fresh → ∀ ν : Env,
    (c.Holds σ I ν ↔ ∀ ν', (∀ y, y ∉ c.vars → ν' y = ν y) → Sat σ I c.dom ν' → Sat σ I c.cond ν')
  | .holds φ, _, ν => by
    simp only [Check.Holds, Check.vars, Check.dom, Check.cond, Sat, List.not_mem_nil, not_false_eq_true,
      forall_true_left]
    exact ⟨fun h ν' hν' => by rw [funext hν']; exact h, fun h => h ν (fun _ => rfl)⟩
  | .implies a b, hf, ν => by
    simp only [Check.Holds, Check.vars, Check.dom, Check.cond, Sat]
    rw [holds_iff b hf.2 ν]
    refine ⟨fun h ν' hν' hd => h ?_ ν' hν' hd.2, fun h ha ν' hν' hd => h ν' hν' ⟨?_, hd⟩⟩
    · exact (sat_env_congr a fun z hz => hν' z (hf.1 z hz)).mp hd.1
    · exact (sat_env_congr a fun z hz => hν' z (hf.1 z hz)).mpr ha
  | .all xs filter body, hf, ν => by
    simp only [Check.Holds, Check.vars, Check.dom, Check.cond, Sat, List.mem_append, not_or]
    constructor
    · intro h ν'' hν'' hd
      -- `ν'` takes the `forall`'s variables from `ν''` and the inner ones from `ν`.
      let ν' : Env := fun y => if y ∈ body.vars then ν y else ν'' y
      have hν' : ∀ y, y ∉ xs → ν' y = ν y := by
        intro y hy
        by_cases hb : y ∈ body.vars
        · simp [ν', hb]
        · simp only [ν', hb, ite_false]; exact hν'' y ⟨hy, hb⟩
      have hfil : Sat σ I filter ν' :=
        (sat_env_congr filter fun z hz => by simp [ν', hf.1 z hz]).mpr hd.1
      refine (holds_iff body hf.2 ν').mp (h ν' hν' hfil) ν'' (fun y hy => by simp [ν', hy]) hd.2
    · intro h ν' hν' hfil
      refine (holds_iff body hf.2 ν').mpr fun ν'' hν'' hd => h ν'' (fun y hy => ?_) ⟨?_, hd⟩
      · rw [hν'' y hy.2, hν' y hy.1]
      · exact (sat_env_congr filter fun z hz => hν'' z (hf.1 z hz)).mpr hfil

/-- Lowering a check is correct: the check as written holds at every
valuation exactly when no instance of its domain fails its condition, which
is what `Decl.check keys c.dom c.cond` reports (`Program.CheckFails`). -/
theorem lower_correct (c : Check) (hf : c.Fresh) :
    (∀ ν, c.Holds σ I ν) ↔ ¬ ∃ ν, Sat σ I c.dom ν ∧ ¬ Sat σ I c.cond ν := by
  constructor
  · rintro h ⟨ν, hd, hc⟩
    exact hc ((holds_iff c hf ν).mp (h ν) ν (fun _ _ => rfl) hd)
  · intro h ν
    refine (holds_iff c hf ν).mpr fun ν' _ hd => ?_
    by_contra hc
    exact h ⟨ν', hd, hc⟩

end

end Mica
