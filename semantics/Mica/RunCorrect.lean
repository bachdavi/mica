import Mica.ExecCorrect
import Mica.Run

/-!
# The program runner computes the model

Relates `Mica.Exec.run` to `Mica.Program` and `Mica.Reach`, for the data
part of a program (relations that do not read decisions):

* `solutions_sat`, `solutions_undef`: enumerating a safe body's free
  variables finds every valuation where it holds (decision 1), resp. where it
  is undefined;
* `final_correct`: when no stratum diverged, the strata are a valid
  stratification (`ValidStrata`) and every evaluated declaration is in the
  verified fragment, the final tables are `Program.interp` on every data
  relation, for every assignment; recursive strata included;
* `relations_correct`, `undefined_correct`, `checkFailures_sound`,
  `checkFailures_complete`: the report, assuming only what `run` itself
  reports: no `unverified` entry (which covers `ValidStrata`, `run_verified`)
  and not `diverged`.
-/

namespace Mica.Exec

open Mica

noncomputable section

variable {σ : Assignment}

/-! ## Enumeration order -/

theorem order_go_perm (φ : Formula) :
    ∀ (fuel : Nat) (done rest : List Var), (order.go φ fuel done rest).Perm (done ++ rest)
  | 0, done, rest => by simp [order.go]
  | fuel + 1, done, rest => by
    simp only [order.go]
    split
    · rename_i x hx
      refine (order_go_perm φ fuel _ _).trans ?_
      rw [List.append_assoc]
      exact List.Perm.append_left done (List.perm_cons_erase (List.mem_of_find?_eq_some hx)).symm
    · exact List.Perm.refl _

theorem order_perm (vars : List Var) (φ : Formula) : (order vars φ).Perm vars := by
  simpa [order] using order_go_perm φ vars.length [] vars

theorem mem_order_free {φ : Formula} {z : Var} : z ∈ order φ.free.eraseDups φ ↔ z ∈ φ.free := by
  rw [(order_perm _ φ).mem_iff, List.mem_eraseDups]

theorem safeTop_iff {φ : Formula} :
    safeTop φ = true ↔ safe φ = true ∧ limitedInOrder φ (order φ.free.eraseDups φ) = true := by
  simp [safeTop]

/-! ## Enumerating a body's free variables -/

/-- A total valuation that is `ε` wherever `ε` is defined. -/
def totalize (ε : DEnv) : Env := fun z => ((ε z).map .data).getD (.data (.bool false))

theorem totalize_agrees {ε : DEnv} {z : Var} (h : (ε z).isSome) : some (totalize ε z) = lift ε z := by
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  simp [totalize, lift, hw]

theorem mem_solutions {m : Bool} {T : Tables} {φ : Formula} {ν : DEnv} {k : K} :
    (ν, k) ∈ solutions m T φ ↔ ν ∈ assignments m T (order φ.free.eraseDups φ) φ m (fun _ => none) ∧
      k = k3 m T φ ν := by
  simp only [solutions, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨ν', h, rfl, rfl⟩; exact ⟨h, rfl⟩
  · rintro ⟨h, rfl⟩; exact ⟨ν, h, rfl, rfl⟩

/-- A decision-1 valuation is defined on every free variable. -/
theorem solutions_defined {T : Tables} {φ : Formula} {ν : DEnv} {k : K} (h : (ν, k) ∈ solutions false T φ) :
    ∀ z ∈ φ.free, (ν z).isSome := by
  have h := (mem_solutions.mp h).1
  intro z hz
  exact (assignments_sound _ false _ ν h).2 rfl z (mem_order_free.mpr hz)

/-- Decision 1: the enumeration finds, up to agreement on the free variables,
exactly the valuations where a safe body holds. -/
theorem solutions_sat (T : Tables) {φ : Formula} (hs : safeTop φ = true) :
    (∀ ν, (ν, K.t) ∈ solutions false T φ → ∀ μ : Env, (∀ z ∈ φ.free, some (μ z) = lift ν z) →
      Sat σ (tablesInterp T) φ μ) ∧
    (∀ μ : Env, Sat σ (tablesInterp T) φ μ →
      ∃ ν, (ν, K.t) ∈ solutions false T φ ∧ ∀ z ∈ φ.free, some (μ z) = lift ν z) := by
  obtain ⟨hsafe, hord⟩ := safeTop_iff.mp hs
  refine ⟨fun ν hν μ hμ => ?_, fun μ hμ => ?_⟩
  · have hk := (mem_solutions.mp hν).2
    exact ((k3_sat σ T hsafe hμ).1.mp hk.symm)
  · have hl := (correct_and_limitedS σ T φ hsafe).2
    obtain ⟨ε, hε, hag⟩ := assignmentsS_complete hl φ.free (fun z hz => hz) _ hord (fun _ => none) μ
      (fun z hz hzv => absurd (mem_order_free.mpr hz) hzv) hμ
    refine ⟨ε, mem_solutions.mpr ⟨hε, ?_⟩, hag⟩
    exact ((k3_sat σ T hsafe hag).1.mpr hμ).symm

/-- Report: the enumeration finds an undefined valuation exactly when the body
is undefined somewhere. -/
theorem solutions_undef (T : Tables) {φ : Formula} (hs : safeTop φ = true) :
    (∃ ν, (ν, K.u) ∈ solutions true T φ) ↔ ∃ μ : PEnv, φ.Undef σ (tablesInterp T) μ := by
  obtain ⟨hsafe, hord⟩ := safeTop_iff.mp hs
  constructor
  · rintro ⟨ν, hν⟩
    exact ⟨lift ν, (k3_undef σ T hsafe (fun z _ => rfl)).mp (mem_solutions.mp hν).2.symm⟩
  · rintro ⟨μ, hμ⟩
    have hl := (correct_and_limited σ T φ hsafe).2
    obtain ⟨ε, hε, hag⟩ := assignments_complete hl φ.free (fun z hz => hz) _ true hord (fun _ => none) μ
      (fun z hz hzv => absurd (mem_order_free.mpr hz) hzv) hμ.2 (fun h => by cases h)
    exact ⟨ε, mem_solutions.mpr ⟨hε, ((k3_undef σ T hsafe hag).mpr hμ).symm⟩⟩

theorem sample_isSome (T : Tables) {φ : Formula} (hs : safeTop φ = true) :
    (sample T φ).isSome ↔ ∃ μ : PEnv, φ.Undef σ (tablesInterp T) μ := by
  rw [← solutions_undef T hs]
  simp only [sample, Option.isSome_map]
  constructor
  · intro h
    obtain ⟨⟨ν, k⟩, hm⟩ := Option.isSome_iff_exists.mp h
    have := List.find?_some hm
    simp only [beq_iff_eq] at this
    subst this
    exact ⟨ν, List.mem_of_find?_eq_some hm⟩
  · rintro ⟨ν, hν⟩
    exact List.find?_isSome.mpr ⟨_, hν, by simp⟩

/-- A reached definition: the enumeration finds a valuation where its
expression has no value and its guards are not false exactly when there is
one. -/
theorem reachedAt_isSome (T : Tables) {g : Formula × Term} (hs : safeTop (reachedScope g) = true) :
    (reachedAt T g).isSome ↔
      ∃ μ : PEnv, evalTermP μ g.2 = none ∧ ¬ Fls σ (tablesInterp T) g.1 μ := by
  obtain ⟨hsafe, hord⟩ := safeTop_iff.mp hs
  have hg : safe g.1 = true := by
    simp only [reachedScope, safe, Bool.and_eq_true] at hsafe; exact hsafe.1
  have hfree : ∀ z ∈ g.1.free, z ∈ (reachedScope g).free := fun z hz => by
    simp [reachedScope, Formula.free, hz]
  have hvars : ∀ z ∈ g.2.vars, z ∈ (reachedScope g).free := fun z hz => by
    simp [reachedScope, Formula.free, hz]
  simp only [reachedAt, List.find?_isSome, Bool.and_eq_true, bne_iff_ne, ne_eq, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨ε, -, hk, he⟩
    refine ⟨lift ε, by rw [evalTermD_lift, he]; rfl, fun hf => hk ?_⟩
    exact (k3_correct σ T hg (fun z _ => rfl)).2.mpr hf
  · rintro ⟨μ, he, hf⟩
    have hl := (correct_and_limited σ T _ hsafe).2
    have hn : ¬ Fls σ (tablesInterp T) (reachedScope g) μ := by
      simp only [reachedScope, Fls, not_or]
      refine ⟨hf, ?_⟩
      rintro ⟨u, -, -, hu, -⟩
      rw [he] at hu; cases hu
    obtain ⟨ε, hε, hag⟩ := assignments_complete hl _ (fun z hz => hz) _ true hord (fun _ => none) μ
      (fun z hz hzv => absurd (mem_order_free.mpr hz) hzv) hn (fun h => by cases h)
    refine ⟨ε, hε, fun hk => hf ?_, ?_⟩
    · exact (k3_correct σ T hg (fun z hz => hag z (hfree z hz))).2.mp hk
    · have := evalTermP_congr g.2 (fun z hz => hag z (hvars z hz))
      rw [he, evalTermD_lift] at this
      cases h : evalTermD ε g.2 with
      | none => rfl
      | some _ => rw [h] at this; cases this

/-- The report's reached-definition clause is decided by enumeration. -/
theorem reachedSample_isSome (T : Tables) {φ : Formula}
    (hs : ∀ g ∈ φ.reachedDefs, safeTop (reachedScope g) = true) :
    (reachedSample T φ).isSome ↔ φ.ReachesDef σ (tablesInterp T) := by
  simp only [reachedSample, Formula.ReachesDef]
  revert hs
  generalize φ.reachedDefs = l
  intro hs
  induction l with
  | nil => simp
  | cons g rest ih =>
    simp only [List.findSome?_cons]
    have hg := reachedAt_isSome (σ := σ) T (hs g (List.mem_cons_self ..))
    have ih := ih fun g' h => hs g' (List.mem_cons_of_mem _ h)
    cases h : reachedAt T g with
    | some ε =>
      simp only [Option.map_some, Option.isSome_some, List.mem_cons, true_iff]
      rw [h] at hg
      exact ⟨g, .inl rfl, hg.mp rfl⟩
    | none =>
      simp only [Option.map_none, List.mem_cons]
      rw [h] at hg
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff] at hg
      rw [ih]
      constructor
      · rintro ⟨g', hg', hr⟩; exact ⟨g', .inr hg', hr⟩
      · rintro ⟨g', hg' | hg', hr⟩
        · subst hg'; exact absurd hr hg
        · exact ⟨g', hg', hr⟩

theorem undefinedSample_isSome (T : Tables) {φ : Formula} (hs : safeTop φ = true)
    (hr : ∀ g ∈ φ.reachedDefs, safeTop (reachedScope g) = true) :
    (undefinedSample T φ).isSome ↔
      (∃ μ : PEnv, φ.Undef σ (tablesInterp T) μ) ∨ φ.ReachesDef σ (tablesInterp T) := by
  rw [← sample_isSome T hs, ← reachedSample_isSome T hr]
  simp only [undefinedSample]
  cases sample T φ <;> simp

/-! ## Interpretations: congruence and monotonicity -/

theorem sat_congr {I I' : Interp} :
    ∀ (φ : Formula), (∀ r ∈ φ.rels, I r = I' r) → ∀ ν, (Sat σ I φ ν ↔ Sat σ I' φ ν)
  | .tt, _, _ => Iff.rfl
  | .atom r args, h, ν => by simp only [Sat, h r (by simp [Formula.rels])]
  | .bind .., _, _ => Iff.rfl
  | .cmp .., _, _ => Iff.rfl
  | .and φ ψ, h, ν => by
    simp only [Sat, sat_congr φ (fun r hr => h r (by simp [Formula.rels, hr])) ν,
      sat_congr ψ (fun r hr => h r (by simp [Formula.rels, hr])) ν]
  | .or φ ψ, h, ν => by
    simp only [Sat, sat_congr φ (fun r hr => h r (by simp [Formula.rels, hr])) ν,
      sat_congr ψ (fun r hr => h r (by simp [Formula.rels, hr])) ν]
  | .not φ, h, ν => by simp only [Sat, sat_congr φ (fun r hr => h r (by simpa [Formula.rels])) ν]
  | .ex x φ, h, ν => by
    simp only [Sat, sat_congr φ (fun r hr => h r (by simpa [Formula.rels]))]
  | .reduce locals body aggs, h, ν => by
    simp only [Sat, sat_congr body (fun r hr => h r (by simpa [Formula.rels]))]

theorem tru_fls_congr {I I' : Interp} :
    ∀ (φ : Formula), (∀ r ∈ φ.rels, I r = I' r) →
      (∀ μ, Tru σ I φ μ ↔ Tru σ I' φ μ) ∧ (∀ μ, Fls σ I φ μ ↔ Fls σ I' φ μ)
  | .tt, _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | .atom r args, h => by
    have := h r (by simp [Formula.rels])
    exact ⟨fun μ => by simp only [Tru, this], fun μ => by simp only [Fls, this]⟩
  | .bind .., _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | .cmp .., _ => ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  | .and φ ψ, h => by
    obtain ⟨h1, h2⟩ := tru_fls_congr φ (fun r hr => h r (by simp [Formula.rels, hr]))
    obtain ⟨h3, h4⟩ := tru_fls_congr ψ (fun r hr => h r (by simp [Formula.rels, hr]))
    exact ⟨fun μ => by simp only [Tru, h1, h3], fun μ => by simp only [Fls, h2, h4]⟩
  | .or φ ψ, h => by
    obtain ⟨h1, h2⟩ := tru_fls_congr φ (fun r hr => h r (by simp [Formula.rels, hr]))
    obtain ⟨h3, h4⟩ := tru_fls_congr ψ (fun r hr => h r (by simp [Formula.rels, hr]))
    exact ⟨fun μ => by simp only [Tru, h1, h2, h3, h4], fun μ => by simp only [Fls, h2, h4]⟩
  | .not φ, h => by
    obtain ⟨h1, h2⟩ := tru_fls_congr φ (fun r hr => h r (by simpa [Formula.rels]))
    exact ⟨fun μ => by simp only [Tru, h2], fun μ => by simp only [Fls, h1]⟩
  | .ex x φ, h => by
    obtain ⟨h1, h2⟩ := tru_fls_congr φ (fun r hr => h r (by simpa [Formula.rels]))
    exact ⟨fun μ => by simp only [Tru, h1, h2], fun μ => by simp only [Fls, h2]⟩
  | .reduce locals body aggs, h => by
    obtain ⟨h1, h2⟩ := tru_fls_congr body (fun r hr => h r (by simpa [Formula.rels]))
    have e1 : Tru σ I body = Tru σ I' body := funext fun μ => propext (h1 μ)
    have e2 : Fls σ I body = Fls σ I' body := funext fun μ => propext (h2 μ)
    exact ⟨fun μ => by simp only [Tru, e1, e2], fun μ => by simp only [Fls, e1, e2]⟩

theorem undef_congr {I I' : Interp} {φ : Formula} (h : ∀ r ∈ φ.rels, I r = I' r) (μ : PEnv) :
    φ.Undef σ I μ ↔ φ.Undef σ I' μ := by
  obtain ⟨h1, h2⟩ := tru_fls_congr (σ := σ) φ h
  simp only [Formula.Undef, h1, h2]

theorem reachesDef_congr {I I' : Interp} {φ : Formula} (h : ∀ r ∈ φ.rels, I r = I' r) :
    φ.ReachesDef σ I ↔ φ.ReachesDef σ I' := by
  simp only [Formula.ReachesDef]
  refine exists_congr fun g => and_congr_right fun hg => exists_congr fun μ => and_congr_right fun _ => ?_
  have := (tru_fls_congr (σ := σ) g.1 fun r hr => h r (reachedDefs_rels hg r hr)).2 μ
  rw [this]

/-- Growing the relations of `R`, where they occur only positively, keeps a
formula satisfied. -/
theorem sat_mono {R : List Rel} {I I' : Interp} (hle : ∀ r ∈ R, I r ⊆ I' r) :
    ∀ (φ : Formula), (∀ r ∈ φ.rels, r ∉ R → I r = I' r) → posIn R φ = true →
      ∀ ν, Sat σ I φ ν → Sat σ I' φ ν
  | .tt, _, _, _, h => h
  | .atom r args, he, _, ν, h => by
    simp only [Sat] at h ⊢
    by_cases hr : r ∈ R
    · exact hle r hr h
    · rwa [← he r (by simp [Formula.rels]) hr]
  | .bind .., _, _, _, h => h
  | .cmp .., _, _, _, h => h
  | .and φ ψ, he, hp, ν, h => by
    simp only [posIn, Bool.and_eq_true] at hp
    exact ⟨sat_mono hle φ (fun r hr => he r (by simp [Formula.rels, hr])) hp.1 ν h.1,
      sat_mono hle ψ (fun r hr => he r (by simp [Formula.rels, hr])) hp.2 ν h.2⟩
  | .or φ ψ, he, hp, ν, h => by
    simp only [posIn, Bool.and_eq_true] at hp
    exact h.imp (sat_mono hle φ (fun r hr => he r (by simp [Formula.rels, hr])) hp.1 ν)
      (sat_mono hle ψ (fun r hr => he r (by simp [Formula.rels, hr])) hp.2 ν)
  | .ex x φ, he, hp, ν, h => by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, sat_mono hle φ (fun r hr => he r (by simpa [Formula.rels])) hp _ hv⟩
  | .not φ, he, hp, ν, h => by
    simp only [posIn, List.all_eq_true, decide_eq_true_eq] at hp
    exact (sat_congr (.not φ) (fun r hr => he r hr (hp r (by simpa [Formula.rels] using hr))) ν).mp h
  | .reduce locals body aggs, he, hp, ν, h => by
    simp only [posIn, List.all_eq_true, decide_eq_true_eq] at hp
    exact (sat_congr (.reduce locals body aggs)
      (fun r hr => he r hr (hp r (by simpa [Formula.rels] using hr))) ν).mp h

/-! ## Tables -/

theorem lookup_filter_ne {rels : Rels} {r q : Rel} (h : q ≠ r) :
    (rels.filter (·.1 ≠ r)).lookup q = rels.lookup q := by
  induction rels with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [ne_eq, decide_not] at ih ⊢
    by_cases ha : a = r
    · subst ha
      have : (q == a) = false := by simp [h]
      simp [List.filter_cons, List.lookup, this, ih]
    · by_cases hq : q = a
      · subst hq; simp [List.filter_cons, List.lookup, ha]
      · have : (q == a) = false := by simp [hq]
        simp [List.filter_cons, List.lookup, ha, this, ih]

theorem mem_lookupTable_insert {rels : Rels} {r : Rel} {rows : List (List Value)} {q : Rel}
    {row : List Value} :
    row ∈ lookupTable (insertRows rels r rows).1 q ↔ row ∈ lookupTable rels q ∨ (q = r ∧ row ∈ rows) := by
  dsimp only [insertRows]
  split
  · rename_i hn
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_not] at hn
    constructor
    · exact .inl
    · rintro (h | ⟨rfl, h⟩)
      · exact h
      · exact hn row h
  · by_cases hq : q = r
    · subst hq
      simp only [lookupTable, List.lookup, beq_self_eq_true, Option.getD_some, List.mem_append,
        List.mem_eraseDups, List.mem_filter, decide_eq_true_eq, true_and]
      constructor
      · rintro (h | ⟨h, -⟩)
        · exact .inl h
        · exact .inr h
      · rintro (h | h)
        · exact .inl h
        · by_cases ho : row ∈ (rels.lookup q).getD []
          · exact .inl ho
          · exact .inr ⟨h, ho⟩
    · have : (q == r) = false := by simp [hq]
      simp only [lookupTable, List.lookup, this, lookup_filter_ne hq, hq, false_and, or_false]

theorem insertRows_unchanged {rels : Rels} {r : Rel} {rows : List (List Value)}
    (h : (insertRows rels r rows).2 = false) :
    (insertRows rels r rows).1 = rels ∧ ∀ row ∈ rows, row ∈ lookupTable rels r := by
  dsimp only [insertRows] at h ⊢
  by_cases hn : (List.filter (fun x => decide (x ∉ (rels.lookup r).getD [])) rows).isEmpty = true
  · rw [if_pos hn]
    simp only [List.isEmpty_iff, List.filter_eq_nil_iff, decide_eq_true_eq, not_not] at hn
    exact ⟨rfl, hn⟩
  · rw [if_neg hn] at h; simp at h

/-- One step of a pass. -/
def passStep (T : Tables) (acc : Rels × Bool) (rule : Rule) : Rels × Bool :=
  let (next, grew) := insertRows acc.1 rule.1 (heads T rule.2.1 rule.2.2)
  (next, acc.2 || grew)

theorem pass_eq (rules : List Rule) (rels : Rels) :
    pass rules rels = rules.foldl (passStep (lookupTable rels)) (rels, false) := rfl

theorem foldl_passStep_mem (T : Tables) {q : Rel} {row : List Value} :
    ∀ (rules : List Rule) (acc : Rels × Bool),
      row ∈ lookupTable (rules.foldl (passStep T) acc).1 q ↔
        row ∈ lookupTable acc.1 q ∨ ∃ rule ∈ rules, rule.1 = q ∧ row ∈ heads T rule.2.1 rule.2.2
  | [], acc => by simp
  | rule :: rest, acc => by
    rw [List.foldl_cons, foldl_passStep_mem T rest]
    simp only [passStep, mem_lookupTable_insert, List.mem_cons, exists_eq_or_imp]
    constructor
    · rintro ((h | ⟨rfl, h⟩) | h)
      · exact .inl h
      · exact .inr (.inl ⟨rfl, h⟩)
      · exact .inr (.inr h)
    · rintro (h | ⟨rfl, h⟩ | h)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨rfl, h⟩)
      · exact .inr h

theorem foldl_passStep_unchanged (T : Tables) :
    ∀ (rules : List Rule) (acc : Rels × Bool), (rules.foldl (passStep T) acc).2 = false →
      acc.2 = false ∧ (rules.foldl (passStep T) acc).1 = acc.1 ∧
        ∀ rule ∈ rules, ∀ row ∈ heads T rule.2.1 rule.2.2, row ∈ lookupTable acc.1 rule.1
  | [], acc, h => by simpa using h
  | rule :: rest, acc, h => by
    rw [List.foldl_cons] at h ⊢
    obtain ⟨h1, h2, h3⟩ := foldl_passStep_unchanged T rest _ h
    simp only [passStep, Bool.or_eq_false_iff] at h1 h2 h3
    obtain ⟨hu, hrows⟩ := insertRows_unchanged h1.2
    refine ⟨h1.1, ?_, ?_⟩
    · simp only [passStep]; rw [h2, hu]
    · intro rl hrl row hrow
      rcases List.mem_cons.mp hrl with rfl | hrl
      · exact hrows row hrow
      · have := h3 rl hrl row hrow; rwa [hu] at this

theorem mem_pass {rules : List Rule} {rels : Rels} {q : Rel} {row : List Value} :
    row ∈ lookupTable (pass rules rels).1 q ↔
      row ∈ lookupTable rels q ∨ ∃ rule ∈ rules, rule.1 = q ∧ row ∈ heads (lookupTable rels) rule.2.1 rule.2.2 := by
  rw [pass_eq, foldl_passStep_mem]

theorem saturate_induct (Inv : Rels → Prop) {rules : List Rule} (hstep : ∀ rels, Inv rels → Inv (pass rules rels).1) :
    ∀ (n : Nat) (rels : Rels), Inv rels → Inv (saturate n rules rels).1
  | 0, _, h => h
  | n + 1, rels, h => by
    simp only [saturate]
    split
    · exact saturate_induct Inv hstep n _ (hstep rels h)
    · exact hstep rels h

/-- A converged stratum is closed under its rules. -/
theorem saturate_closed {rules : List Rule} :
    ∀ (n : Nat) (rels : Rels), (saturate n rules rels).2 = true →
      ∀ rule ∈ rules, ∀ row ∈ heads (lookupTable (saturate n rules rels).1) rule.2.1 rule.2.2,
        row ∈ lookupTable (saturate n rules rels).1 rule.1
  | 0, _, h => by simp [saturate] at h
  | n + 1, rels, h => by
    simp only [saturate] at h ⊢
    by_cases hch : (pass rules rels).2 = true
    · simp only [hch, ↓reduceIte] at h ⊢; exact saturate_closed n _ h
    · simp only [hch, ↓reduceIte] at h ⊢
      have hu := foldl_passStep_unchanged (lookupTable rels) rules (rels, false)
        (by rw [← pass_eq]; simpa using hch)
      rw [← pass_eq] at hu
      rw [hu.2.1]; exact hu.2.2

theorem mem_initFacts_aux {q : Rel} {row : List Value} :
    ∀ (ds : List Decl) (acc : Rels),
      row ∈ lookupTable (ds.foldl addFacts acc) q ↔
        row ∈ lookupTable acc q ∨ ∃ rows, Decl.facts q rows ∈ ds ∧ row ∈ rows
  | [], acc => by simp
  | d :: rest, acc => by
    rw [List.foldl_cons, mem_initFacts_aux rest]
    cases d with
    | facts r rows =>
      simp only [addFacts, mem_lookupTable_insert, List.mem_cons, Decl.facts.injEq]
      constructor
      · rintro ((h | ⟨rfl, h⟩) | ⟨rs, h, h'⟩)
        · exact .inl h
        · exact .inr ⟨rows, .inl ⟨rfl, rfl⟩, h⟩
        · exact .inr ⟨rs, .inr h, h'⟩
      · rintro (h | ⟨rs, ⟨rfl, rfl⟩ | h, h'⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr ⟨rfl, h'⟩)
        · exact .inr ⟨rs, h, h'⟩
    | _ => simp [addFacts]

/-- The literal rows of `q`. -/
def factRows (P : Program) (q : Rel) (row : List Value) : Prop := ∃ rows, Decl.facts q rows ∈ P.decls ∧ row ∈ rows

theorem mem_initFacts {P : Program} {q : Rel} {row : List Value} :
    row ∈ lookupTable (initFacts P) q ↔ factRows P q row := by
  rw [initFacts, mem_initFacts_aux]; simp [lookupTable, factRows]

/-! ## Decision relations -/

/-- Defined relations not (yet) known to read decisions. -/
def openCount (P : Program) (acc : List Rel) : Nat :=
  ((P.decls.filterMap Decl.defines).toFinset.filter (· ∉ acc)).card

/-- `acc` is closed under "a relation defined from one in `acc`". -/
def DecClosed (P : Program) (acc : List Rel) : Prop :=
  ∀ d ∈ P.decls, ∀ r, d.defines = some r → (∃ q ∈ d.uses, q ∈ acc) → r ∈ acc

theorem mem_decisionStep {P : Program} {acc : List Rel} {r : Rel} :
    r ∈ decisionStep P acc ↔ r ∉ acc ∧ ∃ d ∈ P.decls, d.defines = some r ∧ ∃ q ∈ d.uses, q ∈ acc := by
  simp only [decisionStep, List.mem_filterMap]
  constructor
  · rintro ⟨d, hdm, hdr⟩
    split at hdr
    · rename_i r' hr'
      split at hdr
      · rename_i hc
        cases hdr
        obtain ⟨q, hq, hqa⟩ := List.any_eq_true.mp hc.2
        exact ⟨hc.1, d, hdm, hr', q, hq, by simpa using hqa⟩
      · cases hdr
    · cases hdr
  · rintro ⟨hra, d, hdm, hdr, q, hq, hqa⟩
    refine ⟨d, hdm, ?_⟩
    simp only [hdr]
    rw [if_pos ⟨hra, List.any_eq_true.mpr ⟨q, hq, by simpa using hqa⟩⟩]

theorem decisionRels_go (P : Program) :
    ∀ (n : Nat) (acc : List Rel), openCount P acc < n → (∀ r ∈ acc, DependsOnDecisions P r) →
      acc ⊆ decisionRels.go P n acc ∧ (∀ r ∈ decisionRels.go P n acc, DependsOnDecisions P r) ∧
        DecClosed P (decisionRels.go P n acc)
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, acc, hn, hd => by
    simp only [decisionRels.go]
    split
    · rename_i hm
      refine ⟨fun _ h => h, hd, ?_⟩
      intro d hdm r hr ⟨q, hq, hqa⟩
      by_contra hra
      simp only [List.isEmpty_iff] at hm
      have : r ∈ decisionStep P acc := mem_decisionStep.mpr ⟨hra, d, hdm, hr, q, hq, hqa⟩
      rw [hm] at this; simp at this
    · rename_i hm
      obtain ⟨r0, hr0⟩ := List.exists_mem_of_ne_nil (decisionStep P acc) (fun h => hm (by simp [h]))
      have hlt : openCount P (acc ++ (decisionStep P acc).eraseDups) < openCount P acc := by
        apply Finset.card_lt_card
        refine ⟨fun x hx => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter, List.mem_append, not_or] at hx ⊢; exact ⟨hx.1, hx.2.1⟩
        · obtain ⟨hra, d, hdm, hdr, -⟩ := mem_decisionStep.mp hr0
          have : r0 ∈ (P.decls.filterMap Decl.defines).toFinset.filter (· ∉ acc) := by
            simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filterMap]
            exact ⟨⟨d, hdm, hdr⟩, hra⟩
          have := hsub this
          simp only [Finset.mem_filter, List.mem_append, List.mem_eraseDups, not_or] at this
          exact this.2.2 hr0
      obtain ⟨h1, h2, h3⟩ := decisionRels_go P n (acc ++ (decisionStep P acc).eraseDups) (by omega) (by
        intro r hr
        rcases List.mem_append.mp hr with h | h
        · exact hd r h
        · obtain ⟨-, d, hdm, hdr, q, hq, hqa⟩ := mem_decisionStep.mp (List.mem_eraseDups.mp h)
          exact .uses hdm hdr hq (hd q hqa))
      exact ⟨fun x hx => h1 (List.mem_append_left _ hx), h2, h3⟩

theorem mem_decisionRels {P : Program} {r : Rel} : r ∈ decisionRels P ↔ DependsOnDecisions P r := by
  have hacc : ∀ r ∈ P.decls.filterMap (fun | .var r .. => some r | _ => none), DependsOnDecisions P r := by
    intro r hr
    obtain ⟨d, hdm, hdr⟩ := List.mem_filterMap.mp hr
    cases d <;> simp at hdr
    subst hdr; exact .var hdm
  have hcount : openCount P (P.decls.filterMap fun | .var r .. => some r | _ => none) < P.decls.length + 1 := by
    have := (List.toFinset_card_le (P.decls.filterMap Decl.defines)).trans (List.length_filterMap_le _ _)
    have := Finset.card_filter_le ((P.decls.filterMap Decl.defines).toFinset)
      (· ∉ P.decls.filterMap fun | .var r .. => some r | _ => none)
    simp only [openCount]; omega
  obtain ⟨h1, h2, h3⟩ := decisionRels_go P _ _ hcount hacc
  refine ⟨h2 r, fun h => ?_⟩
  induction h with
  | var hm => exact h1 (List.mem_filterMap.mpr ⟨_, hm, rfl⟩)
  | uses hdm hdr hs _ ih => exact h3 _ hdm _ hdr ⟨_, hs, ih⟩

theorem data_iff {P : Program} {r : Rel} : P.data r ↔ r ∉ decisionRels P := by
  simp [Program.data, mem_decisionRels]

/-- A data relation reads only data relations. -/
theorem data_of_uses {P : Program} {d : Decl} (hd : d ∈ P.decls) {r q : Rel} (hr : d.defines = some r)
    (hq : q ∈ d.uses) (h : P.data r) : P.data q :=
  fun hq' => h (.uses hd hr hq hq')


theorem all_decide_congr {d1 d2 : Rel → Prop} [DecidablePred d1] [DecidablePred d2] {l : List Rel}
    (h : ∀ r ∈ l, (d1 r ↔ d2 r)) : l.all (fun r => decide (d1 r)) = l.all (fun r => decide (d2 r)) := by
  induction l with
  | nil => rfl
  | cons r rest ih =>
    simp only [List.all_cons, ih (fun q hq => h q (List.mem_cons_of_mem _ hq)),
      decide_eq_decide.mpr (h r List.mem_cons_self)]
/-- Instance domains agree where the relations they call are classified
alike. -/
theorem dom_congr {vk1 vk2 : Rel → Option Nat} {d1 d2 : Rel → Prop} [DecidablePred d1] [DecidablePred d2]
    (keys : List Var) : ∀ φ : Formula, (∀ r ∈ φ.rels, (d1 r ↔ d2 r) ∧ (¬ d2 r → vk1 r = vk2 r)) →
      φ.dom vk1 d1 keys = φ.dom vk2 d2 keys
  | .and φ ψ, h => by
    simp only [Formula.rels, List.mem_append] at h
    simp only [Formula.dom, dom_congr keys φ (fun r hr => h r (.inl hr)),
      dom_congr keys ψ (fun r hr => h r (.inr hr))]
  | .ex x φ, h => by simp only [Formula.dom, dom_congr keys φ h]
  | .atom r args, h => by
    obtain ⟨h1, h2⟩ := h r (by simp [Formula.rels])
    by_cases hd : d2 r
    · simp only [Formula.dom, h1, hd, ↓reduceIte]
    · simp only [Formula.dom, h1, hd, ↓reduceIte, h2 hd]
  | .or φ ψ, h => by
    simp only [Formula.dom, all_decide_congr (fun r hr => (h r hr).1)]
  | .not φ, h => by
    simp only [Formula.dom, all_decide_congr (fun r hr => (h r (by simpa [Formula.rels] using hr)).1)]
  | .reduce l b aggs, h => by
    simp only [Formula.dom, all_decide_congr (fun r hr => (h r (by simpa [Formula.rels] using hr)).1)]
  | .cmp .., _ | .bind .., _ | .tt, _ => by simp only [Formula.dom]

theorem dataVars_congr {vk1 vk2 : Rel → Option Nat} {d1 d2 : Rel → Prop} [DecidablePred d1] [DecidablePred d2] :
    ∀ φ : Formula, (∀ r ∈ φ.rels, (d1 r ↔ d2 r) ∧ (¬ d2 r → vk1 r = vk2 r)) →
      φ.dataVars vk1 d1 = φ.dataVars vk2 d2
  | .and φ ψ, h => by
    simp only [Formula.rels, List.mem_append] at h
    simp only [Formula.dataVars, dataVars_congr φ (fun r hr => h r (.inl hr)),
      dataVars_congr ψ (fun r hr => h r (.inr hr))]
  | .ex x φ, h => by simp only [Formula.dataVars, dataVars_congr φ h]
  | .atom r args, h => by
    obtain ⟨h1, h2⟩ := h r (by simp [Formula.rels])
    by_cases hd : d2 r
    · simp only [Formula.dataVars, h1, hd, ↓reduceIte]
    · simp only [Formula.dataVars, h1, hd, ↓reduceIte, h2 hd]
  | .cmp .., _ | .bind .., _ | .or .., _ | .tt, _ | .not _, _ | .reduce .., _ => by simp only [Formula.dataVars]

theorem defined_congr {d1 d2 : Rel → Prop} [DecidablePred d1] [DecidablePred d2] (bound : List Var) :
    ∀ φ : Formula, (∀ r ∈ φ.rels, (d1 r ↔ d2 r)) → φ.defined d1 bound = φ.defined d2 bound
  | .and φ ψ, h => by
    simp only [Formula.rels, List.mem_append] at h
    simp only [Formula.defined, defined_congr bound φ (fun r hr => h r (.inl hr)),
      defined_congr bound ψ (fun r hr => h r (.inr hr))]
  | .ex x φ, h => by simp only [Formula.defined, defined_congr bound φ h]
  | .reduce l b aggs, h => by
    simp only [Formula.defined, all_decide_congr (fun r hr => h r (by simpa [Formula.rels] using hr))]
  | .atom .., _ | .cmp .., _ | .bind .., _ | .or .., _ | .tt, _ | .not _, _ => by simp only [Formula.defined]

theorem closeDefined_congr {d1 d2 : Rel → Prop} [DecidablePred d1] [DecidablePred d2] (φ : Formula)
    (h : ∀ r ∈ φ.rels, (d1 r ↔ d2 r)) : ∀ (n : Nat) (bound : List Var),
      closeDefined d1 φ n bound = closeDefined d2 φ n bound
  | 0, _ => rfl
  | n + 1, bound => by
    simp only [closeDefined, defined_congr bound φ h, closeDefined_congr φ h n]

theorem selecting_congr {vk1 vk2 : Rel → Option Nat} {d1 d2 : Rel → Prop} [DecidablePred d1] [DecidablePred d2]
    (keys : List Var) (φ : Formula) (h : ∀ r ∈ φ.rels, (d1 r ↔ d2 r) ∧ (¬ d2 r → vk1 r = vk2 r)) :
    φ.selecting vk1 d1 keys = φ.selecting vk2 d2 keys := by
  simp only [Formula.selecting, dataVars_congr φ h, closeDefined_congr φ (fun r hr => (h r hr).1)]

/-! ## Heads, rules, verification -/

theorem mem_heads {T : Tables} {ps : List Var} {body : Formula} {row : List Value} :
    row ∈ heads T ps body ↔ ∃ ε, (ε, K.t) ∈ solutions false T body ∧ ps.mapM ε = some row := by
  simp only [heads, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨ε, k, hm, h⟩
    by_cases hk : k = .t
    · subst hk; exact ⟨ε, hm, by simpa using h⟩
    · have : (k == K.t) = false := by cases k <;> simp_all
      simp [this] at h
  · rintro ⟨ε, hm, h⟩
    exact ⟨ε, .t, hm, by simpa using h⟩

theorem mapM_of_agree {ε : DEnv} {μ : Env} : ∀ {ps : List Var}, (∀ p ∈ ps, some (μ p) = lift ε p) →
    ∃ row, ps.mapM ε = some row ∧ ps.map μ = row.map .data
  | [], _ => ⟨[], rfl, rfl⟩
  | p :: ps, h => by
    obtain ⟨row, h1, h2⟩ := mapM_of_agree (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have hp := h p List.mem_cons_self
    simp only [lift] at hp
    cases he : ε p with
    | none => simp [he] at hp
    | some w =>
      rw [he] at hp
      simp only [Option.map_some, Option.some.injEq] at hp
      exact ⟨w :: row, by simp [List.mapM_cons, he, h1], by simp [hp, h2]⟩

theorem map_totalize {ε : DEnv} : ∀ {ps : List Var} {row : List Value}, ps.mapM ε = some row →
    ps.map (totalize ε) = row.map .data
  | [], row, h => by simp at h; subst h; rfl
  | p :: ps, row, h => by
    simp only [List.mapM_cons] at h
    cases he : ε p with
    | none => simp [he] at h
    | some w =>
      cases hr : ps.mapM ε with
      | none => simp [he, hr] at h
      | some rest =>
        simp only [he, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        simp [totalize, he, map_totalize hr]

theorem mem_stratumRules {P : Program} {isData : Rel → Bool} {s : List Rel} {rule : Rule} :
    rule ∈ stratumRules P isData s ↔
      ∃ r ps body, rule = (r, ps, body) ∧ Decl.defn r ps body ∈ P.decls ∧ r ∈ s ∧ isData r = true := by
  simp only [stratumRules, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    cases d with
    | defn r ps body =>
      simp only at h
      split at h
      · rename_i hc; cases h; exact ⟨r, ps, body, rfl, hd, hc.1, hc.2⟩
      · cases h
    | _ => simp at h
  · rintro ⟨r, ps, body, rfl, hd, hr, hdat⟩
    exact ⟨_, hd, by simp [hr, hdat]⟩

/-- Every evaluated declaration is in the verified fragment (`run` reports
none `unverified`). -/
def Verified (P : Program) : Prop := ∀ d ∈ P.decls, unverifiedOf (decisionRels P) d = []

theorem covers_iff {ys xs : List Var} : covers ys xs = true ↔ ∀ x ∈ xs, x ∈ ys := by
  simp [covers]

theorem verified_defn {P : Program} (hV : Verified P) {r : Rel} {ps : List Var} {body : Formula}
    (hd : Decl.defn r ps body ∈ P.decls) (hr : P.data r) :
    safeTop body = true ∧ ∀ p ∈ ps, p ∈ body.free := by
  have h := hV _ hd
  have hr' : r ∉ decisionRels P := data_iff.mp hr
  simp only [unverifiedOf, hr', ↓reduceIte, List.append_eq_nil_iff] at h
  obtain ⟨⟨h1, -⟩, h2⟩ := h
  refine ⟨?_, ?_⟩
  · by_contra hs; simp [hs] at h1
  · by_contra hc
    have : covers body.free ps = false := by
      rw [← Bool.not_eq_true, covers_iff]; exact hc
    simp [this] at h2

/-- A verified data rule's reached definitions are enumerable. -/
theorem verified_defn_reached {P : Program} (hV : Verified P) {r : Rel} {ps : List Var} {body : Formula}
    (hd : Decl.defn r ps body ∈ P.decls) (hr : P.data r) :
    ∀ g ∈ body.reachedDefs, safeTop (reachedScope g) = true := by
  have h := hV _ hd
  have hr' : r ∉ decisionRels P := data_iff.mp hr
  simp only [unverifiedOf, hr', ↓reduceIte, List.append_eq_nil_iff] at h
  obtain ⟨⟨-, h1⟩, -⟩ := h
  by_contra hc
  have : (body.reachedDefs.all fun g => safeTop (reachedScope g)) = false := by
    simpa [List.all_eq_true] using hc
  simp [this] at h1

theorem verified_check {P : Program} (hV : Verified P) {r : Rel} {keys : List Var} {δ cond : Formula}
    (hd : Decl.check r keys δ cond ∈ P.decls) (hb : ∀ q ∈ (δ.and cond).rels, P.data q) :
    safeTop (δ.and cond) = true ∧ safeTop δ = true ∧ (∀ k ∈ keys, k ∈ δ.free) ∧
      ∀ z ∈ (δ.and cond).free, z ∈ δ.free := by
  have h := hV _ hd
  have hb' : ((δ.and cond).rels.any fun q => decide (q ∈ decisionRels P)) = false := by
    simp only [List.any_eq_false, decide_eq_true_eq]; exact fun q hq => data_iff.mp (hb q hq)
  simp only [unverifiedOf, hb', Bool.false_eq_true, ↓reduceIte, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨h1, -⟩, h3⟩, h4⟩ := h
  refine ⟨by by_contra hs; simp [hs] at h1, by by_contra hs; simp [hs] at h3, ?_⟩
  by_contra hc
  have : (covers δ.free keys && covers δ.free (δ.and cond).free) = false := by
    rw [← Bool.not_eq_true, Bool.and_eq_true, covers_iff, covers_iff]; exact fun h => hc h
  simp [this] at h4

/-! ## Strata -/

/-- A stratum as a set. -/
def toSet (s : List Rel) : Set Rel := {r | r ∈ s}

/-- Strata in order: disjoint, and a data rule reads no relation of a later
stratum, and relations of its own stratum only positively (`posIn`). -/
def StratOk (P : Program) : List (List Rel) → Prop
  | [] => True
  | s :: rest => (∀ r ∈ s, ∀ s' ∈ rest, r ∉ s') ∧
      (∀ r ps body, Decl.defn r ps body ∈ P.decls → r ∈ s → P.data r →
        posIn s body = true ∧ ∀ q ∈ body.rels, ∀ s' ∈ rest, q ∉ s') ∧
      StratOk P rest

/-- A valid stratification of the data part of `P`: every defined data
relation is in some stratum, and `StratOk`. -/
structure ValidStrata (P : Program) (strata : List (List Rel)) : Prop where
  covers : ∀ d ∈ P.decls, ∀ r, d.defines = some r → P.data r → ∃ s ∈ strata, r ∈ s
  ok : StratOk P strata

theorem mem_closeOver {P : Program} {R : Set Rel} {base : Interp} {r : Rel} {t : List SymVal} :
    t ∈ closeOver σ P R base r ↔ ∀ J : Interp, base ≤ J → (∀ r ∈ R, step σ P J r ⊆ J r) →
      (∀ r ∉ R, J r = base r) → t ∈ J r := by
  simp only [closeOver, sInf_apply, Set.iInf_eq_iInter, Set.mem_iInter, Subtype.forall, Set.mem_setOf_eq]
  constructor
  · intro h J h1 h2 h3; exact h J ⟨h1, h2, h3⟩
  · rintro h J ⟨h1, h2, h3⟩; exact h J h1 h2 h3

theorem closeOver_off {P : Program} {R : Set Rel} {base : Interp} {r : Rel} (hr : r ∉ R) :
    closeOver σ P R base r = base r := by
  classical
  ext t
  constructor
  · intro ht
    have := mem_closeOver.mp ht (fun q => if q ∈ R then Set.univ else base q)
      (fun q => by by_cases hq : q ∈ R <;> simp [hq]) (fun q hq => by simp [hq]) (fun q hq => by simp [hq])
    simpa [hr] using this
  · intro ht
    exact mem_closeOver.mpr fun J h1 _ _ => h1 r ht

theorem step_defn {P : Program} {J : Interp} {r : Rel} {ps : List Var} {body : Formula} {ν : Env}
    (hd : Decl.defn r ps body ∈ P.decls) (hs : Sat σ J body ν) : ps.map ν ∈ step σ P J r :=
  ⟨_, hd, rfl, ν, hs, rfl⟩

theorem step_facts {P : Program} {J : Interp} {r : Rel} {rows : List (List Value)} {row : List Value}
    (hd : Decl.facts r rows ∈ P.decls) (hr : row ∈ rows) : row.map .data ∈ step σ P J r :=
  ⟨_, hd, rfl, row, hr, rfl⟩

theorem step_cases {P : Program} {J : Interp} {r : Rel} {t : List SymVal} (ht : t ∈ step σ P J r) :
    (∃ ps body ν, Decl.defn r ps body ∈ P.decls ∧ Sat σ J body ν ∧ t = ps.map ν) ∨
    (∃ rows, Decl.facts r rows ∈ P.decls ∧ ∃ row ∈ rows, t = row.map .data) ∨
    (∃ keys cols body, Decl.var r keys cols body ∈ P.decls) := by
  obtain ⟨d, hd, h⟩ := ht
  cases d with
  | defn r' ps body => obtain ⟨rfl, ν, hs, rfl⟩ := h; exact .inl ⟨ps, body, ν, hd, hs, rfl⟩
  | facts r' rows => obtain ⟨rfl, row, hr, rfl⟩ := h; exact .inr (.inl ⟨rows, hd, row, hr, rfl⟩)
  | var r' keys cols body => obtain ⟨rfl, -⟩ := h; exact .inr (.inr ⟨keys, cols, body, hd⟩)
  | require => exact h.elim
  | check => exact h.elim
  | objective => exact h.elim

theorem tablesInterp_congr {T T' : Tables} {q : Rel} (h : ∀ row, row ∈ T q ↔ row ∈ T' q) :
    tablesInterp T q = tablesInterp T' q := by
  ext t; simp only [tablesInterp, Set.mem_setOf_eq, h]

/-- The run's tables against the model, before the strata `rem`: relations of
earlier strata are the model, later ones are only their literal rows and
empty in the model. -/
structure Inv (P : Program) (base : Interp) (rels : Rels) (rem : List (List Rel)) : Prop where
  done : ∀ q, P.data q → (∀ s ∈ rem, q ∉ s) → tablesInterp (lookupTable rels) q = base q
  todo : ∀ q, (∃ s ∈ rem, q ∈ s) → base q = ∅ ∧ ∀ row, row ∈ lookupTable rels q ↔ factRows P q row

theorem inv_init {P : Program} {strata : List (List Rel)} (hv : ValidStrata P strata) :
    Inv P ⊥ (initFacts P) strata where
  done q hq hn := by
    ext t
    simp only [tablesInterp, Set.mem_setOf_eq, Pi.bot_apply, Set.bot_eq_empty, Set.mem_empty_iff_false,
      iff_false, not_exists, not_and]
    intro row hrow _
    obtain ⟨rows, hd, -⟩ := mem_initFacts.mp hrow
    obtain ⟨s, hs, hqs⟩ := hv.covers _ hd q rfl hq
    exact hn s hs hqs
  todo q _ := ⟨by simp, fun row => mem_initFacts⟩

section Stratum

variable {P : Program} {isData : Rel → Bool}

theorem stratum_step (hdata : ∀ r, isData r = true ↔ P.data r) (hV : Verified P)
    {s : List Rel} {rest : List (List Rel)} (hok : StratOk P (s :: rest))
    {base : Interp} {rels : Rels} (hinv : Inv P base rels (s :: rest)) {n : Nat}
    (hconv : (saturate n (stratumRules P isData s) rels).2 = true) :
    Inv P (closeOver σ P (toSet s) base) (saturate n (stratumRules P isData s) rels).1 rest := by
  classical
  obtain ⟨hdisj, hrules, -⟩ := hok
  set rules := stratumRules P isData s with hrules_def
  set next := (saturate n rules rels).1 with hnext
  set L := closeOver σ P (toSet s) base with hL
  have hrule : ∀ rule ∈ rules, ∃ r ps body, rule = (r, ps, body) ∧ Decl.defn r ps body ∈ P.decls ∧
      r ∈ s ∧ P.data r := by
    intro rule h
    obtain ⟨r, ps, body, rfl, hd, hr, hdat⟩ := mem_stratumRules.mp h
    exact ⟨r, ps, body, rfl, hd, hr, (hdata r).mp hdat⟩
  -- Body relations of a stratum rule: data, and of this or an earlier stratum.
  have hbody : ∀ r ps body, Decl.defn r ps body ∈ P.decls → r ∈ s → P.data r → ∀ q ∈ body.rels,
      P.data q ∧ (q ∈ s ∨ ∀ s' ∈ s :: rest, q ∉ s') := by
    intro r ps body hd hr hdat q hq
    refine ⟨data_of_uses hd rfl hq hdat, ?_⟩
    by_cases hqs : q ∈ s
    · exact .inl hqs
    · refine .inr fun s' hs' => ?_
      rcases List.mem_cons.mp hs' with rfl | hs'
      · exact hqs
      · exact (hrules r ps body hd hr hdat).2 q hq s' hs'
  -- Nothing outside the stratum changes; nothing is lost.
  have hU : ∀ q, q ∉ s → ∀ row, row ∈ lookupTable next q ↔ row ∈ lookupTable rels q :=
    saturate_induct (fun X => ∀ q, q ∉ s → ∀ row, row ∈ lookupTable X q ↔ row ∈ lookupTable rels q)
      (fun X hX q hq row => by
        rw [mem_pass]
        constructor
        · rintro (h | ⟨rule, hr, rfl, -⟩)
          · exact (hX q hq row).mp h
          · obtain ⟨r, ps, body, rfl, -, hrs, -⟩ := hrule rule hr; exact absurd hrs hq
        · intro h; exact .inl ((hX q hq row).mpr h)) n rels (fun _ _ _ => Iff.rfl)
  have hM : ∀ q row, row ∈ lookupTable rels q → row ∈ lookupTable next q :=
    saturate_induct (fun X => ∀ q row, row ∈ lookupTable rels q → row ∈ lookupTable X q)
      (fun X hX q row h => mem_pass.mpr (.inl (hX q row h))) n rels (fun _ _ h => h)
  have hC := saturate_closed n rels hconv
  have hfacts : ∀ q ∈ s, ∀ row, row ∈ lookupTable rels q ↔ factRows P q row :=
    fun q hq => (hinv.todo q ⟨s, List.mem_cons_self, hq⟩).2
  have hempty : ∀ q ∈ s, base q = ∅ := fun q hq => (hinv.todo q ⟨s, List.mem_cons_self, hq⟩).1
  -- Soundness: every row is in the model.
  have hsound : ∀ q ∈ s, tablesInterp (lookupTable next) q ⊆ L q := by
    have := saturate_induct (fun X => (∀ q ∈ s, tablesInterp (lookupTable X) q ⊆ L q) ∧
        ∀ q, q ∉ s → ∀ row, row ∈ lookupTable X q ↔ row ∈ lookupTable rels q)
      (rules := rules) (fun X ⟨hX, hXu⟩ => by
        refine ⟨fun q hq t ht => ?_, fun q hq row => ?_⟩
        · obtain ⟨row, hrow, rfl⟩ := ht
          rcases mem_pass.mp hrow with h | ⟨rule, hr, hq', hh⟩
          · exact hX q hq ⟨row, h, rfl⟩
          · obtain ⟨r, ps, body, rfl, hd, hrs, hdat⟩ := hrule rule hr
            simp only at hq' hh; subst hq'
            obtain ⟨ε, hε, hmap⟩ := mem_heads.mp hh
            obtain ⟨hsafe, -⟩ := verified_defn hV hd hdat
            have hsat := (solutions_sat (σ := σ) (lookupTable X) hsafe).1 ε hε (totalize ε)
              (fun z hz => totalize_agrees (solutions_defined hε z hz))
            refine mem_closeOver.mpr fun J hbJ hcJ hoJ => ?_
            have hLJ : ∀ q, L q ⊆ J q := fun q t ht => mem_closeOver.mp ht J hbJ hcJ hoJ
            have hsatJ := sat_mono (σ := σ) (R := s) (I := tablesInterp (lookupTable X)) (I' := J)
              (fun r' hr' => (hX r' hr').trans (hLJ r'))
              body (fun r' hr' hns => by
                obtain ⟨hd', hor⟩ := hbody r ps body hd hrs hdat r' hr'
                have hout : ∀ s' ∈ s :: rest, r' ∉ s' := hor.resolve_left hns
                rw [tablesInterp_congr (hXu r' hns), hinv.done r' hd' hout, hoJ r' hns])
              ((hrules r ps body hd hrs hdat).1) _ hsat
            have := hcJ r hrs (step_defn hd hsatJ)
            rwa [map_totalize hmap] at this
        · rw [mem_pass]
          constructor
          · rintro (h | ⟨rule, hr, rfl, -⟩)
            · exact (hXu q hq row).mp h
            · obtain ⟨r, ps, body, rfl, -, hrs, -⟩ := hrule rule hr; exact absurd hrs hq
          · intro h; exact .inl ((hXu q hq row).mpr h))
      n rels ⟨fun q hq t ht => by
        obtain ⟨row, hrow, rfl⟩ := ht
        obtain ⟨rows, hd, hr⟩ := (hfacts q hq row).mp hrow
        exact mem_closeOver.mpr fun J _ hcJ _ => hcJ q hq (step_facts hd hr), fun _ _ _ => Iff.rfl⟩
    exact this.1
  -- Completeness: the tables are closed, so they contain the model.
  have hcomplete : ∀ q ∈ s, P.data q → L q ⊆ tablesInterp (lookupTable next) q := by
    intro q hq hdq t ht
    let J : Interp := fun r => if r ∈ s then (if P.data r then tablesInterp (lookupTable next) r else Set.univ)
      else base r
    have hJ := mem_closeOver.mp ht J
      (fun r => by
        by_cases hr : r ∈ s
        · simp [hempty r hr]
        · simp [J, hr])
      (fun r hr t ht => by
        change r ∈ s at hr
        by_cases hdr : P.data r
        · simp only [J, hr, hdr, ↓reduceIte]
          rcases step_cases ht with ⟨ps, body, ν, hd, hs, rfl⟩ | ⟨rows, hd, row, hrow, rfl⟩ | ⟨keys, cols, body, hd⟩
          · have hsT : Sat σ (tablesInterp (lookupTable next)) body ν := by
              refine (sat_congr body (fun q' hq' => ?_) ν).mp hs
              obtain ⟨hdq', hor⟩ := hbody r ps body hd hr hdr q' hq'
              rcases hor with hq's | hout
              · simp [J, hq's, hdq']
              · have hq's : q' ∉ s := hout s List.mem_cons_self
                simp only [J, hq's, ↓reduceIte]
                rw [← hinv.done q' hdq' hout, tablesInterp_congr (hU q' hq's)]
            obtain ⟨hsafe, hps⟩ := verified_defn hV hd hdr
            obtain ⟨ε, hε, hag⟩ := (solutions_sat (σ := σ) (lookupTable next) hsafe).2 ν hsT
            obtain ⟨row, hrow, hmap⟩ := mapM_of_agree (fun p hp => hag p (hps p hp))
            have := hC (r, ps, body) (mem_stratumRules.mpr ⟨r, ps, body, rfl, hd, hr, (hdata r).mpr hdr⟩)
              row (mem_heads.mpr ⟨ε, hε, hrow⟩)
            exact ⟨row, this, hmap⟩
          · exact ⟨row, hM r row ((hfacts r hr row).mpr ⟨rows, hd, hrow⟩), rfl⟩
          · exact absurd (DependsOnDecisions.var hd) hdr
        · simp [J, hr, hdr])
      (fun r hr => by
        change r ∉ s at hr
        simp [J, hr])
    simpa [J, hq, hdq] using hJ
  refine ⟨fun q hdq hout => ?_, fun q ⟨s', hs', hqs'⟩ => ?_⟩
  · by_cases hqs : q ∈ s
    · exact Set.Subset.antisymm (hsound q hqs) (hcomplete q hqs hdq)
    · have hout' : ∀ s' ∈ s :: rest, q ∉ s' := by
        intro s' hs'
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact hqs
        · exact hout s' hs'
      rw [tablesInterp_congr (hU q hqs), hinv.done q hdq hout', hL, closeOver_off hqs]
  · have hqs : q ∉ s := fun h => hdisj q h s' hs' hqs'
    refine ⟨?_, fun row => ?_⟩
    · rw [hL, closeOver_off hqs]
      exact (hinv.todo q ⟨s', List.mem_cons_of_mem _ hs', hqs'⟩).1
    · rw [hU q hqs]
      exact (hinv.todo q ⟨s', List.mem_cons_of_mem _ hs', hqs'⟩).2 row

end Stratum

theorem evalStrata_correct {P : Program} {isData : Rel → Bool} (hdata : ∀ r, isData r = true ↔ P.data r)
    (hV : Verified P) (fuel : Nat) :
    ∀ (rem : List (List Rel)) (base : Interp) (rels : Rels), StratOk P rem → Inv P base rels rem →
      (evalStrata P isData fuel rem rels).2 = false →
      ∀ q, P.data q → tablesInterp (lookupTable (evalStrata P isData fuel rem rels).1) q =
        (rem.map toSet).foldl (fun I R => closeOver σ P R I) base q
  | [], base, rels, _, hinv, _, q, hq => by
    simp only [evalStrata, List.map_nil, List.foldl_nil]
    exact hinv.done q hq (by simp)
  | s :: rest, base, rels, hok, hinv, hdiv, q, hq => by
    simp only [evalStrata] at hdiv ⊢
    cases hs : saturate fuel (stratumRules P isData s) rels with
    | mk next conv =>
      cases he : evalStrata P isData fuel rest next with
      | mk fin dv =>
        simp only [hs, he, Bool.or_eq_false_iff, Bool.not_eq_false'] at hdiv ⊢
        have hconv : (saturate fuel (stratumRules P isData s) rels).2 = true := by rw [hs]; exact hdiv.2
        have hinv' := stratum_step (σ := σ) hdata hV hok hinv hconv
        rw [hs] at hinv'
        have := evalStrata_correct hdata hV fuel rest _ next hok.2.2 hinv' (by rw [he]; exact hdiv.1) q hq
        rw [he] at this
        simpa only [List.map_cons, List.foldl_cons] using this

theorem isData_iff (P : Program) (r : Rel) : decide (r ∉ decisionRels P) = true ↔ P.data r := by
  simp [data_iff]

/-- When no stratum diverged and every evaluated declaration is verified, the
final tables are the model on every data relation, under every assignment. -/
theorem final_correct {P : Program} {strata : List (List Rel)} {fuel : Nat} (hv : ValidStrata P strata)
    (hV : Verified P) (hdiv : (final P strata fuel).2 = false) (σ : Assignment) :
    ∀ q, P.data q → tablesInterp (lookupTable (final P strata fuel).1) q = P.interp σ (strata.map toSet) q :=
  evalStrata_correct (σ := σ) (isData_iff P) hV fuel strata ⊥ (initFacts P) hv.ok (inv_init hv) hdiv

/-! ## The report -/

theorem stratOk_sound {P : Program} : ∀ {strata : List (List Rel)},
    stratOk P (decisionRels P) strata = true → StratOk P strata
  | [], _ => trivial
  | s :: rest, h => by
    simp only [stratOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨h1, fun r ps body hd hr hdat => ?_, stratOk_sound h3⟩
    have := h2 _ hd
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_not,
      Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    rcases this with (h | h) | h
    · exact absurd hr h
    · exact absurd h (data_iff.mp hdat)
    · exact h

theorem stratCovers_sound {P : Program} {strata : List (List Rel)}
    (h : stratCovers P (decisionRels P) strata = true) :
    ∀ d ∈ P.decls, ∀ r, d.defines = some r → P.data r → ∃ s ∈ strata, r ∈ s := by
  intro d hd r hr hdat
  simp only [stratCovers, List.all_eq_true] at h
  have := h d hd
  simp only [hr, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at this
  exact this.resolve_left (data_iff.mp hdat)

/-- No `unverified` declarations: the strata are a valid stratification and
every evaluated declaration is in the verified fragment. -/
theorem run_verified {P : Program} {strata : List (List Rel)} {fuel : Nat}
    (h : (run P strata fuel).unverified = []) : ValidStrata P strata ∧ Verified P := by
  cases hf : final P strata fuel
  simp only [run, hf, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at h
  obtain ⟨h1, h2⟩ := h
  have hs : stratOk P (decisionRels P) strata = true ∧ stratCovers P (decisionRels P) strata = true := by
    by_contra hc
    rw [← Bool.and_eq_true] at hc
    simp [hc] at h1
  exact ⟨⟨stratCovers_sound hs.2, stratOk_sound hs.1⟩, h2⟩

theorem run_diverged (P : Program) (strata : List (List Rel)) (fuel : Nat) :
    (run P strata fuel).diverged = (final P strata fuel).2 := by
  cases h : final P strata fuel
  simp [run, h]

/-- The data relations of the report are the model, and every defined data
relation is reported. -/
theorem relations_correct {P : Program} {strata : List (List Rel)} {fuel : Nat}
    (hV : (run P strata fuel).unverified = []) (hdiv : (run P strata fuel).diverged = false) (σ : Assignment) :
    (∀ r rows, (r, rows) ∈ (run P strata fuel).relations →
      P.data r ∧ {t | ∃ row ∈ rows, t = row.map .data} = P.interp σ (strata.map toSet) r) ∧
    (∀ d ∈ P.decls, ∀ r, d.defines = some r → P.data r →
      ∃ rows, (r, rows) ∈ (run P strata fuel).relations) := by
  obtain ⟨hv, hV⟩ := run_verified hV
  rw [run_diverged] at hdiv
  have hfin := final_correct hv hV hdiv σ
  cases h : final P strata fuel with
  | mk rels dv =>
    rw [h] at hfin
    simp only [run, h, List.mem_filterMap]
    refine ⟨fun r rows ⟨r', _, hr'⟩ => ?_, fun d hd r hr hdat => ⟨lookupTable rels r, r, ?_, ?_⟩⟩
    · split at hr'
      · rename_i hdat
        obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hr')
        subst h1 h2
        have hdat' := (isData_iff P r').mp hdat
        exact ⟨hdat', hfin r' hdat'⟩
      · cases hr'
    · exact List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨d, hd, hr⟩)
    · rw [if_pos ((isData_iff P r).mpr hdat)]

theorem run_undefined (P : Program) (strata : List (List Rel)) (fuel : Nat) :
    (run P strata fuel).undefined =
      P.decls.filterMap (undefinedOf (fun r => r ∉ decisionRels P) (lookupTable (final P strata fuel).1)) := by
  cases h : final P strata fuel
  simp [run, h]

/-- The undefined report: a data rule is reported exactly when it reaches an
undefined operation (`Decl.Undef`), under any assignment. -/
theorem undefined_correct {P : Program} {strata : List (List Rel)} {fuel : Nat}
    (hV : (run P strata fuel).unverified = []) (hdiv : (run P strata fuel).diverged = false) (σ : Assignment)
    {d : Decl} (hd : d ∈ P.decls)
    (hdat : ∃ r ps body, d = .defn r ps body ∧ P.data r) :
    (undefinedOf (fun r => r ∉ decisionRels P) (lookupTable (final P strata fuel).1) d).isSome ↔
      d.Undef P σ (P.interp σ (strata.map toSet)) := by
  obtain ⟨hv, hV⟩ := run_verified hV
  rw [run_diverged] at hdiv
  have hfin := final_correct hv hV hdiv σ
  set T := lookupTable (final P strata fuel).1
  -- The body reads data relations only, where the tables are the model.
  have key : ∀ body : Formula, safeTop body = true → (∀ g ∈ body.reachedDefs, safeTop (reachedScope g) = true) →
      (∀ q ∈ body.rels, P.data q) →
      ((undefinedSample T body).isSome ↔ (∃ ν, body.Undef σ (P.interp σ (strata.map toSet)) ν) ∨
        body.ReachesDef σ (P.interp σ (strata.map toSet))) := by
    intro body hs hr hb
    rw [undefinedSample_isSome (σ := σ) T hs hr]
    exact or_congr (exists_congr fun μ => undef_congr (fun q hq => hfin q (hb q hq)) μ)
      (reachesDef_congr fun q hq => hfin q (hb q hq))
  obtain ⟨r, ps, body, rfl, hr⟩ := hdat
  have hb : ∀ q ∈ body.rels, P.data q := fun q hq => data_of_uses hd rfl hq hr
  simp only [undefinedOf, (isData_iff P r).mpr hr, ↓reduceIte, Option.isSome_map, Decl.Undef]
  exact key body (verified_defn hV hd hr).1 (verified_defn_reached hV hd hr) hb

theorem mem_falseInstances {T : Tables} {r : Rel} {keys : List Var} {body δ : Formula}
    {x : Rel × List (Var × Value)} :
    x ∈ falseInstances T r keys body δ ↔ ∃ ν vals, (ν, K.t) ∈ solutions false T δ ∧ k3 false T body ν = .f ∧
      keys.mapM ν = some vals ∧ x = (r, keys.zip vals) := by
  simp only [falseInstances, List.mem_filterMap, Prod.exists]
  constructor
  · rintro ⟨ν, k, hm, h⟩
    by_cases hk : k = .t ∧ k3 false T body ν = .f
    · obtain ⟨rfl, hf⟩ := hk
      simp only [hf, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
      cases hv : keys.mapM ν with
      | none => simp [hv] at h
      | some vals => simp only [hv, Option.map_some, Option.some.injEq] at h; exact ⟨ν, vals, hm, hf, hv, h.symm⟩
    · have : (k == K.t && k3 false T body ν == K.f) = false := by
        cases k <;> cases hk3 : k3 false T body ν <;> simp_all
      simp [this] at h
  · rintro ⟨ν, vals, hm, hf, hv, rfl⟩
    exact ⟨ν, .t, hm, by simp [hf, hv]⟩

/-- Instance `ν` of check `r` fails: its domain holds and its condition does
not (both read data only, so under every assignment). -/
def _root_.Mica.Program.CheckFails (P : Program) (strata : List (Set Rel)) (r : Rel) (ν : Env) : Prop :=
  ∃ keys δ cond, .check r keys δ cond ∈ P.decls ∧
    ∀ σ, Sat σ (P.interp σ strata) δ ν ∧ ¬ Sat σ (P.interp σ strata) cond ν

theorem run_checkFailures (P : Program) (strata : List (List Rel)) (fuel : Nat) :
    (run P strata fuel).checkFailures =
      (P.decls.flatMap (checkFalseOf (decisionRels P) (lookupTable (final P strata fuel).1))).eraseDups := by
  cases h : final P strata fuel
  simp [run, h]

/-- Soundness of the check failures: each is a failing instance of a check
(`Program.CheckFails`). -/
theorem checkFailures_sound {P : Program} {strata : List (List Rel)} {fuel : Nat}
    (hV : (run P strata fuel).unverified = []) (hdiv : (run P strata fuel).diverged = false)
    {r : Rel} {inst : List (Var × Value)} (h : (r, inst) ∈ (run P strata fuel).checkFailures) :
    ∃ (keys : List Var) (δ cond : Formula) (vals : List Value) (μ : Env),
      Decl.check r keys δ cond ∈ P.decls ∧ inst = keys.zip vals ∧
      keys.map μ = vals.map .data ∧ P.CheckFails (strata.map toSet) r μ := by
  obtain ⟨hv, hV⟩ := run_verified hV
  rw [run_diverged] at hdiv
  set T := lookupTable (final P strata fuel).1
  rw [run_checkFailures, List.mem_eraseDups, List.mem_flatMap] at h
  obtain ⟨d, hd, hx⟩ := h
  cases d with
  | check r' keys δ cond =>
    simp only [checkFalseOf] at hx
    split at hx
    · simp at hx
    · rename_i hb
      have hb' : ∀ q ∈ (δ.and cond).rels, P.data q := by
        intro q hq; rw [data_iff]; intro hm
        exact hb (List.any_eq_true.mpr ⟨q, hq, by simpa using hm⟩)
      obtain ⟨ε, vals, hm, hf, hk, hx⟩ := mem_falseInstances.mp hx
      cases hx
      obtain ⟨hsafe, hsafeδ, -, hfree⟩ := verified_check hV hd hb'
      refine ⟨keys, δ, cond, vals, totalize ε, hd, rfl, map_totalize hk, keys, δ, cond, hd, fun σ => ?_⟩
      have hfin := final_correct hv hV hdiv σ
      have hagδ : ∀ z ∈ δ.free, some (totalize ε z) = lift ε z :=
        fun z hz => totalize_agrees (solutions_defined hm z hz)
      have hδs : Sat σ (P.interp σ (strata.map toSet)) δ (totalize ε) := by
        have := (solutions_sat (σ := σ) T hsafeδ).1 ε hm (totalize ε) hagδ
        exact (sat_congr δ (fun q hq => hfin q (hb' q (by simp [Formula.rels, hq]))) _).mp this
      refine ⟨hδs, fun hc => ?_⟩
      have hs : Sat σ (P.interp σ (strata.map toSet)) (δ.and cond) (totalize ε) := ⟨hδs, hc⟩
      have hs' := (sat_congr (δ.and cond) (fun q hq => hfin q (hb' q hq)) _).mpr hs
      have := (k3_sat σ T (safeTop_iff.mp hsafe).1
        (fun z hz => hagδ z (hfree z hz))).1.mpr hs'
      rw [hf] at this; cases this
  | _ => simp [checkFalseOf] at hx

/-- Completeness of the check failures: every failing instance of a check is
reported. -/
theorem checkFailures_complete {P : Program} {strata : List (List Rel)} {fuel : Nat}
    (hV : (run P strata fuel).unverified = [])
    (hdiv : (run P strata fuel).diverged = false)
    {r : Rel} {keys : List Var} {δ cond : Formula} (hd : Decl.check r keys δ cond ∈ P.decls)
    (hb : ∀ q ∈ (δ.and cond).rels, P.data q) {μ : Env}
    (hf : ∀ σ, Sat σ (P.interp σ (strata.map toSet)) δ μ ∧ ¬ Sat σ (P.interp σ (strata.map toSet)) cond μ) :
    ∃ vals, keys.map μ = vals.map .data ∧ (r, keys.zip vals) ∈ (run P strata fuel).checkFailures := by
  obtain ⟨hv, hV⟩ := run_verified hV
  rw [run_diverged] at hdiv
  set T := lookupTable (final P strata fuel).1
  let σ : Assignment := fun _ => 0
  have hfin := final_correct hv hV hdiv σ
  obtain ⟨hsafe, hsafeδ, hkeys, hfree⟩ := verified_check hV hd hb
  have hsδ := (sat_congr δ (fun q hq => hfin q (hb q (by simp [Formula.rels, hq]))) μ).mpr (hf σ).1
  obtain ⟨ε, hε, hag⟩ := (solutions_sat (σ := σ) T hsafeδ).2 μ hsδ
  have hbody : k3 false T (δ.and cond) ε = .f := by
    have h := k3_sat σ T (safeTop_iff.mp hsafe).1 (μ := μ) (fun z hz => hag z (hfree z hz))
    have hn : ¬ Sat σ (tablesInterp T) (δ.and cond) μ := fun hs =>
      (hf σ).2 ((sat_congr (δ.and cond) (fun q hq => hfin q (hb q hq)) μ).mp hs).2
    cases hk : k3 false T (δ.and cond) ε
    · exact absurd (h.1.mp hk) hn
    · rfl
    · exact absurd hk h.2
  obtain ⟨vals, hvals, hmap⟩ := mapM_of_agree (μ := μ) (ε := ε) (fun k hk => hag k (hkeys k hk))
  refine ⟨vals, hmap, ?_⟩
  rw [run_checkFailures, List.mem_eraseDups, List.mem_flatMap]
  refine ⟨_, hd, ?_⟩
  have hb' : ((δ.and cond).rels.any fun q => decide (q ∈ decisionRels P)) = false := by
    simp only [List.any_eq_false, decide_eq_true_eq]; exact fun q hq => data_iff.mp (hb q hq)
  simp only [checkFalseOf, hb', Bool.false_eq_true, ↓reduceIte]
  exact mem_falseInstances.mpr ⟨ε, vals, hε, hbody, hvals, rfl⟩

/-! ## Keys -/

theorem mem_duplicateKeys {cols : List Nat} {rows : List (List Value)} {k : List (Option Value)} :
    k ∈ duplicateKeys cols rows ↔
      ∃ t ∈ rows, ∃ t' ∈ rows, t' ≠ t ∧ cols.map (t'[·]?) = k ∧ cols.map (t[·]?) = k := by
  simp only [duplicateKeys, List.mem_map, List.mem_filter, List.any_eq_true, Bool.and_eq_true, bne_iff_ne,
    beq_iff_eq]
  constructor
  · rintro ⟨t, ⟨ht, t', ht', hne, he⟩, rfl⟩
    exact ⟨t, ht, t', ht', hne, he, rfl⟩
  · rintro ⟨t, ht, t', ht', hne, he, rfl⟩
    exact ⟨t, ⟨ht, t', ht', hne, he⟩, rfl⟩

theorem keyOf_map (cols : List Nat) (row : List Value) :
    cols.map ((row.map SymVal.data)[·]?) = (cols.map (row[·]?)).map (Option.map .data) := by
  rw [List.map_map]
  exact List.map_congr_left fun i _ => by simp [List.getElem?_map]

theorem data_injective : Function.Injective SymVal.data := fun _ _ h => by cases h; rfl

/-- The keys rows of a table share, as data tuples. -/
theorem sharedKey_tables {cols : List Nat} {T : Tables} {r : Rel} {k : List (Option SymVal)} :
    SharedKey cols (tablesInterp T r) k ↔
      ∃ kd ∈ duplicateKeys cols (T r), k = kd.map (Option.map .data) := by
  have hinj : Function.Injective (List.map (Option.map SymVal.data)) :=
    List.map_injective_iff.mpr (Option.map_injective data_injective)
  constructor
  · rintro ⟨_, ⟨row, hr, rfl⟩, _, ⟨row', hr', rfl⟩, hne, hk', hk⟩
    rw [keyOf_map] at hk hk'
    refine ⟨cols.map (row[·]?), mem_duplicateKeys.mpr ⟨row, hr, row', hr', ?_, ?_, rfl⟩, hk.symm⟩
    · rintro rfl; exact hne rfl
    · exact hinj (hk'.trans hk.symm)
  · rintro ⟨kd, hkd, rfl⟩
    obtain ⟨row, hr, row', hr', hne, hk', rfl⟩ := mem_duplicateKeys.mp hkd
    refine ⟨_, ⟨row, hr, rfl⟩, _, ⟨row', hr', rfl⟩, ?_, ?_, keyOf_map cols row⟩
    · intro h; exact hne (List.map_injective_iff.mpr data_injective h)
    · rw [keyOf_map, hk']

theorem run_duplicateKeys (P : Program) (strata : List (List Rel)) (fuel : Nat) :
    (run P strata fuel).duplicateKeys =
      (P.keys.flatMap (duplicatesOf (fun r => r ∉ decisionRels P) (lookupTable (final P strata fuel).1))).eraseDups := by
  cases h : final P strata fuel
  simp [run, h]

/-- The key report: a data relation with key columns violates its key at `k`
exactly when the run reports `k`. -/
theorem duplicateKeys_correct {P : Program} {strata : List (List Rel)} {fuel : Nat}
    (hV : (run P strata fuel).unverified = []) (hdiv : (run P strata fuel).diverged = false)
    {r : Rel} (hdat : P.data r) (k : List (Option SymVal)) :
    P.KeyViolated (strata.map toSet) r k ↔
      ∃ kd, k = kd.map (Option.map .data) ∧ (r, kd) ∈ (run P strata fuel).duplicateKeys := by
  obtain ⟨hv, hV⟩ := run_verified hV
  rw [run_diverged] at hdiv
  have hfin := fun σ => final_correct hv hV hdiv σ r hdat
  have hd : decide (r ∉ decisionRels P) = true := (isData_iff P r).mpr hdat
  rw [run_duplicateKeys]
  simp only [List.mem_eraseDups, List.mem_flatMap, duplicatesOf]
  constructor
  · rintro ⟨cols, hmem, hall⟩
    have := hall fun _ => 0
    rw [← hfin] at this
    obtain ⟨kd, hkd, rfl⟩ := sharedKey_tables.mp this
    exact ⟨kd, rfl, (r, cols), hmem, by simp only [hd, ↓reduceIte]; exact List.mem_map.mpr ⟨kd, hkd, rfl⟩⟩
  · rintro ⟨kd, rfl, ⟨r', cols⟩, hmem, hin⟩
    split at hin
    · obtain ⟨kd', hkd', he⟩ := List.mem_map.mp hin
      cases he
      exact ⟨cols, hmem, fun σ => by rw [← hfin σ]; exact sharedKey_tables.mpr ⟨kd, hkd', rfl⟩⟩
    · cases hin

end

end Mica.Exec
