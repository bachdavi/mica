import Mica.ExecLemmas

/-!
# The executable semantics computes the specification

Relates `Mica.Exec` (computable, over finite tables) to the specification,
on `safe` formulas (range restriction, `Mica.Exec.safe`):

* `k3_correct`: the three-valued evaluator is exactly `Tru`/`Fls`
  (`Mica.Reach`) over the tables' interpretation, at every valuation that
  agrees with the evaluator's on the free variables; hence `k3_undef`: it
  finds exactly the undefined valuations;
* `k3_sat`: in decision-1 mode it is exactly `Sat` (`Mica.Semantics`).

Quantifiers range over all values in the specification and over finitely
many candidates in the evaluator. What makes them agree is
`limited_candidates`: wherever a body is not false (resp. holds), a limited
variable takes one of its candidates, so every other value makes the body
false. Aggregates are compared on contribution lists without repeats
(`Mica.ExecLemmas`).

Trusted, not proven: that `nearestFloatBits` is IEEE round-to-nearest (it is
the specification of rounding). That `run` computes the stratified model from
`k3` is `Mica.RunCorrect`.
-/

namespace Mica.Exec

open Mica

noncomputable section

variable {σ : Assignment}

/-! ## Facts about the specification -/

/-- A formula is never both true and false. -/
theorem not_tru_and_fls {I : Interp} : ∀ (φ : Formula) (μ : PEnv), ¬ (Tru σ I φ μ ∧ Fls σ I φ μ)
  | .tt, _, h => h.2
  | .atom r args, μ, ⟨⟨t, ht, hm⟩, hf⟩ => hf t ht hm
  | .bind x e, μ, ⟨⟨u, hu, hx⟩, hf⟩ => by
    rcases hf with ⟨u', hu', hx'⟩ | ⟨hn, hx'⟩
    · rw [hu] at hu'; cases hu'; exact hx' hx
    · rw [hu] at hn; cases hn
  | .cmp op a b, μ, ⟨⟨u, w, o, ha, hb, hc, ht⟩, ⟨u', w', o', ha', hb', hc', hf⟩⟩ => by
    rw [ha] at ha'; cases ha'; rw [hb] at hb'; cases hb'; rw [hc] at hc'; cases hc'
    rw [ht] at hf; cases hf
  | .and φ ψ, μ, ⟨⟨h1, h2⟩, hf⟩ => hf.elim (fun h => not_tru_and_fls φ μ ⟨h1, h⟩)
      (fun h => not_tru_and_fls ψ μ ⟨h2, h⟩)
  | .or φ ψ, μ, ⟨⟨h, _⟩, hf⟩ => h.elim (fun h => not_tru_and_fls φ μ ⟨h, hf.1⟩)
      (fun h => not_tru_and_fls ψ μ ⟨h, hf.2⟩)
  | .not φ, μ, ⟨ht, hf⟩ => not_tru_and_fls φ μ ⟨hf, ht⟩
  | .ex x φ, μ, ⟨⟨⟨v, hv⟩, _⟩, hf⟩ => not_tru_and_fls φ _ ⟨hv, hf (some v)⟩
  | .reduce locals body aggs, μ, ⟨ht, a, ha, hf⟩ => by
    obtain ⟨hod, -, -, s, hs, hrel⟩ := ht a ha
    rcases hf with ⟨hn, -⟩ | ⟨-, ⟨s', hs', hn⟩ | ⟨hn, -⟩⟩
    · exact hn hod
    · rw [hs] at hs'; cases hs'
      refine hn ⟨_, le_refl _, ?_, hrel⟩
      rintro c ⟨ν', hg, hd, htb, he⟩
      exact ⟨ν', hg, hd, fun hfb => not_tru_and_fls body ν' ⟨htb, hfb⟩, he⟩
    · rw [hs] at hn; cases hn

theorem mapM_some_of_mem {μ : PEnv} : ∀ {args : List Arg} {t : List SymVal} {x : Var},
    args.mapM (evalArgP μ) = some t → .var x ∈ args → (μ x).isSome
  | [], _, _, _, h => by simp at h
  | a :: as, t, x, h, hm => by
    simp only [List.mapM_cons] at h
    cases ha : evalArgP μ a with
    | none => simp [ha] at h
    | some va =>
      cases hs : as.mapM (evalArgP μ) with
      | none => simp [ha, hs] at h
      | some ts =>
        rcases List.mem_cons.mp hm with rfl | hm
        · simp only [evalArgP] at ha; simp [ha]
        · exact mapM_some_of_mem hs hm

/-- A limited variable that is undefined makes its formula not true. -/
theorem not_tru_of_limited {I : Interp} : ∀ (φ : Formula) (x : Var), limited x φ = true → ∀ μ : PEnv,
    ¬ Tru σ I φ (Function.update μ x none)
  | .atom r args, x, hl, μ, ⟨t, ht, _⟩ => by
    have := mapM_some_of_mem ht (by simpa [limited, List.contains_eq_mem] using hl); simp at this
  | .bind y e, x, hl, μ, ⟨u, _, hx⟩ => by
    simp only [limited, Bool.and_eq_true, beq_iff_eq] at hl
    rw [hl.1] at hx; simp at hx
  | .and φ ψ, x, hl, μ, ⟨h1, h2⟩ => by
    simp only [limited, Bool.or_eq_true] at hl
    exact hl.elim (fun h => not_tru_of_limited φ x h μ h1) (fun h => not_tru_of_limited ψ x h μ h2)
  | .or φ ψ, x, hl, μ, ⟨h, _⟩ => by
    simp only [limited, Bool.and_eq_true] at hl
    exact h.elim (not_tru_of_limited φ x hl.1 μ) (not_tru_of_limited ψ x hl.2 μ)
  | .ex y φ, x, hl, μ, ⟨⟨v, hv⟩, _⟩ => by
    simp only [limited, Bool.and_eq_true, bne_iff_ne, ne_eq] at hl
    rw [update_update_comm (Ne.symm hl.1.1)] at hv
    exact not_tru_of_limited φ x hl.1.2 _ hv
  | .reduce locals body aggs, x, hl, μ, h => by
    simp only [limited, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at hl
    obtain ⟨a, ha, hr, -⟩ := hl.2
    obtain ⟨-, -, -, s, hs, -⟩ := h a ha
    rw [hr] at hs; simp at hs
  | .not (.not φ), x, hl, μ, h => not_tru_of_limited φ x (by simpa [limited] using hl) μ (by simpa [Tru, Fls] using h)

/-! ## Statements -/

/-- `k3` in report mode is `Tru`/`Fls` at valuations agreeing on the free
variables. -/
def CorrectR (σ : Assignment) (T : Tables) (φ : Formula) : Prop :=
  ∀ ν μ, Agrees φ.free ν μ →
    (k3 true T φ ν = .t ↔ Tru σ (tablesInterp T) φ μ) ∧ (k3 true T φ ν = .f ↔ Fls σ (tablesInterp T) φ μ)

/-- Where `φ` is not false, a limited variable takes one of its candidates. -/
def LimitedR (σ : Assignment) (T : Tables) (φ : Formula) : Prop :=
  ∀ x, limited x φ = true → ∀ ν μ, Agrees (srcVars x φ) ν μ → ∀ v,
    ¬ Fls σ (tablesInterp T) φ (Function.update μ x (some v)) → ∃ w, v = .data w ∧ w ∈ vals true T x φ ν

/-! ## Atomic formulas -/

theorem correct_tt (T : Tables) : CorrectR σ T .tt := by
  intro ν μ _; simp [k3, Tru, Fls]

theorem correct_atom (T : Tables) (r : Rel) (args : List Arg) : CorrectR σ T (.atom r args) := by
  intro ν μ h
  have he : args.mapM (evalArgP μ) = (args.mapM (evalArgD ν)).map (List.map .data) := by
    rw [evalArgsP_congr args h, evalArgs_lift]
  simp only [k3, Tru, Fls, he]
  cases args.mapM (evalArgD ν) with
  | none => simp
  | some row =>
    simp only [Option.map_some, Option.some.injEq, forall_eq', exists_eq_left', mem_tablesInterp]
    by_cases hm : row ∈ T r <;> simp [hm]

theorem correct_bind (T : Tables) (x : Var) (e : Term) : CorrectR σ T (.bind x e) := by
  intro ν μ h
  have he : evalTermP μ e = (evalTermD ν e).map .data :=
    evalTermP_agrees fun z hz => h z (List.mem_cons_of_mem _ hz)
  have hx : μ x = (ν x).map .data := h x List.mem_cons_self
  simp only [k3, Tru, Fls, he, hx]
  cases evalTermD ν e <;> cases ν x <;> simp; exact ⟨eq_comm, not_congr eq_comm⟩

theorem correct_cmp (T : Tables) (op : CmpOp) (a b : Term) : CorrectR σ T (.cmp op a b) := by
  intro ν μ h
  have ha : evalTermP μ a = (evalTermD ν a).map .data :=
    evalTermP_agrees fun z hz => h z (List.mem_append_left _ hz)
  have hb : evalTermP μ b = (evalTermD ν b).map .data :=
    evalTermP_agrees fun z hz => h z (List.mem_append_right _ hz)
  simp only [k3, Tru, Fls, ha, hb]
  cases evalTermD ν a <;> cases evalTermD ν b <;> simp [symCompare]; split <;> simp_all

theorem correct_and (T : Tables) {φ ψ : Formula} (h1 : CorrectR σ T φ) (h2 : CorrectR σ T ψ) :
    CorrectR σ T (.and φ ψ) := by
  intro ν μ h
  have h1 := h1 ν μ fun z hz => h z (List.mem_append_left _ hz)
  have h2 := h2 ν μ fun z hz => h z (List.mem_append_right _ hz)
  simp only [k3, Tru, Fls, K.and_t, K.and_f, h1.1, h1.2, h2.1, h2.2]; exact ⟨trivial, trivial⟩

theorem correct_or (T : Tables) {φ ψ : Formula} (h1 : CorrectR σ T φ) (h2 : CorrectR σ T ψ) :
    CorrectR σ T (.or φ ψ) := by
  intro ν μ h
  have h1 := h1 ν μ fun z hz => h z (List.mem_append_left _ hz)
  have h2 := h2 ν μ fun z hz => h z (List.mem_append_right _ hz)
  simp only [k3, Tru, Fls, K.strictOr_t, K.strictOr_f, h1.1, h1.2, h2.1, h2.2]; exact ⟨trivial, trivial⟩

theorem correct_not (T : Tables) {φ : Formula} (h1 : CorrectR σ T φ) : CorrectR σ T (.not φ) := by
  intro ν μ h
  have h1 := h1 ν μ h
  simp only [k3, Tru, Fls, K.not_t, K.not_f, h1.1, h1.2]; exact ⟨trivial, trivial⟩

/-! ## Candidates of atomic formulas and connectives -/

theorem mapM_getElem? {f : Arg → Option SymVal} : ∀ {args : List Arg} {t : List SymVal} {i : Nat} {a : Arg},
    args.mapM f = some t → args[i]? = some a → f a = t[i]?
  | [], _, _, _, _, h => by simp at h
  | b :: as, t, i, a, h, hi => by
    simp only [List.mapM_cons] at h
    cases hb : f b with
    | none => simp [hb] at h
    | some vb =>
      cases hs : as.mapM f with
      | none => simp [hb, hs] at h
      | some ts =>
        simp only [hb, hs, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        cases i with
        | zero => simp at hi; subst hi; simp [hb]
        | succ i => simpa using mapM_getElem? hs (by simpa using hi)

theorem limited_atom (T : Tables) (r : Rel) (args : List Arg) : LimitedR σ T (.atom r args) := by
  intro x hl ν μ _ v hn
  simp only [Fls, not_forall, not_not, exists_prop] at hn
  obtain ⟨t, ht, ⟨row, hrow, rfl⟩⟩ := hn
  have hm : .var x ∈ args := by simpa [limited, List.contains_eq_mem] using hl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have := mapM_getElem? ht hi
  simp only [evalArgP, Function.update_self, List.getElem?_map] at this
  cases hr : row[i]? with
  | none => simp [hr] at this
  | some w =>
    simp only [hr, Option.map_some, Option.some.injEq] at this
    refine ⟨w, this, ?_⟩
    simp only [vals, atomVals, List.mem_flatMap, List.mem_filterMap]
    refine ⟨i, ⟨(.var x, i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, by simp⟩, row, hrow, hr⟩

theorem limited_bind (T : Tables) (y : Var) (e : Term) : LimitedR σ T (.bind y e) := by
  intro x hl ν μ h v hn
  simp only [limited, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at hl
  obtain ⟨rfl, hx⟩ := hl
  have he : evalTermP (Function.update μ y (some v)) e = (evalTermD ν e).map .data := by
    rw [evalTermP_congr e (μ' := μ) fun z hz => by
      simp [Function.update, show z ≠ y from fun h => hx (h ▸ hz)]]
    exact evalTermP_agrees fun z hz => h z (by simp [srcVars, hz])
  simp only [Fls, he, Function.update_self, ne_eq, not_or, not_exists, not_and, Option.map_eq_none_iff,
    reduceCtorEq, not_false_eq_true, and_true] at hn
  cases hd : evalTermD ν e with
  | none => simp_all
  | some w =>
    have := hn.1 (.data w) (by simp [hd])
    simp only [Option.some.injEq, not_not] at this
    exact ⟨w, this, by simp [vals, hd]⟩

theorem limited_and (T : Tables) {φ ψ : Formula} (h1 : LimitedR σ T φ) (h2 : LimitedR σ T ψ) :
    LimitedR σ T (.and φ ψ) := by
  intro x hl ν μ h v hn
  simp only [Fls, not_or] at hn
  simp only [limited, Bool.or_eq_true] at hl
  simp only [vals, List.mem_append]
  rcases hl with hl | hl
  · obtain ⟨w, hv, hw⟩ := h1 x hl ν μ (fun z hz => h z (by simp [srcVars, hz])) v hn.1
    exact ⟨w, hv, .inl hw⟩
  · obtain ⟨w, hv, hw⟩ := h2 x hl ν μ (fun z hz => h z (by simp [srcVars, hz])) v hn.2
    exact ⟨w, hv, .inr hw⟩

theorem limited_or (T : Tables) {φ ψ : Formula} (h1 : LimitedR σ T φ) (h2 : LimitedR σ T ψ) :
    LimitedR σ T (.or φ ψ) := by
  intro x hl ν μ h v hn
  simp only [Fls, not_and_or] at hn
  simp only [limited, Bool.and_eq_true] at hl
  simp only [vals, List.mem_append]
  rcases hn with hn | hn
  · obtain ⟨w, hv, hw⟩ := h1 x hl.1 ν μ (fun z hz => h z (by simp [srcVars, hz])) v hn
    exact ⟨w, hv, .inl hw⟩
  · obtain ⟨w, hv, hw⟩ := h2 x hl.2 ν μ (fun z hz => h z (by simp [srcVars, hz])) v hn
    exact ⟨w, hv, .inr hw⟩

/-! ## Quantifiers -/

/-- A double negation (an elaborated anchor) limits what its formula limits. -/
theorem limited_notnot (T : Tables) {φ : Formula} (h : LimitedR σ T φ) : LimitedR σ T (.not (.not φ)) := by
  intro x hl ν μ ha v hf
  have := h x (by simpa [limited] using hl) ν μ (by simpa [srcVars] using ha) v (by simpa [Tru, Fls] using hf)
  simpa [vals] using this

theorem limited_ex (T : Tables) {y : Var} {φ : Formula} (h1 : LimitedR σ T φ) : LimitedR σ T (.ex y φ) := by
  intro x hl ν μ h v hn
  simp only [limited, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hl
  obtain ⟨⟨hyx, hx⟩, hy⟩ := hl
  simp only [Fls, not_forall] at hn
  obtain ⟨w', hw'⟩ := hn
  rw [update_update_comm (Ne.symm hyx)] at hw'
  have hvals : ∀ o w, (o = none ∨ ∃ w₂, o = some w₂ ∧ w₂ ∈ vals true T y φ ν) → w ∈ vals true T x φ (upd ν y o) →
      w ∈ vals true T x (.ex y φ) ν := by
    intro o w ho hw
    rw [vals]; simp only [hyx, ↓reduceIte, List.mem_flatMap, List.mem_cons, List.mem_map]
    refine ⟨o, ?_, hw⟩
    rcases ho with rfl | ⟨w₂, rfl, h₂⟩
    · exact .inl rfl
    · exact .inr ⟨w₂, List.mem_eraseDups.mpr h₂, rfl⟩
  by_cases hs : y ∈ srcVars x φ
  · have hsrc : srcVars x (.ex y φ) = (srcVars x φ).filter (· ≠ y) ++ srcVars y φ := by
      simp [srcVars, hyx, hs]
    have hy := hy.resolve_left (by simpa using hs)
    -- The witness for `y` is undefined or one of its candidates.
    obtain ⟨o, ho, rfl⟩ : ∃ o : Option Value, (o = none ∨ ∃ w₂, o = some w₂ ∧ w₂ ∈ vals true T y φ ν) ∧
        w' = o.map .data := by
      cases w' with
      | none => exact ⟨none, .inl rfl, rfl⟩
      | some sv =>
        have hn : ¬ Fls σ (tablesInterp T) φ (Function.update (Function.update μ x (some v)) y (some sv)) := by
          rwa [update_update_comm (Ne.symm hyx)]
        obtain ⟨w₂, rfl, h₂⟩ := h1 y hy.1 ν _ (fun z hz => by
          rw [Function.update_of_ne (fun h : z = x => hy.2 (h ▸ hz))]
          exact h z (by rw [hsrc]; exact List.mem_append_right _ hz)) sv hn
        exact ⟨some w₂, .inr ⟨w₂, rfl, h₂⟩, rfl⟩
    obtain ⟨w, rfl, hw⟩ := h1 x hx (upd ν y o) _ (fun z hz => by
      rw [lift_upd]
      by_cases hzy : z = y
      · subst hzy; simp
      · rw [Function.update_of_ne hzy, Function.update_of_ne hzy]
        exact h z (by rw [hsrc]; exact List.mem_append_left _ (by simp [hz, hzy]))) v hw'
    exact ⟨w, rfl, hvals o w ho hw⟩
  · have hsrc : srcVars x (.ex y φ) = srcVars x φ := by simp [srcVars, hyx, hs]
    obtain ⟨w, rfl, hw⟩ := h1 x hx (upd ν y none) (Function.update μ y w') (fun z hz => by
      have hzy : z ≠ y := fun h => hs (h ▸ hz)
      rw [lift_upd, Function.update_of_ne hzy, Function.update_of_ne hzy]
      exact h z (by rw [hsrc]; exact hz)) v hw'
    exact ⟨w, rfl, hvals none w (.inl rfl) hw⟩

theorem k3_ex (m : Bool) (T : Tables) (x : Var) (φ : Formula) (ν : DEnv) :
    k3 m T (.ex x φ) ν = if !φ.free.contains x then k3 m T φ ν else
      let cs := (vals m T x φ ν).eraseDups
      if !m then (if cs.any fun v => k3 m T φ (upd ν x (some v)) == .t then .t else .f)
      else
        let ks := (none :: cs.map some).map fun v => k3 m T φ (upd ν x v)
        if ks.all (· == .f) then .f else if ks.any (· == .u) then .u else .t := by
  rw [k3]

theorem correct_ex (T : Tables) {x : Var} {φ : Formula} (hs : safe (.ex x φ) = true)
    (h1 : CorrectR σ T φ) (hl : LimitedR σ T φ) : CorrectR σ T (.ex x φ) := by
  intro ν μ h
  have hfree : ∀ z ∈ φ.free, z ≠ x → μ z = lift ν z := fun z hz hzx =>
    h z (by simp [Formula.free, hz, hzx])
  -- Every valuation of `x` agrees with an evaluator valuation.
  have hc : ∀ o : Option Value, CorrectR σ T φ → (k3 true T φ (upd ν x o) = .t ↔
      Tru σ (tablesInterp T) φ (Function.update μ x (o.map .data))) ∧
      (k3 true T φ (upd ν x o) = .f ↔ Fls σ (tablesInterp T) φ (Function.update μ x (o.map .data))) := by
    intro o h1
    refine h1 _ _ fun z hz => ?_
    rw [lift_upd]
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]; exact hfree z hz hzx
  rw [k3_ex]
  simp only [safe, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at hs
  by_cases hx : x ∈ φ.free
  · have hx' : φ.free.contains x = true := by simpa using hx
    have hlim : limited x φ = true ∧ ∀ y ∈ srcVars x φ, y ≠ x ∧ y ∈ φ.free := by
      rcases hs.2 with h | h
      · exact h
      · exact absurd hx h
    simp only [hx', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    set cs := (vals true T x φ ν).eraseDups
    set ks := (none :: cs.map some).map fun v => k3 true T φ (upd ν x v)
    have hagree : Agrees (srcVars x φ) ν μ := fun z hz => hfree z (hlim.2 z hz).2 (hlim.2 z hz).1
    -- Values outside the candidates make the body false.
    have outside : ∀ sv : SymVal, (∀ w, sv = .data w → w ∉ vals true T x φ ν) →
        Fls σ (tablesInterp T) φ (Function.update μ x (some sv)) := by
      intro sv hsv
      by_contra hn
      obtain ⟨w, rfl, hw⟩ := hl x hlim.1 ν μ hagree sv hn
      exact hsv w rfl hw
    have mem_ks : ∀ k, k ∈ ks ↔ ∃ o : Option Value, (o = none ∨ ∃ w ∈ vals true T x φ ν, o = some w) ∧
        k3 true T φ (upd ν x o) = k := by
      intro k
      simp only [ks, cs, List.mem_map, List.mem_cons, List.mem_eraseDups]
      constructor
      · rintro ⟨o, ho, rfl⟩
        refine ⟨o, ?_, rfl⟩
        rcases ho with rfl | ⟨w, hw, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨w, hw, rfl⟩
      · rintro ⟨o, ho, rfl⟩
        refine ⟨o, ?_, rfl⟩
        rcases ho with rfl | ⟨w, hw, rfl⟩
        · exact .inl rfl
        · exact .inr ⟨w, hw, rfl⟩
    have allF : (∀ k ∈ ks, k = .f) ↔ Fls σ (tablesInterp T) (.ex x φ) μ := by
      simp only [Fls]
      constructor
      · intro hk v
        cases v with
        | none => exact ((hc none h1).2).mp (hk _ ((mem_ks _).mpr ⟨none, .inl rfl, rfl⟩))
        | some sv =>
          by_cases hsv : ∃ w, sv = .data w ∧ w ∈ vals true T x φ ν
          · obtain ⟨w, rfl, hw⟩ := hsv
            exact ((hc (some w) h1).2).mp (hk _ ((mem_ks _).mpr ⟨some w, .inr ⟨w, hw, rfl⟩, rfl⟩))
          · exact outside sv fun w hw hm => hsv ⟨w, hw, hm⟩
      · intro hf k hk
        obtain ⟨o, -, rfl⟩ := (mem_ks k).mp hk
        exact ((hc o h1).2).mpr (hf _)
    have noU : (∀ k ∈ ks, k ≠ .u) ↔ ∀ v, Tru σ (tablesInterp T) φ (Function.update μ x v) ∨
        Fls σ (tablesInterp T) φ (Function.update μ x v) := by
      constructor
      · intro hk v
        have key : ∀ o : Option Value, (o = none ∨ ∃ w ∈ vals true T x φ ν, o = some w) →
            Tru σ (tablesInterp T) φ (Function.update μ x (o.map .data)) ∨
            Fls σ (tablesInterp T) φ (Function.update μ x (o.map .data)) := by
          intro o ho
          have := hk _ ((mem_ks _).mpr ⟨o, ho, rfl⟩)
          have hc := hc o h1
          cases hk3 : k3 true T φ (upd ν x o)
          · exact .inl (hc.1.mp hk3)
          · exact .inr (hc.2.mp hk3)
          · exact absurd hk3 this
        cases v with
        | none => exact key none (.inl rfl)
        | some sv =>
          by_cases hsv : ∃ w, sv = .data w ∧ w ∈ vals true T x φ ν
          · obtain ⟨w, rfl, hw⟩ := hsv; exact key (some w) (.inr ⟨w, hw, rfl⟩)
          · exact .inr (outside sv fun w hw hm => hsv ⟨w, hw, hm⟩)
      · intro hv k hk hu
        obtain ⟨o, -, rfl⟩ := (mem_ks k).mp hk
        have hc := hc o h1
        rcases hv (o.map .data) with ht | hf
        · rw [hc.1.mpr ht] at hu; cases hu
        · rw [hc.2.mpr hf] at hu; cases hu
    have someT : (∃ k ∈ ks, k = .t) ↔ ∃ v, Tru σ (tablesInterp T) φ (Function.update μ x (some v)) := by
      constructor
      · rintro ⟨k, hk, rfl⟩
        obtain ⟨o, ho, ht⟩ := (mem_ks _).mp hk
        rcases ho with rfl | ⟨w, -, rfl⟩
        · have := ((hc none h1).1).mp ht
          exact absurd this (not_tru_of_limited φ x hlim.1 μ)
        · exact ⟨_, ((hc (some w) h1).1).mp ht⟩
      · rintro ⟨sv, ht⟩
        have hn : ¬ Fls σ (tablesInterp T) φ (Function.update μ x (some sv)) :=
          fun hf => not_tru_and_fls φ _ ⟨ht, hf⟩
        obtain ⟨w, rfl, hw⟩ := hl x hlim.1 ν μ hagree sv hn
        exact ⟨_, (mem_ks _).mpr ⟨some w, .inr ⟨w, hw, rfl⟩, rfl⟩, ((hc (some w) h1).1).mpr ht⟩
    have hall : (ks.all (· == .f)) = true ↔ ∀ k ∈ ks, k = .f := by simp
    have hany : (ks.any (· == .u)) = true ↔ ∃ k ∈ ks, k = .u := by simp
    constructor
    · constructor
      · intro hk
        split at hk
        · cases hk
        · split at hk
          · cases hk
          · rename_i hnf hnu
            simp only [Tru]
            refine ⟨someT.mp ?_, noU.mp fun k hk' hu => hnu (hany.mpr ⟨k, hk', hu⟩)⟩
            by_contra hnt
            apply hnf; apply hall.mpr
            intro k hk'
            have hnu' : k ≠ .u := fun hu => hnu (hany.mpr ⟨k, hk', hu⟩)
            cases k
            · exact absurd ⟨_, hk', rfl⟩ hnt
            · rfl
            · exact absurd rfl hnu'
      · rintro ⟨ht, hv⟩
        have hnu := noU.mpr hv
        obtain ⟨k, hk, rfl⟩ := someT.mpr ht
        have hnf : ¬ (ks.all (· == .f)) = true := fun ha => by
          have := hall.mp ha _ hk; cases this
        have hnu' : ¬ (ks.any (· == .u)) = true := fun ha => by
          obtain ⟨k', hk', hu⟩ := hany.mp ha; exact hnu k' hk' hu
        simp [hnf, hnu']
    · rw [← allF, ← hall]
      constructor
      · intro hk; split at hk
        · assumption
        · split at hk <;> cases hk
      · intro ha; simp [ha]
  · -- `x` does not occur: the body does not depend on it.
    have hx' : φ.free.contains x = false := by simpa [List.contains_eq_mem] using hx
    simp only [hx', Bool.not_false, ↓reduceIte]
    have hc' : ∀ v : Option SymVal, CorrectR σ T φ → (k3 true T φ ν = .t ↔
        Tru σ (tablesInterp T) φ (Function.update μ x v)) ∧
        (k3 true T φ ν = .f ↔ Fls σ (tablesInterp T) φ (Function.update μ x v)) := by
      intro v h1
      refine h1 _ _ fun z hz => ?_
      have hzx : z ≠ x := fun h => hx (h ▸ hz)
      rw [Function.update_of_ne hzx]; exact hfree z hz hzx
    simp only [Tru, Fls]
    constructor
    · constructor
      · intro hk
        exact ⟨⟨.data (.i64 0), ((hc' _ h1).1).mp hk⟩, fun v => .inl (((hc' v h1).1).mp hk)⟩
      · rintro ⟨⟨v, hv⟩, -⟩; exact ((hc' _ h1).1).mpr hv
    · constructor
      · intro hk v; exact ((hc' v h1).2).mp hk
      · intro hf; exact ((hc' none h1).2).mpr (hf none)

/-! ## Aggregates -/

theorem k3_reduce (m : Bool) (T : Tables) (locals : List Var) (body : Formula) (aggs : List Agg) (ν : DEnv) :
    k3 m T (.reduce locals body aggs) ν =
      aggs.foldl (fun acc a => acc.and (aggK m locals body a ν
        (assignments m T (order locals body) body true ν) (assignments m T (order locals body) body false ν)
        fun ν' => k3 m T body ν')) .t := by
  rw [k3]

theorem vals_reduce (m : Bool) (T : Tables) (x : Var) (locals : List Var) (body : Formula) (aggs : List Agg)
    (ν : DEnv) : vals m T x (.reduce locals body aggs) ν =
      atomVals T x body ++ aggs.flatMap fun a => if a.result = x then
        aggCands a (possible (assignments m T (order locals body) body false ν) (fun ν' => k3 m T body ν') a)
      else [] := by
  rw [vals]

/-- A valuation found by the enumeration of `vs`: a member of the group. -/
theorem assignments_complete {T : Tables} {body : Formula} (hl : LimitedR σ T body)
    (R : List Var) (hR : ∀ z ∈ body.free, z ∈ R) :
    ∀ (vs : List Var) (u : Bool), limitedInOrder body vs = true → ∀ (ν : DEnv) (ρ : PEnv),
      (∀ z ∈ R, z ∉ vs → ρ z = lift ν z) → ¬ Fls σ (tablesInterp T) body ρ →
      (u = false → ∀ z ∈ vs, (ρ z).isSome) →
      ∃ ε ∈ assignments true T vs body u ν, ∀ z ∈ R, ρ z = lift ε z
  | [], u, _, ν, ρ, h, _, _ => ⟨ν, by rw [assignments_nil]; simp, fun z hz => h z hz (by simp)⟩
  | x :: rest, u, ho, ν, ρ, h, hn, hu => by
    simp only [limitedInOrder, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at ho
    obtain ⟨⟨hlx, hsrc⟩, hrest⟩ := ho
    have step : ∀ o : Option Value, (o = none ∧ u = true ∨ ∃ w, o = some w ∧ w ∈ vals true T x body ν) →
        ρ x = o.map .data → ∃ ε ∈ assignments true T (x :: rest) body u ν, ∀ z ∈ R, ρ z = lift ε z := by
      intro o ho hx
      obtain ⟨ε, hε, hag⟩ := assignments_complete hl R hR rest u hrest (upd ν x o) ρ (fun z hz hzr => by
        rw [lift_upd]
        by_cases hzx : z = x
        · subst hzx; rw [hx]; simp
        · rw [Function.update_of_ne hzx]; exact h z hz (by simp [hzx, hzr])) hn
        (fun hu' z hz => hu hu' z (List.mem_cons_of_mem _ hz))
      exact ⟨ε, mem_assignments_cons ho hε, hag⟩
    cases hx : ρ x with
    | none =>
      cases u
      · have := hu rfl x List.mem_cons_self; simp [hx] at this
      · exact step none (.inl ⟨rfl, rfl⟩) hx
    | some v =>
      have hn' : ¬ Fls σ (tablesInterp T) body (Function.update ρ x (some v)) := by
        rwa [← hx, Function.update_eq_self]
      obtain ⟨w, rfl, hw⟩ := hl x hlx ν ρ (fun z hz => h z (hR z (hsrc z hz).2) (hsrc z hz).1) v hn'
      exact step (some w) (.inr ⟨w, rfl, hw⟩) hx

/-- …and every enumerated valuation is (the values of) a group member. -/
theorem group_of_assignments {m : Bool} {T : Tables} {locals vs : List Var} {body : Formula}
    (hperm : vs.Perm locals) {u : Bool} {ν ε : DEnv} (hε : ε ∈ assignments m T vs body u ν)
    {R : List Var} {μ : PEnv} (hagree : ∀ z ∈ R, z ∉ locals → μ z = lift ν z) :
    ∃ ρ, Group locals μ ρ ∧ (u = false → ∀ z ∈ locals, (ρ z).isSome) ∧ ∀ z ∈ R, ρ z = lift ε z := by
  classical
  obtain ⟨h1, h2⟩ := assignments_sound vs u ν ε hε
  refine ⟨fun z => if z ∈ locals then lift ε z else μ z, fun z hz => by simp [hz], fun hu z hz => ?_,
    fun z hz => ?_⟩
  · have := h2 hu z (hperm.mem_iff.mpr hz); simp [hz, lift, this]
  · by_cases hl : z ∈ locals
    · simp [hl]
    · simp only [hl, ↓reduceIte]
      rw [hagree z hz hl, lift, lift, h1 z (fun h => hl (hperm.mem_iff.mp h))]

section Members

variable {T : Tables} {locals : List Var} {body : Formula} {a : Agg} {ν : DEnv} {μ : PEnv}

/-- The variables a group member is compared on. -/
def groupVars (body : Formula) (a : Agg) : List Var := body.free ++ a.args.flatMap Term.vars

theorem mem_outer {z : Var} (hz : z ∈ groupVars body a) (hl : z ∉ locals) : z ∈ outer locals body a := by
  simp only [outer, List.mem_filter, decide_eq_true_eq]; exact ⟨hz, hl⟩

/-- Contributions of the members where `Q` holds, by enumeration. -/
theorem contribs_eq (hl : LimitedR σ T body)
    (hord : limitedInOrder body (order locals body) = true) (hperm : (order locals body).Perm locals)
    (hagree : ∀ z ∈ outer locals body a, μ z = lift ν z)
    (Q : PEnv → Prop) (p : K → Bool)
    (hQ : ∀ ε ρ, Agrees body.free ε ρ → (Q ρ ↔ p (k3 true T body ε) = true))
    (hQF : ∀ ρ, Q ρ → ¬ Fls σ (tablesInterp T) body ρ) :
    Contribs Q locals μ a =
      img (contributions (assignments true T (order locals body) body false ν) (fun ε => p (k3 true T body ε)) a) := by
  have hag : ∀ z ∈ groupVars body a, z ∉ locals → μ z = lift ν z := fun z hz hl => hagree z (mem_outer hz hl)
  ext c; constructor
  · rintro ⟨ρ, hg, hd, hq, he⟩
    obtain ⟨ε, hε, hρ⟩ := assignments_complete hl (groupVars body a) (fun z hz => List.mem_append_left _ hz)
      (order locals body) false hord ν ρ (fun z hz hzo => by
        have hzl : z ∉ locals := fun h => hzo (hperm.mem_iff.mpr h)
        rw [hg z hzl]; exact hag z hz hzl) (hQF ρ hq) (fun _ z hz => hd z (hperm.mem_iff.mp hz))
    have hp := (hQ ε ρ fun z hz => hρ z (List.mem_append_left _ hz)).mp hq
    rw [evalTermsP_congr a.args (μ' := lift ε) fun z hz => hρ z (List.mem_append_right _ hz),
      evalTermsD_lift] at he
    cases hm : a.args.mapM (evalTermD ε) with
    | none => simp [hm] at he
    | some l =>
      simp only [hm, Option.map_some, Option.some.injEq] at he
      subst he
      exact ⟨l, mem_contributions.mpr ⟨ε, hε, hp, hm⟩, rfl⟩
  · rintro ⟨l, hl', rfl⟩
    obtain ⟨ε, hε, hp, hm⟩ := mem_contributions.mp hl'
    obtain ⟨ρ, hg, hd, hρ⟩ := group_of_assignments hperm hε hag
    refine ⟨ρ, hg, hd rfl, (hQ ε ρ fun z hz => hρ z (List.mem_append_left _ hz)).mpr hp, ?_⟩
    rw [evalTermsP_congr a.args (μ' := lift ε) fun z hz => hρ z (List.mem_append_right _ hz),
      evalTermsD_lift, hm]
    rfl

/-- Every member is true with defined arguments, or false, by enumeration. -/
theorem membersDefined_iff (hC : CorrectR σ T body) (hl : LimitedR σ T body)
    (hord : limitedInOrder body (order locals body) = true) (hperm : (order locals body).Perm locals)
    (hagree : ∀ z ∈ outer locals body a, μ z = lift ν z) :
    (∀ ν', Group locals μ ν' →
      (Tru σ (tablesInterp T) body ν' ∧ (evalTermsP ν' a.args).isSome) ∨ Fls σ (tablesInterp T) body ν') ↔
    ((assignments true T (order locals body) body true ν).all fun ν' => match k3 true T body ν' with
      | .t => (a.args.mapM (evalTermD ν')).isSome
      | .f => true
      | .u => false) = true := by
  have hag : ∀ z ∈ groupVars body a, z ∉ locals → μ z = lift ν z := fun z hz hl => hagree z (mem_outer hz hl)
  have args_eq : ∀ ε ρ, (∀ z ∈ groupVars body a, ρ z = lift ε z) →
      evalTermsP ρ a.args = (a.args.mapM (evalTermD ε)).map (List.map .data) := fun ε ρ hρ => by
    rw [evalTermsP_congr a.args (μ' := lift ε) fun z hz => hρ z (List.mem_append_right _ hz), evalTermsD_lift]
  simp only [List.all_eq_true]
  constructor
  · intro h ε hε
    obtain ⟨ρ, hg, -, hρ⟩ := group_of_assignments hperm hε hag
    have hc := hC ε ρ fun z hz => hρ z (List.mem_append_left _ hz)
    rcases h ρ hg with ⟨ht, hd⟩ | hf
    · rw [hc.1.mpr ht]; rw [args_eq ε ρ hρ] at hd; simpa using hd
    · rw [hc.2.mpr hf]
  · intro h ρ hg
    by_cases hf : Fls σ (tablesInterp T) body ρ
    · exact .inr hf
    · obtain ⟨ε, hε, hρ⟩ := assignments_complete hl (groupVars body a) (fun z hz => List.mem_append_left _ hz)
        (order locals body) true hord ν ρ (fun z hz hzo => by
          have hzl : z ∉ locals := fun h => hzo (hperm.mem_iff.mpr h)
          rw [hg z hzl]; exact hag z hz hzl) hf (fun h => by cases h)
      have hc := hC ε ρ fun z hz => hρ z (List.mem_append_left _ hz)
      have := h ε hε
      cases hk : k3 true T body ε with
      | t => rw [hk] at this; exact .inl ⟨hc.1.mp hk, by rw [args_eq ε ρ hρ]; simpa using this⟩
      | f => exact absurd (hc.2.mp hk) hf
      | u => rw [hk] at this; cases this

end Members

/-- The contribution sets between the true and the not-false members are
exactly the lists `possible` enumerates. -/
theorem possible_iff {a : Agg} (hty : a.ty ≠ .symbolic) {TC PC : List (List Value)} (hT : TC ⊆ PC)
    (hTn : TC.Nodup) (hPn : PC.Nodup) (r : SymVal) :
    (∃ C, img TC ⊆ C ∧ C ⊆ img PC ∧ AggRel a C r) ↔
      ∃ L ∈ (subsets (PC.filter (· ∉ TC))).map (TC ++ ·), ∃ s, r = .data s ∧ aggRelD a L s = true := by
  constructor
  · rintro ⟨C, h1, h2, hr⟩
    obtain ⟨S, hS, rfl⟩ := between_img hT h1 h2
    exact ⟨TC ++ S, List.mem_map.mpr ⟨S, mem_subsets.mpr hS, rfl⟩,
      (aggRel_iff hty (nodup_between hTn hPn hS) r).mp hr⟩
  · rintro ⟨L, hL, hr⟩
    obtain ⟨S, hS, rfl⟩ := List.mem_map.mp hL
    have hS := mem_subsets.mp hS
    refine ⟨img (TC ++ S), fun c ⟨l, hl, he⟩ => ⟨l, List.mem_append_left _ hl, he⟩, ?_,
      (aggRel_iff hty (nodup_between hTn hPn hS) r).mpr hr⟩
    rintro c ⟨l, hl, rfl⟩
    rcases List.mem_append.mp hl with h | h
    · exact ⟨l, hT h, rfl⟩
    · exact ⟨l, (List.mem_filter.mp (hS.subset h)).1, rfl⟩

theorem tc_sub_pc {defs : List DEnv} {kb : DEnv → K} {a : Agg} :
    contributions defs (fun ε => kb ε == .t) a ⊆ contributions defs (fun ε => kb ε != .f) a := by
  intro l hl
  obtain ⟨ε, hε, hp, hm⟩ := mem_contributions.mp hl
  refine mem_contributions.mpr ⟨ε, hε, ?_, hm⟩
  simp only [beq_iff_eq] at hp; simp [hp]

section Reduce

variable {T : Tables} {locals : List Var} {body : Formula} {aggs : List Agg}

/-- The pieces of `safe (.reduce …)`. -/
theorem safe_reduce (h : safe (.reduce locals body aggs) = true) :
    safe body = true ∧ limitedInOrder body (order locals body) = true ∧ (order locals body).Perm locals ∧
      ∀ a ∈ aggs, a.ty ≠ .symbolic ∧ a.result ∉ locals ∧ a.result ∉ outer locals body a := by
  simp only [safe, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at h
  exact ⟨h.1.1.1, h.1.1.2, List.isPerm_iff.mp h.1.2, fun a ha => ⟨(h.2 a ha).1.1, (h.2 a ha).1.2, (h.2 a ha).2⟩⟩

/-- `aggK` in report mode, over its computed pieces. -/
def aggKCore (od : Bool) (res : Option Value) (md : Bool) (a : Agg) (TC : List (List Value))
    (Ps : List (List (List Value))) : K :=
  if !od then (if res.isNone then .u else .f) else
  match res with
  | some s =>
    if md && aggDefinedD a TC && aggRelD a TC s then .t
    else if Ps.any (aggRelD a · s) then .u else .f
  | none => if md && aggDefinedD a TC then .f else .u

theorem aggKCore_correct {a : Agg} (hty : a.ty ≠ .symbolic) {od md : Bool} {res : Option Value}
    {TC : List (List Value)} (hTn : TC.Nodup) {Ps : List (List (List Value))} (hTP : TC ∈ Ps)
    {OD CD : Prop} (hod : OD ↔ od = true) (hmd : CD ↔ md = true) {Poss : SymVal → Prop}
    (hposs : ∀ r, Poss r ↔ ∃ L ∈ Ps, ∃ s, r = .data s ∧ aggRelD a L s = true) :
    (aggKCore od res md a TC Ps = .t ↔
      OD ∧ CD ∧ AggDefined a (img TC) ∧ ∃ s, res.map SymVal.data = some s ∧ AggRel a (img TC) s) ∧
    (aggKCore od res md a TC Ps = .f ↔ (¬ OD ∧ res.map SymVal.data ≠ none) ∨
      (OD ∧ ((∃ s, res.map SymVal.data = some s ∧ ¬ Poss s) ∨
        (res.map SymVal.data = none ∧ CD ∧ AggDefined a (img TC))))) := by
  rw [hod, hmd, aggDefined_iff hty hTn]
  simp only [aggKCore]
  cases od
  · cases res <;> simp
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and, not_true_eq_false, false_and,
      false_or]
    cases res with
    | none => cases md <;> cases aggDefinedD a TC <;> simp
    | some s =>
      simp only [Option.map_some, Option.some.injEq, exists_eq_left', reduceCtorEq, false_and, or_false,
        aggRel_iff hty hTn, SymVal.data.injEq, hposs]
      have hany : (Ps.any fun L => aggRelD a L s) = true ↔ ∃ L ∈ Ps, aggRelD a L s = true := by simp
      by_cases ht : (md && aggDefinedD a TC && aggRelD a TC s) = true
      · simp only [Bool.and_eq_true] at ht
        simp only [ht, Bool.and_self, ↓reduceIte, true_and, reduceCtorEq, false_iff, not_not]
        exact ⟨TC, hTP, ht.2⟩
      · have ht2 : ¬ (md = true ∧ aggDefinedD a TC = true ∧ aggRelD a TC s = true) :=
          fun h => ht (by simp [h.1, h.2.1, h.2.2])
        have ht' : (md && aggDefinedD a TC && aggRelD a TC s) = false := by simpa using ht
        by_cases ha : ∃ L ∈ Ps, aggRelD a L s = true
        · have : (Ps.any fun L => aggRelD a L s) = true := hany.mpr ha
          simp [ht', this, ha, ht2]
        · have : (Ps.any fun L => aggRelD a L s) = false := by
            cases h : Ps.any fun L => aggRelD a L s
            · rfl
            · exact absurd (hany.mp h) ha
          simp [ht', this, ha, ht2]

/-- One aggregate: `aggK` is its clause of `Tru`/`Fls`. -/
theorem aggK_correct (hC : CorrectR σ T body) (hl : LimitedR σ T body)
    (hord : limitedInOrder body (order locals body) = true) (hperm : (order locals body).Perm locals)
    {a : Agg} (hty : a.ty ≠ .symbolic) {ν : DEnv} {μ : PEnv}
    (hagree : ∀ z ∈ outer locals body a, μ z = lift ν z) (hres : μ a.result = lift ν a.result) :
    let I := tablesInterp T
    let k := aggK true locals body a ν (assignments true T (order locals body) body true ν)
      (assignments true T (order locals body) body false ν) fun ν' => k3 true T body ν'
    (k = .t ↔ (∀ y ∈ outer locals body a, (μ y).isSome) ∧
      (∀ ν', Group locals μ ν' → (Tru σ I body ν' ∧ (evalTermsP ν' a.args).isSome) ∨ Fls σ I body ν') ∧
      AggDefined a (Contribs (Tru σ I body) locals μ a) ∧
      ∃ s, μ a.result = some s ∧ AggRel a (Contribs (Tru σ I body) locals μ a) s) ∧
    (k = .f ↔ (¬ (∀ y ∈ outer locals body a, (μ y).isSome) ∧ μ a.result ≠ none) ∨
      ((∀ y ∈ outer locals body a, (μ y).isSome) ∧
        ((∃ s, μ a.result = some s ∧ ¬ ∃ C, Contribs (Tru σ I body) locals μ a ⊆ C ∧
            C ⊆ Contribs (fun ν' => ¬ Fls σ I body ν') locals μ a ∧ AggRel a C s) ∨
         (μ a.result = none ∧
           (∀ ν', Group locals μ ν' → (Tru σ I body ν' ∧ (evalTermsP ν' a.args).isSome) ∨ Fls σ I body ν') ∧
           AggDefined a (Contribs (Tru σ I body) locals μ a))))) := by
  intro I k
  have hTC : Contribs (Tru σ I body) locals μ a =
      img (contributions (assignments true T (order locals body) body false ν) (fun ε => k3 true T body ε == .t) a) :=
    contribs_eq hl hord hperm hagree _ (· == .t) (fun ε ρ h => by
      have := hC ε ρ h; simp only [beq_iff_eq]; exact this.1.symm)
      (fun ρ ht hf => not_tru_and_fls body ρ ⟨ht, hf⟩)
  have hPC : Contribs (fun ν' => ¬ Fls σ I body ν') locals μ a =
      img (contributions (assignments true T (order locals body) body false ν) (fun ε => k3 true T body ε != .f) a) :=
    contribs_eq hl hord hperm hagree _ (· != .f) (fun ε ρ h => by
      have := hC ε ρ h; simp only [bne_iff_ne, ne_eq]; exact not_congr this.2.symm) (fun _ h => h)
  have hOD : (∀ y ∈ outer locals body a, (μ y).isSome) ↔
      ((outer locals body a).all fun y => (ν y).isSome) = true := by
    simp only [List.all_eq_true]
    exact forall₂_congr fun y hy => by rw [hagree y hy]; simp [lift]
  rw [hTC, hPC, hres]
  have hk : k = aggKCore ((outer locals body a).all fun y => (ν y).isSome) (ν a.result)
      ((assignments true T (order locals body) body true ν).all fun ν' => match k3 true T body ν' with
        | .t => (a.args.mapM (evalTermD ν')).isSome
        | .f => true
        | .u => false) a
      (contributions (assignments true T (order locals body) body false ν) (fun ε => k3 true T body ε == .t) a)
      (possible (assignments true T (order locals body) body false ν) (fun ε => k3 true T body ε) a) := by
    simp only [k, aggK, aggKCore]; rfl
  rw [hk]
  exact aggKCore_correct hty (nodup_contributions _ _ _)
    (List.mem_map.mpr ⟨[], mem_subsets.mpr (List.nil_sublist _), by simp⟩) hOD
    (membersDefined_iff hC hl hord hperm hagree)
    (possible_iff hty tc_sub_pc (nodup_contributions _ _ _) (nodup_contributions _ _ _))

theorem correct_reduce (hs : safe (.reduce locals body aggs) = true)
    (hC : CorrectR σ T body) (hl : LimitedR σ T body) : CorrectR σ T (.reduce locals body aggs) := by
  obtain ⟨-, hord, hperm, haggs⟩ := safe_reduce hs
  intro ν μ h
  have hfree : ∀ a ∈ aggs, (∀ z ∈ outer locals body a, μ z = lift ν z) ∧ μ a.result = lift ν a.result := by
    intro a ha
    refine ⟨fun z hz => h z ?_, h _ ?_⟩
    · simp only [outer, List.mem_filter, decide_eq_true_eq, List.mem_append] at hz
      simp only [Formula.free, List.mem_append, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
      rcases hz.1 with hz' | hz'
      · exact .inl ⟨.inl hz', hz.2⟩
      · exact .inl ⟨.inr ⟨a, ha, List.mem_flatMap.mp hz'⟩, hz.2⟩
    · simp only [Formula.free, List.mem_append, List.mem_map]; exact .inr ⟨a, ha, rfl⟩
  rw [k3_reduce]
  simp only [Tru, Fls]
  rw [foldl_and_t, foldl_and_f]
  simp only [true_and, reduceCtorEq, false_or]
  constructor
  · exact forall₂_congr fun a ha =>
      (aggK_correct hC hl hord hperm (haggs a ha).1 (hfree a ha).1 (hfree a ha).2).1
  · exact exists_congr fun a => and_congr_right fun ha =>
      (aggK_correct hC hl hord hperm (haggs a ha).1 (hfree a ha).1 (hfree a ha).2).2

theorem limited_reduce (hs : safe (.reduce locals body aggs) = true)
    (hC : CorrectR σ T body) (hl : LimitedR σ T body) : LimitedR σ T (.reduce locals body aggs) := by
  obtain ⟨-, hord, hperm, haggs⟩ := safe_reduce hs
  intro x hlim ν μ h v hn
  simp only [limited, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    List.any_eq_true, beq_iff_eq] at hlim
  obtain ⟨-, a, ha, rfl, hxo⟩ := hlim
  have hagree : ∀ z ∈ outer locals body a, Function.update μ a.result (some v) z = lift ν z := by
    intro z hz
    have hzx : z ≠ a.result := fun h => hxo (h ▸ hz)
    rw [Function.update_of_ne hzx]
    exact h z (by simp only [srcVars, List.mem_flatMap]; exact ⟨a, ha, by simp [hz]⟩)
  have hn' := fun hf => hn ⟨a, ha, hf⟩
  have hres : Function.update μ a.result (some v) a.result = some v := Function.update_self ..
  have hod : ∀ y ∈ outer locals body a, (Function.update μ a.result (some v) y).isSome := by
    by_contra hod; exact hn' (.inl ⟨hod, by rw [hres]; simp⟩)
  have hposs : ∃ C, Contribs (Tru σ (tablesInterp T) body) locals (Function.update μ a.result (some v)) a ⊆ C ∧
      C ⊆ Contribs (fun ν' => ¬ Fls σ (tablesInterp T) body ν') locals (Function.update μ a.result (some v)) a ∧
      AggRel a C v := by
    by_contra hp; exact hn' (.inr ⟨hod, .inl ⟨v, hres, hp⟩⟩)
  have hTC : Contribs (Tru σ (tablesInterp T) body) locals (Function.update μ a.result (some v)) a =
      img (contributions (assignments true T (order locals body) body false ν)
        (fun ε => k3 true T body ε == .t) a) :=
    contribs_eq hl hord hperm hagree _ (· == .t) (fun ε ρ h => by
      have := hC ε ρ h; simp only [beq_iff_eq]; exact this.1.symm)
      (fun ρ ht hf => not_tru_and_fls body ρ ⟨ht, hf⟩)
  have hPC : Contribs (fun ν' => ¬ Fls σ (tablesInterp T) body ν') locals (Function.update μ a.result (some v)) a =
      img (contributions (assignments true T (order locals body) body false ν)
        (fun ε => k3 true T body ε != .f) a) :=
    contribs_eq hl hord hperm hagree _ (· != .f) (fun ε ρ h => by
      have := hC ε ρ h; simp only [bne_iff_ne, ne_eq]; exact not_congr this.2.symm) (fun _ h => h)
  rw [hTC, hPC] at hposs
  obtain ⟨L, hL, s, rfl, hs⟩ := (possible_iff (haggs a ha).1 tc_sub_pc (nodup_contributions _ _ _)
    (nodup_contributions _ _ _) v).mp hposs
  refine ⟨s, rfl, ?_⟩
  rw [vals_reduce]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, ?_⟩)
  simp only [↓reduceIte]
  exact mem_aggCands hs hL

end Reduce

/-! ## Report mode -/

theorem correct_and_limited (σ : Assignment) (T : Tables) :
    ∀ φ : Formula, safe φ = true → CorrectR σ T φ ∧ LimitedR σ T φ
  | .tt, _ => ⟨correct_tt T, fun x h => by simp [limited] at h⟩
  | .atom r args, _ => ⟨correct_atom T r args, limited_atom T r args⟩
  | .bind x e, _ => ⟨correct_bind T x e, limited_bind T x e⟩
  | .cmp op a b, _ => ⟨correct_cmp T op a b, fun x h => by simp [limited] at h⟩
  | .and φ ψ, hs => by
    simp only [safe, Bool.and_eq_true] at hs
    have h1 := correct_and_limited σ T φ hs.1; have h2 := correct_and_limited σ T ψ hs.2
    exact ⟨correct_and T h1.1 h2.1, limited_and T h1.2 h2.2⟩
  | .or φ ψ, hs => by
    simp only [safe, Bool.and_eq_true] at hs
    have h1 := correct_and_limited σ T φ hs.1; have h2 := correct_and_limited σ T ψ hs.2
    exact ⟨correct_or T h1.1 h2.1, limited_or T h1.2 h2.2⟩
  | .not φ, hs => by
    simp only [safe] at hs
    have h1 := correct_and_limited σ T φ hs
    refine ⟨correct_not T h1.1, ?_⟩
    cases φ with
    | not ψ => exact limited_notnot T (correct_and_limited σ T ψ (by simpa [safe] using hs)).2
    | _ => intro x h; simp [limited] at h
  | .ex x φ, hs => by
    have h1 := correct_and_limited σ T φ (by simp only [safe, Bool.and_eq_true] at hs; exact hs.1)
    exact ⟨correct_ex T hs h1.1 h1.2, limited_ex T h1.2⟩
  | .reduce locals body aggs, hs => by
    have h1 := correct_and_limited σ T body (safe_reduce hs).1
    exact ⟨correct_reduce hs h1.1 h1.2, limited_reduce hs h1.1 h1.2⟩

/-- On safe formulas, the executable report reading is exactly `Tru`/`Fls`
over the tables' interpretation, at every valuation that agrees with the
evaluator's on the free variables. -/
theorem k3_correct (σ : Assignment) (T : Tables) {φ : Formula} (hs : safe φ = true) {ν : DEnv} {μ : PEnv}
    (h : ∀ z ∈ φ.free, μ z = (ν z).map .data) :
    (k3 true T φ ν = .t ↔ Tru σ (tablesInterp T) φ μ) ∧ (k3 true T φ ν = .f ↔ Fls σ (tablesInterp T) φ μ) :=
  (correct_and_limited σ T φ hs).1 ν μ h

/-- …so the executable report finds exactly the undefined valuations. -/
theorem k3_undef (σ : Assignment) (T : Tables) {φ : Formula} (hs : safe φ = true) {ν : DEnv} {μ : PEnv}
    (h : ∀ z ∈ φ.free, μ z = (ν z).map .data) :
    k3 true T φ ν = .u ↔ φ.Undef σ (tablesInterp T) μ := by
  have := k3_correct σ T hs h
  simp only [Formula.Undef, ← this.1, ← this.2]
  cases k3 true T φ ν <;> decide

/-! ## Decision-1 mode -/

/-- `k3` in decision-1 mode is `Sat` at total valuations agreeing on the free
variables, and never undefined. -/
def CorrectS (σ : Assignment) (T : Tables) (φ : Formula) : Prop :=
  ∀ ν (μ : Env), Agrees φ.free ν (some ∘ μ) →
    (k3 false T φ ν = .t ↔ Sat σ (tablesInterp T) φ μ) ∧ k3 false T φ ν ≠ .u

/-- Where `φ` holds, a limited variable takes one of its candidates. -/
def LimitedS (σ : Assignment) (T : Tables) (φ : Formula) : Prop :=
  ∀ x, limited x φ = true → ∀ ν (μ : Env), Agrees (srcVars x φ) ν (some ∘ μ) → ∀ v,
    Sat σ (tablesInterp T) φ (Function.update μ x v) → ∃ w, v = .data w ∧ w ∈ vals false T x φ ν

theorem evalTerm_agrees {ν : DEnv} {μ : Env} {t : Term} (h : Agrees t.vars ν (some ∘ μ)) :
    evalTerm μ t = (evalTermD ν t).map .data := by
  rw [← evalTermP_some, evalTermP_agrees h]

theorem evalTerms_agrees {ν : DEnv} {μ : Env} {ts : List Term} (h : Agrees (ts.flatMap Term.vars) ν (some ∘ μ)) :
    evalTerms μ ts = (ts.mapM (evalTermD ν)).map (List.map .data) := by
  rw [← evalTermsP_some, evalTermsP_congr ts (μ' := lift ν) h, evalTermsD_lift]

theorem K.or_t {a b : K} : a.or b = .t ↔ a = .t ∨ b = .t := by cases a <;> cases b <;> decide
theorem K.or_u {a b : K} (ha : a ≠ .u) (hb : b ≠ .u) : a.or b ≠ .u := by
  cases a <;> cases b <;> simp_all [K.or]
theorem K.and_u {a b : K} (ha : a ≠ .u) (hb : b ≠ .u) : a.and b ≠ .u := by
  cases a <;> cases b <;> simp_all [K.and]
theorem K.not_u {a : K} (ha : a ≠ .u) : a.not ≠ .u := by cases a <;> simp_all [K.not]
theorem K.eq_f_iff {a : K} (ha : a ≠ .u) : a = .f ↔ ¬ a = .t := by cases a <;> simp_all

theorem foldl_and_ne_u (l : List Agg) (f : Agg → K) (hf : ∀ a ∈ l, f a ≠ .u) :
    ∀ acc : K, acc ≠ .u → l.foldl (fun acc a => acc.and (f a)) acc ≠ .u := by
  induction l with
  | nil => exact fun acc h => h
  | cons a l ih =>
    exact fun acc h => ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) _ (K.and_u h (hf a List.mem_cons_self))

theorem correctS_tt (T : Tables) : CorrectS σ T .tt := by
  intro ν μ _; simp [k3, Sat]

theorem correctS_atom (T : Tables) (r : Rel) (args : List Arg) : CorrectS σ T (.atom r args) := by
  intro ν μ h
  have he : args.mapM (evalArgP (some ∘ μ)) = (args.mapM (evalArgD ν)).map (List.map .data) := by
    rw [evalArgsP_congr args h, evalArgs_lift]
  rw [evalArgsP_some] at he
  simp only [k3, Sat]
  cases hm : args.mapM (evalArgD ν) with
  | none => simp [hm] at he
  | some row =>
    simp only [hm, Option.map_some, Option.some.injEq] at he
    rw [he, mem_tablesInterp]
    by_cases hr : row ∈ T r <;> simp [hr]

theorem correctS_bind (T : Tables) (x : Var) (e : Term) : CorrectS σ T (.bind x e) := by
  intro ν μ h
  have he := evalTerm_agrees (μ := μ) (t := e) fun z hz => h z (List.mem_cons_of_mem _ hz)
  have hx : some (μ x) = (ν x).map .data := h x List.mem_cons_self
  simp only [k3, Sat, he]
  cases hν : ν x with
  | none => simp [hν] at hx
  | some w =>
    simp only [hν, Option.map_some, Option.some.injEq] at hx
    rw [hx]
    cases evalTermD ν e <;> simp
    split <;> simp_all

theorem correctS_cmp (T : Tables) (op : CmpOp) (a b : Term) : CorrectS σ T (.cmp op a b) := by
  intro ν μ h
  have ha := evalTerm_agrees (μ := μ) (t := a) fun z hz => h z (List.mem_append_left _ hz)
  have hb := evalTerm_agrees (μ := μ) (t := b) fun z hz => h z (List.mem_append_right _ hz)
  simp only [k3, Sat, ha, hb]
  cases evalTermD ν a <;> cases evalTermD ν b <;> simp [symCompare]; split <;> simp_all; split <;> simp_all

theorem correctS_and (T : Tables) {φ ψ : Formula} (h1 : CorrectS σ T φ) (h2 : CorrectS σ T ψ) :
    CorrectS σ T (.and φ ψ) := by
  intro ν μ h
  have h1 := h1 ν μ fun z hz => h z (List.mem_append_left _ hz)
  have h2 := h2 ν μ fun z hz => h z (List.mem_append_right _ hz)
  simp only [k3, Sat, K.and_t, h1.1, h2.1]
  exact ⟨trivial, K.and_u h1.2 h2.2⟩

theorem correctS_or (T : Tables) {φ ψ : Formula} (h1 : CorrectS σ T φ) (h2 : CorrectS σ T ψ) :
    CorrectS σ T (.or φ ψ) := by
  intro ν μ h
  have h1 := h1 ν μ fun z hz => h z (List.mem_append_left _ hz)
  have h2 := h2 ν μ fun z hz => h z (List.mem_append_right _ hz)
  have hu : (k3 false T φ ν == .u || k3 false T ψ ν == .u) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact ⟨h1.2, h2.2⟩
  simp only [k3, Sat, hu, Bool.false_eq_true, ↓reduceIte, K.or_t, h1.1, h2.1]
  exact ⟨trivial, K.or_u h1.2 h2.2⟩

theorem correctS_not (T : Tables) {φ : Formula} (h1 : CorrectS σ T φ) : CorrectS σ T (.not φ) := by
  intro ν μ h
  have h1 := h1 ν μ h
  simp only [k3, Sat, K.not_t, K.eq_f_iff h1.2, h1.1]
  exact ⟨trivial, K.not_u h1.2⟩

theorem limitedS_atom (T : Tables) (r : Rel) (args : List Arg) : LimitedS σ T (.atom r args) := by
  intro x hl ν μ _ v hs
  simp only [Sat] at hs
  obtain ⟨row, hrow, he⟩ := hs
  have hm : .var x ∈ args := by simpa [limited, List.contains_eq_mem] using hl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have := congrArg (·[i]?) he
  simp only [List.getElem?_map, hi, Option.map_some, evalArg, Function.update_self] at this
  cases hr : row[i]? with
  | none => simp [hr] at this
  | some w =>
    simp only [hr, Option.map_some, Option.some.injEq] at this
    refine ⟨w, this, ?_⟩
    simp only [vals, atomVals, List.mem_flatMap, List.mem_filterMap]
    exact ⟨i, ⟨(.var x, i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, by simp⟩, row, hrow, hr⟩

theorem limitedS_bind (T : Tables) (y : Var) (e : Term) : LimitedS σ T (.bind y e) := by
  intro x hl ν μ h v hs
  simp only [limited, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hl
  obtain ⟨rfl, hx⟩ := hl
  simp only [Sat, Function.update_self] at hs
  have he : evalTerm (Function.update μ y v) e = (evalTermD ν e).map .data := by
    rw [← evalTermP_some, evalTermP_congr e (μ' := some ∘ μ) fun z hz => by
      simp [Function.update, show z ≠ y from fun h => hx (h ▸ hz)]]
    exact evalTermP_agrees fun z hz => h z (by simp [srcVars, hz])
  rw [he] at hs
  cases hd : evalTermD ν e with
  | none => simp [hd] at hs
  | some w =>
    simp only [hd, Option.map_some, Option.some.injEq] at hs
    exact ⟨w, hs.symm, by simp [vals, hd]⟩

theorem limitedS_and (T : Tables) {φ ψ : Formula} (h1 : LimitedS σ T φ) (h2 : LimitedS σ T ψ) :
    LimitedS σ T (.and φ ψ) := by
  intro x hl ν μ h v hs
  simp only [Sat] at hs
  simp only [limited, Bool.or_eq_true] at hl
  simp only [vals, List.mem_append]
  rcases hl with hl | hl
  · obtain ⟨w, hv, hw⟩ := h1 x hl ν μ (fun z hz => h z (by simp [srcVars, hz])) v hs.1
    exact ⟨w, hv, .inl hw⟩
  · obtain ⟨w, hv, hw⟩ := h2 x hl ν μ (fun z hz => h z (by simp [srcVars, hz])) v hs.2
    exact ⟨w, hv, .inr hw⟩

theorem limitedS_or (T : Tables) {φ ψ : Formula} (h1 : LimitedS σ T φ) (h2 : LimitedS σ T ψ) :
    LimitedS σ T (.or φ ψ) := by
  intro x hl ν μ h v hs
  simp only [Sat] at hs
  simp only [limited, Bool.and_eq_true] at hl
  simp only [vals, List.mem_append]
  rcases hs with hs | hs
  · obtain ⟨w, hv, hw⟩ := h1 x hl.1 ν μ (fun z hz => h z (by simp [srcVars, hz])) v hs
    exact ⟨w, hv, .inl hw⟩
  · obtain ⟨w, hv, hw⟩ := h2 x hl.2 ν μ (fun z hz => h z (by simp [srcVars, hz])) v hs
    exact ⟨w, hv, .inr hw⟩

theorem limitedS_notnot (T : Tables) {φ : Formula} (h : LimitedS σ T φ) : LimitedS σ T (.not (.not φ)) := by
  intro x hl ν μ ha v hf
  have := h x (by simpa [limited] using hl) ν μ (by simpa [srcVars] using ha) v (by simpa [Sat] using hf)
  simpa [vals] using this

theorem limitedS_ex (T : Tables) {y : Var} {φ : Formula} (h1 : LimitedS σ T φ) : LimitedS σ T (.ex y φ) := by
  intro x hl ν μ h v hs
  simp only [limited, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hl
  obtain ⟨⟨hyx, hx⟩, hy⟩ := hl
  simp only [Sat] at hs
  obtain ⟨w', hw'⟩ := hs
  have hvals : ∀ o w, (o = none ∨ ∃ w₂, o = some w₂ ∧ w₂ ∈ vals false T y φ ν) → w ∈ vals false T x φ (upd ν y o) →
      w ∈ vals false T x (.ex y φ) ν := by
    intro o w ho hw
    rw [vals]; simp only [hyx, ↓reduceIte, List.mem_flatMap, List.mem_cons, List.mem_map]
    refine ⟨o, ?_, hw⟩
    rcases ho with rfl | ⟨w₂, rfl, h₂⟩
    · exact .inl rfl
    · exact .inr ⟨w₂, List.mem_eraseDups.mpr h₂, rfl⟩
  by_cases hs : y ∈ srcVars x φ
  · have hsrc : srcVars x (.ex y φ) = (srcVars x φ).filter (· ≠ y) ++ srcVars y φ := by
      simp [srcVars, hyx, hs]
    have hy := hy.resolve_left (by simpa using hs)
    obtain ⟨w₂, rfl, h₂⟩ := h1 y hy.1 ν (Function.update μ x v) (fun z hz => by
      simp only [Function.comp]
      rw [Function.update_of_ne (fun h : z = x => hy.2 (h ▸ hz))]
      exact h z (by rw [hsrc]; exact List.mem_append_right _ hz)) w' hw'
    rw [update_update_comm' (Ne.symm hyx)] at hw'
    obtain ⟨w, rfl, hw⟩ := h1 x hx (upd ν y (some w₂)) _ (fun z hz => by
      rw [lift_upd]
      by_cases hzy : z = y
      · subst hzy; simp
      · simp only [Function.comp]
        rw [Function.update_of_ne hzy, Function.update_of_ne hzy]
        exact h z (by rw [hsrc]; exact List.mem_append_left _ (by simp [hz, hzy]))) v hw'
    exact ⟨w, rfl, hvals (some w₂) w (.inr ⟨w₂, rfl, h₂⟩) hw⟩
  · have hsrc : srcVars x (.ex y φ) = srcVars x φ := by simp [srcVars, hyx, hs]
    rw [update_update_comm' (Ne.symm hyx)] at hw'
    obtain ⟨w, rfl, hw⟩ := h1 x hx (upd ν y none) (Function.update μ y w') (fun z hz => by
      have hzy : z ≠ y := fun h => hs (h ▸ hz)
      simp only [Function.comp]
      rw [lift_upd, Function.update_of_ne hzy, Function.update_of_ne hzy]
      exact h z (by rw [hsrc]; exact hz)) v hw'
    exact ⟨w, rfl, hvals none w (.inl rfl) hw⟩

theorem correctS_ex (T : Tables) {x : Var} {φ : Formula} (hs : safe (.ex x φ) = true)
    (h1 : CorrectS σ T φ) (hl : LimitedS σ T φ) : CorrectS σ T (.ex x φ) := by
  intro ν μ h
  have hfree : ∀ z ∈ φ.free, z ≠ x → some (μ z) = lift ν z := fun z hz hzx =>
    h z (by simp [Formula.free, hz, hzx])
  have hc : ∀ w : Value, (k3 false T φ (upd ν x (some w)) = .t ↔
      Sat σ (tablesInterp T) φ (Function.update μ x (.data w))) ∧ k3 false T φ (upd ν x (some w)) ≠ .u := by
    intro w
    refine h1 _ _ fun z hz => ?_
    simp only [Function.comp]
    rw [lift_upd]
    by_cases hzx : z = x
    · subst hzx; simp
    · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]; exact hfree z hz hzx
  rw [k3_ex]
  simp only [safe, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hs
  by_cases hx : x ∈ φ.free
  · have hx' : φ.free.contains x = true := by simpa [List.contains_eq_mem] using hx
    have hlim : limited x φ = true ∧ ∀ y ∈ srcVars x φ, y ≠ x ∧ y ∈ φ.free := by
      rcases hs.2 with h | h
      · exact h
      · exact absurd hx h
    simp only [hx', Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    have hagree : Agrees (srcVars x φ) ν (some ∘ μ) := fun z hz => hfree z (hlim.2 z hz).2 (hlim.2 z hz).1
    have hany : ((vals false T x φ ν).eraseDups.any fun v => k3 false T φ (upd ν x (some v)) == .t) = true ↔
        Sat σ (tablesInterp T) (.ex x φ) μ := by
      simp only [List.any_eq_true, List.mem_eraseDups, beq_iff_eq, Sat]
      constructor
      · rintro ⟨w, -, ht⟩; exact ⟨_, (hc w).1.mp ht⟩
      · rintro ⟨v, hv⟩
        obtain ⟨w, rfl, hw⟩ := hl x hlim.1 ν μ hagree v hv
        exact ⟨w, hw, (hc w).1.mpr hv⟩
    rw [← hany]
    constructor
    · constructor
      · intro h; split at h
        · assumption
        · cases h
      · intro h; simp [h]
    · split <;> simp
  · have hx' : φ.free.contains x = false := by simpa [List.contains_eq_mem] using hx
    simp only [hx', Bool.not_false, ↓reduceIte]
    have hc' : ∀ v : SymVal, (k3 false T φ ν = .t ↔ Sat σ (tablesInterp T) φ (Function.update μ x v)) ∧
        k3 false T φ ν ≠ .u := by
      intro v
      refine h1 _ _ fun z hz => ?_
      have hzx : z ≠ x := fun h => hx (h ▸ hz)
      simp only [Function.comp]
      rw [Function.update_of_ne hzx]; exact hfree z hz hzx
    refine ⟨?_, (hc' (.data (.i64 0))).2⟩
    simp only [Sat]
    constructor
    · intro hk; exact ⟨.data (.i64 0), (hc' _).1.mp hk⟩
    · rintro ⟨v, hv⟩; exact (hc' v).1.mpr hv

/-- A total valuation agreeing with an enumerated one: a member of the group. -/
theorem assignmentsS_complete {T : Tables} {body : Formula} (hl : LimitedS σ T body)
    (R : List Var) (hR : ∀ z ∈ body.free, z ∈ R) :
    ∀ (vs : List Var), limitedInOrder body vs = true → ∀ (ν : DEnv) (ρ : Env),
      (∀ z ∈ R, z ∉ vs → some (ρ z) = lift ν z) → Sat σ (tablesInterp T) body ρ →
      ∃ ε ∈ assignments false T vs body false ν, ∀ z ∈ R, some (ρ z) = lift ε z
  | [], _, ν, ρ, h, _ => ⟨ν, by rw [assignments_nil]; simp, fun z hz => h z hz (by simp)⟩
  | x :: rest, ho, ν, ρ, h, hs => by
    simp only [limitedInOrder, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq] at ho
    obtain ⟨⟨hlx, hsrc⟩, hrest⟩ := ho
    have hs' : Sat σ (tablesInterp T) body (Function.update ρ x (ρ x)) := by rwa [Function.update_eq_self]
    obtain ⟨w, hw, hwv⟩ := hl x hlx ν ρ (fun z hz => h z (hR z (hsrc z hz).2) (hsrc z hz).1) _ hs'
    obtain ⟨ε, hε, hag⟩ := assignmentsS_complete hl R hR rest hrest (upd ν x (some w)) ρ (fun z hz hzr => by
      rw [lift_upd]
      by_cases hzx : z = x
      · subst hzx; rw [hw]; simp
      · rw [Function.update_of_ne hzx]; exact h z hz (by simp [hzx, hzr])) hs
    exact ⟨ε, mem_assignments_cons (.inr ⟨w, rfl, hwv⟩) hε, hag⟩

theorem groupS_of_assignments {m : Bool} {T : Tables} {locals vs : List Var} {body : Formula}
    (hperm : vs.Perm locals) {ν ε : DEnv} (hε : ε ∈ assignments m T vs body false ν)
    {R : List Var} {μ : Env} (hagree : ∀ z ∈ R, z ∉ locals → some (μ z) = lift ν z) :
    ∃ ρ : Env, (∀ y, y ∉ locals → ρ y = μ y) ∧ ∀ z ∈ R, some (ρ z) = lift ε z := by
  classical
  obtain ⟨h1, h2⟩ := assignments_sound vs false ν ε hε
  refine ⟨fun z => if z ∈ locals then ((ε z).map .data).getD (μ z) else μ z,
    fun z hz => by simp [hz], fun z hz => ?_⟩
  by_cases hl : z ∈ locals
  · have := h2 rfl z (hperm.mem_iff.mpr hl)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp this
    simp [hl, hw, lift]
  · simp only [hl, ↓reduceIte]
    rw [hagree z hz hl, lift, lift, h1 z (fun h => hl (hperm.mem_iff.mp h))]

/-- The satisfied contributions, by enumeration. -/
theorem contributionsS_eq {T : Tables} {locals : List Var} {body : Formula} {a : Agg} {ν : DEnv} {μ : Env}
    (hC : CorrectS σ T body) (hl : LimitedS σ T body)
    (hord : limitedInOrder body (order locals body) = true) (hperm : (order locals body).Perm locals)
    (hagree : ∀ z ∈ outer locals body a, some (μ z) = lift ν z) :
    Mica.contributions σ (tablesInterp T) locals body a μ =
      img (contributions (assignments false T (order locals body) body false ν)
        (fun ε => k3 false T body ε == .t) a) := by
  have hag : ∀ z ∈ groupVars body a, z ∉ locals → some (μ z) = lift ν z :=
    fun z hz hl => hagree z (mem_outer hz hl)
  ext c; constructor
  · rintro ⟨ρ, hg, hs, he⟩
    obtain ⟨ε, hε, hρ⟩ := assignmentsS_complete hl (groupVars body a) (fun z hz => List.mem_append_left _ hz)
      (order locals body) hord ν ρ (fun z hz hzo => by
        have hzl : z ∉ locals := fun h => hzo (hperm.mem_iff.mpr h)
        rw [hg z hzl]; exact hag z hz hzl) hs
    have hk := ((hC ε ρ fun z hz => hρ z (List.mem_append_left _ hz)).1).mpr hs
    rw [evalTerms_agrees (ν := ε) fun z hz => hρ z (List.mem_append_right _ hz)] at he
    cases hm : a.args.mapM (evalTermD ε) with
    | none => simp [hm] at he
    | some l =>
      simp only [hm, Option.map_some, Option.some.injEq] at he
      subst he
      exact ⟨l, mem_contributions.mpr ⟨ε, hε, by simp [hk], hm⟩, rfl⟩
  · rintro ⟨l, hl', rfl⟩
    obtain ⟨ε, hε, hp, hm⟩ := mem_contributions.mp hl'
    obtain ⟨ρ, hg, hρ⟩ := groupS_of_assignments hperm hε hag
    simp only [beq_iff_eq] at hp
    refine ⟨ρ, hg, ((hC ε ρ fun z hz => hρ z (List.mem_append_left _ hz)).1).mp hp, ?_⟩
    rw [evalTerms_agrees (ν := ε) fun z hz => hρ z (List.mem_append_right _ hz), hm]
    rfl

theorem limitedS_reduce {T : Tables} {locals : List Var} {body : Formula} {aggs : List Agg}
    (hs : safe (.reduce locals body aggs) = true)
    (hC : CorrectS σ T body) (hl : LimitedS σ T body) : LimitedS σ T (.reduce locals body aggs) := by
  obtain ⟨-, hord, hperm, haggs⟩ := safe_reduce hs
  intro x hlim ν μ h v hsat
  simp only [limited, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    List.any_eq_true, beq_iff_eq] at hlim
  obtain ⟨-, a, ha, rfl, hxo⟩ := hlim
  have hagree : ∀ z ∈ outer locals body a, some (Function.update μ a.result v z) = lift ν z := by
    intro z hz
    have hzx : z ≠ a.result := fun h => hxo (h ▸ hz)
    rw [Function.update_of_ne hzx]
    exact h z (by simp only [srcVars, List.mem_flatMap]; exact ⟨a, ha, by simp [hz]⟩)
  have hrel := sat_reduce.mp hsat a ha
  rw [Function.update_self, contributionsS_eq hC hl hord hperm hagree,
    aggRel_iff (haggs a ha).1 (nodup_contributions _ _ _)] at hrel
  obtain ⟨s, rfl, hs⟩ := hrel
  refine ⟨s, rfl, ?_⟩
  rw [vals_reduce]
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, ?_⟩)
  simp only [↓reduceIte]
  exact mem_aggCands hs (List.mem_map.mpr ⟨[], mem_subsets.mpr (List.nil_sublist _), by simp⟩)

theorem correctS_reduce {T : Tables} {locals : List Var} {body : Formula} {aggs : List Agg}
    (hs : safe (.reduce locals body aggs) = true)
    (hC : CorrectS σ T body) (hl : LimitedS σ T body) : CorrectS σ T (.reduce locals body aggs) := by
  obtain ⟨-, hord, hperm, haggs⟩ := safe_reduce hs
  intro ν μ h
  have hfree : ∀ a ∈ aggs, (∀ z ∈ outer locals body a, some (μ z) = lift ν z) ∧
      some (μ a.result) = lift ν a.result := by
    intro a ha
    refine ⟨fun z hz => h z ?_, h _ ?_⟩
    · simp only [outer, List.mem_filter, decide_eq_true_eq, List.mem_append] at hz
      simp only [Formula.free, List.mem_append, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
      rcases hz.1 with hz' | hz'
      · exact .inl ⟨.inl hz', hz.2⟩
      · exact .inl ⟨.inr ⟨a, ha, List.mem_flatMap.mp hz'⟩, hz.2⟩
    · simp only [Formula.free, List.mem_append, List.mem_map]; exact .inr ⟨a, ha, rfl⟩
  have per : ∀ a ∈ aggs, (aggK false locals body a ν (assignments false T (order locals body) body true ν)
      (assignments false T (order locals body) body false ν) (fun ν' => k3 false T body ν') = .t ↔
        AggRel a (Mica.contributions σ (tablesInterp T) locals body a μ) (μ a.result)) ∧
      aggK false locals body a ν (assignments false T (order locals body) body true ν)
        (assignments false T (order locals body) body false ν) (fun ν' => k3 false T body ν') ≠ .u := by
    intro a ha
    rw [contributionsS_eq hC hl hord hperm (hfree a ha).1, aggRel_iff (haggs a ha).1 (nodup_contributions _ _ _)]
    have hr := (hfree a ha).2
    cases hν : ν a.result with
    | none => simp [lift, hν] at hr
    | some w =>
      simp only [lift, hν, Option.map_some, Option.some.injEq] at hr
      simp only [aggK, Bool.not_false, ↓reduceIte, hν, hr, SymVal.data.injEq, exists_eq_left']
      by_cases hr' : aggRelD a (contributions (assignments false T (order locals body) body false ν)
        (fun ε => k3 false T body ε == .t) a) w = true <;> simp [hr']
  rw [k3_reduce, sat_reduce, foldl_and_t]
  refine ⟨by simp only [true_and]; exact forall₂_congr fun a ha => (per a ha).1, ?_⟩
  exact foldl_and_ne_u aggs _ (fun a ha => (per a ha).2) _ (by decide)

theorem correct_and_limitedS (σ : Assignment) (T : Tables) :
    ∀ φ : Formula, safe φ = true → CorrectS σ T φ ∧ LimitedS σ T φ
  | .tt, _ => ⟨correctS_tt T, fun x h => by simp [limited] at h⟩
  | .atom r args, _ => ⟨correctS_atom T r args, limitedS_atom T r args⟩
  | .bind x e, _ => ⟨correctS_bind T x e, limitedS_bind T x e⟩
  | .cmp op a b, _ => ⟨correctS_cmp T op a b, fun x h => by simp [limited] at h⟩
  | .and φ ψ, hs => by
    simp only [safe, Bool.and_eq_true] at hs
    have h1 := correct_and_limitedS σ T φ hs.1; have h2 := correct_and_limitedS σ T ψ hs.2
    exact ⟨correctS_and T h1.1 h2.1, limitedS_and T h1.2 h2.2⟩
  | .or φ ψ, hs => by
    simp only [safe, Bool.and_eq_true] at hs
    have h1 := correct_and_limitedS σ T φ hs.1; have h2 := correct_and_limitedS σ T ψ hs.2
    exact ⟨correctS_or T h1.1 h2.1, limitedS_or T h1.2 h2.2⟩
  | .not φ, hs => by
    simp only [safe] at hs
    have h1 := correct_and_limitedS σ T φ hs
    refine ⟨correctS_not T h1.1, ?_⟩
    cases φ with
    | not ψ => exact limitedS_notnot T (correct_and_limitedS σ T ψ (by simpa [safe] using hs)).2
    | _ => intro x h; simp [limited] at h
  | .ex x φ, hs => by
    have h1 := correct_and_limitedS σ T φ (by simp only [safe, Bool.and_eq_true] at hs; exact hs.1)
    exact ⟨correctS_ex T hs h1.1 h1.2, limitedS_ex T h1.2⟩
  | .reduce locals body aggs, hs => by
    have h1 := correct_and_limitedS σ T body (safe_reduce hs).1
    exact ⟨correctS_reduce hs h1.1 h1.2, limitedS_reduce hs h1.1 h1.2⟩

/-- On safe formulas, the executable decision-1 reading is exactly `Sat`
over the tables' interpretation, at every total valuation agreeing with the
evaluator's on the free variables; it is never undefined. -/
theorem k3_sat (σ : Assignment) (T : Tables) {φ : Formula} (hs : safe φ = true) {ν : DEnv} {μ : Env}
    (h : ∀ z ∈ φ.free, some (μ z) = (ν z).map .data) :
    (k3 false T φ ν = .t ↔ Sat σ (tablesInterp T) φ μ) ∧ k3 false T φ ν ≠ .u :=
  (correct_and_limitedS σ T φ hs).1 ν μ h

end

end Mica.Exec
