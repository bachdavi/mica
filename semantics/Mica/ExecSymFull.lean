import Mica.ExecSymCorrect
import Mica.ExecCorrect

/-!
# The symbolic evaluator computes the specification (safe formulas)

Extends `Mica.ExecSymCorrect` from the quantifier-free fragment to every
`safe` formula (`Mica.Exec.safe`, the range restriction the data oracle
checks): `exists` and aggregates over decision values included.

* `dnf_correct`: on a safe formula, at a valuation `ν` of the evaluator that
  is part of a total valuation `μ` (`Sub`) and binds the formula's free
  variables, an assignment satisfies some alternative of `dnf` exactly when
  it satisfies the formula (`Sat` over the tables' interpretation);
* `alternatives_correct`: hence the alternatives the oracle emits for a safe
  requirement instance are its body, under every assignment (negation and
  disjunction included); `instance_correct`: likewise the rows of a
  conjunctive body (a `var` body's bounds).

What makes quantifiers agree is `LimitedY`: wherever a body holds, a limited
variable takes one of its candidates (the symbolic analogue of
`Mica.Exec.LimitedS`). Aggregates: an aggregate evaluates only when the
membership of every group member is decided (`constTruth`), so the
contribution set is the same under every assignment; it is the image of the
evaluator's contribution list (`contributions_eq`), and the affine total of
that list is the specification's `∑ᶠ` (`aggRelS_iff`). Decision-valued
contributions make the total symbolic (`Mica.TotalIsC`).
-/

namespace Mica.Sym

open Mica Exec

noncomputable section

variable {σ : Assignment}

/-! ## Valuations -/

/-- `ν` is part of `μ`: wherever `ν` binds a variable, `μ` has its value. -/
def Sub (ν : SEnv) (μ : Env) : Prop := ∀ y w, ν y = some w → μ y = w.toSym

theorem Sub.supd_none {ν : SEnv} {μ : Env} (h : Sub ν μ) (x : Var) (v : SymVal) :
    Sub (supd ν x none) (Function.update μ x v) := by
  intro y w hy
  simp only [supd] at hy
  split at hy
  · cases hy
  · next hyx => rw [Function.update_of_ne hyx]; exact h y w hy

theorem Sub.supd_none' {ν : SEnv} {μ : Env} (h : Sub ν μ) (x : Var) : Sub (supd ν x none) μ := by
  have := h.supd_none x (μ x); rwa [Function.update_eq_self] at this

theorem Sub.supd_some {ν : SEnv} {μ : Env} (h : Sub ν μ) {x : Var} {w : SV} {v : SymVal} (hw : w.toSym = v) :
    Sub (supd ν x (some w)) (Function.update μ x v) := by
  intro y u hy
  simp only [supd] at hy
  split at hy
  · next hyx => subst hyx; cases hy; simp [hw]
  · next hyx => rw [Function.update_of_ne hyx]; exact h y u hy

theorem Sub.update_of_none {ν : SEnv} {μ : Env} (h : Sub ν μ) {x : Var} (hx : ν x = none) (v : SymVal) :
    Sub ν (Function.update μ x v) := by
  intro y w hy
  have hyx : y ≠ x := fun he => by rw [he, hx] at hy; cases hy
  rw [Function.update_of_ne hyx]; exact h y w hy

theorem Sub.unbind {ν : SEnv} {μ : Env} (h : Sub ν μ) (xs : List Var) : Sub (unbind ν xs) μ := by
  intro y w hy
  simp only [Mica.Sym.unbind] at hy
  split at hy
  · cases hy
  · exact h y w hy

theorem SEnv.WF.supd_none {ν : SEnv} (h : ν.WF) (x : Var) : (Mica.Sym.supd ν x none).WF := by
  intro y w hy
  simp only [Mica.Sym.supd] at hy
  split at hy
  · cases hy
  · exact h y w hy

theorem SEnv.WF.unbind {ν : SEnv} (h : ν.WF) (xs : List Var) : (unbind ν xs).WF := by
  intro y w hy
  simp only [Mica.Sym.unbind] at hy
  split at hy
  · cases hy
  · exact h y w hy

theorem agree_of_sub {ν : SEnv} {μ : Env} (hs : Sub ν μ) {S : List Var} (hd : ∀ z ∈ S, (ν z).isSome) :
    ∀ z ∈ S, some (μ z) = (ν z).map SV.toSym := by
  intro z hz
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hd z hz)
  rw [hw, hs z w hw]; rfl

/-! ## Evaluation in `Except` -/

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem mapM_zip {ε α β : Type} {f : α → Except ε β} : ∀ {l : List α} {rs : List β}, l.mapM f = .ok rs →
    (∀ p ∈ l.zip rs, f p.1 = .ok p.2) ∧ ∀ a ∈ l, ∃ b, (a, b) ∈ l.zip rs
  | [], rs, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; simp
  | a :: l, rs, h => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hf : f a with
    | error e => rw [hf] at h; cases h
    | ok b =>
      rw [hf] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok bs =>
        rw [hl] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        obtain ⟨ih1, ih2⟩ := mapM_zip hl
        refine ⟨fun p hp => ?_, fun a' ha' => ?_⟩
        · simp only [List.zip_cons_cons, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact hf
          · exact ih1 p hp
        · rcases List.mem_cons.mp ha' with rfl | ha'
          · exact ⟨b, by simp⟩
          · obtain ⟨b', hb'⟩ := ih2 a' ha'
            exact ⟨b', by simp [hb']⟩

theorem mapM_ok_mem {ε α β : Type} {f : α → Except ε β} {l : List α} {rs : List β} (h : l.mapM f = .ok rs)
    {a : α} (ha : a ∈ l) : ∃ b ∈ rs, f a = .ok b := by
  obtain ⟨h1, h2⟩ := mapM_zip h
  obtain ⟨b, hb⟩ := h2 a ha
  exact ⟨b, (List.of_mem_zip hb).2, h1 _ hb⟩

theorem SV.wfb_of_WF {v : SV} (h : v.WF) : v.wfb = true := by
  cases v with
  | data _ => rfl
  | lin l =>
    simp only [SV.wfb, Lin.wfb, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq]
    exact ⟨by simpa using h.1, h.2⟩

/-- A well-formed candidate survives filtering and deduplication, up to its
value. -/
theorem cover_wf {cs : List SV} {w : SV} (hw : w ∈ cs) (hwf : w.WF) :
    ∃ b ∈ uniqBy (· == ·) (cs.filter SV.wfb), b.WF ∧ b.toSym = w.toSym := by
  obtain ⟨b, hb, he⟩ := uniqBy_cover (eq := (· == ·)) (List.mem_filter.mpr ⟨hw, SV.wfb_of_WF hwf⟩)
  have hbwf : b.WF := SV.wfb_spec (List.mem_filter.mp (uniqBy_mem hb)).2
  refine ⟨b, hb, hbwf, ?_⟩
  rcases he with rfl | he
  · rfl
  · exact ((SV.beq_iff hwf hbwf).mp he).symm

theorem wf_of_mem_uniq {cs : List SV} {b : SV} (hb : b ∈ uniqBy (· == ·) (cs.filter SV.wfb)) : b.WF :=
  SV.wfb_spec (List.mem_filter.mp (uniqBy_mem hb)).2

/-! ## Statements -/

/-- `dnf` is `Sat` at valuations that are part of the total one and bind the
free variables. -/
def CorrectY (σ : Assignment) (T : STables) (φ : Formula) : Prop :=
  ∀ (ν : SEnv) (μ : Env), ν.WF → Sub ν μ → (∀ z ∈ φ.free, (ν z).isSome) →
    ∀ d, dnf T φ ν = .ok d → (Dnf.holds σ d ↔ Sat σ (sinterp T) φ μ)

/-- Where `φ` holds, a limited variable takes one of its candidates (computed
with the variable unbound and its sources bound). -/
def LimitedY (σ : Assignment) (T : STables) (φ : Formula) : Prop :=
  ∀ x, limited x φ = true → ∀ (ν : SEnv) (μ : Env), ν.WF → Sub ν μ → ν x = none →
    (∀ z ∈ srcVars x φ, z ≠ x → (ν z).isSome) → ∀ cs, svals T x φ ν = .ok cs →
    ∀ v, Sat σ (sinterp T) φ (Function.update μ x v) → ∃ w ∈ cs, w.WF ∧ w.toSym = v

theorem limited_free : ∀ (φ : Formula) (x : Var), limited x φ = true → x ∈ φ.free
  | .atom _ args, x, h => by
    simp only [limited, List.contains_eq_mem, decide_eq_true_eq] at h
    simp only [Formula.free, List.mem_filterMap]; exact ⟨_, h, rfl⟩
  | .bind y e, x, h => by
    simp only [limited, Bool.and_eq_true, beq_iff_eq] at h
    simp [Formula.free, h.1]
  | .and φ ψ, x, h => by
    simp only [limited, Bool.or_eq_true] at h
    simp only [Formula.free, List.mem_append]
    exact h.imp (limited_free φ x) (limited_free ψ x)
  | .or φ ψ, x, h => by
    simp only [limited, Bool.and_eq_true] at h
    simp only [Formula.free, List.mem_append]
    exact .inl (limited_free φ x h.1)
  | .ex y φ, x, h => by
    simp only [limited, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    simp only [Formula.free, List.mem_filter, decide_eq_true_eq]
    exact ⟨limited_free φ x h.1.2, Ne.symm h.1.1⟩
  | .reduce locals body aggs, x, h => by
    simp only [limited, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨-, a, ha, rfl, -⟩ := h
    simp only [Formula.free, List.mem_append, List.mem_map]; exact .inr ⟨a, ha, rfl⟩
  | .not (.not φ), x, h => by
    simp only [Formula.free]; exact limited_free φ x (by simpa [limited] using h)
  | .tt, _, h | .cmp .., _, h | .not .tt, _, h | .not (.atom ..), _, h | .not (.bind ..), _, h
  | .not (.cmp ..), _, h | .not (.and ..), _, h | .not (.or ..), _, h | .not (.ex ..), _, h
  | .not (.reduce ..), _, h => by simp [limited] at h

/-! ## Atomic formulas, connectives -/

theorem correctY_qf (T : STables) (hT : T.WF) {φ : Formula} (hq : φ.QF) : CorrectY σ T φ :=
  fun ν μ hν hs hd d h => dnf_qf σ hT φ hq ν μ hν (agree_of_sub hs hd) d h

theorem correctY_and (T : STables) {φ ψ : Formula} (h1 : CorrectY σ T φ) (h2 : CorrectY σ T ψ) :
    CorrectY σ T (.and φ ψ) := by
  intro ν μ hν hsub hd d h
  have hd1 : ∀ z ∈ φ.free, (ν z).isSome := fun z hz => hd z (by simp [Formula.free, hz])
  have hd2 : ∀ z ∈ ψ.free, (ν z).isSome := fun z hz => hd z (by simp [Formula.free, hz])
  simp only [dnf, bind, Except.bind] at h
  cases hl : dnf T φ ν with
  | error e => rw [hl] at h; cases h
  | ok l =>
    rw [hl] at h
    have ih1 := h1 ν μ hν hsub hd1 l hl
    simp only [Sat]
    by_cases he : l.isEmpty = true
    · simp only [he, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
      have : l = [] := List.isEmpty_iff.mp he
      subst this
      exact ⟨fun hh => absurd hh (Dnf.holds_nil σ), fun hh => absurd (ih1.mpr hh.1) (Dnf.holds_nil σ)⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      cases hr : dnf T ψ ν with
      | error e => rw [hr] at h; cases h
      | ok r =>
        rw [hr] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        rw [Dnf.holds_product, ih1, h2 ν μ hν hsub hd2 r hr]

theorem correctY_or (T : STables) {φ ψ : Formula} (h1 : CorrectY σ T φ) (h2 : CorrectY σ T ψ) :
    CorrectY σ T (.or φ ψ) := by
  intro ν μ hν hsub hd d h
  have hd1 : ∀ z ∈ φ.free, (ν z).isSome := fun z hz => hd z (by simp [Formula.free, hz])
  have hd2 : ∀ z ∈ ψ.free, (ν z).isSome := fun z hz => hd z (by simp [Formula.free, hz])
  simp only [dnf, bind, Except.bind] at h
  cases hl : dnf T φ ν with
  | error e => rw [hl] at h; cases h
  | ok l =>
    rw [hl] at h
    cases hr : dnf T ψ ν with
    | error e => rw [hr] at h; cases h
    | ok r =>
      rw [hr] at h
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [Sat]
      rw [Dnf.holds_append, h1 ν μ hν hsub hd1 l hl, h2 ν μ hν hsub hd2 r hr]

theorem correctY_not (T : STables) {φ : Formula} (h1 : CorrectY σ T φ) : CorrectY σ T (.not φ) := by
  intro ν μ hν hsub hd d h
  simp only [dnf, bind, Except.bind] at h
  cases hl : dnf T φ ν with
  | error e => rw [hl] at h; cases h
  | ok l =>
    rw [hl] at h
    have ih := h1 ν μ hν hsub (fun z hz => hd z (by simpa [Formula.free] using hz)) l hl
    simp only [Sat]
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    rw [negDnf_holds, ih]

/-! ## Candidates of atomic formulas -/

theorem zipAll_of_eq {ν : SEnv} {μ : Env} (hν : ν.WF) (hs : Sub ν μ) :
    ∀ (args : List Arg) (row : List SV), (∀ v ∈ row, v.WF) → args.map (evalArg μ) = row.map SV.toSym →
      ∀ p ∈ args.zip row, (match p.1 with
        | .const c => p.2 == SV.data c
        | .var y => (ν y).all (· == p.2)) = true
  | [], _, _, _, p, hp => by simp at hp
  | _ :: _, [], _, he, p, _ => by simp at he
  | a :: as, w :: ws, hw, he, p, hp => by
    simp only [List.map_cons, List.cons.injEq] at he
    simp only [List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · have hwf := hw w List.mem_cons_self
      cases a with
      | const c =>
        have h1 : w.toSym = .data c := he.1.symm
        cases w with
        | data v =>
          simp only [SV.toSym, SymVal.data.injEq] at h1; subst h1
          show SV.same _ _ = true
          simp [SV.same]
        | lin l => simp [SV.toSym] at h1
      | var y =>
        have h1 : μ y = w.toSym := he.1
        show (ν y).all (· == w) = true
        cases hy : ν y with
        | none => rfl
        | some u =>
          simp only [Option.all_some]
          exact (SV.beq_iff (hν y u hy) hwf).mpr ((hs y u hy).symm.trans h1)
    · exact zipAll_of_eq hν hs as ws (fun v hv => hw v (List.mem_cons_of_mem _ hv)) he.2 p hp

theorem rowMatches_of_eq {ν : SEnv} {μ : Env} (hν : ν.WF) (hs : Sub ν μ) {args : List Arg} {row : List SV}
    (hw : ∀ v ∈ row, v.WF) (he : args.map (evalArg μ) = row.map SV.toSym) : rowMatches ν args row = true := by
  have hlen : row.length = args.length := by
    have := congrArg List.length he; simpa using this.symm
  unfold rowMatches
  simp only [hlen, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro p hp
  have := zipAll_of_eq hν hs args row hw he p hp
  obtain ⟨a, v⟩ := p
  exact this

theorem limitedY_atom (T : STables) (hT : T.WF) (r : Rel) (args : List Arg) : LimitedY σ T (.atom r args) := by
  intro x hl ν μ hν hs _ _ cs hc v hsat
  simp only [svals, pure, Except.pure, Except.ok.injEq] at hc; subst hc
  simp only [Sat, sinterp, Set.mem_ofPred_eq] at hsat
  obtain ⟨row, hrow, he⟩ := hsat
  have hm : .var x ∈ args := by simpa [limited, List.contains_eq_mem] using hl
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  have hi' := congrArg (·[i]?) he
  simp only [List.getElem?_map, hi, Option.map_some, evalArg, Function.update_self] at hi'
  cases hr : row[i]? with
  | none => simp [hr] at hi'
  | some w =>
    simp only [hr, Option.map_some, Option.some.injEq] at hi'
    refine ⟨w, ?_, hT r row hrow w (List.mem_of_getElem? hr), hi'.symm⟩
    simp only [atomValsS, List.mem_flatMap, List.mem_filterMap, List.mem_filter]
    refine ⟨i, ⟨(.var x, i), List.mk_mem_zipIdx_iff_getElem?.mpr hi, by simp⟩, row, ⟨hrow, ?_⟩, hr⟩
    refine rowMatches_of_eq (μ := Function.update μ x v) (hν.unbind [x]) ?_ (hT r row hrow) he
    intro y u hy
    simp only [Mica.Sym.unbind, List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hy
    split at hy
    · cases hy
    · next hyx => rw [Function.update_of_ne hyx]; exact hs y u hy

theorem limitedY_bind (T : STables) (y : Var) (e : Term) : LimitedY σ T (.bind y e) := by
  intro x hl ν μ hν hs _ hsrc cs hc v hsat
  simp only [limited, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not] at hl
  obtain ⟨rfl, hxe⟩ := hl
  simp only [svals, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hc; subst hc
  simp only [Sat, Function.update_self] at hsat
  obtain ⟨he1, he2⟩ := evalTermS_spec hν (μ := Function.update μ y v) e fun z hz => by
    have hzy : z ≠ y := fun h => hxe (h ▸ hz)
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hsrc z (by simp [srcVars, hz]) hzy)
    rw [Function.update_of_ne hzy, hw, hs z w hw]; rfl
  rw [← he1] at hsat
  cases hd : evalTermS ν e with
  | none => simp [hd] at hsat
  | some w =>
    simp only [hd, Option.map_some, Option.some.injEq] at hsat
    exact ⟨w, by simp, he2 w hd, hsat⟩

theorem limitedY_and (T : STables) {φ ψ : Formula} (h1 : LimitedY σ T φ) (h2 : LimitedY σ T ψ) :
    LimitedY σ T (.and φ ψ) := by
  intro x hl ν μ hν hs hx hsrc cs hc v hsat
  simp only [svals] at hc
  obtain ⟨c1, hc1, hc⟩ := except_bind_ok hc
  obtain ⟨c2, hc2, hc⟩ := except_bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc; subst hc
  simp only [Sat] at hsat
  simp only [limited, Bool.or_eq_true] at hl
  rcases hl with hl | hl
  · obtain ⟨w, hw, h⟩ := h1 x hl ν μ hν hs hx (fun z hz => hsrc z (by simp [srcVars, hz])) c1 hc1 v hsat.1
    exact ⟨w, List.mem_append_left _ hw, h⟩
  · obtain ⟨w, hw, h⟩ := h2 x hl ν μ hν hs hx (fun z hz => hsrc z (by simp [srcVars, hz])) c2 hc2 v hsat.2
    exact ⟨w, List.mem_append_right _ hw, h⟩

theorem limitedY_or (T : STables) {φ ψ : Formula} (h1 : LimitedY σ T φ) (h2 : LimitedY σ T ψ) :
    LimitedY σ T (.or φ ψ) := by
  intro x hl ν μ hν hs hx hsrc cs hc v hsat
  simp only [svals] at hc
  obtain ⟨c1, hc1, hc⟩ := except_bind_ok hc
  obtain ⟨c2, hc2, hc⟩ := except_bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc; subst hc
  simp only [Sat] at hsat
  simp only [limited, Bool.and_eq_true] at hl
  rcases hsat with hsat | hsat
  · obtain ⟨w, hw, h⟩ := h1 x hl.1 ν μ hν hs hx (fun z hz => hsrc z (by simp [srcVars, hz])) c1 hc1 v hsat
    exact ⟨w, List.mem_append_left _ hw, h⟩
  · obtain ⟨w, hw, h⟩ := h2 x hl.2 ν μ hν hs hx (fun z hz => hsrc z (by simp [srcVars, hz])) c2 hc2 v hsat
    exact ⟨w, List.mem_append_right _ hw, h⟩

/-! ## Existential quantifiers -/

/-- A double negation (an elaborated anchor) limits what its formula limits. -/
theorem limitedY_notnot (T : STables) {φ : Formula} (h : LimitedY σ T φ) : LimitedY σ T (.not (.not φ)) := by
  intro x hl ν μ hw hs hx hd cs hc v hv
  exact h x (by simpa [limited] using hl) ν μ hw hs hx (by simpa [srcVars] using hd) cs
    (by simpa [svals] using hc) v (by simpa [Sat] using hv)

theorem limitedY_ex (T : STables) {y : Var} {φ : Formula} (h1 : LimitedY σ T φ) : LimitedY σ T (.ex y φ) := by
  intro x hl ν μ hν hs hx hsrc cs hc v hsat
  simp only [limited, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hl
  obtain ⟨⟨hyx, hxl⟩, hy⟩ := hl
  simp only [Sat] at hsat
  obtain ⟨w', hw'⟩ := hsat
  have hw'' := hw'
  rw [update_update_comm' (Ne.symm hyx)] at hw''
  have hxν : (supd ν y none) x = none := by simp [supd, Ne.symm hyx, hx]
  simp only [svals, hyx, ↓reduceIte] at hc
  by_cases hyf : y ∈ φ.free
  · have hyf' : φ.free.contains y = true := by simpa [List.contains_eq_mem] using hyf
    simp only [hyf', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hc
    obtain ⟨cy, hcy, hc⟩ := except_bind_ok hc
    obtain ⟨vs, hvs, hc⟩ := except_bind_ok hc
    simp only [pure, Except.pure, Except.ok.injEq] at hc; subst hc
    by_cases hys : y ∈ srcVars x φ
    · have hsrcE : srcVars x (.ex y φ) = (srcVars x φ).filter (· ≠ y) ++ srcVars y φ := by
        simp [srcVars, hyx, hys]
      obtain ⟨hly, hxy⟩ := hy.resolve_left (by simpa using hys)
      obtain ⟨w₂, hw₂, hw₂wf, hw₂v⟩ := h1 y hly (supd ν y none) (Function.update μ x v) (hν.supd_none y)
        ((hs.update_of_none hx v).supd_none' y) (by simp [supd])
        (fun z hz hzy => by
          have hzx : z ≠ x := fun h => hxy (h ▸ hz)
          simp only [supd, hzy, ↓reduceIte]
          exact hsrc z (by rw [hsrcE]; exact List.mem_append_right _ hz) hzx) cy hcy w' hw'
      obtain ⟨b, hb, hbwf, hbv⟩ := cover_wf hw₂ hw₂wf
      obtain ⟨r, hr, hrok⟩ := mapM_ok_mem hvs (a := some b) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
      obtain ⟨w, hw, h⟩ := h1 x hxl (supd ν y (some b)) (Function.update μ y w') (hν.supd hbwf)
        (hs.supd_some (by rw [hbv, hw₂v])) (by simp [supd, Ne.symm hyx, hx])
        (fun z hz hzx => by
          by_cases hzy : z = y
          · subst hzy; simp [supd]
          · simp only [supd, hzy, ↓reduceIte]
            exact hsrc z (by rw [hsrcE]; exact List.mem_append_left _ (by simp [hz, hzy])) hzx) r hrok v hw''
      exact ⟨w, List.mem_flatten.mpr ⟨r, hr, hw⟩, h⟩
    · have hsrcE : srcVars x (.ex y φ) = srcVars x φ := by simp [srcVars, hyx, hys]
      obtain ⟨r, hr, hrok⟩ := mapM_ok_mem hvs (a := none) List.mem_cons_self
      obtain ⟨w, hw, h⟩ := h1 x hxl (supd ν y none) (Function.update μ y w') (hν.supd_none y)
        (hs.supd_none y w') hxν
        (fun z hz hzx => by
          have hzy : z ≠ y := fun h => hys (h ▸ hz)
          simp only [supd, hzy, ↓reduceIte]
          exact hsrc z (by rw [hsrcE]; exact hz) hzx) r hrok v hw''
      exact ⟨w, List.mem_flatten.mpr ⟨r, hr, hw⟩, h⟩
  · have hyf' : φ.free.contains y = false := by simpa [List.contains_eq_mem] using hyf
    simp only [hyf', Bool.not_false, ↓reduceIte] at hc
    have hys : y ∉ srcVars x φ := fun hys =>
      hyf (limited_free φ y (hy.resolve_left (by simpa using hys)).1)
    have hsrcE : srcVars x (.ex y φ) = srcVars x φ := by simp [srcVars, hyx, hys]
    exact h1 x hxl (supd ν y none) (Function.update μ y w') (hν.supd_none y) (hs.supd_none y w') hxν
      (fun z hz hzx => by
        have hzy : z ≠ y := fun h => hys (h ▸ hz)
        simp only [supd, hzy, ↓reduceIte]
        exact hsrc z (by rw [hsrcE]; exact hz) hzx) cs hc v hw''

theorem correctY_ex (T : STables) {x : Var} {φ : Formula} (hsafe : safe (.ex x φ) = true)
    (h1 : CorrectY σ T φ) (hl : LimitedY σ T φ) : CorrectY σ T (.ex x φ) := by
  intro ν μ hν hsub hd d h
  have hfree : ∀ z ∈ φ.free, z ≠ x → (ν z).isSome := fun z hz hzx =>
    hd z (by simp [Formula.free, hz, hzx])
  simp only [safe, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, bne_iff_ne, ne_eq,
    List.contains_eq_mem, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hsafe
  simp only [Sat]
  by_cases hx : x ∈ φ.free
  · have hx' : φ.free.contains x = true := by simpa [List.contains_eq_mem] using hx
    have hlim : limited x φ = true ∧ ∀ y ∈ srcVars x φ, y ≠ x ∧ y ∈ φ.free := by
      rcases hsafe.2 with h | h
      · exact h
      · exact absurd hx h
    simp only [dnf, hx', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨cs, hcs, h⟩ := except_bind_ok h
    obtain ⟨ds, hds, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have hdx : ∀ b : SV, ∀ z ∈ φ.free, ((supd ν x (some b)) z).isSome := by
      intro b z hz
      by_cases hzx : z = x
      · subst hzx; simp [supd]
      · simp only [supd, hzx, ↓reduceIte]; exact hfree z hz hzx
    constructor
    · rintro ⟨alt, halt, hrows⟩
      obtain ⟨dv, hdv, haltv⟩ := List.mem_flatten.mp halt
      obtain ⟨v, hvmem, hv⟩ := mapM_ok hds dv hdv
      have hwf : v.WF := wf_of_mem_uniq hvmem
      exact ⟨v.toSym, (h1 (supd ν x (some v)) (Function.update μ x v.toSym) (hν.supd hwf)
        (hsub.supd_some rfl) (hdx v) dv hv).mp ⟨alt, haltv, hrows⟩⟩
    · rintro ⟨v', hv'⟩
      obtain ⟨w, hw, hwf, hwv⟩ := hl x hlim.1 (supd ν x none) μ (hν.supd_none x) (hsub.supd_none' x)
        (by simp [supd])
        (fun z hz hzx => by simp only [supd, hzx, ↓reduceIte]; exact hfree z (hlim.2 z hz).2 hzx) cs hcs v' hv'
      obtain ⟨b, hb, hbwf, hbv⟩ := cover_wf hw hwf
      obtain ⟨db, hdb, hdbok⟩ := mapM_ok_mem hds hb
      have hh := (h1 (supd ν x (some b)) (Function.update μ x b.toSym) (hν.supd hbwf) (hsub.supd_some rfl)
        (hdx b) db hdbok).mpr (by rw [hbv, hwv]; exact hv')
      obtain ⟨alt, halt, hrows⟩ := hh
      exact ⟨alt, List.mem_flatten.mpr ⟨db, hdb, halt⟩, hrows⟩
  · have hx' : φ.free.contains x = false := by simpa [List.contains_eq_mem] using hx
    simp only [dnf, hx', Bool.not_false, ↓reduceIte] at h
    have hc : ∀ v : SymVal, Dnf.holds σ d ↔ Sat σ (sinterp T) φ (Function.update μ x v) := fun v =>
      h1 (supd ν x none) _ (hν.supd_none x) (hsub.supd_none x v) (fun z hz => by
        have hzx : z ≠ x := fun he => hx (he ▸ hz)
        simp only [supd, hzx, ↓reduceIte]; exact hfree z hz hzx) d h
    exact ⟨fun hh => ⟨μ x, (hc _).mp hh⟩, fun ⟨v, hv⟩ => (hc v).mpr hv⟩

/-! ## Group members -/

theorem sassign_sound {T : STables} {φ : Formula} : ∀ (vs : List Var) (ν : SEnv) (es : List SEnv), ν.WF →
    sassign T vs φ ν = .ok es → ∀ ε ∈ es, ε.WF ∧ (∀ z, z ∉ vs → ε z = ν z) ∧ ∀ z ∈ vs, (ε z).isSome
  | [], ν, es, hν, h => by
    rw [sassign] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro ε hε
    simp only [List.mem_singleton] at hε; subst hε
    exact ⟨hν, fun _ _ => rfl, fun _ h => by simp at h⟩
  | x :: rest, ν, es, hν, h => by
    rw [sassign] at h
    obtain ⟨cs, -, h⟩ := except_bind_ok h
    obtain ⟨ess, hess, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    intro ε hε
    obtain ⟨e, he, hεe⟩ := List.mem_flatten.mp hε
    obtain ⟨b, hb, hbok⟩ := mapM_ok hess e he
    obtain ⟨h1, h2, h3⟩ := sassign_sound rest _ e (hν.supd (wf_of_mem_uniq hb)) hbok ε hεe
    refine ⟨h1, fun z hz => ?_, fun z hz => ?_⟩
    · have hzx : z ≠ x := fun h => hz (h ▸ List.mem_cons_self)
      rw [h2 z (fun h => hz (List.mem_cons_of_mem _ h))]
      simp [supd, hzx]
    · by_cases hzr : z ∈ rest
      · exact h3 z hzr
      · have hzx : z = x := by
          rcases List.mem_cons.mp hz with h | h
          · exact h
          · exact absurd h hzr
        subst hzx; rw [h2 z hzr]; simp [supd]

theorem sassign_complete {T : STables} {body : Formula} (hl : LimitedY σ T body) :
    ∀ (vs : List Var), limitedInOrder body vs = true → ∀ (ν : SEnv) (ρ : Env) (es : List SEnv), ν.WF →
      Sub ν ρ → (∀ z ∈ body.free, z ∉ vs → (ν z).isSome) → sassign T vs body ν = .ok es →
      Sat σ (sinterp T) body ρ → ∃ ε ∈ es, Sub ε ρ
  | [], _, ν, ρ, es, _, hs, _, h, _ => by
    rw [sassign] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨ν, List.mem_singleton_self _, hs⟩
  | x :: rest, ho, ν, ρ, es, hν, hs, hd, h, hsat => by
    simp only [limitedInOrder, Bool.and_eq_true, List.all_eq_true] at ho
    obtain ⟨⟨hlx, hsrc⟩, hrest⟩ := ho
    have hsrc' : ∀ z ∈ srcVars x body, z ∉ x :: rest ∧ z ∈ body.free := fun z hz => by
      have := hsrc z hz
      simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
        decide_eq_true_eq] at this
      exact this
    rw [sassign] at h
    obtain ⟨cs, hcs, h⟩ := except_bind_ok h
    obtain ⟨ess, hess, h⟩ := except_bind_ok h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have hsat' : Sat σ (sinterp T) body (Function.update ρ x (ρ x)) := by rwa [Function.update_eq_self]
    obtain ⟨w, hw, hwf, hwv⟩ := hl x hlx (supd ν x none) ρ (hν.supd_none x) (hs.supd_none' x) (by simp [supd])
      (fun z hz hzx => by
        simp only [supd, hzx, ↓reduceIte]
        exact hd z (hsrc' z hz).2 (hsrc' z hz).1) cs hcs _ hsat'
    obtain ⟨b, hb, hbwf, hbv⟩ := cover_wf hw hwf
    obtain ⟨e, he, heok⟩ := mapM_ok_mem hess hb
    have hsb : Sub (supd ν x (some b)) ρ := by
      have := hs.supd_some (x := x) (w := b) (v := ρ x) (by rw [hbv, hwv])
      rwa [Function.update_eq_self] at this
    obtain ⟨ε, hε, hεs⟩ := sassign_complete hl rest hrest (supd ν x (some b)) ρ e (hν.supd hbwf) hsb
      (fun z hz hzr => by
        by_cases hzx : z = x
        · subst hzx; simp [supd]
        · simp only [supd, hzx, ↓reduceIte]
          exact hd z hz (fun h => by
            rcases List.mem_cons.mp h with h | h
            · exact hzx h
            · exact hzr h)) heok hsat
    exact ⟨ε, List.mem_flatten.mpr ⟨e, he, hε⟩, hεs⟩

theorem constTruth_iff {d : Dnf} {b : Bool} (h : constTruth d = .ok b) : Dnf.holds σ d ↔ b = true := by
  unfold constTruth at h
  by_cases h1 : d.any (·.isEmpty) = true
  · simp only [h1, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨fun _ => rfl, fun _ => Dnf.holds_of_empty σ h1⟩
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : d.isEmpty = true
    · simp only [h2, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
      have : d = [] := List.isEmpty_iff.mp h2
      subst this
      exact ⟨fun hh => absurd hh (Dnf.holds_nil σ), fun hh => by cases hh⟩
    · simp only [h2, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h

theorem mem_defsOf {members : List SEnv} {truth : List Bool} {ε : SEnv} :
    ε ∈ defsOf members truth ↔ (ε, true) ∈ members.zip truth := by
  simp only [defsOf, List.mem_filterMap]
  constructor
  · rintro ⟨⟨ν', b⟩, hp, hb⟩
    cases b
    · simp at hb
    · simp only [↓reduceIte, Option.some.injEq] at hb; subst hb; exact hp
  · intro h; exact ⟨(ε, true), h, rfl⟩

theorem evalTermsS_spec {ν : SEnv} (hν : ν.WF) {μ : Env} : ∀ ts : List Term,
    (∀ z ∈ ts.flatMap Term.vars, some (μ z) = (ν z).map SV.toSym) →
    (ts.mapM (evalTermS ν)).map (List.map SV.toSym) = evalTerms μ ts ∧
      ∀ l, ts.mapM (evalTermS ν) = some l → ∀ v ∈ l, v.WF
  | [], _ => ⟨rfl, fun l hl v hv => by
      simp only [List.mapM_nil, pure, Option.some.injEq] at hl; subst hl; cases hv⟩
  | t :: ts, h => by
    obtain ⟨h1, h2⟩ := evalTermS_spec hν t fun z hz => h z (by simp [List.flatMap_cons, hz])
    obtain ⟨k1, k2⟩ := evalTermsS_spec hν ts fun z hz => h z (by
      simp only [List.flatMap_cons, List.mem_append]; exact .inr hz)
    unfold evalTerms at k1 ⊢
    simp only [List.mapM_cons]
    cases he : evalTermS ν t with
    | none =>
      rw [he] at h1
      simp only [Option.map_none] at h1
      simp [← h1]
    | some u =>
      rw [he] at h1
      simp only [Option.map_some] at h1
      cases hs : ts.mapM (evalTermS ν) with
      | none =>
        rw [hs] at k1
        simp only [Option.map_none] at k1
        simp [← h1, ← k1]
      | some us =>
        rw [hs] at k1
        simp only [Option.map_some] at k1
        refine ⟨by simp [← h1, ← k1], fun l hl v hv => ?_⟩
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hl
        subst hl
        rcases List.mem_cons.mp hv with rfl | hv
        · exact h2 v he
        · exact k2 us hs v hv

theorem evalTermsS_wf {ν : SEnv} (hν : ν.WF) {ts : List Term} (hd : ∀ z ∈ ts.flatMap Term.vars, (ν z).isSome)
    {l : List SV} (h : ts.mapM (evalTermS ν) = some l) : ∀ v ∈ l, v.WF :=
  (evalTermsS_spec hν (μ := fun z => ((ν z).map SV.toSym).getD (.data (.i64 0))) ts (fun z hz => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (hd z hz); simp [hw])).2 l h

/-! ## Aggregates over contribution lists -/

/-- Contribution lists as a set of semantic tuples. -/
def imgS (C : List (List SV)) : Set (List SymVal) := {c | ∃ l ∈ C, c = l.map SV.toSym}

open Classical in
theorem imgS_eq (C : List (List SV)) : imgS C = ↑((C.map (List.map SV.toSym)).toFinset) := by
  ext c; simp [imgS, eq_comm]

theorem imgS_finite (C : List (List SV)) : (imgS C).Finite := by
  classical
  rw [imgS_eq]; exact Finset.finite_toSet _

theorem imgS_ncard {C : List (List SV)} (h : (C.map (List.map SV.toSym)).Nodup) : (imgS C).ncard = C.length := by
  classical
  rw [imgS_eq, Set.ncard_coe_finset, List.toFinset_card_of_nodup h, List.length_map]

theorem imgS_nonempty {C : List (List SV)} : (imgS C).Nonempty ↔ C ≠ [] := by
  constructor
  · rintro ⟨c, l, h, -⟩ rfl; simp at h
  · intro h; obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil C h; exact ⟨_, l, hl, rfl⟩

theorem SV.toSym_eq_data {u : SV} {v : Value} : u.toSym = .data v ↔ u = .data v := by
  cases u <;> simp [SV.toSym]

theorem beq_data_iff {u : SV} {v : Value} : (u == SV.data v) = true ↔ u = .data v := by
  show SV.same u (.data v) = true ↔ _
  cases u <;> simp [SV.same]

theorem contributionValue_toSym {c : List SV} (hc : ∀ v ∈ c, v.WF) :
    contributionValue (c.map SV.toSym) = (lastLin c).map Lin.toAffine := by
  simp only [contributionValue, lastLin, List.getLast?_map]
  cases hl : c.getLast? with
  | none => rfl
  | some u =>
    simp only [Option.map_some, Option.bind_some]
    exact ((SV.lin?_spec (hc u (List.mem_of_getLast? hl))).1).symm

theorem totalS_foldl : ∀ (C : List (List SV)) (acc : Lin), acc.WF →
    (C.foldl (fun acc c => acc.add ((lastLin c).getD (Lin.const 0))) acc).toAffine =
      acc.toAffine + (C.map fun c => ((lastLin c).map Lin.toAffine).getD 0).sum ∧
    (C.foldl (fun acc c => acc.add ((lastLin c).getD (Lin.const 0))) acc).WF
  | [], acc, h => ⟨by simp, h⟩
  | c :: C, acc, h => by
    obtain ⟨h1, h2⟩ := Lin.add_spec (b := (lastLin c).getD (Lin.const 0)) h
    obtain ⟨k1, k2⟩ := totalS_foldl C _ h2
    refine ⟨?_, k2⟩
    have hc : ((lastLin c).getD (Lin.const 0)).toAffine = ((lastLin c).map Lin.toAffine).getD 0 := by
      cases lastLin c <;> rfl
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [k1, h1, hc, add_assoc]

theorem totalS_spec (C : List (List SV)) :
    (totalS C).toAffine = (C.map fun c => ((lastLin c).map Lin.toAffine).getD 0).sum ∧ (totalS C).WF := by
  obtain ⟨h1, h2⟩ := totalS_foldl C (Lin.const 0) (Lin.WF.const 0)
  refine ⟨?_, h2⟩
  rw [totalS, h1, Lin.toAffine_const, Prod.mk_zero_zero, zero_add]

theorem finsum_imgS {C : List (List SV)} (hw : ∀ c ∈ C, ∀ v ∈ c, v.WF) (hn : (C.map (List.map SV.toSym)).Nodup) :
    ∑ᶠ c ∈ imgS C, (contributionValue c).getD 0 = (totalS C).toAffine := by
  classical
  rw [imgS_eq, finsum_mem_coe_finset, List.sum_toFinset _ hn, (totalS_spec C).1, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  simp only [Function.comp, contributionValue_toSym (hw c hc)]

theorem symbolic_imgS (C : List (List SV)) : Symbolic (imgS C) ↔ symbolicC C = true := by
  simp only [Symbolic, imgS, symbolicC, List.any_eq_true]
  constructor
  · rintro ⟨c, ⟨l, hl, rfl⟩, w, hw⟩
    rw [List.getLast?_map] at hw
    refine ⟨l, hl, ?_⟩
    cases hg : l.getLast? with
    | none => simp [hg] at hw
    | some u =>
      simp only [hg, Option.map_some, Option.some.injEq] at hw
      cases u with
      | data v => simp [SV.toSym] at hw
      | lin q => rfl
  · rintro ⟨l, hl, h⟩
    cases hg : l.getLast? with
    | none => simp [hg] at h
    | some u =>
      cases u with
      | data v => simp [hg] at h
      | lin q => exact ⟨_, ⟨l, hl, rfl⟩, q.toAffine, by rw [List.getLast?_map, hg]; rfl⟩

theorem numericS_iff (a : Agg) {C : List (List SV)} (hw : ∀ c ∈ C, ∀ v ∈ c, v.WF) :
    (a.kind.numeric = true → ∀ c ∈ imgS C, (contributionValue c).isSome) ↔
      (!a.kind.numeric || C.all fun c => (lastLin c).isSome) = true := by
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · intro h
    by_cases hk : a.kind.numeric = true
    · refine .inr fun l hl => ?_
      have := h hk _ ⟨l, hl, rfl⟩
      rw [contributionValue_toSym (hw l hl)] at this; simpa using this
    · exact .inl (by simpa using hk)
  · rintro (hk | h) hk' c ⟨l, hl, rfl⟩
    · rw [hk] at hk'; cases hk'
    · rw [contributionValue_toSym (hw l hl)]; simpa using h l hl

/-! ### Statistics: contributions that are all data -/

theorem datas_eq_some {c : List SV} {l : List Value} : datas c = some l ↔ c = l.map SV.data := by
  induction c generalizing l with
  | nil => cases l <;> simp [datas]
  | cons u c ih =>
    cases u with
    | lin q => cases l <;> simp [datas]
    | data v =>
      cases l with
      | nil => simp [datas]
      | cons w l =>
        simp only [datas, Option.map_eq_some_iff, List.map_cons, List.cons.injEq, SV.data.injEq]
        constructor
        · rintro ⟨a, ha, rfl, rfl⟩; exact ⟨rfl, ih.mp ha⟩
        · rintro ⟨rfl, hc⟩; exact ⟨l, ih.mpr hc, rfl, rfl⟩

theorem datasAll_eq_some {C : List (List SV)} {L : List (List Value)} :
    datasAll C = some L ↔ C = L.map (List.map SV.data) := by
  induction C generalizing L with
  | nil => cases L <;> simp [datasAll]
  | cons c C ih =>
    cases hd : datas c with
    | none =>
      simp only [datasAll, hd]
      refine ⟨fun h => (by cases h), fun h => ?_⟩
      cases L with
      | nil => cases h
      | cons l L =>
        simp only [List.map_cons, List.cons.injEq] at h
        rw [datas_eq_some.mpr h.1] at hd; cases hd
    | some l' =>
      cases hD : datasAll C with
      | none =>
        simp only [datasAll, hd, hD]
        refine ⟨fun h => (by cases h), fun h => ?_⟩
        cases L with
        | nil => cases h
        | cons l L =>
          simp only [List.map_cons, List.cons.injEq] at h
          rw [ih.mpr h.2] at hD; cases hD
      | some L' =>
        simp only [datasAll, hd, hD, Option.some.injEq]
        constructor
        · rintro rfl
          simp only [List.map_cons, List.cons.injEq]
          exact ⟨datas_eq_some.mp hd, ih.mp hD⟩
        · intro h
          cases L with
          | nil => cases h
          | cons l L =>
            simp only [List.map_cons, List.cons.injEq] at h
            rw [datas_eq_some.mpr h.1] at hd
            rw [ih.mpr h.2] at hD
            cases hd; cases hD; rfl

theorem imgS_datas (L : List (List Value)) : imgS (L.map (List.map SV.data)) = img L := by
  ext c
  simp only [imgS, img, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    exact ⟨l, hl, by rw [List.map_map]; rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨_, ⟨l, hl, rfl⟩, by rw [List.map_map]; rfl⟩

theorem nodup_of_datas {L : List (List Value)}
    (hn : ((L.map (List.map SV.data)).map (List.map SV.toSym)).Nodup) : L.Nodup := by
  rw [List.map_map] at hn; exact hn.of_map _

theorem eq_map_data_of_toSym : ∀ {c : List SV} {l : List Value}, c.map SV.toSym = l.map SymVal.data →
    c = l.map SV.data
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | u :: c, v :: l, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨SV.toSym_eq_data.mp h.1, eq_map_data_of_toSym h.2⟩

/-- Contributions whose set is a set of data tuples are data. -/
theorem exists_datas : ∀ {C : List (List SV)}, (∀ c ∈ C, ∃ l : List Value, c = l.map SV.data) →
    ∃ L : List (List Value), C = L.map (List.map SV.data)
  | [], _ => ⟨[], rfl⟩
  | c :: C, h => by
    obtain ⟨l, rfl⟩ := h c (List.mem_cons_self ..)
    obtain ⟨L, rfl⟩ := exists_datas (C := C) fun d hd => h d (List.mem_cons_of_mem _ hd)
    exact ⟨l :: L, rfl⟩

theorem datas_of_imgS {C : List (List SV)} {L' : List (List Value)} (h : imgS C = img L') :
    ∃ L : List (List Value), C = L.map (List.map SV.data) :=
  exists_datas fun c hc => by
    have : c.map SV.toSym ∈ img L' := h ▸ (⟨c, hc, rfl⟩ : c.map SV.toSym ∈ imgS C)
    obtain ⟨l, -, hl⟩ := this
    exact ⟨l, eq_map_data_of_toSym hl⟩

theorem statRelS_iff (st : Stat) {C : List (List SV)} (hn : (C.map (List.map SV.toSym)).Nodup) (s : SV) :
    (match datasAll C, s with
      | some L, .data v => statRelD st L v
      | _, _ => false) = true ↔ StatRel st (imgS C) s.toSym := by
  constructor
  · intro h
    cases hD : datasAll C with
    | none => simp [hD] at h
    | some L =>
      cases s with
      | lin q => simp [hD] at h
      | data v =>
        simp only [hD] at h
        have hC := datasAll_eq_some.mp hD
        subst hC
        exact ⟨L, nodup_of_datas hn, imgS_datas L, v, rfl, h⟩
  · rintro ⟨L', hL', himg, v, hv, hrel⟩
    obtain ⟨L, rfl⟩ := datas_of_imgS (L' := L') himg
    have hsv : s = .data v := SV.toSym_eq_data.mp hv
    subst hsv
    have hp : L.Perm L' := perm_of_img_eq (nodup_of_datas hn) hL' (by rw [← imgS_datas]; exact himg)
    simp only [datasAll_eq_some.mpr rfl]
    rw [statRelD_perm st hp]; exact hrel

theorem Lin.toAffine_fst (q : Lin) : q.toAffine.1 = q.c := rfl

theorem any_beq_iff {β : Type} {o : Option β} {g : β → Value} {s : SV} :
    (∃ b, o = some b ∧ s = .data (g b)) ↔ o.any (fun b => s == SV.data (g b)) = true := by
  cases o <;> simp [beq_data_iff]

theorem totalIsS_iff (ty : AggTy) (C : List (List SV)) {q : Lin} (hq : q.WF) {s : SV} (hs : s.WF) :
    TotalIsC ty (imgS C) q.toAffine s.toSym ↔ totalIsS ty (symbolicC C) q s = true := by
  have hlin : (s == SV.lin q) = true ↔ s.toSym = .affine q.toAffine := SV.beq_iff hs hq
  unfold TotalIsC totalIsS
  rw [symbolic_imgS]
  cases hsym : symbolicC C
  · simp only [Bool.false_eq_true, false_implies, not_false_eq_true, forall_const, true_and]
    cases ty with
    | symbolic => simp only [TotalIs]; exact hlin.symm
    | data t =>
      cases t <;> simp [TotalIs, Lin.toAffine_fst, ← Lin.isConst_iff hq, SV.toSym_eq_data,
        floatInRange_iff, and_assoc]
      all_goals (intro _ _; exact any_beq_iff (g := fun x => _))
  · simp only [forall_const, not_true_eq_false, false_implies, and_true, ↓reduceIte]
    exact hlin.symm

theorem aggRelS_iff {a : Agg} {C : List (List SV)} (hw : ∀ c ∈ C, ∀ v ∈ c, v.WF)
    (hn : (C.map (List.map SV.toSym)).Nodup) {s : SV} (hs : s.WF) :
    aggRelS a C s = true ↔ AggRel a (imgS C) s.toSym := by
  have hT := totalS_spec C
  unfold AggRel aggRelS
  rw [numericS_iff a hw]
  simp only [imgS_finite, true_and, Bool.and_eq_true]
  apply and_congr_right; intro _
  cases hk : a.kind <;> simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
  · rw [finsum_imgS hw hn, totalIsS_iff _ _ hT.2 hs]
  · rw [imgS_ncard hn, beq_data_iff, SV.toSym_eq_data]
  · cases s with
    | lin l => simp [Extremum, SV.toSym]
    | data v =>
      simp only [Extremum, SV.toSym, SymVal.data.injEq, exists_eq_left', Bool.and_eq_true, List.any_eq_true,
        List.all_eq_true]
      apply and_congr
      · constructor
        · rintro ⟨l, hl, h⟩
          refine ⟨_, ⟨l, hl, rfl⟩, ?_⟩
          rw [List.getLast?_map]
          cases hg : l.getLast? with
          | none => simp [hg] at h
          | some u =>
            cases u with
            | data w => simp only [hg, beq_iff_eq] at h; simp [h, SV.toSym]
            | lin q => simp [hg] at h
        · rintro ⟨c, ⟨l, hl, rfl⟩, h⟩
          refine ⟨l, hl, ?_⟩
          rw [List.getLast?_map] at h
          cases hg : l.getLast? with
          | none => simp [hg] at h
          | some u =>
            cases u with
            | data w => simp only [hg, Option.map_some, Option.some.injEq, SV.toSym, SymVal.data.injEq] at h; simp [h]
            | lin q => simp [hg, SV.toSym] at h
      · constructor
        · rintro h c ⟨l, hl, rfl⟩
          have := h l hl
          rw [List.getLast?_map]
          cases hg : l.getLast? with
          | none => simp [hg] at this
          | some u =>
            cases u with
            | data w => simp only [hg] at this; exact ⟨w, by simp [SV.toSym], by simpa using this⟩
            | lin q => simp [hg] at this
        · rintro h l hl
          obtain ⟨w, hw, hc⟩ := h _ ⟨l, hl, rfl⟩
          rw [List.getLast?_map] at hw
          cases hg : l.getLast? with
          | none => simp [hg] at hw
          | some u =>
            cases u with
            | data w' =>
              simp only [hg, Option.map_some, Option.some.injEq, SV.toSym, SymVal.data.injEq] at hw
              subst hw; simpa using hc
            | lin q => simp [hg, SV.toSym] at hw
  · cases s with
    | lin l => simp [Extremum, SV.toSym]
    | data v =>
      simp only [Extremum, SV.toSym, SymVal.data.injEq, exists_eq_left', Bool.and_eq_true, List.any_eq_true,
        List.all_eq_true]
      apply and_congr
      · constructor
        · rintro ⟨l, hl, h⟩
          refine ⟨_, ⟨l, hl, rfl⟩, ?_⟩
          rw [List.getLast?_map]
          cases hg : l.getLast? with
          | none => simp [hg] at h
          | some u =>
            cases u with
            | data w => simp only [hg, beq_iff_eq] at h; simp [h, SV.toSym]
            | lin q => simp [hg] at h
        · rintro ⟨c, ⟨l, hl, rfl⟩, h⟩
          refine ⟨l, hl, ?_⟩
          rw [List.getLast?_map] at h
          cases hg : l.getLast? with
          | none => simp [hg] at h
          | some u =>
            cases u with
            | data w => simp only [hg, Option.map_some, Option.some.injEq, SV.toSym, SymVal.data.injEq] at h; simp [h]
            | lin q => simp [hg, SV.toSym] at h
      · constructor
        · rintro h c ⟨l, hl, rfl⟩
          have := h l hl
          rw [List.getLast?_map]
          cases hg : l.getLast? with
          | none => simp [hg] at this
          | some u =>
            cases u with
            | data w => simp only [hg] at this; exact ⟨w, by simp [SV.toSym], by simpa using this⟩
            | lin q => simp [hg] at this
        · rintro h l hl
          obtain ⟨w, hw, hc⟩ := h _ ⟨l, hl, rfl⟩
          rw [List.getLast?_map] at hw
          cases hg : l.getLast? with
          | none => simp [hg] at hw
          | some u =>
            cases u with
            | data w' =>
              simp only [hg, Option.map_some, Option.some.injEq, SV.toSym, SymVal.data.injEq] at hw
              subst hw; simpa using hc
            | lin q => simp [hg, SV.toSym] at hw
  · rw [finsum_imgS hw hn, imgS_ncard hn, imgS_nonempty]
    have hsm := Lin.smul_spec (1 / (C.length : Rat)) hT.2
    have he : ((C.length : ℚ)⁻¹ • (totalS C).toAffine) = ((totalS C).smul (1 / (C.length : Rat))).toAffine := by
      rw [hsm.1, one_div]
    rw [he, totalIsS_iff _ _ hsm.2 hs, Bool.and_eq_true, Bool.not_eq_true']
    have hC : C.isEmpty = false ↔ C ≠ [] := by cases C <;> simp
    rw [hC]
  · exact statRelS_iff _ hn s

/-- Every value an aggregate takes is among its candidates. -/
theorem mem_totalCands {ty : AggTy} {C : List (List SV)} {q : Lin} (hq : q.WF) {v : SymVal}
    (h : TotalIsC ty (imgS C) q.toAffine v) : ∃ w ∈ totalCands ty (symbolicC C) q, w.WF ∧ w.toSym = v := by
  unfold totalCands
  cases hsym : symbolicC C
  · have h2 := h.2 (fun h' => by rw [symbolic_imgS, hsym] at h'; cases h')
    cases ty with
    | symbolic =>
      simp only [TotalIs] at h2
      simp only [Bool.false_or, beq_self_eq_true, ↓reduceIte, List.mem_singleton, exists_eq_left]
      exact ⟨hq, h2.symm⟩
    | data t =>
      cases t with simp only [TotalIs] at h2
      | int t =>
        obtain ⟨h0, hden, v', hv', rfl⟩ := h2
        have hc : q.isConst = true := (Lin.isConst_iff hq).mpr h0
        refine ⟨.data v', ?_, trivial, rfl⟩
        simp [hc, show q.c.den = 1 from hden, show checkInt t q.c.num = some v' from hv']
      | float t =>
        obtain ⟨h0, hr, b, hb, rfl⟩ := h2
        have hc : q.isConst = true := (Lin.isConst_iff hq).mpr h0
        refine ⟨.data (.float t b), ?_, trivial, rfl⟩
        simp [hc, (floatInRange_iff t q.c).mpr hr, show nearestBits t q.c = some b from hb]
  · simp only [Bool.true_or, ↓reduceIte, List.mem_singleton, exists_eq_left]
    exact ⟨hq, (h.1 ((symbolic_imgS C).mpr hsym)).symm⟩

theorem mem_aggCandS {a : Agg} {C : List (List SV)} (hw : ∀ c ∈ C, ∀ v ∈ c, v.WF)
    (hn : (C.map (List.map SV.toSym)).Nodup) {v : SymVal} (h : AggRel a (imgS C) v) :
    ∃ w ∈ aggCandS a C, w.WF ∧ w.toSym = v := by
  obtain ⟨-, -, hk⟩ := h
  have hT := totalS_spec C
  simp only [aggCandS, List.mem_append]
  cases hk' : a.kind <;> rw [hk'] at hk <;> simp only at hk
  · rw [finsum_imgS hw hn] at hk
    obtain ⟨w, h1, h2, h3⟩ := mem_totalCands hT.2 hk
    exact ⟨w, .inl (.inl (.inl (.inr h1))), h2, h3⟩
  · rw [imgS_ncard hn] at hk; subst hk
    exact ⟨_, .inl (.inl (.inl (.inl (List.mem_singleton_self _)))), trivial, rfl⟩
  ·
    obtain ⟨w, rfl, ⟨c, ⟨l, hl, rfl⟩, hc⟩, -⟩ := hk
    rw [List.getLast?_map] at hc
    cases hg : l.getLast? with
    | none => simp [hg] at hc
    | some u =>
      simp only [hg, Option.map_some, Option.some.injEq, SV.toSym_eq_data] at hc
      subst hc
      exact ⟨.data w, .inl (.inr (List.mem_filterMap.mpr ⟨l, hl, hg⟩)), trivial, rfl⟩
  ·
    obtain ⟨w, rfl, ⟨c, ⟨l, hl, rfl⟩, hc⟩, -⟩ := hk
    rw [List.getLast?_map] at hc
    cases hg : l.getLast? with
    | none => simp [hg] at hc
    | some u =>
      simp only [hg, Option.map_some, Option.some.injEq, SV.toSym_eq_data] at hc
      subst hc
      exact ⟨.data w, .inl (.inr (List.mem_filterMap.mpr ⟨l, hl, hg⟩)), trivial, rfl⟩
  · obtain ⟨hne, hk⟩ := hk
    rw [finsum_imgS hw hn, imgS_ncard hn] at hk
    have hsm := Lin.smul_spec (1 / (C.length : Rat)) hT.2
    rw [show ((C.length : ℚ)⁻¹ • (totalS C).toAffine) = ((totalS C).smul (1 / (C.length : Rat))).toAffine by
      rw [hsm.1, one_div]] at hk
    obtain ⟨w, h1, h2, h3⟩ := mem_totalCands hsm.2 hk
    have hCne : C.isEmpty = false := by
      have := imgS_nonempty.mp hne; cases C <;> simp_all
    refine ⟨w, .inl (.inl (.inr ?_)), h2, h3⟩
    simp only [hCne, Bool.false_eq_true, ↓reduceIte]; exact h1
  · rename_i st
    obtain ⟨L', hL', himg, w, rfl, hrel⟩ := hk
    obtain ⟨L, rfl⟩ := datas_of_imgS (L' := L') himg
    have hp : L.Perm L' := perm_of_img_eq (nodup_of_datas hn) hL' (by rw [← imgS_datas]; exact himg)
    rw [← statRelD_perm st hp] at hrel
    refine ⟨.data w, .inr ?_, trivial, rfl⟩
    unfold statCandS
    rw [hk', datasAll_eq_some.mpr rfl]
    refine List.mem_map.mpr ⟨w, List.mem_append.mpr ?_, rfl⟩
    cases st with
    | argmin => exact .inr (argRelD_mem (by simpa [statRelD] using hrel))
    | argmax => exact .inr (argRelD_mem (by simpa [statRelD] using hrel))
    | quantile p => exact .inl (by simp [statValueD_of_statRelD (by simp) (by simp) hrel])
    | stddev => exact .inl (by simp [statValueD_of_statRelD (by simp) (by simp) hrel])
    | stringAgg sep => exact .inl (by simp [statValueD_of_statRelD (by simp) (by simp) hrel])

theorem uniqBy_pairwise {α : Type} {eq : α → α → Bool} : ∀ l : List α, (uniqBy eq l).Pairwise fun a b => eq a b = false
  | [] => List.Pairwise.nil
  | a :: l => by
    simp only [uniqBy]
    split
    · exact uniqBy_pairwise l
    · next h =>
      refine List.Pairwise.cons (fun b hb => ?_) (uniqBy_pairwise l)
      simp only [List.any_eq_true, not_exists, not_and, Bool.not_eq_true] at h
      exact h b hb

theorem nodup_contribS {defs : List SEnv} {a : Agg} (hw : ∀ l ∈ contribS defs a, ∀ v ∈ l, v.WF) :
    ((contribS defs a).map (List.map SV.toSym)).Nodup := by
  have hp := uniqBy_pairwise (eq := fun c d : List SV => c == d) (defs.filterMap fun ν' => a.args.mapM (evalTermS ν'))
  unfold List.Nodup
  rw [List.pairwise_map]
  refine hp.imp_of_mem fun ha hb hab he => ?_
  have := (SV.list_beq_iff (hw _ ha) (hw _ hb)).mpr he
  rw [hab] at this; cases this

/-! ## Aggregates -/

theorem contributions_eq {T : STables} {locals : List Var} {body : Formula} {a : Agg}
    (hC : CorrectY σ T body) (hl : LimitedY σ T body)
    (hord : limitedInOrder body (order locals body) = true) (hperm : (order locals body).Perm locals)
    {ν : SEnv} {μ : Env} (hν : ν.WF) (hs : Sub ν μ) (hout : ∀ z ∈ outer locals body a, (ν z).isSome)
    {members : List SEnv} (hm : sassign T (order locals body) body (unbind ν locals) = .ok members)
    {truth : List Bool} (ht : ∀ p ∈ members.zip truth, ∃ d, dnf T body p.1 = .ok d ∧ constTruth d = .ok p.2)
    (hcov : ∀ ε ∈ members, ∃ b, (ε, b) ∈ members.zip truth) :
    Mica.contributions σ (sinterp T) locals body a μ = imgS (contribS (defsOf members truth) a) ∧
      ∀ l ∈ contribS (defsOf members truth) a, ∀ v ∈ l, v.WF := by
  classical
  have hν0 : (unbind ν locals).WF := hν.unbind locals
  have hsound := sassign_sound (order locals body) (unbind ν locals) members hν0 hm
  have hunb : ∀ z, z ∉ locals → unbind ν locals z = ν z := fun z hz => by
    simp [Mica.Sym.unbind, List.contains_eq_mem, hz]
  have hdef : ∀ ε ∈ members, ∀ z ∈ groupVars body a, (ε z).isSome := by
    intro ε hε z hz
    obtain ⟨-, h2, h3⟩ := hsound ε hε
    by_cases hzl : z ∈ locals
    · exact h3 z (hperm.mem_iff.mpr hzl)
    · rw [h2 z (fun h => hzl (hperm.mem_iff.mp h)), hunb z hzl]
      exact hout z (mem_outer hz hzl)
  have htruth : ∀ ε ∈ members, ∀ b, (ε, b) ∈ members.zip truth → ∀ ρ : Env, Sub ε ρ →
      (Sat σ (sinterp T) body ρ ↔ b = true) := by
    intro ε hε b hb ρ hερ
    obtain ⟨d, hd, hct⟩ := ht _ hb
    rw [← constTruth_iff hct]
    exact (hC ε ρ (hsound ε hε).1 hερ (fun z hz => hdef ε hε z (List.mem_append_left _ hz)) d hd).symm
  have hargs : ∀ ε ∈ members, ∀ ρ : Env, Sub ε ρ →
      (a.args.mapM (evalTermS ε)).map (List.map SV.toSym) = evalTerms ρ a.args :=
    fun ε hε ρ hερ => (evalTermsS_spec (hsound ε hε).1 a.args
      (agree_of_sub hερ fun z hz => hdef ε hε z (List.mem_append_right _ hz))).1
  have hlwf : ∀ ε ∈ members, ∀ l, a.args.mapM (evalTermS ε) = some l → ∀ v ∈ l, v.WF :=
    fun ε hε l hl => evalTermsS_wf (hsound ε hε).1 (fun z hz => hdef ε hε z (List.mem_append_right _ hz)) hl
  have hwf : ∀ l ∈ contribS (defsOf members truth) a, ∀ v ∈ l, v.WF := by
    intro l hl
    obtain ⟨ε, hε, he⟩ := List.mem_filterMap.mp (uniqBy_mem hl)
    exact hlwf ε (List.of_mem_zip (mem_defsOf.mp hε)).1 l he
  refine ⟨?_, hwf⟩
  ext c; constructor
  · rintro ⟨ρ, hg, hsat, he⟩
    have hs0 : Sub (unbind ν locals) ρ := by
      intro y w hy
      by_cases hyl : y ∈ locals
      · simp [Mica.Sym.unbind, List.contains_eq_mem, hyl] at hy
      · rw [hunb y hyl] at hy; rw [hg y hyl]; exact hs y w hy
    obtain ⟨ε, hε, hερ⟩ := sassign_complete hl (order locals body) hord (unbind ν locals) ρ members hν0 hs0
      (fun z hz hzv => by
        have hzl : z ∉ locals := fun h => hzv (hperm.mem_iff.mpr h)
        rw [hunb z hzl]
        exact hout z (mem_outer (List.mem_append_left _ hz) hzl)) hm hsat
    obtain ⟨b, hb⟩ := hcov ε hε
    have hbt : b = true := (htruth ε hε b hb ρ hερ).mp hsat
    subst hbt
    have he' := hargs ε hε ρ hερ
    rw [he] at he'
    cases hm' : a.args.mapM (evalTermS ε) with
    | none => rw [hm'] at he'; cases he'
    | some l =>
      rw [hm'] at he'
      simp only [Option.map_some, Option.some.injEq] at he'
      have hl' : l ∈ (defsOf members truth).filterMap fun ν' => a.args.mapM (evalTermS ν') :=
        List.mem_filterMap.mpr ⟨ε, mem_defsOf.mpr hb, hm'⟩
      obtain ⟨l', hl'', hll⟩ := uniqBy_cover (eq := fun c d : List SV => c == d) hl'
      refine ⟨l', hl'', ?_⟩
      rcases hll with rfl | hll
      · exact he'.symm
      · rw [← he']; exact (SV.list_beq_iff (hlwf ε hε l hm') (hwf l' hl'')).mp hll
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨ε, hε, he⟩ := List.mem_filterMap.mp (uniqBy_mem hl)
    have hz := mem_defsOf.mp hε
    have hεm := (List.of_mem_zip hz).1
    let ρ : Env := fun z => if z ∈ locals then ((ε z).map SV.toSym).getD (μ z) else μ z
    have hερ : Sub ε ρ := by
      intro y w hy
      by_cases hyl : y ∈ locals
      · simp [ρ, hyl, hy]
      · simp only [ρ, hyl, ↓reduceIte]
        obtain ⟨-, h2, -⟩ := hsound ε hεm
        rw [h2 y (fun h => hyl (hperm.mem_iff.mp h)), hunb y hyl] at hy
        exact hs y w hy
    refine ⟨ρ, fun y hy => by simp [ρ, hy], (htruth ε hεm true hz ρ hερ).mpr rfl, ?_⟩
    rw [← hargs ε hεm ρ hερ, he]; rfl

theorem correctY_reduce (T : STables) {locals : List Var} {body : Formula} {aggs : List Agg}
    (hsafe : safe (.reduce locals body aggs) = true) (hC : CorrectY σ T body) (hl : LimitedY σ T body) :
    CorrectY σ T (.reduce locals body aggs) := by
  obtain ⟨-, hord, hperm, -⟩ := safe_reduce hsafe
  intro ν μ hν hsub hd d h
  simp only [dnf] at h
  obtain ⟨members, hm, h⟩ := except_bind_ok h
  obtain ⟨truth, ht, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  obtain ⟨hz1, hz2⟩ := mapM_zip ht
  have ht' : ∀ p ∈ members.zip truth, ∃ d, dnf T body p.1 = .ok d ∧ constTruth d = .ok p.2 := fun p hp => by
    obtain ⟨d, hd, hc⟩ := except_bind_ok (hz1 p hp); exact ⟨d, hd, hc⟩
  have hfree : ∀ a ∈ aggs, (∀ z ∈ outer locals body a, (ν z).isSome) ∧ (ν a.result).isSome := by
    intro a ha
    refine ⟨fun z hz => hd z ?_, hd _ ?_⟩
    · simp only [outer, List.mem_filter, decide_eq_true_eq, List.mem_append] at hz
      simp only [Formula.free, List.mem_append, List.mem_filter, List.mem_flatMap, decide_eq_true_eq]
      rcases hz.1 with hz' | hz'
      · exact .inl ⟨.inl hz', hz.2⟩
      · exact .inl ⟨.inr ⟨a, ha, List.mem_flatMap.mp hz'⟩, hz.2⟩
    · simp only [Formula.free, List.mem_append, List.mem_map]; exact .inr ⟨a, ha, rfl⟩
  have key : ∀ a ∈ aggs, ∃ s, ν a.result = some s ∧
      (aggRelS a (contribS (defsOf members truth) a) s = true ↔
        AggRel a (Mica.contributions σ (sinterp T) locals body a μ) (μ a.result)) := by
    intro a ha
    obtain ⟨hout, hres⟩ := hfree a ha
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hres
    obtain ⟨hceq, hwf⟩ := contributions_eq hC hl hord hperm hν hsub hout hm ht' hz2
    refine ⟨s, hs, ?_⟩
    rw [hceq, hsub _ s hs]
    exact aggRelS_iff hwf (nodup_contribS hwf) (hν _ s hs)
  rw [sat_reduce]
  split
  · next hall =>
    rw [List.all_eq_true] at hall
    refine ⟨fun _ a ha => ?_, fun _ => Dnf.holds_true σ⟩
    obtain ⟨s, hs, hiff⟩ := key a ha
    have := hall a ha
    simp only [hs] at this
    exact hiff.mp this
  · next hall =>
    refine ⟨fun hh => absurd hh (Dnf.holds_nil σ), fun hsat => (hall ?_).elim⟩
    rw [List.all_eq_true]
    intro a ha
    obtain ⟨s, hs, hiff⟩ := key a ha
    simp only [hs]
    exact hiff.mpr (hsat a ha)

theorem limitedY_reduce (T : STables) {locals : List Var} {body : Formula} {aggs : List Agg}
    (hsafe : safe (.reduce locals body aggs) = true) (hC : CorrectY σ T body) (hl : LimitedY σ T body) :
    LimitedY σ T (.reduce locals body aggs) := by
  obtain ⟨-, hord, hperm, -⟩ := safe_reduce hsafe
  intro x hlim ν μ hν hs hx hsrc cs hc v hsat
  simp only [limited, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
    List.any_eq_true, beq_iff_eq] at hlim
  obtain ⟨-, a, ha, rfl, hxo⟩ := hlim
  simp only [svals] at hc
  obtain ⟨members, hm, hc⟩ := except_bind_ok hc
  obtain ⟨truth, ht, hc⟩ := except_bind_ok hc
  simp only [pure, Except.pure, Except.ok.injEq] at hc; subst hc
  obtain ⟨hz1, hz2⟩ := mapM_zip ht
  have ht' : ∀ p ∈ members.zip truth, ∃ d, dnf T body p.1 = .ok d ∧ constTruth d = .ok p.2 := fun p hp => by
    obtain ⟨d, hd, hc⟩ := except_bind_ok (hz1 p hp); exact ⟨d, hd, hc⟩
  have hout : ∀ z ∈ outer locals body a, (ν z).isSome := fun z hz =>
    hsrc z (by simp only [srcVars, List.mem_flatMap]; exact ⟨a, ha, by simp [hz]⟩) (fun h => hxo (h ▸ hz))
  obtain ⟨hceq, hwf⟩ := contributions_eq hC hl hord hperm hν (hs.update_of_none hx v) hout hm ht' hz2
  have hrel := sat_reduce.mp hsat a ha
  rw [Function.update_self, hceq] at hrel
  obtain ⟨w, hw, hwwf, hwv⟩ := mem_aggCandS hwf (nodup_contribS hwf) hrel
  refine ⟨w, List.mem_append_right _ (List.mem_flatMap.mpr ⟨a, ha, ?_⟩), hwwf, hwv⟩
  simp only [↓reduceIte]; exact hw

/-! ## Safe formulas -/

theorem correct_and_limitedY (σ : Assignment) {T : STables} (hT : T.WF) :
    ∀ φ : Formula, safe φ = true → CorrectY σ T φ ∧ LimitedY σ T φ
  | .tt, _ => ⟨correctY_qf T hT trivial, fun x h => by simp [limited] at h⟩
  | .atom r args, _ => ⟨correctY_qf T hT trivial, limitedY_atom T hT r args⟩
  | .bind x e, _ => ⟨correctY_qf T hT trivial, limitedY_bind T x e⟩
  | .cmp op a b, _ => ⟨correctY_qf T hT trivial, fun x h => by simp [limited] at h⟩
  | .and φ ψ, hs => by
    simp only [safe, Bool.and_eq_true] at hs
    have h1 := correct_and_limitedY σ hT φ hs.1
    have h2 := correct_and_limitedY σ hT ψ hs.2
    exact ⟨correctY_and T h1.1 h2.1, limitedY_and T h1.2 h2.2⟩
  | .or φ ψ, hs => by
    simp only [safe, Bool.and_eq_true] at hs
    have h1 := correct_and_limitedY σ hT φ hs.1
    have h2 := correct_and_limitedY σ hT ψ hs.2
    exact ⟨correctY_or T h1.1 h2.1, limitedY_or T h1.2 h2.2⟩
  | .not φ, hs => by
    simp only [safe] at hs
    have h1 := correct_and_limitedY σ hT φ hs
    refine ⟨correctY_not T h1.1, ?_⟩
    cases φ with
    | not ψ => exact limitedY_notnot T (correct_and_limitedY σ hT ψ (by simpa [safe] using hs)).2
    | _ => intro x h; simp [limited] at h
  | .ex x φ, hs => by
    have h1 := correct_and_limitedY σ hT φ (by simp only [safe, Bool.and_eq_true] at hs; exact hs.1)
    exact ⟨correctY_ex T hs h1.1 h1.2, limitedY_ex T h1.2⟩
  | .reduce locals body aggs, hs => by
    have h1 := correct_and_limitedY σ hT body (safe_reduce hs).1
    exact ⟨correctY_reduce T hs h1.1 h1.2, limitedY_reduce T hs h1.1 h1.2⟩

/-- On a safe formula, an assignment satisfies some alternative of `dnf`
exactly when it satisfies the formula, at every total valuation of which the
evaluator's valuation is part, if the latter binds the free variables. -/
theorem dnf_correct (σ : Assignment) {T : STables} (hT : T.WF) {φ : Formula} (hs : safe φ = true)
    {ν : SEnv} {μ : Env} (hν : ν.WF) (hsub : Sub ν μ) (hd : ∀ z ∈ φ.free, (ν z).isSome)
    {d : Dnf} (h : dnf T φ ν = .ok d) : Dnf.holds σ d ↔ Sat σ (sinterp T) φ μ :=
  (correct_and_limitedY σ hT φ hs).1 ν μ hν hsub hd d h

/-- The alternatives the oracle emits for an instance of a safe requirement
body are the body, under every assignment; `[]` (a false instance) is false
under every assignment. -/
theorem alternatives_correct (σ : Assignment) {T : STables} (hT : T.WF) {φ : Formula} (hs : safe φ = true)
    {ν : SEnv} {μ : Env} (hν : ν.WF) (hsub : Sub ν μ) (hd : ∀ z ∈ φ.free, (ν z).isSome)
    {d : Dnf} (h : dnf T φ ν = .ok d) {d' : Dnf} (hc : normalize d = .ok d') :
    Dnf.holds σ d' ↔ Sat σ (sinterp T) φ μ :=
  (normalize_spec σ hc).trans (dnf_correct σ hT hs hν hsub hd h)

/-- What emitted rows `o` mean for a proposition `P`: `some rs` holds exactly
when `P` does; `none` (a false instance) means `P` is false. -/
def RowsMean (σ : Assignment) (o : Option (List Row)) (P : Prop) : Prop :=
  match o with
  | some rs => (∀ r ∈ rs, r.holds σ) ↔ P
  | none => ¬ P

/-- The rows the oracle emits for an instance of a safe body are the body,
under every assignment; a false instance (`none`) is false under every
assignment. -/
theorem instance_correct (σ : Assignment) {T : STables} (hT : T.WF) {φ : Formula} (hs : safe φ = true)
    {ν : SEnv} {μ : Env} (hν : ν.WF) (hsub : Sub ν μ) (hd : ∀ z ∈ φ.free, (ν z).isSome)
    {d : Dnf} (h : dnf T φ ν = .ok d) {rows : Option (List Row)} (hc : conjunction d = .ok rows) :
    RowsMean σ rows (Sat σ (sinterp T) φ μ) := by
  have hspec := conjunction_spec σ hc
  have hq := dnf_correct σ hT hs hν hsub hd h
  cases rows with
  | some rs => exact hspec.trans hq
  | none =>
    intro hsat
    have hh := hq.mpr hsat
    simp only at hspec
    rw [hspec] at hh
    exact Dnf.holds_nil σ hh

end

end Mica.Sym
