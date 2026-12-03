import Mica.Program

/-!
# Metatheory

* `sat_dom`, `sat_instDom`: a `var` body implies its instance domain. A
  requirement states its domain; its instances do not depend on the
  decisions (`Mica.Sym.requirement_instances_indep`); a check reads no decision.
* `sat_congr_of_free`, `sat_mono`: satisfaction depends only on the relations
  a formula calls, monotonically where they occur positively.
* `closeOver_fixpoint`, `closeOver_least`: for a stratum whose relations
  occur only positively in its own rules, `closeOver` is the least fixpoint of
  the derivation step: the stratified semantics is the standard one.
-/

namespace Mica

noncomputable section

variable {σ : Assignment}

/-! ## Instance domains -/

/-- A formula implies its existential closure over any variables. -/
theorem sat_exs_self {I : Interp} {φ : Formula} : ∀ (xs : List Var) {ν : Env},
    Sat σ I φ ν → Sat σ I (Formula.exs xs φ) ν
  | [], _, h => h
  | x :: xs, ν, h => ⟨ν x, by rw [Function.update_eq_self]; exact sat_exs_self xs h⟩

theorem sat_dom {varKeys : Rel → Option Nat} {data : Rel → Prop} [DecidablePred data] {keys : List Var}
    {I : Interp} : ∀ {φ δ : Formula} {ν : Env}, φ.dom varKeys data keys = some δ → Sat σ I φ ν → Sat σ I δ ν
  | .tt, δ, ν, h, _ => by simp [Formula.dom] at h; subst h; trivial
  | .atom r args, δ, ν, h, hs => by
    unfold Formula.dom at h
    split at h
    · cases h; exact hs
    · split at h <;> cases h
      · exact sat_exs_self _ hs
      · trivial
  | .bind x e, δ, ν, h, hs => by
    unfold Formula.dom at h; split at h <;> (cases h; first | exact hs | trivial)
  | .cmp op a b, δ, ν, h, hs => by
    unfold Formula.dom at h; split at h <;> (cases h; first | exact hs | trivial)
  | .and φ ψ, δ, ν, h, hs => by
    simp only [Formula.dom, Option.bind_eq_bind] at h
    cases hφ : φ.dom varKeys data keys <;> cases hψ : ψ.dom varKeys data keys <;> simp_all
    subst h
    exact ⟨sat_dom hφ hs.1, sat_dom hψ hs.2⟩
  | .or φ ψ, δ, ν, h, hs => by
    unfold Formula.dom at h
    split at h
    · cases h; exact hs
    · split at h
      · cases h; trivial
      · cases h
  | .not φ, δ, ν, h, hs => by
    unfold Formula.dom at h; split at h <;> (cases h; first | exact hs | trivial)
  | .ex x φ, δ, ν, h, hs => by
    simp only [Formula.dom] at h
    cases hφ : φ.dom varKeys data keys <;> simp_all
    subst h
    obtain ⟨v, hv⟩ := hs
    exact ⟨v, sat_dom hφ hv⟩
  | .reduce .., δ, ν, h, hs => by
    unfold Formula.dom at h; split at h <;> (cases h; first | exact hs | trivial)

/-- A body implies its declaration's instance domain. -/
theorem sat_instDom {varKeys : Rel → Option Nat} {data : Rel → Prop} [DecidablePred data] {keys : List Var}
    {I : Interp} {φ δ : Formula} {ν : Env} (h : φ.instDom varKeys data keys = some δ) (hs : Sat σ I φ ν) :
    Sat σ I δ ν :=
  let ⟨_, h⟩ := instDom_spec h; sat_dom h hs

/-- A term over data values evaluates to data, if at all. -/
theorem evalTerm_data {ν : Env} : ∀ (t : Term), (∀ x ∈ t.vars, ∃ v, ν x = .data v) →
    evalTerm ν t = none ∨ ∃ d, evalTerm ν t = some (.data d)
  | .var x, h => by obtain ⟨v, hv⟩ := h x (by simp [Term.vars]); exact .inr ⟨v, by simp [evalTerm, hv]⟩
  | .const v, _ => .inr ⟨v, rfl⟩
  | .bin op a b, h => by
    have ha := evalTerm_data a fun x hx => h x (by simp [Term.vars, hx])
    have hb := evalTerm_data b fun x hx => h x (by simp [Term.vars, hx])
    rcases ha with ha | ⟨u, ha⟩
    · left; simp [evalTerm, ha]
    rcases hb with hb | ⟨w, hb⟩
    · left; simp [evalTerm, ha, hb]
    rcases Option.eq_none_or_eq_some (binop op u w) with h' | ⟨d, h'⟩ <;> simp [evalTerm, ha, hb, symBin, h']
  | .app f a, h => by
    rcases evalTerm_data a (fun x hx => h x (by simpa [Term.vars] using hx)) with ha | ⟨u, ha⟩
    · left; simp [evalTerm, ha]
    rcases Option.eq_none_or_eq_some (fn f u) with h' | ⟨d, h'⟩ <;> simp [evalTerm, ha, h']
  | .test t a b, h => by
    have ha := evalTerm_data a fun x hx => h x (by simp [Term.vars, hx])
    have hb := evalTerm_data b fun x hx => h x (by simp [Term.vars, hx])
    rcases ha with ha | ⟨u, ha⟩
    · left; simp [evalTerm, ha]
    rcases hb with hb | ⟨w, hb⟩
    · left; simp [evalTerm, ha, hb]
    rcases Option.eq_none_or_eq_some (strTest t u w) with h' | ⟨d, h'⟩ <;> simp [evalTerm, ha, hb, h']

/-- A combination of comparisons whose variables hold data does not depend
on the assignment or the interpretation. -/
theorem sat_pureCmp_indep {σ' : Assignment} {I J : Interp} :
    ∀ {φ : Formula}, φ.pureCmp = true → ∀ ν : Env, (∀ x ∈ φ.free, ∃ v, ν x = .data v) →
      (Sat σ I φ ν ↔ Sat σ' J φ ν)
  | .cmp op a b, _, ν, hν => by
    have hd : ∀ t : Term, (∀ x ∈ t.vars, ∃ v, ν x = .data v) → evalTerm ν t = none ∨ ∃ d, evalTerm ν t = some (.data d) :=
      fun t ht => evalTerm_data t ht
    rcases hd a (fun x hx => hν x (by simp [Formula.free, hx])) with ha | ⟨u, ha⟩
    · simp [Sat, ha]
    · rcases hd b (fun x hx => hν x (by simp [Formula.free, hx])) with hb | ⟨w, hb⟩
      · simp [Sat, hb]
      · simp [Sat, ha, hb, symCompare]
  | .and φ ψ, h, ν, hν => by
    simp only [Formula.pureCmp, Bool.and_eq_true] at h
    simp only [Sat]
    exact and_congr (sat_pureCmp_indep h.1 ν fun x hx => hν x (by simp [Formula.free, hx]))
      (sat_pureCmp_indep h.2 ν fun x hx => hν x (by simp [Formula.free, hx]))
  | .or φ ψ, h, ν, hν => by
    simp only [Formula.pureCmp, Bool.and_eq_true] at h
    simp only [Sat]
    exact or_congr (sat_pureCmp_indep h.1 ν fun x hx => hν x (by simp [Formula.free, hx]))
      (sat_pureCmp_indep h.2 ν fun x hx => hν x (by simp [Formula.free, hx]))
  | .not φ, h, ν, hν => by
    simp only [Formula.pureCmp] at h
    simp only [Sat]
    exact not_congr (sat_pureCmp_indep h ν fun x hx => hν x (by simpa [Formula.free] using hx))
  | .tt, h, _, _ | .atom .., h, _, _ | .bind .., h, _, _ | .ex .., h, _, _ | .reduce .., h, _, _ => by
    simp [Formula.pureCmp] at h

/-! ## Relevance and monotonicity -/

/-- `φ` calls no relation of `R`. -/
def Formula.Free (R : Set Rel) (φ : Formula) : Prop := ∀ r ∈ φ.rels, r ∉ R

/-- Relations of `R` occur in `φ` only positively: not under `not` and not
inside an aggregate. -/
def Formula.PosIn (R : Set Rel) : Formula → Prop
  | .tt | .atom .. | .bind .. | .cmp .. => True
  | .and φ ψ | .or φ ψ => φ.PosIn R ∧ ψ.PosIn R
  | .ex _ φ => φ.PosIn R
  | .not φ | .reduce _ φ _ => φ.Free R

theorem sat_congr_of_free {R : Set Rel} {I J : Interp} (agree : ∀ r ∉ R, I r = J r) :
    ∀ {φ : Formula} {ν : Env}, φ.Free R → (Sat σ I φ ν ↔ Sat σ J φ ν)
  | .tt, _, _ => Iff.rfl
  | .atom r args, ν, hf => by
    simp only [Sat]; rw [agree r (hf r (by simp [Formula.rels]))]
  | .bind .., _, _ => Iff.rfl
  | .cmp .., _, _ => Iff.rfl
  | .and φ ψ, ν, hf => by
    have h1 := sat_congr_of_free agree (φ := φ) (ν := ν) fun r hr => hf r (by simp [Formula.rels, hr])
    have h2 := sat_congr_of_free agree (φ := ψ) (ν := ν) fun r hr => hf r (by simp [Formula.rels, hr])
    simp only [Sat]; rw [h1, h2]
  | .or φ ψ, ν, hf => by
    have h1 := sat_congr_of_free agree (φ := φ) (ν := ν) fun r hr => hf r (by simp [Formula.rels, hr])
    have h2 := sat_congr_of_free agree (φ := ψ) (ν := ν) fun r hr => hf r (by simp [Formula.rels, hr])
    simp only [Sat]; rw [h1, h2]
  | .not φ, ν, hf => by
    have h := sat_congr_of_free agree (φ := φ) (ν := ν) fun r hr => hf r (by simpa [Formula.rels] using hr)
    simp only [Sat]; rw [h]
  | .ex x φ, ν, hf => by
    simp only [Sat]
    exact exists_congr fun v =>
      sat_congr_of_free agree (φ := φ) (ν := Function.update ν x v) fun r hr => hf r (by simpa [Formula.rels] using hr)
  | .reduce locals body aggs, ν, hf => by
    have hb : ∀ ν', Sat σ I body ν' ↔ Sat σ J body ν' := fun ν' =>
      sat_congr_of_free agree (φ := body) (ν := ν') fun r hr => hf r (by simpa [Formula.rels] using hr)
    have hc : ∀ a, contributions σ I locals body a ν = contributions σ J locals body a ν := by
      intro a; ext c; simp only [contributions, Set.mem_ofPred_eq, hb]
    simp only [sat_reduce, hc]

theorem sat_mono {R : Set Rel} {I J : Interp} (le : I ≤ J) (agree : ∀ r ∉ R, I r = J r) :
    ∀ {φ : Formula} {ν : Env}, φ.PosIn R → Sat σ I φ ν → Sat σ J φ ν
  | .tt, _, _, h => h
  | .atom r _, _, _, h => le r h
  | .bind .., _, _, h => h
  | .cmp .., _, _, h => h
  | .and φ ψ, _, hp, h => ⟨sat_mono le agree hp.1 h.1, sat_mono le agree hp.2 h.2⟩
  | .or φ ψ, _, hp, h => h.elim (fun h => .inl (sat_mono le agree hp.1 h)) (fun h => .inr (sat_mono le agree hp.2 h))
  | .not φ, ν, hp, h => by
    have := sat_congr_of_free agree (σ := σ) (φ := φ) (ν := ν) hp
    simp only [Sat] at h ⊢; rwa [← this]
  | .ex x φ, _, hp, h => by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, sat_mono le agree hp hv⟩
  | .reduce locals body aggs, ν, hp, h => by
    have := sat_congr_of_free agree (σ := σ) (φ := .reduce locals body aggs) (ν := ν)
      (by have hb : body.Free R := hp; simpa [Formula.Free, Formula.rels] using hb)
    exact this.mp h

/-! ## Strata -/

/-- The rules of `P` for relations in `R` use `R` only positively, and the
instance domains of their decision declarations do not use `R` at all. -/
def Program.PositiveStratum (P : Program) (R : Set Rel) : Prop :=
  (∀ r ps body, .defn r ps body ∈ P.decls → body.PosIn R) ∧
  (∀ r keys cols body δ, .var r keys cols body ∈ P.decls → P.dom keys body = some δ → δ.PosIn R)

theorem step_mono {P : Program} {R : Set Rel} (hP : P.PositiveStratum R) {I J : Interp}
    (le : I ≤ J) (agree : ∀ r ∉ R, I r = J r) : step σ P I ≤ step σ P J := by
  intro r t ht
  obtain ⟨d, hd, hm⟩ := ht
  refine ⟨d, hd, ?_⟩
  cases d with
  | defn r' ps body =>
    obtain ⟨hr, ν, hs, ht⟩ := hm
    exact ⟨hr, ν, sat_mono le agree (hP.1 _ _ _ hd) hs, ht⟩
  | facts => exact hm
  | var r' keys cols body =>
    obtain ⟨hr, δ, ν, k, hδ, hs, hk, ht⟩ := hm
    exact ⟨hr, δ, ν, k, hδ, sat_mono le agree (hP.2 _ _ _ _ _ hd hδ) hs, hk, ht⟩
  | require => exact hm
  | check => exact hm
  | objective => exact hm

/-- The pre-fixpoints whose infimum `closeOver` takes. -/
def preFixpoints (σ : Assignment) (P : Program) (R : Set Rel) (base : Interp) : Set Interp :=
  {J | base ≤ J ∧ (∀ r ∈ R, step σ P J r ⊆ J r) ∧ ∀ r ∉ R, J r = base r}

open Classical in
theorem preFixpoints_nonempty (P : Program) (R : Set Rel) (base : Interp) :
    (preFixpoints σ P R base).Nonempty :=
  ⟨fun r => if r ∈ R then Set.univ else base r,
    ⟨fun r => by by_cases h : r ∈ R <;> simp [h], fun r h => by simp [h], fun r h => by simp [h]⟩⟩

theorem closeOver_outside {P : Program} {R : Set Rel} {base : Interp} {r : Rel} (hr : r ∉ R) :
    closeOver σ P R base r = base r := by
  apply le_antisymm
  · obtain ⟨J, hJ⟩ := preFixpoints_nonempty (σ := σ) P R base
    calc closeOver σ P R base r ≤ J r := (sInf_le hJ : closeOver σ P R base ≤ J) r
      _ = base r := hJ.2.2 r hr
  · exact (le_sInf fun J hJ => hJ.1 : base ≤ closeOver σ P R base) r

theorem closeOver_pre {P : Program} {R : Set Rel} (hP : P.PositiveStratum R) (base : Interp) :
    closeOver σ P R base ∈ preFixpoints σ P R base := by
  refine ⟨le_sInf fun J hJ => hJ.1, fun r hr => ?_, fun r hr => closeOver_outside hr⟩
  -- `step` of the infimum lies below every pre-fixpoint.
  have : ∀ J ∈ preFixpoints σ P R base, step σ P (closeOver σ P R base) r ⊆ J r := by
    intro J hJ
    have le : closeOver σ P R base ≤ J := sInf_le hJ
    have agree : ∀ s ∉ R, closeOver σ P R base s = J s := fun s hs => by
      rw [closeOver_outside hs, hJ.2.2 s hs]
    exact (step_mono hP le agree r).trans (hJ.2.1 r hr)
  intro t ht
  show t ∈ (sInf (preFixpoints σ P R base) : Interp) r
  simp only [sInf_apply, Set.iInf_eq_iInter, Set.mem_iInter]
  exact fun J => this J.1 J.2 ht

/-- `closeOver` is a fixpoint on the stratum: each relation of `R` holds
exactly its base tuples and the tuples its rules derive. -/
theorem closeOver_fixpoint {P : Program} {R : Set Rel} (hP : P.PositiveStratum R) (base : Interp)
    {r : Rel} (hr : r ∈ R) :
    closeOver σ P R base r = base r ∪ step σ P (closeOver σ P R base) r := by
  classical
  set K := closeOver σ P R base
  have hK := closeOver_pre (σ := σ) hP base
  apply le_antisymm
  · -- The candidate `J'` below `K` is itself a pre-fixpoint.
    let J' : Interp := fun s => if s ∈ R then base s ∪ step σ P K s else base s
    have le' : J' ≤ K := fun s => by
      by_cases hs : s ∈ R
      · simp only [J', hs, ite_true]; exact Set.union_subset (hK.1 s) (hK.2.1 s hs)
      · simp only [J', hs, ite_false]; exact hK.1 s
    have agree' : ∀ s ∉ R, J' s = K s := fun s hs => by
      simp only [J', hs, ite_false]; exact (closeOver_outside hs).symm
    have pre' : J' ∈ preFixpoints σ P R base := by
      refine ⟨fun s => ?_, fun s hs => ?_, fun s hs => by simp [J', hs]⟩
      · by_cases hs : s ∈ R <;> simp [J', hs]
      · have := step_mono (σ := σ) hP le' agree' s
        simp only [J', hs, ite_true]
        exact this.trans Set.subset_union_right
    have : K ≤ J' := sInf_le pre'
    simpa [J', hr] using this r
  · exact Set.union_subset (hK.1 r) (hK.2.1 r hr)

/-- …and the least one: below every interpretation that extends `base`,
keeps other relations, and is closed under the stratum's rules. -/
theorem closeOver_least {P : Program} {R : Set Rel} {base J : Interp}
    (hJ : J ∈ preFixpoints σ P R base) : closeOver σ P R base ≤ J :=
  sInf_le hJ

end

end Mica

