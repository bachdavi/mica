import Mica.ExecSymFull
import Mica.RunCorrect

/-!
# The oracle's solver model is the specification, over its tables

`Mica.Sym.model` assembles a model from per-declaration pieces; this file
proves each piece against `Sat` over the interpretation of the symbolic
tables `T` it evaluates over (`sinterp T`), under every assignment `σ`:

* `holds_correct`: `holds` enumerates exactly the valuations where a body
  (whose free variables are limited in enumeration order, `safeTop`) holds;
* `instances_correct`: `instances` are exactly the key tuples where an
  instance domain holds;
* `requirement_correct`: some alternative of every instance holds exactly
  when the requirement holds, `∀ μ, δ → body` — the
  requirement clause of `Program.Satisfies`;
* `decision_correct`: the rows of a `var` body at an instance are the body at
  that instance with its columns as decision variables (`varEnv`) — the
  bounds clause of `Program.Satisfies`;
* `objective_correct`: an objective's value is the unique value of its
  result where its body holds — `Program.ObjectiveIs`.

That the tables `model` builds interpret relations as `Program.interp` does,
and so that the whole model is `Program.Satisfies`/`ObjectiveIs`, is
`Mica.ExecSymRun` (`tablesS_correct`, `model_correct`).
-/

namespace Mica.Sym

open Mica Exec

noncomputable section

/-- A total valuation extending `ε`. -/
def extend (ε : SEnv) : Env := fun z => ((ε z).map SV.toSym).getD (.data (.bool false))

theorem sub_extend (ε : SEnv) : Sub ε (extend ε) := fun y w h => by simp [extend, h]

theorem empty_wf : SEnv.WF fun _ => none := fun _ _ h => by cases h

theorem empty_sub (μ : Env) : Sub (fun _ => none) μ := fun _ _ h => by cases h

/-! ## Enumerating a body's valuations -/

theorem holds_correct {σ : Assignment} {T : STables} (hT : T.WF) {φ : Formula} (hs : safeTop φ = true)
    {envs : List SEnv} (h : holds T φ = .ok envs) :
    (∀ ε ∈ envs, ε.WF ∧ (∀ z ∈ φ.free, (ε z).isSome) ∧ ∀ μ, Sub ε μ → Sat σ (sinterp T) φ μ) ∧
    (∀ μ, Sat σ (sinterp T) φ μ → ∃ ε ∈ envs, Sub ε μ) := by
  rw [safeTop_iff] at hs
  obtain ⟨hsafe, hord⟩ := hs
  obtain ⟨hC, hl⟩ := correct_and_limitedY σ hT φ hsafe
  unfold holds at h
  obtain ⟨all, hm, h⟩ := except_bind_ok h
  obtain ⟨truth, ht, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  obtain ⟨hz1, hz2⟩ := mapM_zip ht
  have hsound := sassign_sound _ _ all empty_wf hm
  have hdef : ∀ ε ∈ all, ∀ z ∈ φ.free, (ε z).isSome := fun ε hε z hz =>
    (hsound ε hε).2.2 z (mem_order_free.mpr hz)
  have htruth : ∀ ε ∈ all, ∀ b, (ε, b) ∈ all.zip truth → ∀ μ, Sub ε μ →
      (Sat σ (sinterp T) φ μ ↔ b = true) := by
    intro ε hε b hb μ hμ
    obtain ⟨d, hd, hct⟩ := except_bind_ok (hz1 _ hb)
    rw [← constTruth_iff hct]
    exact (hC ε μ (hsound ε hε).1 hμ (hdef ε hε) d hd).symm
  refine ⟨fun ε hε => ?_, fun μ hsat => ?_⟩
  · have hz := mem_defsOf.mp hε
    have hεa := (List.of_mem_zip hz).1
    exact ⟨(hsound ε hεa).1, hdef ε hεa, fun μ hμ => (htruth ε hεa true hz μ hμ).mpr rfl⟩
  · obtain ⟨ε, hε, hεμ⟩ := sassign_complete hl _ hord (fun _ => none) μ all empty_wf (empty_sub μ)
      (fun z hz hzv => absurd (mem_order_free.mpr hz) hzv) hm hsat
    obtain ⟨b, hb⟩ := hz2 ε hε
    have hbt := (htruth ε hε b hb μ hεμ).mp hsat
    subst hbt
    exact ⟨ε, mem_defsOf.mpr hb, hεμ⟩

/-! ## Instances -/

theorem datas_eq : ∀ {vs : List SV} {k : List Value}, datas vs = some k → vs = k.map .data
  | [], k, h => by simp only [datas, Option.some.injEq] at h; subst h; rfl
  | .lin _ :: _, _, h => by simp [datas] at h
  | .data v :: vs, k, h => by
    simp only [datas, Option.map_eq_some_iff] at h
    obtain ⟨ws, hws, rfl⟩ := h
    simp [datas_eq hws]

theorem mapM_sub {ε : SEnv} {μ : Env} (h : Sub ε μ) :
    ∀ {keys : List Var} {vs : List SV}, keys.mapM ε = some vs → keys.map μ = vs.map SV.toSym
  | [], vs, hm => by simp only [List.mapM_nil, pure, Option.some.injEq] at hm; subst hm; rfl
  | x :: xs, vs, hm => by
    simp only [List.mapM_cons] at hm
    cases hx : ε x with
    | none => simp [hx] at hm
    | some w =>
      cases hr : xs.mapM ε with
      | none => simp [hx, hr] at hm
      | some ws =>
        simp only [hx, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hm
        subst hm
        simp [h x w hx, mapM_sub h hr]

theorem mapM_bound {ε : SEnv} : ∀ {keys : List Var}, (∀ z ∈ keys, (ε z).isSome) → ∃ vs, keys.mapM ε = some vs
  | [], _ => ⟨[], rfl⟩
  | x :: xs, h => by
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    obtain ⟨ws, hws⟩ := mapM_bound (ε := ε) (keys := xs) fun z hz => h z (List.mem_cons_of_mem _ hz)
    exact ⟨w :: ws, by simp [List.mapM_cons, hw, hws]⟩

theorem map_toSym_data (k : List Value) : (k.map SV.data).map SV.toSym = k.map SymVal.data := by
  simp [Function.comp_def, SV.toSym]

theorem instances_correct {σ : Assignment} {T : STables} (hT : T.WF) {keys : List Var} {δ : Formula}
    (hs : safeTop δ = true) {ks : List (List Value)} (h : instances T keys δ = .ok ks) :
    (∀ k ∈ ks, ∃ μ, Sat σ (sinterp T) δ μ ∧ keys.map μ = k.map .data) ∧
    (∀ μ, Sat σ (sinterp T) δ μ → ∃ k ∈ ks, keys.map μ = k.map .data) := by
  unfold instances at h
  by_cases hcov' : covers δ.free keys = true
  swap
  · simp only [hcov', Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
  simp only [hcov', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨envs, henvs, h⟩ := except_bind_ok h
  obtain ⟨ks0, hks0, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  obtain ⟨hh1, hh2⟩ := holds_correct (σ := σ) hT hs henvs
  have hkey : ∀ ε k, instanceKey keys ε = .ok k → ∃ vs, keys.mapM ε = some vs ∧ vs = k.map .data := by
    intro ε k hk
    unfold instanceKey at hk
    split at hk
    · next vs hvs =>
      split at hk
      · next k' hk' =>
        simp only [pure, Except.pure, Except.ok.injEq] at hk; subst hk
        exact ⟨vs, hvs, datas_eq hk'⟩
      · simp [throw, throwThe, MonadExceptOf.throw] at hk
    · simp [throw, throwThe, MonadExceptOf.throw] at hk
  refine ⟨fun k hk => ?_, fun μ hsat => ?_⟩
  · obtain ⟨ε, hε, hεk⟩ := mapM_ok hks0 k (mem_uniq.mp hk)
    obtain ⟨vs, hvs, rfl⟩ := hkey ε k hεk
    obtain ⟨-, -, hsat⟩ := hh1 ε hε
    refine ⟨extend ε, hsat _ (sub_extend ε), ?_⟩
    rw [mapM_sub (sub_extend ε) hvs, map_toSym_data]
  · obtain ⟨ε, hε, hεμ⟩ := hh2 μ hsat
    obtain ⟨-, hbound, -⟩ := hh1 ε hε
    have hkb : ∀ z ∈ keys, (ε z).isSome := fun z hz =>
      hbound z ((covers_iff.mp hcov') z hz)
    obtain ⟨k, hk, hεk⟩ := mapM_ok_mem hks0 hε
    obtain ⟨vs, hvs, rfl⟩ := hkey ε k hεk
    exact ⟨k, mem_uniq.mpr hk, by rw [mapM_sub hεμ hvs, map_toSym_data]⟩

/-! ## Requirements -/

theorem instanceEnv_some {keys : List Var} {k : List Value} {x : Var} {w : SV}
    (h : instanceEnv keys k x = some w) : ∃ (i : Nat) (v : Value), keys[i]? = some x ∧ k[i]? = some v ∧ w = .data v := by
  unfold instanceEnv at h
  split at h
  · next i hi =>
    obtain ⟨hlt, hx, -⟩ := List.idxOf?_eq_some_iff.mp hi
    cases hk : k[i]? with
    | none => simp [hk] at h
    | some v =>
      simp only [hk, Option.map_some, Option.some.injEq] at h
      exact ⟨i, v, by simp [hlt, hx], hk, h.symm⟩
  · cases h

theorem instanceEnv_sub {keys : List Var} {k : List Value} {μ : Env} (h : keys.map μ = k.map .data) :
    Sub (instanceEnv keys k) μ := by
  intro x w hx
  obtain ⟨i, v, hxi, hki, rfl⟩ := instanceEnv_some hx
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map, hxi, hki, Option.map_some, Option.some.injEq] at this
  rw [this]; rfl

theorem instanceEnv_wf (keys : List Var) (k : List Value) : (instanceEnv keys k).WF := by
  intro x w hx
  obtain ⟨i, v, -, -, rfl⟩ := instanceEnv_some hx
  trivial

theorem instanceEnv_bound {keys : List Var} {k : List Value} (hlen : k.length = keys.length) :
    ∀ z ∈ keys, (instanceEnv keys k z).isSome := by
  intro z hz
  unfold instanceEnv
  cases hi : keys.idxOf? z with
  | none => exact absurd hz (List.idxOf?_eq_none_iff.mp hi)
  | some i =>
    obtain ⟨hlt, -, -⟩ := List.idxOf?_eq_some_iff.mp hi
    simp [hlen ▸ hlt]

theorem bodyRows_correct {σ : Assignment} {T : STables} (hT : T.WF) {body : Formula} (hb : safe body = true)
    {ν : SEnv} {μ : Env} (hν : ν.WF) (hsub : Sub ν μ) (hd : ∀ z ∈ body.free, (ν z).isSome)
    {o : Option (List Row)} (h : bodyRows T body ν = .ok o) :
    RowsMean σ o (Sat σ (sinterp T) body μ) := by
  unfold bodyRows at h
  obtain ⟨d, hd', hc⟩ := except_bind_ok h
  exact instance_correct σ hT hb hν hsub hd hd' hc

theorem instanceRows_correct {σ : Assignment} {T : STables} (hT : T.WF) {body : Formula} (hb : safe body = true)
    {ν : SEnv} {μ : Env} (hν : ν.WF) (hsub : Sub ν μ) (hd : ∀ z ∈ body.free, (ν z).isSome)
    {d : Dnf} (h : instanceRows T body ν = .ok d) :
    Dnf.holds σ d ↔ Sat σ (sinterp T) body μ := by
  unfold instanceRows at h
  obtain ⟨d0, hd', hc⟩ := except_bind_ok h
  exact alternatives_correct σ hT hb hν hsub hd hd' hc

/-- The requirement clause of `Program.Satisfies`, over the tables: some
alternative of every instance holds (a false instance has none), exactly
when the body holds wherever the instance domain does. -/
theorem requirement_correct {T : STables} (hT : T.WF) {keys : List Var} {body δ : Formula}
    (hb : safe body = true) (hδ : safeTop δ = true) (hfree : ∀ z ∈ body.free, z ∈ keys)
    {ks : List (List Value)} (hks : instances T keys δ = .ok ks)
    (hrows : ∀ k ∈ ks, ∃ d, instanceRows T body (instanceEnv keys k) = .ok d) (σ : Assignment) :
    (∀ k ∈ ks, ∃ d, instanceRows T body (instanceEnv keys k) = .ok d ∧ Dnf.holds σ d) ↔
      ∀ μ, Sat σ (sinterp T) δ μ → Sat σ (sinterp T) body μ := by
  obtain ⟨hi1, hi2⟩ := instances_correct (σ := σ) hT hδ hks
  have hrow : ∀ k ∈ ks, ∀ μ, keys.map μ = k.map .data → ∀ d,
      instanceRows T body (instanceEnv keys k) = .ok d → (Dnf.holds σ d ↔ Sat σ (sinterp T) body μ) := by
    intro k _ μ hk d hd
    have hlen : k.length = keys.length := by
      have := congrArg List.length hk; simp at this; exact this.symm
    exact instanceRows_correct (σ := σ) hT hb (instanceEnv_wf keys k) (instanceEnv_sub hk)
      (fun z hz => instanceEnv_bound hlen z (hfree z hz)) hd
  constructor
  · intro hall μ hsat
    obtain ⟨k, hk, hkμ⟩ := hi2 μ hsat
    obtain ⟨d, hd, hhold⟩ := hall k hk
    exact (hrow k hk μ hkμ _ hd).mp hhold
  · intro hall k hk
    obtain ⟨μ, hsat, hkμ⟩ := hi1 k hk
    obtain ⟨d, hd⟩ := hrows k hk
    exact ⟨d, hd, (hrow k hk μ hkμ d hd).mpr (hall μ hsat)⟩

/-! ## Decisions -/

theorem termsF_single (x : DV) : termsF [(x, 1)] = Finsupp.single x.toDec 1 := by
  simp [termsF]

theorem decisionEnv_sub {r : Rel} {keys : List Var} {cols : List (Var × DecKind)} {k : List Value} {ν : Env}
    (h : keys.map ν = k.map .data) : Sub (decisionEnv r keys cols k) (varEnv r cols k ν) := by
  intro x w hx
  unfold decisionEnv at hx
  unfold varEnv
  split at hx
  · next c hc =>
    simp only [hc, Option.some.injEq] at hx ⊢
    subst hx
    simp only [SV.toSym, Lin.toAffine, Lin.var, decisionValue, termsF_single]; rfl
  · next hc =>
    simp only [hc]
    exact instanceEnv_sub h x w hx

theorem decisionEnv_wf (r : Rel) (keys : List Var) (cols : List (Var × DecKind)) (k : List Value) :
    (decisionEnv r keys cols k).WF := by
  intro x w hx
  unfold decisionEnv at hx
  split at hx
  · simp only [Option.some.injEq] at hx; subst hx; exact Lin.WF.var _
  · exact instanceEnv_wf keys k x w hx

/-- The bounds clause of `Program.Satisfies`, over the tables: the rows of a
`var` body at data keys `k` are its body with the columns as decision
variables. -/
theorem decision_correct {T : STables} (hT : T.WF) {r : Rel} {keys : List Var} {cols : List (Var × DecKind)}
    {body : Formula} (hb : safe body = true) (hfree : ∀ z ∈ body.free, z ∈ keys ∨ z ∈ cols.map Prod.fst)
    {k : List Value} {ν : Env} (hk : keys.map ν = k.map .data) {o : Option (List Row)}
    (h : bodyRows T body (decisionEnv r keys cols k) = .ok o) (σ : Assignment) :
    RowsMean σ o (Sat σ (sinterp T) body (varEnv r cols k ν)) := by
  have hlen : k.length = keys.length := by
    have := congrArg List.length hk; simp at this; exact this.symm
  refine bodyRows_correct (σ := σ) hT hb (decisionEnv_wf r keys cols k) (decisionEnv_sub hk) (fun z hz => ?_) h
  unfold decisionEnv
  split
  · rfl
  · next hc =>
    rcases hfree z hz with hz | hz
    · exact instanceEnv_bound hlen z hz
    · exact absurd hz (List.idxOf?_eq_none_iff.mp hc)

/-! ## Objectives -/

/-- `Program.ObjectiveIs`, over the tables: the objective's value is the
unique value of its result where its body holds. -/
theorem objective_correct {T : STables} (hT : T.WF) {result : Var} {body : Formula} (hs : safeTop body = true)
    (hres : result ∈ body.free) {l : Lin} (h : objectiveValue T result body = .ok l) (σ : Assignment) :
    ∃ t : SymVal, (∀ μ, Sat σ (sinterp T) body μ → μ result = t) ∧ (∃ μ, Sat σ (sinterp T) body μ) ∧
      t.affine?.map (Affine.eval σ) = some (l.toAffine.eval σ) := by
  unfold objectiveValue at h
  obtain ⟨envs, henvs, h⟩ := except_bind_ok h
  obtain ⟨hh1, hh2⟩ := holds_correct (σ := σ) hT hs henvs
  have hwf : ∀ w ∈ envs.filterMap (· result), w.WF := by
    intro w hw
    obtain ⟨ε, hε, he⟩ := List.mem_filterMap.mp hw
    exact (hh1 ε hε).1 result w he
  simp only at h
  rcases hvs : uniqBy (fun x1 x2 => x1 == x2) (List.filterMap (fun x => x result) envs) with
    _ | ⟨v, _ | ⟨v2, rest⟩⟩
  · simp [hvs, throw, throwThe, MonadExceptOf.throw] at h
  swap
  · simp [hvs, throw, throwThe, MonadExceptOf.throw] at h
  have hvmem : v ∈ envs.filterMap (· result) := uniqBy_mem (hvs ▸ List.mem_singleton_self v)
  have hvwf := hwf v hvmem
  cases hl : v.lin? with
  | none => simp [hvs, hl, throw, throwThe, MonadExceptOf.throw] at h
  | some l' =>
    simp only [hvs, hl, pure, Except.pure, Except.ok.injEq] at h; subst h
    refine ⟨v.toSym, fun μ hsat => ?_, ?_, ?_⟩
    · obtain ⟨ε, hε, hεμ⟩ := hh2 μ hsat
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp ((hh1 ε hε).2.1 result hres)
      have hwmem : w ∈ envs.filterMap (· result) := List.mem_filterMap.mpr ⟨ε, hε, hw⟩
      obtain ⟨b, hb, hwb⟩ := uniqBy_cover (eq := (· == ·)) hwmem
      rw [hvs, List.mem_singleton] at hb; subst hb
      rw [hεμ result w hw]
      rcases hwb with rfl | hwb
      · rfl
      · exact (SV.beq_iff (hwf w hwmem) hvwf).mp hwb
    · obtain ⟨ε, hε, -⟩ := List.mem_filterMap.mp hvmem
      exact ⟨extend ε, (hh1 ε hε).2.2 _ (sub_extend ε)⟩
    · have := (SV.lin?_spec hvwf).1
      rw [hl, Option.map_some] at this
      rw [← this]; rfl

end

end Mica.Sym
