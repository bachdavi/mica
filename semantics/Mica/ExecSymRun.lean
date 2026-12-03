import Mica.ExecSymModel

/-!
# The oracle's solver model is the specification

Composes `Mica.ExecSymModel` (each piece of the model against `Sat` over the
oracle's symbolic tables) with the tables themselves:

* `tablesS_correct`: the symbolic tables `tablesS` builds (data relations as
  `Mica.Exec.run` computes them, `var` relations one decision per key tuple
  of their instance domain and column, derived decision relations to a
  fixpoint, stratum by stratum) interpret every relation as
  `Program.interp` does, under every assignment;
* `model_correct`: an assignment satisfies the emitted model (every
  decision's bounds and integrality, every requirement instance's rows)
  exactly when it satisfies the program (`Program.Satisfies`), and every
  objective value is `Program.ObjectiveIs`;
* `requirement_instances_indep`: a requirement's instances are the same
  under every assignment.

The hypotheses are what the oracle reports itself: no `unverified` entry
(data and model), no divergence, nothing unsupported, and no instance whose
rows are an error.
-/

namespace Mica.Sym

open Mica Exec

noncomputable section

abbrev RelsS := List (Rel × List (List SV))

/-- Every value of every row is well formed. -/
def RowsWF (rows : List (List SV)) : Prop := ∀ row ∈ rows, ∀ v ∈ row, v.WF

/-! ## Tables -/

theorem lookupS_filter_ne {rels : RelsS} {r q : Rel} (h : q ≠ r) :
    (rels.filter (·.1 ≠ r)).lookup q = rels.lookup q := by
  induction rels with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    simp only [ne_eq, decide_not] at ih ⊢
    by_cases ha : a = r
    · subst ha
      have : (q == a) = false := by simp [h]
      simp [List.lookup, this, ih]
    · by_cases hq : q = a
      · subst hq; simp [List.lookup, ha]
      · have : (q == a) = false := by simp [hq]
        simp [List.lookup, ha, this, ih]

theorem image_of_beq {old : List (List SV)} (hold : RowsWF old) {row : List SV} (hrow : ∀ v ∈ row, v.WF)
    (h : old.any (· == row) = true) : ∃ o ∈ old, o.map SV.toSym = row.map SV.toSym := by
  obtain ⟨o, ho, he⟩ := List.any_eq_true.mp h
  exact ⟨o, ho, (SV.list_beq_iff (hold o ho) hrow).mp he⟩

/-- The rows `insertRowsS` keeps, up to their meaning. -/
theorem lookupS_insert {rels : RelsS} {r : Rel} {rows : List (List SV)}
    (hold : RowsWF ((rels.lookup r).getD [])) (hrows : RowsWF rows) (q : Rel) :
    (∀ row ∈ lookupS (insertRowsS rels r rows).1 q, row ∈ lookupS rels q ∨ (q = r ∧ row ∈ rows)) ∧
    (∀ row ∈ lookupS rels q, row ∈ lookupS (insertRowsS rels r rows).1 q) ∧
    (q = r → ∀ row ∈ rows, ∃ o ∈ lookupS (insertRowsS rels r rows).1 q, o.map SV.toSym = row.map SV.toSym) := by
  dsimp only [insertRowsS]
  split
  · next hn =>
    refine ⟨fun row h => .inl h, fun row h => h, fun hq row hr => ?_⟩
    subst hq
    by_cases hin : (((rels.lookup q).getD []).any fun x => x == row) = true
    · exact image_of_beq hold (hrows row hr) hin
    · have hf : row ∈ rows.filter fun row => !((rels.lookup q).getD []).any fun x => x == row := by
        simp only [List.mem_filter, hr, true_and]; simpa using hin
      obtain ⟨b, hb, -⟩ := uniqBy_cover (eq := fun x1 x2 => x1 == x2) hf
      simp only [List.isEmpty_iff] at hn
      rw [hn] at hb; cases hb
  · by_cases hq : q = r
    · subst hq
      simp only [lookupS, List.lookup, beq_self_eq_true, Option.getD_some]
      refine ⟨fun row h => ?_, fun row h => List.mem_append_left _ h, fun _ row hr => ?_⟩
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · exact .inr ⟨trivial, (List.mem_filter.mp (uniqBy_mem h)).1⟩
      · by_cases hin : (((rels.lookup q).getD []).any fun x => x == row) = true
        · obtain ⟨o, ho, he⟩ := image_of_beq hold (hrows row hr) hin
          exact ⟨o, List.mem_append_left _ ho, he⟩
        · have hf : row ∈ rows.filter fun row => !((rels.lookup q).getD []).any fun x => x == row := by
            simp only [List.mem_filter, hr, true_and]; simpa using hin
          obtain ⟨b, hb, he⟩ := uniqBy_cover (eq := fun x1 x2 => x1 == x2) hf
          have hbr : b ∈ rows := (List.mem_filter.mp (uniqBy_mem hb)).1
          refine ⟨b, List.mem_append_right _ hb, ?_⟩
          rcases he with rfl | he
          · rfl
          · exact ((SV.list_beq_iff (hrows row hr) (hrows b hbr)).mp he).symm
    · have : (q == r) = false := by simp [hq]
      simp only [lookupS, List.lookup, this, lookupS_filter_ne hq]
      exact ⟨fun row h => .inl h, fun row h => h, fun h => absurd h hq⟩

theorem lookupS_insert_ne {rels : RelsS} {r : Rel} {rows : List (List SV)} {q : Rel} (hq : q ≠ r) :
    lookupS (insertRowsS rels r rows).1 q = lookupS rels q := by
  dsimp only [insertRowsS]
  split
  · rfl
  · have : (q == r) = false := by simp [hq]
    simp only [lookupS, List.lookup, this, lookupS_filter_ne hq]

theorem wf_insert {rels : RelsS} {r : Rel} {rows : List (List SV)} (hT : (lookupS rels).WF)
    (hrows : RowsWF rows) : (lookupS (insertRowsS rels r rows).1).WF := by
  intro q row h v hv
  rcases (lookupS_insert (fun row h => hT r row h) hrows q).1 row h with h | ⟨-, h⟩
  · exact hT q row h v hv
  · exact hrows row h v hv

/-- The meaning of the tables after an insertion. -/
theorem sinterp_insert {rels : RelsS} {r : Rel} {rows : List (List SV)} (hT : (lookupS rels).WF)
    (hrows : RowsWF rows) (q : Rel) (t : List SymVal) :
    t ∈ sinterp (lookupS (insertRowsS rels r rows).1) q ↔
      t ∈ sinterp (lookupS rels) q ∨ (q = r ∧ ∃ row ∈ rows, t = row.map SV.toSym) := by
  obtain ⟨h1, h2, h3⟩ := lookupS_insert (rels := rels) (fun row h => hT r row h) hrows q
  constructor
  · rintro ⟨row, hrow, rfl⟩
    rcases h1 row hrow with h | ⟨hq, h⟩
    · exact .inl ⟨row, h, rfl⟩
    · exact .inr ⟨hq, row, h, rfl⟩
  · rintro (⟨row, hrow, rfl⟩ | ⟨hq, row, hrow, rfl⟩)
    · exact ⟨row, h2 row hrow, rfl⟩
    · obtain ⟨o, ho, he⟩ := h3 hq row hrow
      exact ⟨o, ho, he.symm⟩

/-- An insertion that changes nothing: the rows were there, up to meaning. -/
theorem insert_unchanged {rels : RelsS} {r : Rel} {rows : List (List SV)} (hT : (lookupS rels).WF)
    (hrows : RowsWF rows) (h : (insertRowsS rels r rows).2 = false) :
    (insertRowsS rels r rows).1 = rels ∧ ∀ row ∈ rows, row.map SV.toSym ∈ sinterp (lookupS rels) r := by
  have he : (insertRowsS rels r rows).1 = rels := by
    dsimp only [insertRowsS] at h ⊢
    split
    · rfl
    · next hn => simp [hn] at h
  refine ⟨he, fun row hrow => ?_⟩
  have := (sinterp_insert hT hrows r (row.map SV.toSym)).mpr (.inr ⟨rfl, row, hrow, rfl⟩)
  rwa [he] at this

/-! ## Rule heads -/

theorem mapM_wf {ε : SEnv} (hε : ε.WF) : ∀ {ps : List Var} {row : List SV}, ps.mapM ε = some row → ∀ v ∈ row, v.WF
  | [], row, h, v, hv => by simp only [List.mapM_nil, pure, Option.some.injEq] at h; subst h; cases hv
  | p :: ps, row, h, v, hv => by
    simp only [List.mapM_cons] at h
    cases hp : ε p with
    | none => simp [hp] at h
    | some w =>
      cases hr : ps.mapM ε with
      | none => simp [hp, hr] at h
      | some ws =>
        simp only [hp, hr, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp hv with rfl | hv
        · exact hε p v hp
        · exact mapM_wf hε hr v hv

/-- The heads of a rule are exactly the head tuples where its body holds,
under every assignment. -/
theorem headsS_correct {σ : Assignment} {T : STables} (hT : T.WF) {ps : List Var} {body : Formula}
    (hs : safeTop body = true) (hps : ∀ p ∈ ps, p ∈ body.free) {hs' : List (List SV)}
    (h : headsS T ps body = .ok hs') :
    RowsWF hs' ∧ (∀ row ∈ hs', ∃ μ, Sat σ (sinterp T) body μ ∧ row.map SV.toSym = ps.map μ) ∧
      ∀ μ, Sat σ (sinterp T) body μ → ∃ row ∈ hs', row.map SV.toSym = ps.map μ := by
  unfold headsS at h
  obtain ⟨envs, henvs, h⟩ := except_bind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  obtain ⟨hh1, hh2⟩ := holds_correct (σ := σ) hT hs henvs
  refine ⟨fun row hrow => ?_, fun row hrow => ?_, fun μ hsat => ?_⟩
  · obtain ⟨ε, hε, he⟩ := List.mem_filterMap.mp hrow
    exact mapM_wf (hh1 ε hε).1 he
  · obtain ⟨ε, hε, he⟩ := List.mem_filterMap.mp hrow
    exact ⟨extend ε, (hh1 ε hε).2.2 _ (sub_extend ε), (mapM_sub (sub_extend ε) he).symm⟩
  · obtain ⟨ε, hε, hεμ⟩ := hh2 μ hsat
    obtain ⟨row, hrow⟩ := mapM_bound (ε := ε) (keys := ps) fun z hz => (hh1 ε hε).2.1 z (hps z hz)
    exact ⟨row, List.mem_filterMap.mpr ⟨ε, hε, hrow⟩, (mapM_sub hεμ hrow).symm⟩

/-! ## Passes and saturation -/

/-- A rule's heads under `T` contain `t`. -/
def HeadT (T : STables) (rule : Exec.Rule) (t : List SymVal) : Prop :=
  ∃ hs, headsS T rule.2.1 rule.2.2 = .ok hs ∧ ∃ row ∈ hs, t = row.map SV.toSym

/-- Rules in the verified fragment. -/
def RulesOK (rules : List Exec.Rule) : Prop :=
  ∀ rule ∈ rules, safeTop rule.2.2 = true ∧ ∀ p ∈ rule.2.1, p ∈ rule.2.2.free

theorem passS_spec {T : STables} (hTw : T.WF) :
    ∀ {rules : List Exec.Rule}, RulesOK rules → ∀ {rels : RelsS} {c : Bool} {next : RelsS} {ch : Bool},
      (lookupS rels).WF → passS T rules (rels, c) = .ok (next, ch) →
      (lookupS next).WF ∧
      (∀ q t, t ∈ sinterp (lookupS next) q ↔
        t ∈ sinterp (lookupS rels) q ∨ ∃ rule ∈ rules, rule.1 = q ∧ HeadT T rule t) ∧
      (∀ rule ∈ rules, ∃ hs, headsS T rule.2.1 rule.2.2 = .ok hs) ∧
      (∀ q, (∀ rule ∈ rules, rule.1 ≠ q) → lookupS next q = lookupS rels q) ∧
      (ch = false → c = false ∧ next = rels ∧ ∀ rule ∈ rules, ∀ t, HeadT T rule t → t ∈ sinterp (lookupS rels) rule.1)
  | [], _, rels, c, next, ch, hw, h => by
    simp only [passS, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨hw, fun q t => ?_, fun rule hr => absurd hr List.not_mem_nil, fun _ _ => rfl,
      fun h => ⟨h, rfl, fun rule hr => absurd hr List.not_mem_nil⟩⟩
    simp
  | (r, ps, body) :: rest, hok, rels, c, next, ch, hw, h => by
    simp only [passS] at h
    obtain ⟨hs, hhs, h⟩ := except_bind_ok h
    have hok1 := hok (r, ps, body) List.mem_cons_self
    have hrest : RulesOK rest := fun rule hr => hok rule (List.mem_cons_of_mem _ hr)
    obtain ⟨hwf, -, -⟩ := headsS_correct (σ := fun _ => 0) hTw hok1.1 hok1.2 hhs
    have hw1 := wf_insert (r := r) hw hwf
    obtain ⟨h1, h2, h3, h4, h5⟩ := passS_spec hTw hrest hw1 h
    refine ⟨h1, fun q t => ?_, fun rule hr => ?_, fun q hq => ?_, fun hch => ?_⟩
    · rw [h2, sinterp_insert hw hwf]
      constructor
      · rintro ((h | ⟨hq, row, hrow, rfl⟩) | ⟨rule, hr, hq, ht⟩)
        · exact .inl h
        · exact .inr ⟨(r, ps, body), List.mem_cons_self, hq.symm, hs, hhs, row, hrow, rfl⟩
        · exact .inr ⟨rule, List.mem_cons_of_mem _ hr, hq, ht⟩
      · rintro (h | ⟨rule, hr, hq, ht⟩)
        · exact .inl (.inl h)
        · rcases List.mem_cons.mp hr with rfl | hr
          · obtain ⟨hs', hhs', row, hrow, rfl⟩ := ht
            rw [hhs] at hhs'; cases hhs'
            exact .inl (.inr ⟨hq.symm, row, hrow, rfl⟩)
          · exact .inr ⟨rule, hr, hq, ht⟩
    · rcases List.mem_cons.mp hr with rfl | hr
      · exact ⟨hs, hhs⟩
      · exact h3 rule hr
    · rw [h4 q fun rule hr => hq rule (List.mem_cons_of_mem _ hr)]
      exact lookupS_insert_ne fun he => hq (r, ps, body) List.mem_cons_self he.symm
    · obtain ⟨hc, hn, hcl⟩ := h5 hch
      simp only [Bool.or_eq_false_iff] at hc
      obtain ⟨hu, hrows⟩ := insert_unchanged hw hwf hc.2
      rw [hu] at hn hcl
      refine ⟨hc.1, hn, fun rule hr t ht => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨hs', hhs', row, hrow, rfl⟩ := ht
        rw [hhs] at hhs'; cases hhs'
        exact hrows row hrow
      · exact hcl rule hr t ht

/-- What a converged saturation guarantees: an invariant of every pass holds
at the end, and the result is closed under the rules. -/
theorem saturateS_spec {rules : List Exec.Rule} (hok : RulesOK rules) (Inv : RelsS → Prop)
    (hwf : ∀ X, Inv X → (lookupS X).WF)
    (hstep : ∀ X next ch, Inv X → passS (lookupS X) rules (X, false) = .ok (next, ch) → Inv next) :
    ∀ (n : Nat) (rels fin : RelsS), Inv rels → saturateS rules n rels = .ok fin →
      Inv fin ∧ (∀ rule ∈ rules, ∀ t, HeadT (lookupS fin) rule t → t ∈ sinterp (lookupS fin) rule.1) ∧
        ∀ rule ∈ rules, ∃ hs, headsS (lookupS fin) rule.2.1 rule.2.2 = .ok hs
  | 0, _, _, _, h => by simp [saturateS, throw, throwThe, MonadExceptOf.throw] at h
  | n + 1, rels, fin, hi, h => by
    simp only [saturateS] at h
    obtain ⟨⟨next, ch⟩, hp, h⟩ := except_bind_ok h
    have hi' := hstep rels next ch hi hp
    cases ch with
    | true => exact saturateS_spec hok Inv hwf hstep n next fin hi' h
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      obtain ⟨-, -, h3, -, h5⟩ := passS_spec (hwf rels hi) hok (hwf rels hi) hp
      obtain ⟨-, hn, hcl⟩ := h5 rfl
      subst hn
      exact ⟨hi', hcl, h3⟩

/-! ## The data tables of decision relations -/

/-- `run` adds no rows to decision relations: they hold their literal rows. -/
theorem final_nondata {P : Program} {strata : List (List Rel)} {fuel : Nat} {q : Rel} (hq : ¬ P.data q)
    (row : List Value) : row ∈ lookupTable (final P strata fuel).1 q ↔ factRows P q row := by
  have key : ∀ (rem : List (List Rel)) (rels : Rels), (∀ row, row ∈ lookupTable rels q ↔ factRows P q row) →
      ∀ row, row ∈ lookupTable (evalStrata P (fun r => decide (r ∉ decisionRels P)) fuel rem rels).1 q ↔
        factRows P q row := by
    intro rem
    induction rem with
    | nil => intro rels h; simpa [evalStrata] using h
    | cons s rest ih =>
      intro rels h
      simp only [evalStrata]
      apply ih
      refine saturate_induct (fun X => ∀ row, row ∈ lookupTable X q ↔ factRows P q row) (fun X hX row => ?_)
        fuel rels h
      rw [mem_pass]
      constructor
      · rintro (h | ⟨rule, hr, hq', -⟩)
        · exact (hX row).mp h
        · obtain ⟨r, ps, body, rfl, -, -, hdat⟩ := mem_stratumRules.mp hr
          simp only at hq'; subst hq'
          exact absurd ((isData_iff P r).mp hdat) hq
      · intro h; exact .inl ((hX row).mpr h)
  exact key strata (initFacts P) (fun row => mem_initFacts) row

/-! ## Strata -/

section Strata

variable {σ : Assignment} {P : Program}

theorem foldl_off {q : Rel} : ∀ (rem : List (List Rel)) (base : Interp), (∀ s ∈ rem, q ∉ s) →
    (rem.map toSet).foldl (fun I R => closeOver σ P R I) base q = base q
  | [], _, _ => rfl
  | s :: rest, base, h => by
    simp only [List.map_cons, List.foldl_cons]
    rw [foldl_off rest _ fun s' hs' => h s' (List.mem_cons_of_mem _ hs')]
    exact closeOver_off (h s List.mem_cons_self)

/-- `step` on a `var` relation. -/
theorem step_var {J : Interp} {r : Rel} {keys : List Var} {cols : List (Var × DecKind)} {body δ : Formula}
    (hd : Decl.var r keys cols body ∈ P.decls) (hδ : P.dom keys body = some δ) {ν : Env} {k : List Value}
    (hs : Sat σ J δ ν) (hk : keys.map ν = k.map .data) :
    k.map .data ++ (List.range cols.length).map (decisionValue r k) ∈ step σ P J r :=
  ⟨_, hd, rfl, δ, ν, k, hδ, hs, hk, rfl⟩

theorem step_cases' {J : Interp} {r : Rel} {t : List SymVal} (ht : t ∈ step σ P J r) :
    (∃ ps body ν, Decl.defn r ps body ∈ P.decls ∧ Sat σ J body ν ∧ t = ps.map ν) ∨
    (∃ rows, Decl.facts r rows ∈ P.decls ∧ ∃ row ∈ rows, t = row.map .data) ∨
    (∃ keys cols body δ ν k, Decl.var r keys cols body ∈ P.decls ∧ P.dom keys body = some δ ∧
      Sat σ J δ ν ∧ keys.map ν = k.map .data ∧ t = k.map .data ++ (List.range cols.length).map (decisionValue r k)) := by
  obtain ⟨d, hd, h⟩ := ht
  cases d with
  | defn r' ps body => obtain ⟨rfl, ν, hs, rfl⟩ := h; exact .inl ⟨ps, body, ν, hd, hs, rfl⟩
  | facts r' rows => obtain ⟨rfl, row, hr, rfl⟩ := h; exact .inr (.inl ⟨rows, hd, row, hr, rfl⟩)
  | var r' keys cols body =>
    obtain ⟨rfl, δ, ν, k, hδ, hs, hk, rfl⟩ := h
    exact .inr (.inr ⟨keys, cols, body, δ, ν, k, hd, hδ, hs, hk, rfl⟩)
  | require => exact h.elim
  | check => exact h.elim
  | objective => exact h.elim

end Strata

/-- The oracle's instance domains are the program's. -/
theorem instDom_eq (P : Program) (keys : List Var) (body : Formula) :
    P.dom keys body = body.instDom P.varKeys (fun s => s ∉ decisionRels P) keys := by
  classical
  have c1 : ∀ r ∈ body.rels, (P.data r ↔ r ∉ decisionRels P) ∧ (¬ r ∉ decisionRels P → (fun _ : Rel => (none : Option Nat)) r = (fun _ => none) r) :=
    fun _ _ => ⟨data_iff, fun _ => rfl⟩
  have c2 : ∀ r ∈ body.rels, (P.data r ↔ r ∉ decisionRels P) ∧ (¬ r ∉ decisionRels P → P.varKeys r = P.varKeys r) :=
    fun _ _ => ⟨data_iff, fun _ => rfl⟩
  have s1 := selecting_congr keys body c1
  have s2 := selecting_congr keys body c2
  have h1 := dom_congr (body.selecting (fun _ => none) (fun s => s ∉ decisionRels P) keys) body c1
  have h2 := dom_congr (body.selecting P.varKeys (fun s => s ∉ decisionRels P) keys) body c2
  unfold Program.dom Formula.instDom Formula.domain
  rw [s1, s2, h1, h2]

/-! ## The verified fragment, as propositions -/

/-- `stratOkS`, read as a proposition. -/
def StratOkS (P : Program) : List (List Rel) → Prop
  | [] => True
  | s :: rest => ((∀ r ∈ s, ¬ P.data r) ∨ ∀ r ∈ s, P.data r) ∧
      (∀ r ps body, Decl.defn r ps body ∈ P.decls → r ∈ s → ¬ P.data r →
        posIn s body = true ∧ ∀ q ∈ body.rels, ∀ s' ∈ rest, q ∉ s') ∧
      (∀ r keys cols body δ, Decl.var r keys cols body ∈ P.decls → r ∈ s → P.dom keys body = some δ →
        ∀ q ∈ δ.rels, q ∉ s ∧ ∀ s' ∈ rest, q ∉ s') ∧
      StratOkS P rest

theorem stratOkS_sound {P : Program} : ∀ {strata : List (List Rel)},
    stratOkS P (decisionRels P) strata = true → StratOkS P strata
  | [], _ => trivial
  | s :: rest, h => by
    simp only [stratOkS, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hpure, hds⟩, hrest⟩ := h
    refine ⟨?_, fun r ps body hd hr hdat => ?_, fun r keys cols body δ hd hr hδ q hq => ?_, stratOkS_sound hrest⟩
    · rcases hpure with h | h
      · exact .inl fun r hr hd => data_iff.mp hd (h r hr)
      · exact .inr fun r hr => data_iff.mpr (h r hr)
    · have := hds _ hd
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
        Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
      rcases this with (h | h) | h
      · exact absurd hr h
      · exact absurd (data_iff.mpr h) hdat
      · exact h
    · have := hds _ hd
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
      rcases this with h | h
      · exact absurd hr h
      · rw [← instDom_eq, hδ] at h
        simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
        exact h q hq

theorem stratCoversS_sound {P : Program} {strata : List (List Rel)}
    (h : stratCoversS P (decisionRels P) strata = true) :
    ∀ d ∈ P.decls, ∀ r, d.defines = some r → ¬ P.data r → ∃ s ∈ strata, r ∈ s := by
  intro d hd r hr hdat
  simp only [stratCoversS, List.all_eq_true] at h
  have := h d hd
  simp only [hr, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at this
  rcases this with h | h
  · exact absurd (data_iff.mpr h) hdat
  · exact h

/-- Every declaration the model reads is in the verified fragment. -/
def VerifiedS (P : Program) : Prop := ∀ d ∈ P.decls, unverifiedS P (decisionRels P) d = []

theorem ite_nil {p : Prop} [Decidable p] {l : List String} (h : (if p then [] else l) = []) (hl : l ≠ []) : p := by
  by_contra hp; simp [hp] at h; exact hl h

theorem verifiedS_var {P : Program} (hV : VerifiedS P) {r : Rel} {keys : List Var} {cols : List (Var × DecKind)}
    {body : Formula} (hd : Decl.var r keys cols body ∈ P.decls) :
    safe body = true ∧ (∀ z ∈ body.free, z ∈ keys ∨ z ∈ cols.map Prod.fst) ∧ cols ≠ [] ∧
      (∀ d ∈ P.decls, d.defines = some r → d = .var r keys cols body) ∧
      ∀ δ, P.dom keys body = some δ → safeTop δ = true := by
  have h := hV _ hd
  simp only [unverifiedS, List.append_eq_nil_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨ite_nil h1 (by simp), fun z hz => ?_, fun hc => ?_, fun d hd' hdr => ?_, fun δ hδ => ?_⟩
  · have := covers_iff.mp (ite_nil h2 (by simp)) z hz
    simpa using this
  · subst hc; simp at h3
  · have hlen : (P.decls.filter fun d => d.defines == some r).length = 1 := by
      have := ite_nil h4 (by simp); simpa using this
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
    have hm1 : Decl.var r keys cols body ∈ P.decls.filter fun d => d.defines == some r :=
      List.mem_filter.mpr ⟨hd, by simp [Decl.defines]⟩
    have hm2 : d ∈ P.decls.filter fun d => d.defines == some r := List.mem_filter.mpr ⟨hd', by simp [hdr]⟩
    rw [hx, List.mem_singleton] at hm1 hm2
    rw [hm1, hm2]
  · rw [← instDom_eq, hδ] at h5
    exact ite_nil h5 (by simp)

theorem verifiedS_defn {P : Program} (hV : VerifiedS P) {r : Rel} {ps : List Var} {body : Formula}
    (hd : Decl.defn r ps body ∈ P.decls) (hr : ¬ P.data r) :
    safeTop body = true ∧ ∀ p ∈ ps, p ∈ body.free := by
  have h := hV _ hd
  have hr' : r ∈ decisionRels P := by by_contra h; exact hr (data_iff.mpr h)
  simp only [unverifiedS, hr', not_true_eq_false, ↓reduceIte, List.append_eq_nil_iff] at h
  exact ⟨ite_nil h.1 (by simp), covers_iff.mp (ite_nil h.2 (by simp))⟩

theorem verifiedS_require {P : Program} (hV : VerifiedS P) {r : Rel} {keys : List Var} {δ cond : Formula}
    (hd : Decl.require r keys δ cond ∈ P.decls) :
    safe cond = true ∧ (∀ z ∈ cond.free, z ∈ keys) ∧ safeTop δ = true := by
  have h := hV _ hd
  simp only [unverifiedS, List.append_eq_nil_iff] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact ⟨ite_nil h1 (by simp), covers_iff.mp (ite_nil h2 (by simp)), ite_nil h3 (by simp)⟩

theorem verifiedS_objective {P : Program} (hV : VerifiedS P) {sense : Sense} {r : Rel} {result : Var}
    {body : Formula} (hd : Decl.objective sense r result body ∈ P.decls) :
    safeTop body = true ∧ result ∈ body.free := by
  have h := hV _ hd
  simp only [unverifiedS, List.append_eq_nil_iff] at h
  exact ⟨ite_nil h.1 (by simp), by simpa using ite_nil h.2 (by simp)⟩

/-! ## Deciding `var` declarations -/

theorem mem_varDecls {P : Program} {v : VarDecl} :
    v ∈ varDecls P ↔ Decl.var v.1 v.2.1 v.2.2.1 v.2.2.2 ∈ P.decls := by
  obtain ⟨r, keys, cols, body⟩ := v
  simp only [varDecls, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    cases d <;> simp_all
  · intro h; exact ⟨_, h, rfl⟩

theorem toSym_var (r : Rel) (k : List Value) (c : Nat) :
    (SV.lin (.var ⟨r, k, c⟩)).toSym = decisionValue r k c := by
  simp only [SV.toSym, Lin.toAffine, Lin.var, decisionValue, termsF_single]; rfl

theorem varRows_wf (r : Rel) (n : Nat) (ks : List (List Value)) : RowsWF (varRows r n ks) := by
  intro row hrow v hv
  simp only [varRows, List.mem_map] at hrow
  obtain ⟨k, -, rfl⟩ := hrow
  rcases List.mem_append.mp hv with hv | hv
  · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv; trivial
  · obtain ⟨c, -, rfl⟩ := List.mem_map.mp hv; exact Lin.WF.var _

theorem varRow_toSym (r : Rel) (n : Nat) (k : List Value) :
    (k.map SV.data ++ (List.range n).map fun c => SV.lin (.var ⟨r, k, c⟩)).map SV.toSym =
      k.map .data ++ (List.range n).map (decisionValue r k) := by
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun c _ => toSym_var r k c

theorem varRows_image {r : Rel} {n : Nat} {ks : List (List Value)} {t : List SymVal} :
    (∃ row ∈ varRows r n ks, t = row.map SV.toSym) ↔
      ∃ k ∈ ks, t = k.map .data ++ (List.range n).map (decisionValue r k) := by
  simp only [varRows, List.mem_map]
  constructor
  · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, varRow_toSym r n k⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, (varRow_toSym r n k).symm⟩

theorem sinterp_at {A B : RelsS} {q : Rel} (h : lookupS A q = lookupS B q) :
    sinterp (lookupS A) q = sinterp (lookupS B) q := by
  unfold sinterp; rw [h]

/-- The tuples of `var` relation `r` the semantics derives from `δ` under `I`. -/
def VarSet (σ : Assignment) (I : Interp) (r : Rel) (keys : List Var) (n : Nat) (δ : Formula) :
    Set (List SymVal) :=
  {t | ∃ k, (∃ μ, Sat σ I δ μ ∧ keys.map μ = k.map .data) ∧
    t = k.map .data ++ (List.range n).map (decisionValue r k)}

/-- A decided `var` declaration: its key tuples are those of its instance
domain under `I`. -/
def DecidedOK (σ : Assignment) (P : Program) (I : Interp) (e : VarDecl × List (List Value)) : Prop :=
  Decl.var e.1.1 e.1.2.1 e.1.2.2.1 e.1.2.2.2 ∈ P.decls ∧ ∃ δ, P.dom e.1.2.1 e.1.2.2.2 = some δ ∧
    ∀ k, k ∈ e.2 ↔ ∃ μ, Sat σ I δ μ ∧ e.1.2.1.map μ = k.map .data

theorem map_data_inj {k k' : List Value} (h : k.map SymVal.data = k'.map SymVal.data) : k = k' :=
  List.map_injective_iff.mpr (fun _ _ h => by cases h; rfl) h

/-- The key tuples `instances` finds, as a characterization. -/
theorem instances_iff {σ : Assignment} {T : STables} (hT : T.WF) {keys : List Var} {δ : Formula}
    (hs : safeTop δ = true) {ks : List (List Value)} (h : instances T keys δ = .ok ks) (k : List Value) :
    k ∈ ks ↔ ∃ μ, Sat σ (sinterp T) δ μ ∧ keys.map μ = k.map .data := by
  obtain ⟨h1, h2⟩ := instances_correct (σ := σ) hT hs h
  refine ⟨h1 k, fun ⟨μ, hsat, hk⟩ => ?_⟩
  obtain ⟨k', hk', he⟩ := h2 μ hsat
  rwa [map_data_inj (hk.symm.trans he)]

theorem decideVar_unsup (P : Program) (D : List Rel) (X : SState) (v : VarDecl) :
    ∃ e, (decideVar P D X v).unsupported = X.unsupported ++ e ∧
      (e = [] → ∃ δ ks, v.2.2.2.instDom P.varKeys (fun s => s ∉ D) v.2.1 = some δ ∧
        instances (lookupS X.srels) v.2.1 δ = .ok ks ∧
        decideVar P D X v = SState.mk (insertRowsS X.srels v.1 (varRows v.1 v.2.2.1.length ks)).1
          (X.decided ++ [(v, ks)]) X.unsupported) := by
  obtain ⟨r, keys, cols, body⟩ := v
  cases hδ : body.instDom P.varKeys (fun s => s ∉ D) keys with
  | none => simp only [decideVar, hδ]; exact ⟨_, rfl, fun h => by simp at h⟩
  | some δ =>
    cases hks : instances (lookupS X.srels) keys δ with
    | error e => simp only [decideVar, hδ, hks]; exact ⟨_, rfl, fun h => by simp at h⟩
    | ok ks => simp only [decideVar, hδ, hks]; exact ⟨[], by simp, fun _ => ⟨δ, ks, rfl, hks, rfl⟩⟩

theorem foldl_decideVar_unsup (P : Program) (D : List Rel) :
    ∀ (L : List VarDecl) (X : SState), ∃ e, (L.foldl (decideVar P D) X).unsupported = X.unsupported ++ e
  | [], X => ⟨[], by simp⟩
  | v :: L, X => by
    obtain ⟨e1, h1, -⟩ := decideVar_unsup P D X v
    obtain ⟨e2, h2⟩ := foldl_decideVar_unsup P D L (decideVar P D X v)
    exact ⟨e1 ++ e2, by simp only [List.foldl_cons, h2, h1, List.append_assoc]⟩

section Vars

variable {σ : Assignment} {P : Program} {Istar : Interp}

/-- While deciding the `var` declarations `done` of a stratum: their
relations are their `VarSet`, everything else is unchanged. -/
structure QV (σ : Assignment) (P : Program) (Istar : Interp) (st X : SState) (done : List VarDecl) : Prop where
  wf : (lookupS X.srels).WF
  unch : ∀ q, (∀ v ∈ done, v.1 ≠ q) → lookupS X.srels q = lookupS st.srels q
  vars : ∀ v ∈ done, ∃ δ, P.dom v.2.1 v.2.2.2 = some δ ∧
    sinterp (lookupS X.srels) v.1 = VarSet σ Istar v.1 v.2.1 v.2.2.1.length δ
  dec : ∀ e ∈ X.decided, DecidedOK σ P Istar e
  grow : ∀ e ∈ st.decided, e ∈ X.decided
  cover : ∀ v ∈ done, ∃ ks, (v, ks) ∈ X.decided

theorem decideVars_spec (hV : VerifiedS P) {st : SState} {s : List Rel} {rest : List (List Rel)}
    (hout : ∀ q, q ∉ s → (∀ s' ∈ rest, q ∉ s') → sinterp (lookupS st.srels) q = Istar q)
    (hdom : ∀ v ∈ (varDecls P).filter (·.1 ∈ s), ∀ δ, P.dom v.2.1 v.2.2.2 = some δ →
      ∀ q ∈ δ.rels, q ∉ s ∧ ∀ s' ∈ rest, q ∉ s')
    (hfacts : ∀ v ∈ (varDecls P).filter (·.1 ∈ s), sinterp (lookupS st.srels) v.1 = ∅) :
    ∀ (L : List VarDecl) (X : SState) (done : List VarDecl), (∀ v ∈ L ++ done, v ∈ (varDecls P).filter (·.1 ∈ s)) →
      QV σ P Istar st X done → (L.foldl (decideVar P (decisionRels P)) X).unsupported = X.unsupported →
      QV σ P Istar st (L.foldl (decideVar P (decisionRels P)) X) (done ++ L)
  | [], X, done, _, hq, _ => by simpa using hq
  | v :: L, X, done, hmem, hq, hu => by
    obtain ⟨e1, h1, hok⟩ := decideVar_unsup P (decisionRels P) X v
    obtain ⟨e2, h2⟩ := foldl_decideVar_unsup P (decisionRels P) L (decideVar P (decisionRels P) X v)
    simp only [List.foldl_cons] at hu ⊢
    have hu' := hu
    rw [h2, h1] at hu'
    have he1 : e1 = [] := by
      have hl := congrArg List.length hu'
      simp only [List.length_append] at hl
      exact List.eq_nil_of_length_eq_zero (by omega)
    obtain ⟨δ, ks, hδ, hks, hX'⟩ := hok he1
    have hvmem : v ∈ (varDecls P).filter (·.1 ∈ s) := hmem v (by simp)
    have hfil : ∀ w ∈ (varDecls P).filter (·.1 ∈ s), w.1 ∈ s := fun w hw => by
      simpa using (List.mem_filter.mp hw).2
    obtain ⟨r, keys, cols, body⟩ := v
    have hvd : Decl.var r keys cols body ∈ P.decls := mem_varDecls.mp (List.mem_filter.mp hvmem).1
    obtain ⟨-, -, -, huniq, hsafeδ⟩ := verifiedS_var hV hvd
    have hδP : P.dom keys body = some δ := by rw [instDom_eq]; exact hδ
    simp only at hks hX' hδ
    -- A `var` declaration of the stratum named `r` is this one.
    have hsame : ∀ w ∈ (varDecls P).filter (·.1 ∈ s), w.1 = r → w = (r, keys, cols, body) := by
      intro w hw hwr
      obtain ⟨r', keys', cols', body'⟩ := w
      simp only at hwr; subst hwr
      have := huniq _ (mem_varDecls.mp (List.mem_filter.mp hw).1) rfl
      simp only [Decl.var.injEq] at this
      obtain ⟨-, rfl, rfl, rfl⟩ := this; rfl
    -- The domain reads only relations outside the stratum: the model.
    have hagree : ∀ q ∈ δ.rels, sinterp (lookupS X.srels) q = Istar q := by
      intro q hq'
      obtain ⟨hqs, hqr⟩ := hdom _ hvmem δ hδP q hq'
      rw [sinterp_at (hq.unch q fun w hw he => hqs (he ▸ hfil w (hmem w (List.mem_append_right _ hw))))]
      exact hout q hqs hqr
    have hks_iff : ∀ k, k ∈ ks ↔ ∃ μ, Sat σ Istar δ μ ∧ keys.map μ = k.map .data := by
      intro k
      rw [instances_iff (σ := σ) hq.wf (hsafeδ δ hδP) hks k]
      simp only [sat_congr (σ := σ) δ hagree]
    have hrows := varRows_wf r cols.length ks
    have hq' : QV σ P Istar st (decideVar P (decisionRels P) X (r, keys, cols, body)) (done ++ [(r, keys, cols, body)]) := by
      rw [hX']
      refine ⟨wf_insert hq.wf hrows, fun q hq2 => ?_, fun w hw => ?_, fun e he => ?_,
        fun e he => List.mem_append_left _ (hq.grow e he), fun w hw => ?_⟩
      · have hqr : q ≠ r := fun h => hq2 (r, keys, cols, body) (by simp) h.symm
        rw [lookupS_insert_ne hqr]
        exact hq.unch q fun w hw => hq2 w (List.mem_append_left _ hw)
      · by_cases hwr : w.1 = r
        · have hw' := hsame w (hmem w (by simp at hw ⊢; tauto)) hwr
          subst hw'
          refine ⟨δ, hδP, ?_⟩
          ext t
          simp only at *
          rw [sinterp_insert hq.wf hrows, varRows_image]
          constructor
          · rintro (ht | ⟨-, k, hk, rfl⟩)
            · by_cases hd : ∃ w ∈ done, w.1 = r
              · obtain ⟨w, hwd, hwr'⟩ := hd
                have := hsame w (hmem w (List.mem_append_right _ hwd)) hwr'
                subst this
                obtain ⟨δ', hδ', hset⟩ := hq.vars _ hwd
                rw [hδP] at hδ'; cases hδ'
                rw [hset] at ht; exact ht
              · have hu2 := sinterp_at (hq.unch r fun w hw he => hd ⟨w, hw, he⟩)
                rw [hu2, hfacts _ hvmem] at ht; exact ht.elim
            · exact ⟨k, (hks_iff k).mp hk, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            exact .inr ⟨rfl, k, (hks_iff k).mpr hk, rfl⟩
        · have hwd : w ∈ done := by
            rcases List.mem_append.mp hw with h | h
            · exact h
            · simp at h; subst h; exact absurd rfl hwr
          obtain ⟨δ', hδ', hset⟩ := hq.vars w hwd
          refine ⟨δ', hδ', ?_⟩
          rw [sinterp_at (lookupS_insert_ne hwr)]; exact hset
      · rcases List.mem_append.mp he with he | he
        · exact hq.dec e he
        · simp only [List.mem_singleton] at he; subst he
          exact ⟨hvd, δ, hδP, hks_iff⟩
      · rcases List.mem_append.mp hw with hw | hw
        · obtain ⟨ks', hks'⟩ := hq.cover w hw
          exact ⟨ks', List.mem_append_left _ hks'⟩
        · simp only [List.mem_singleton] at hw; subst hw
          exact ⟨ks, by simp⟩
    have := decideVars_spec hV hout hdom hfacts L _ (done ++ [(r, keys, cols, body)])
      (fun w hw => hmem w (by simp at hw ⊢; tauto)) hq' (by rw [hu, h1, he1, List.append_nil])
    simpa using this

end Vars

/-! ## Strata of decision relations -/

theorem mem_decisionRules {P : Program} {D : List Rel} {s : List Rel} {rule : Exec.Rule} :
    rule ∈ decisionRules P D s ↔
      ∃ r ps body, rule = (r, ps, body) ∧ Decl.defn r ps body ∈ P.decls ∧ r ∈ s ∧ r ∈ D := by
  simp only [decisionRules, List.mem_filterMap]
  constructor
  · rintro ⟨d, hd, h⟩
    cases d with
    | defn r ps body =>
      simp only at h
      split at h
      · rename_i hc; cases h; exact ⟨r, ps, body, rfl, hd, hc.1, hc.2⟩
      · cases h
    | _ => simp at h
  · rintro ⟨r, ps, body, rfl, hd, hr, hD⟩
    exact ⟨_, hd, by simp [hr, hD]⟩

theorem stratumS_cases (P : Program) (D : List Rel) (fuel : Nat) (st : SState) (s : List Rel)
    (hu : (stratumS P D fuel st s).unsupported = st.unsupported) :
    let X1 := ((varDecls P).filter (·.1 ∈ s)).foldl (decideVar P D) st
    X1.unsupported = st.unsupported ∧
      ((decisionRules P D s = [] ∧ stratumS P D fuel st s = X1) ∨
       ∃ next, saturateS (decisionRules P D s) fuel X1.srels = .ok next ∧
         stratumS P D fuel st s = { X1 with srels := next }) := by
  intro X1
  obtain ⟨e, he⟩ := foldl_decideVar_unsup P D ((varDecls P).filter (·.1 ∈ s)) st
  unfold stratumS at hu ⊢
  simp only at hu ⊢
  split
  · next hr =>
    simp only [hr, ↓reduceIte] at hu
    exact ⟨hu, .inl ⟨List.isEmpty_iff.mp hr, rfl⟩⟩
  · next hr =>
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at hu ⊢
    split
    · next next hn =>
      rw [hn] at hu
      exact ⟨hu, .inr ⟨next, hn, rfl⟩⟩
    · next err hn =>
      rw [hn] at hu
      simp only at hu
      exfalso
      have hl := congrArg List.length hu
      have hl2 := congrArg List.length he
      simp only [List.length_append, List.length_map] at hl hl2
      have : (decisionRules P D s).length ≠ 0 := by
        intro h0; exact hr (List.isEmpty_iff.mpr (List.eq_nil_of_length_eq_zero h0))
      change (List.foldl (decideVar P D) st (List.filter (fun x => decide (x.1 ∈ s)) (varDecls P))).unsupported.length +
        _ = _ at hl
      omega

section Tables

variable {σ : Assignment} {P : Program} {Istar : Interp}

/-- The symbolic tables before the strata `rem`, against the model `Istar`:
data relations are the model throughout; decision relations of earlier
strata are `base`, later ones only their literal rows (and empty in `base`). -/
structure SInv (σ : Assignment) (P : Program) (Istar base : Interp) (st : SState) (rem : List (List Rel)) :
    Prop where
  wf : (lookupS st.srels).WF
  fold : Istar = (rem.map toSet).foldl (fun I R => closeOver σ P R I) base
  data : ∀ q, P.data q → sinterp (lookupS st.srels) q = Istar q
  done : ∀ q, ¬ P.data q → (∀ s ∈ rem, q ∉ s) → sinterp (lookupS st.srels) q = base q
  todo : ∀ q, ¬ P.data q → (∃ s ∈ rem, q ∈ s) →
    base q = ∅ ∧ sinterp (lookupS st.srels) q = {t | ∃ row, factRows P q row ∧ t = row.map .data}
  dec : ∀ e ∈ st.decided, DecidedOK σ P Istar e
  cover : ∀ v ∈ varDecls P, (∀ s ∈ rem, v.1 ∉ s) → ∃ ks, (v, ks) ∈ st.decided
  vars : ∀ v ∈ varDecls P, (∀ s ∈ rem, v.1 ∉ s) → ∃ δ, P.dom v.2.1 v.2.2.2 = some δ ∧
    base v.1 = VarSet σ Istar v.1 v.2.1 v.2.2.1.length δ

theorem SInv.outside {base : Interp} {st : SState} {rem : List (List Rel)} (h : SInv σ P Istar base st rem)
    {q : Rel} (hq : ∀ s ∈ rem, q ∉ s) : sinterp (lookupS st.srels) q = base q ∧ Istar q = base q := by
  have hI : Istar q = base q := by rw [h.fold]; exact foldl_off rem base hq
  refine ⟨?_, hI⟩
  by_cases hd : P.data q
  · rw [h.data q hd, hI]
  · exact h.done q hd hq

theorem not_data_var {r : Rel} {keys : List Var} {cols : List (Var × DecKind)} {body : Formula}
    (hd : Decl.var r keys cols body ∈ P.decls) : ¬ P.data r := fun h => h (.var hd)

theorem stratumS_spec (hV : VerifiedS P) (fuel : Nat) {base : Interp} {st : SState} {s : List Rel}
    {rest : List (List Rel)} (hinv : SInv σ P Istar base st (s :: rest)) (hok : StratOkS P (s :: rest))
    (hdisj : ∀ r ∈ s, ∀ s' ∈ rest, r ∉ s')
    (hu : (stratumS P (decisionRels P) fuel st s).unsupported = st.unsupported) :
    SInv σ P Istar (closeOver σ P (toSet s) base) (stratumS P (decisionRels P) fuel st s) rest := by
  classical
  obtain ⟨hpure, hdefn, hvar, -⟩ := hok
  set D := decisionRels P with hD
  set VS := (varDecls P).filter (·.1 ∈ s) with hVS
  set X1 := VS.foldl (decideVar P D) st with hX1
  set rules := decisionRules P D s with hrules
  set L := closeOver σ P (toSet s) base with hL
  obtain ⟨hX1u, hcases⟩ := stratumS_cases P D fuel st s hu
  have hVSmem : ∀ v ∈ VS, Decl.var v.1 v.2.1 v.2.2.1 v.2.2.2 ∈ P.decls ∧ v.1 ∈ s := fun v hv =>
    ⟨mem_varDecls.mp (List.mem_filter.mp hv).1, by simpa using (List.mem_filter.mp hv).2⟩
  -- A non-data relation of `s` makes every relation of `s` non-data.
  have hnd : ∀ q ∈ s, ¬ P.data q → ∀ r ∈ s, ¬ P.data r := by
    intro q hq hqd
    rcases hpure with h | h
    · exact h
    · exact absurd (h q hq) hqd
  have hfactsVar : ∀ v ∈ VS, ∀ row, ¬ factRows P v.1 row := by
    rintro v hv row ⟨rows, hd, -⟩
    obtain ⟨hvd, -⟩ := hVSmem v hv
    have := (verifiedS_var hV hvd).2.2.2.1 _ hd rfl
    cases this
  -- Deciding the `var` declarations.
  have hQ : QV σ P Istar st X1 VS := by
    have := decideVars_spec (σ := σ) (Istar := Istar) hV (st := st) (s := s) (rest := rest)
      (fun q hqs hqr => by
        obtain ⟨h1, h2⟩ := hinv.outside (q := q) (by
          intro s' hs'; rcases List.mem_cons.mp hs' with rfl | hs'
          · exact hqs
          · exact hqr s' hs')
        rw [h1, h2])
      (fun v hv δ hδ q hq => by
        obtain ⟨hvd, hvs⟩ := hVSmem v hv
        exact hvar _ _ _ _ δ hvd hvs hδ q hq)
      (fun v hv => by
        obtain ⟨hvd, hvs⟩ := hVSmem v hv
        rw [(hinv.todo v.1 (not_data_var hvd) ⟨s, List.mem_cons_self, hvs⟩).2]
        ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        exact fun row h _ => hfactsVar v hv row h)
      VS st [] (fun v hv => by rw [List.append_nil] at hv; exact hv)
      ⟨hinv.wf, fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil, hinv.dec, fun _ h => h,
        fun _ h => absurd h List.not_mem_nil⟩ hX1u
    simpa using this
  -- Relations of the stratum's rules.
  have hrule : ∀ rule ∈ rules, ∃ r ps body, rule = (r, ps, body) ∧ Decl.defn r ps body ∈ P.decls ∧
      r ∈ s ∧ ¬ P.data r := by
    intro rule h
    obtain ⟨r, ps, body, rfl, hd, hr, hrD⟩ := mem_decisionRules.mp h
    exact ⟨r, ps, body, rfl, hd, hr, fun h => data_iff.mp h hrD⟩
  have hrok : RulesOK rules := by
    intro rule h
    obtain ⟨r, ps, body, rfl, hd, -, hdat⟩ := hrule rule h
    exact verifiedS_defn hV hd hdat
  -- Outside the stratum and earlier: unchanged, and the model.
  have hearly : ∀ q, q ∉ s → (∀ s' ∈ rest, q ∉ s') → sinterp (lookupS st.srels) q = base q ∧ L q = base q := by
    intro q hqs hqr
    have hout : ∀ s' ∈ s :: rest, q ∉ s' := by
      intro s' hs'; rcases List.mem_cons.mp hs' with rfl | hs'
      · exact hqs
      · exact hqr s' hs'
    exact ⟨(hinv.outside hout).1, closeOver_off hqs⟩
  have hX1out : ∀ q, q ∉ s → lookupS X1.srels q = lookupS st.srels q :=
    fun q hq => hQ.unch q fun v hv he => hq (he ▸ (hVSmem v hv).2)
  -- The tuples of a `var` relation of the stratum: `VarSet` over the model,
  -- which is `step` over any `J` that is `base` outside the stratum.
  have hvarset : ∀ v ∈ VS, ∀ δ, P.dom v.2.1 v.2.2.2 = some δ → ∀ J : Interp, (∀ r, r ∉ s → J r = base r) →
      ∀ μ, (Sat σ J δ μ ↔ Sat σ Istar δ μ) := by
    intro v hv δ hδ J hJ μ
    obtain ⟨hvd, hvs⟩ := hVSmem v hv
    refine sat_congr δ (fun q hq => ?_) μ
    obtain ⟨hqs, hqr⟩ := hvar _ _ _ _ δ hvd hvs hδ q hq
    have hout : ∀ s' ∈ s :: rest, q ∉ s' := by
      intro s' hs'; rcases List.mem_cons.mp hs' with rfl | hs'
      · exact hqs
      · exact hqr s' hs'
    rw [hJ q hqs, (hinv.outside hout).2]
  -- `X1`, in the stratum, is below the model.
  have hX1sound : ∀ q ∈ s, ¬ P.data q → sinterp (lookupS X1.srels) q ⊆ L q := by
    intro q hq hqd t ht
    by_cases hv : ∃ v ∈ VS, v.1 = q
    · obtain ⟨v, hv, rfl⟩ := hv
      obtain ⟨δ, hδ, hset⟩ := hQ.vars v hv
      rw [hset] at ht
      obtain ⟨k, ⟨μ, hsat, hk⟩, rfl⟩ := ht
      obtain ⟨hvd, hvs⟩ := hVSmem v hv
      refine mem_closeOver.mpr fun J hbJ hcJ hoJ => hcJ v.1 hvs ?_
      exact step_var hvd hδ ((hvarset v hv δ hδ J hoJ μ).mpr hsat) hk
    · rw [sinterp_at (hQ.unch q fun v hv' he => hv ⟨v, hv', he⟩),
        (hinv.todo q hqd ⟨s, List.mem_cons_self, hq⟩).2] at ht
      obtain ⟨row, ⟨rows, hd, hr⟩, rfl⟩ := ht
      exact mem_closeOver.mpr fun J _ hcJ _ => hcJ q hq (step_facts hd hr)
  -- The rules, to a fixpoint.
  let Inv : RelsS → Prop := fun X => (lookupS X).WF ∧
    (∀ q, (∀ rule ∈ rules, rule.1 ≠ q) → lookupS X q = lookupS X1.srels q) ∧
    (∀ q, sinterp (lookupS X1.srels) q ⊆ sinterp (lookupS X) q) ∧
    (∀ q ∈ s, ¬ P.data q → sinterp (lookupS X) q ⊆ L q)
  have hInv1 : Inv X1.srels := ⟨hQ.wf, fun _ _ => rfl, fun _ => le_refl _, hX1sound⟩
  have hheadout : ∀ rule ∈ rules, rule.1 ∈ s := fun rule h => by
    obtain ⟨r, ps, body, rfl, -, hr, -⟩ := hrule rule h; exact hr
  have hstep : ∀ X next ch, Inv X → passS (lookupS X) rules (X, false) = .ok (next, ch) → Inv next := by
    rintro X next ch ⟨hw, hun, hmo, hso⟩ hp
    obtain ⟨h1, h2, -, h4, -⟩ := passS_spec hw hrok hw hp
    refine ⟨h1, fun q hq => (h4 q hq).trans (hun q hq), fun q t ht => (h2 q t).mpr (.inl (hmo q ht)),
      fun q hq hqd t ht => ?_⟩
    rcases (h2 q t).mp ht with ht | ⟨rule, hr, hrq, hs', hhs, row, hrow, rfl⟩
    · exact hso q hq hqd ht
    · obtain ⟨r, ps, body, rfl, hd, hrs, hrd⟩ := hrule rule hr
      simp only at hrq hhs; subst hrq
      obtain ⟨hsafe, hps⟩ := verifiedS_defn hV hd hrd
      obtain ⟨-, hsnd, -⟩ := headsS_correct (σ := σ) hw hsafe hps hhs
      obtain ⟨μ, hsat, he⟩ := hsnd row hrow
      rw [he]
      refine mem_closeOver.mpr fun J hbJ hcJ hoJ => ?_
      have hLJ : ∀ q, L q ⊆ J q := fun q t ht => mem_closeOver.mp ht J hbJ hcJ hoJ
      have hsatJ := sat_mono (σ := σ) (R := s) (I := sinterp (lookupS X)) (I' := J)
        (fun r' hr' => (hso r' hr' (hnd r hrs hrd r' hr')).trans (hLJ r'))
        body (fun r' hr' hns => by
          have hr'r : ∀ s' ∈ rest, r' ∉ s' := (hdefn r ps body hd hrs hrd).2 r' hr'
          rw [sinterp_at (hun r' fun rule h he => hns (he ▸ hheadout rule h)), sinterp_at (hX1out r' hns),
            (hearly r' hns hr'r).1, hoJ r' hns])
        (hdefn r ps body hd hrs hrd).1 μ hsat
      exact hcJ r hrs (step_defn hd hsatJ)
  -- The stratum's result.
  obtain ⟨X2, hX2, hInv2, hclosed, hheads, hdec2⟩ : ∃ X2 : SState, stratumS P D fuel st s = X2 ∧ Inv X2.srels ∧
      (∀ rule ∈ rules, ∀ t, HeadT (lookupS X2.srels) rule t → t ∈ sinterp (lookupS X2.srels) rule.1) ∧
      (∀ rule ∈ rules, ∃ hs, headsS (lookupS X2.srels) rule.2.1 rule.2.2 = .ok hs) ∧
      X2.decided = X1.decided := by
    rcases hcases with ⟨hr0, he⟩ | ⟨next, hn, he⟩
    · exact ⟨X1, he, hInv1, (fun rule h => by simp only [hrules, hr0, List.not_mem_nil] at h),
        (fun rule h => by simp only [hrules, hr0, List.not_mem_nil] at h), rfl⟩
    · obtain ⟨hi, hc, hh⟩ := saturateS_spec hrok Inv (fun X h => h.1) hstep fuel X1.srels next hInv1 hn
      exact ⟨{ X1 with srels := next }, he, hi, hc, hh, rfl⟩
  rw [hX2]
  obtain ⟨hw2, hun2, hmo2, hso2⟩ := hInv2
  have hunch : ∀ q, (∀ v ∈ VS, v.1 ≠ q) → (∀ rule ∈ rules, rule.1 ≠ q) →
      sinterp (lookupS X2.srels) q = sinterp (lookupS st.srels) q :=
    fun q h1 h2 => sinterp_at ((hun2 q h2).trans (hQ.unch q h1))
  have hunch_out : ∀ q, q ∉ s → sinterp (lookupS X2.srels) q = sinterp (lookupS st.srels) q :=
    fun q hq => hunch q (fun v hv he => hq (he ▸ (hVSmem v hv).2)) (fun rule h he => hq (he ▸ hheadout rule h))
  -- Completeness: the result, on the stratum, is closed under `step`.
  have hcomp : ∀ q ∈ s, ¬ P.data q → L q ⊆ sinterp (lookupS X2.srels) q := by
    intro q hq hqd t ht
    have hall := hnd q hq hqd
    let J : Interp := fun r => if r ∈ s then sinterp (lookupS X2.srels) r else base r
    have hJout : ∀ r, r ∉ s → J r = base r := fun r hr => by simp [J, hr]
    have hJ := mem_closeOver.mp ht J
      (fun r => by
        by_cases hr : r ∈ s
        · simp [hr, (hinv.todo r (hall r hr) ⟨s, List.mem_cons_self, hr⟩).1]
        · simp [J, hr])
      (fun r hr t ht => by
        change r ∈ s at hr
        simp only [J, hr, ↓reduceIte]
        rcases step_cases' ht with ⟨ps, body, ν, hd, hsat, rfl⟩ | ⟨rows, hd, row, hrow, rfl⟩ |
            ⟨keys, cols, body, δ, ν, k, hd, hδ, hsat, hk, rfl⟩
        · have hrule' : (r, ps, body) ∈ rules :=
            mem_decisionRules.mpr ⟨r, ps, body, rfl, hd, hr, by
              by_contra h; exact hall r hr (data_iff.mpr h)⟩
          have hsT : Sat σ (sinterp (lookupS X2.srels)) body ν := by
            refine (sat_congr body (fun q' hq' => ?_) ν).mp hsat
            by_cases hq's : q' ∈ s
            · simp [J, hq's]
            · have hr' := (hdefn r ps body hd hr (hall r hr)).2 q' hq'
              rw [hJout q' hq's, hunch_out q' hq's, (hearly q' hq's hr').1]
          obtain ⟨hsafe, hps⟩ := verifiedS_defn hV hd (hall r hr)
          obtain ⟨hs', hhs⟩ := hheads _ hrule'
          obtain ⟨-, -, hcpl⟩ := headsS_correct (σ := σ) hw2 hsafe hps hhs
          obtain ⟨row, hrow, he⟩ := hcpl ν hsT
          exact hclosed _ hrule' _ ⟨hs', hhs, row, hrow, he.symm⟩
        · have h0 : row.map SymVal.data ∈ sinterp (lookupS st.srels) r := by
            rw [(hinv.todo r (hall r hr) ⟨s, List.mem_cons_self, hr⟩).2]
            exact ⟨row, ⟨rows, hd, hrow⟩, rfl⟩
          have hnv : ∀ v ∈ VS, v.1 ≠ r := fun v hv he => hfactsVar v hv row (he ▸ ⟨rows, hd, hrow⟩)
          rw [← sinterp_at (hQ.unch r hnv)] at h0
          exact hmo2 r h0
        · have hv : (r, keys, cols, body) ∈ VS := List.mem_filter.mpr ⟨mem_varDecls.mpr hd, by simpa using hr⟩
          obtain ⟨δ', hδ', hset⟩ := hQ.vars _ hv
          simp only at hδ' hset
          rw [hδ] at hδ'; cases hδ'
          apply hmo2 r
          rw [hset]
          exact ⟨k, ⟨ν, (hvarset _ hv δ hδ J hJout ν).mp hsat, hk⟩, rfl⟩)
      hJout
    simpa [J, hq] using hJ
  refine ⟨hw2, ?_, fun q hq => ?_, fun q hqd hqr => ?_, fun q hqd ⟨s', hs', hqs'⟩ => ?_, ?_, fun v hv hvr => ?_,
    fun v hv hvr => ?_⟩
  · rw [hinv.fold]; simp [List.map_cons, List.foldl_cons, hL]
  · have hnv : ∀ v ∈ VS, v.1 ≠ q := fun v hv he => not_data_var (hVSmem v hv).1 (he ▸ hq)
    have hnr : ∀ rule ∈ rules, rule.1 ≠ q := fun rule h he => by
      obtain ⟨r, ps, body, rfl, -, -, hrd⟩ := hrule rule h
      simp only at he; subst he; exact hrd hq
    rw [hunch q hnv hnr]; exact hinv.data q hq
  · by_cases hqs : q ∈ s
    · exact Set.Subset.antisymm (hso2 q hqs hqd) (hcomp q hqs hqd)
    · rw [hunch_out q hqs, (hearly q hqs hqr).1, (hearly q hqs hqr).2]
  · have hqs : q ∉ s := fun h => hdisj q h s' hs' hqs'
    rw [hL, closeOver_off hqs, hunch_out q hqs]
    exact hinv.todo q hqd ⟨s', List.mem_cons_of_mem _ hs', hqs'⟩
  · rw [hdec2]; exact hQ.dec
  · rw [hdec2]
    by_cases hvs : v.1 ∈ s
    · exact hQ.cover v (List.mem_filter.mpr ⟨hv, by simpa using hvs⟩)
    · obtain ⟨ks, hks⟩ := hinv.cover v hv fun s' hs' => by
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact hvs
        · exact hvr s' hs'
      exact ⟨ks, hQ.grow _ hks⟩
  · have hvd := mem_varDecls.mp hv
    by_cases hvs : v.1 ∈ s
    · have hvVS : v ∈ VS := List.mem_filter.mpr ⟨hv, by simpa using hvs⟩
      obtain ⟨δ, hδ, hset⟩ := hQ.vars v hvVS
      refine ⟨δ, hδ, ?_⟩
      have hnr : ∀ rule ∈ rules, rule.1 ≠ v.1 := fun rule h he => by
        obtain ⟨r, ps, body, rfl, hd, -, -⟩ := hrule rule h
        simp only at he; subst he
        have := (verifiedS_var hV hvd).2.2.2.1 _ hd rfl
        cases this
      rw [← hset, ← sinterp_at (hun2 v.1 hnr)]
      exact (Set.Subset.antisymm (hso2 v.1 hvs (not_data_var hvd)) (hcomp v.1 hvs (not_data_var hvd))).symm
    · obtain ⟨δ, hδ, hset⟩ := hinv.vars v hv fun s' hs' => by
        rcases List.mem_cons.mp hs' with rfl | hs'
        · exact hvs
        · exact hvr s' hs'
      exact ⟨δ, hδ, by rw [hL, closeOver_off hvs, hset]⟩

end Tables

theorem exists_append_of {α : Type} {a b c : List α} (h : a = b ++ c) (d : List α) : ∃ e, a ++ d = b ++ e :=
  ⟨c ++ d, by rw [h, List.append_assoc]⟩

theorem stratumS_unsup (P : Program) (D : List Rel) (fuel : Nat) (st : SState) (s : List Rel) :
    ∃ e, (stratumS P D fuel st s).unsupported = st.unsupported ++ e := by
  obtain ⟨e, he⟩ := foldl_decideVar_unsup P D ((varDecls P).filter (·.1 ∈ s)) st
  unfold stratumS
  simp only
  split
  · exact ⟨e, he⟩
  · split
    · exact ⟨e, he⟩
    · exact exists_append_of he _

theorem foldl_stratumS_unsup (P : Program) (D : List Rel) (fuel : Nat) :
    ∀ (rem : List (List Rel)) (st : SState), ∃ e, (rem.foldl (stratumS P D fuel) st).unsupported = st.unsupported ++ e
  | [], st => ⟨[], by simp⟩
  | s :: rest, st => by
    obtain ⟨e1, h1⟩ := stratumS_unsup P D fuel st s
    obtain ⟨e2, h2⟩ := foldl_stratumS_unsup P D fuel rest (stratumS P D fuel st s)
    exact ⟨e1 ++ e2, by simp only [List.foldl_cons, h2, h1, List.append_assoc]⟩

section Tables

variable {σ : Assignment} {P : Program} {Istar : Interp}

theorem strata_spec (hV : VerifiedS P) (fuel : Nat) :
    ∀ (rem : List (List Rel)) (base : Interp) (st : SState), SInv σ P Istar base st rem → StratOk P rem →
      StratOkS P rem → (rem.foldl (stratumS P (decisionRels P) fuel) st).unsupported = st.unsupported →
      SInv σ P Istar ((rem.map toSet).foldl (fun I R => closeOver σ P R I) base)
        (rem.foldl (stratumS P (decisionRels P) fuel) st) []
  | [], base, st, h, _, _, _ => by simpa using h
  | s :: rest, base, st, h, hok, hokS, hu => by
    simp only [List.foldl_cons, List.map_cons] at hu ⊢
    obtain ⟨e1, h1⟩ := stratumS_unsup P (decisionRels P) fuel st s
    obtain ⟨e2, h2⟩ := foldl_stratumS_unsup P (decisionRels P) fuel rest (stratumS P (decisionRels P) fuel st s)
    have hu' := hu
    rw [h2, h1] at hu'
    have he1 : e1 = [] := by
      have hl := congrArg List.length hu'
      simp only [List.length_append] at hl
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hs1 : (stratumS P (decisionRels P) fuel st s).unsupported = st.unsupported := by rw [h1, he1, List.append_nil]
    exact strata_spec hV fuel rest _ _ (stratumS_spec hV fuel h hokS hok.1 hs1) hok.2.2 hokS.2.2.2
      (by rw [hu, hs1])

end Tables

theorem lookupS_dataRows (rels : Rels) (q : Rel) :
    lookupS (rels.map fun (r, rows) => (r, rows.map (·.map SV.data))) q = (lookupTable rels q).map (·.map SV.data) := by
  induction rels with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a, b⟩ := p
    by_cases h : q = a
    · subst h; simp [lookupS, lookupTable, List.lookup]
    · have : (q == a) = false := by simp [h]
      simp only [lookupS, lookupTable, List.map_cons, List.lookup, this] at ih ⊢
      exact ih

theorem sinterp_dataRows (rels : Rels) (q : Rel) :
    sinterp (lookupS (rels.map fun (r, rows) => (r, rows.map (·.map SV.data)))) q = tablesInterp (lookupTable rels) q := by
  ext t
  simp only [sinterp, tablesInterp, lookupS_dataRows, List.mem_map, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨row, hrow, rfl⟩, rfl⟩
    exact ⟨row, hrow, (map_toSym_data row)⟩
  · rintro ⟨row, hrow, rfl⟩
    exact ⟨_, ⟨row, hrow, rfl⟩, (map_toSym_data row).symm⟩

/-- The symbolic tables are the model, under every assignment; every `var`
declaration is decided, with the key tuples of its instance domain. -/
theorem tablesS_correct {P : Program} {strata : List (List Rel)} {fuel : Nat}
    (hR : (run P strata fuel).unverified = []) (hdiv : (final P strata fuel).2 = false)
    (hM : (model P strata fuel).unverified = []) (hU : (tablesS P strata fuel).unsupported = [])
    (σ : Assignment) :
    let st := tablesS P strata fuel
    (lookupS st.srels).WF ∧ (∀ q, sinterp (lookupS st.srels) q = P.interp σ (strata.map toSet) q) ∧
      (∀ e ∈ st.decided, DecidedOK σ P (P.interp σ (strata.map toSet)) e) ∧
      (∀ v ∈ varDecls P, ∃ ks, (v, ks) ∈ st.decided) ∧
      ∀ v ∈ varDecls P, ∃ δ, P.dom v.2.1 v.2.2.2 = some δ ∧
        P.interp σ (strata.map toSet) v.1 = VarSet σ (P.interp σ (strata.map toSet)) v.1 v.2.1 v.2.2.1.length δ := by
  intro st
  obtain ⟨hvalid, hverified⟩ := run_verified hR
  simp only [model, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hM
  obtain ⟨hMs, hMd⟩ := hM
  have hstrat : stratOkS P (decisionRels P) strata = true ∧ stratCoversS P (decisionRels P) strata = true := by
    by_contra hc
    rw [← Bool.and_eq_true] at hc
    simp [hc] at hMs
  have hVS : VerifiedS P := hMd
  have hokS := stratOkS_sound hstrat.1
  have hcov := stratCoversS_sound hstrat.2
  set Istar := P.interp σ (strata.map toSet)
  -- The data tables.
  rcases hf : final P strata fuel with ⟨rels, dv⟩
  have hfinal := final_correct (σ := σ) hvalid hverified hdiv
  rw [hf] at hfinal
  let st0 : SState := { srels := rels.map fun (r, rows) => (r, rows.map (·.map .data)), decided := [], unsupported := [] }
  have hst0 : ∀ q, sinterp (lookupS st0.srels) q = tablesInterp (lookupTable rels) q :=
    fun q => sinterp_dataRows rels q
  have hinv0 : SInv σ P Istar ⊥ st0 strata := by
    refine ⟨fun q row hrow v hv => ?_, rfl, fun q hq => ?_, fun q hqd hq => ?_, fun q hqd _ => ?_,
      fun e he => absurd he List.not_mem_nil, fun v hv hvr => ?_, fun v hv hvr => ?_⟩
    · change row ∈ lookupS (rels.map fun (r, rows) => (r, rows.map (·.map SV.data))) q at hrow
      rw [lookupS_dataRows] at hrow
      obtain ⟨row', -, rfl⟩ := List.mem_map.mp hrow
      obtain ⟨w, -, rfl⟩ := List.mem_map.mp hv; trivial
    · rw [hst0]; exact hfinal q hq
    · ext t
      simp only [hst0, tablesInterp, Pi.bot_apply, Set.bot_eq_empty, Set.mem_empty_iff_false, iff_false]
      rintro ⟨row, hrow, rfl⟩
      have := (final_nondata (strata := strata) (fuel := fuel) hqd row).mp (by rw [hf]; exact hrow)
      obtain ⟨rows, hd, -⟩ := this
      obtain ⟨s, hs, hqs⟩ := hcov _ hd q rfl hqd
      exact hq s hs hqs
    · refine ⟨rfl, ?_⟩
      ext t
      simp only [hst0, Set.mem_ofPred_eq, tablesInterp]
      constructor
      · rintro ⟨row, hrow, rfl⟩
        exact ⟨row, (final_nondata (strata := strata) (fuel := fuel) hqd row).mp (by rw [hf]; exact hrow), rfl⟩
      · rintro ⟨row, hrow, rfl⟩
        exact ⟨row, by have := (final_nondata (strata := strata) (fuel := fuel) hqd row).mpr hrow; rwa [hf] at this, rfl⟩
    · obtain ⟨hvd, -⟩ : Decl.var v.1 v.2.1 v.2.2.1 v.2.2.2 ∈ P.decls ∧ True := ⟨mem_varDecls.mp hv, trivial⟩
      obtain ⟨s, hs, hvs⟩ := hcov _ hvd v.1 rfl (not_data_var hvd)
      exact absurd hvs (hvr s hs)
    · have hvd := mem_varDecls.mp hv
      obtain ⟨s, hs, hvs⟩ := hcov _ hvd v.1 rfl (not_data_var hvd)
      exact absurd hvs (hvr s hs)
  -- The strata.
  have hst : st = ((varDecls P).filter fun v => !strata.any (v.1 ∈ ·)).foldl (decideVar P (decisionRels P))
      (strata.foldl (stratumS P (decisionRels P) fuel) st0) := by
    simp only [st, tablesS, hf]
    rfl
  have hextra : ((varDecls P).filter fun v => !strata.any (v.1 ∈ ·)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    have hvd := mem_varDecls.mp hv
    obtain ⟨s, hs, hvs⟩ := hcov _ hvd v.1 rfl (not_data_var hvd)
    simp only [Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq, not_forall, not_not]
    exact ⟨s, hs, hvs⟩
  rw [hextra, List.foldl_nil] at hst
  have hu1 : (strata.foldl (stratumS P (decisionRels P) fuel) st0).unsupported = st0.unsupported := by
    rw [← hst]; exact hU
  have hfin := strata_spec (σ := σ) (Istar := Istar) hVS fuel strata ⊥ st0 hinv0 hvalid.ok hokS hu1
  rw [← hst] at hfin
  have hI := hfin.fold
  simp only [List.map_nil, List.foldl_nil] at hI
  refine ⟨hfin.wf, fun q => ?_, hfin.dec, fun v hv => hfin.cover v hv fun s h => absurd h List.not_mem_nil,
    fun v hv => ?_⟩
  swap
  · obtain ⟨δ, hδ, hset⟩ := hfin.vars v hv fun s h => absurd h List.not_mem_nil
    exact ⟨δ, hδ, by rw [hI]; exact hset⟩
  by_cases hq : P.data q
  · exact hfin.data q hq
  · rw [hfin.done q hq fun s h => absurd h List.not_mem_nil, ← hI]

/-! ## The model -/

/-- The integrality of a decision of kind `k` with value `q`. -/
def KindHolds : DecKind → ℚ → Prop
  | .real, _ => True
  | .integer, q => ∃ n : ℤ, q = n
  | .binary, q => q = 0 ∨ q = 1

/-- Rows that exist and hold. -/
def RowsHold (σ : Assignment) (o : Except String (Option (List Row))) : Prop :=
  ∃ rs, o = .ok (some rs) ∧ ∀ r ∈ rs, r.holds σ

/-- Alternatives that exist, one of which holds. -/
def DnfHolds (σ : Assignment) (o : Except String Dnf) : Prop :=
  ∃ d, o = .ok d ∧ Dnf.holds σ d

/-- `σ` satisfies the emitted model: every decision's bounds and integrality,
some alternative of every requirement instance. -/
def ModelHolds (σ : Assignment) (m : Model) : Prop :=
  (∀ d ∈ m.decisions, RowsHold σ d.rows ∧ KindHolds d.kind (σ ⟨d.rel, d.keys, d.col⟩)) ∧
  ∀ i ∈ m.requirements, DnfHolds σ i.rows

/-- No rows of the model are an error (a constraint outside what solvers
accept); the oracle emits these as `{"error": …}`. -/
def NoErrors (m : Model) : Prop :=
  (∀ d ∈ m.decisions, ∃ o, d.rows = .ok o) ∧ ∀ i ∈ m.requirements, ∃ o, i.rows = .ok o

theorem mem_decisionsOf {ST : STables} {e : VarDecl × List (List Value)} {d : Decision} :
    d ∈ decisionsOf ST e ↔ ∃ k ∈ e.2, ∃ c x kind, e.1.2.2.1[c]? = some (x, kind) ∧
      d = { rel := e.1.1, keys := k, col := c, kind,
            rows := bodyRows ST e.1.2.2.2 (decisionEnv e.1.1 e.1.2.1 e.1.2.2.1 k) } := by
  obtain ⟨⟨r, keys, cols, body⟩, ks⟩ := e
  simp only [decisionsOf, List.mem_flatMap, List.mem_map, Prod.exists]
  constructor
  · rintro ⟨k, hk, x, kind, c, hc, rfl⟩
    exact ⟨k, hk, c, x, kind, List.mk_mem_zipIdx_iff_getElem?.mp hc, rfl⟩
  · rintro ⟨k, hk, c, x, kind, hc, rfl⟩
    exact ⟨k, hk, x, kind, c, List.mk_mem_zipIdx_iff_getElem?.mpr hc, rfl⟩

theorem requirementOf_spec {ST : STables} {d : Decl} :
    (∀ i ∈ (requirementOf ST d).1, ∃ r keys δ cond ks, d = .require r keys δ cond ∧
      instances ST keys δ = .ok ks ∧
      ∃ k ∈ ks, i = { rel := r, keys := k, rows := instanceRows ST cond (instanceEnv keys k) }) ∧
    ∀ {r keys δ cond}, d = .require r keys δ cond → (requirementOf ST d).2 = [] →
      ∃ ks, instances ST keys δ = .ok ks ∧
        ∀ k ∈ ks, { rel := r, keys := k, rows := instanceRows ST cond (instanceEnv keys k) } ∈ (requirementOf ST d).1 := by
  constructor
  · intro i hi
    cases d with
    | require r keys δ cond =>
      simp only [requirementOf] at hi
      split at hi
      · cases hi
      · next ks hks =>
        obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hi
        exact ⟨r, keys, δ, cond, ks, rfl, hks, k, hk, rfl⟩
    | _ => simp [requirementOf] at hi
  · intro r keys δ cond hd hu
    subst hd
    simp only [requirementOf] at hu ⊢
    split at hu
    · cases hu
    · next ks hks =>
      refine ⟨ks, hks, fun k hk => ?_⟩
      simp only [hks]
      exact List.mem_map.mpr ⟨k, hk, rfl⟩

theorem append_cons_ne {α : Type} (a : List α) (b : α) (c : List α) : ¬ (a ++ b :: c = a) := by
  intro h; have := congrArg List.length h; simp at this

/-- A requirement's instances do not depend on the decisions: under every
assignment, the program's interpretation selects the same key tuples (those
`instances` computes over the symbolic tables, which no assignment enters),
assuming only what the oracle reports itself. The domain is evaluated over
the symbolic tables, where a key tuple is data: a domain whose instances
depended on decision values is reported as unsupported. -/
theorem requirement_instances_indep {P : Program} {strata : List (List Rel)} {fuel : Nat}
    (hR : (run P strata fuel).unverified = []) (hdiv : (run P strata fuel).diverged = false)
    (hM : (model P strata fuel).unverified = []) (hU : (model P strata fuel).unsupported = [])
    {r : Rel} {keys : List Var} {δ cond : Formula} (hd : Decl.require r keys δ cond ∈ P.decls)
    (σ σ' : Assignment) (k : List Value) :
    (∃ μ, Sat σ (P.interp σ (strata.map toSet)) δ μ ∧ keys.map μ = k.map .data) ↔
      (∃ μ, Sat σ' (P.interp σ' (strata.map toSet)) δ μ ∧ keys.map μ = k.map .data) := by
  classical
  rw [run_diverged] at hdiv
  set st := tablesS P strata fuel with hst
  set ST := lookupS st.srels with hST
  have hU' := hU
  simp only [model, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hU'
  obtain ⟨hUt, hUr⟩ := hU'
  obtain ⟨hT, hTI, -, -, -⟩ := tablesS_correct hR hdiv hM hUt σ
  obtain ⟨-, hTI', -, -, -⟩ := tablesS_correct hR hdiv hM hUt σ'
  have hM' := hM
  simp only [model, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hM'
  obtain ⟨-, -, hsδ⟩ := verifiedS_require hM'.2 hd
  obtain ⟨ks, hks, -⟩ := (requirementOf_spec (ST := ST)).2 rfl (hUr _ hd)
  have e1 := instances_iff (σ := σ) hT hsδ hks k
  have e2 := instances_iff (σ := σ') hT hsδ hks k
  rw [funext hTI] at e1
  rw [funext hTI'] at e2
  exact e1.symm.trans e2

/-- The oracle's solver model is the program's: an assignment satisfies the
emitted decisions (bounds, integrality) and requirement instances exactly
when it satisfies `Program.Satisfies`, and every objective value is
`Program.ObjectiveIs`, assuming only what the oracle reports itself. -/
theorem model_correct {P : Program} {strata : List (List Rel)} {fuel : Nat}
    (hR : (run P strata fuel).unverified = []) (hdiv : (run P strata fuel).diverged = false)
    (hM : (model P strata fuel).unverified = []) (hU : (model P strata fuel).unsupported = [])
    (hE : NoErrors (model P strata fuel)) (σ : Assignment) :
    (ModelHolds σ (model P strata fuel) ↔ P.Satisfies (strata.map toSet) σ) ∧
    ∀ o ∈ (model P strata fuel).objectives, ∀ l, o.value = .ok l →
      P.ObjectiveIs (strata.map toSet) o.rel σ (l.toAffine.eval σ) := by
  classical
  rw [run_diverged] at hdiv
  set st := tablesS P strata fuel with hst
  set ST := lookupS st.srels with hST
  set I := P.interp σ (strata.map toSet) with hI
  have hU' := hU
  simp only [model, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hU'
  obtain ⟨hUt, hUr⟩ := hU'
  obtain ⟨hT, hTI, hdec, hcov, hvset⟩ := tablesS_correct hR hdiv hM hUt σ
  have hTI' : sinterp ST = I := funext hTI
  have hM' := hM
  simp only [model, List.append_eq_nil_iff, List.flatMap_eq_nil_iff] at hM'
  have hVS : VerifiedS P := hM'.2
  have hmdec : (model P strata fuel).decisions = st.decided.flatMap (decisionsOf ST) := rfl
  have hmreq : (model P strata fuel).requirements =
      P.decls.flatMap fun d => (requirementOf ST d).1 := rfl
  -- Decisions.
  have hdecs : ∀ d ∈ (model P strata fuel).decisions, ∃ r keys cols body ks δ k c x,
      Decl.var r keys cols body ∈ P.decls ∧ ((r, keys, cols, body), ks) ∈ st.decided ∧ P.dom keys body = some δ ∧
      (∀ k, k ∈ ks ↔ ∃ μ, Sat σ I δ μ ∧ keys.map μ = k.map .data) ∧ k ∈ ks ∧ cols[c]? = some (x, d.kind) ∧
      d = { rel := r, keys := k, col := c, kind := d.kind, rows := bodyRows ST body (decisionEnv r keys cols k) } := by
    intro d hd
    rw [hmdec, List.mem_flatMap] at hd
    obtain ⟨⟨⟨r, keys, cols, body⟩, ks⟩, he, hd⟩ := hd
    obtain ⟨hvd, δ, hδ, hks⟩ := hdec _ he
    obtain ⟨k, hk, c, x, kind, hc, rfl⟩ := mem_decisionsOf.mp hd
    exact ⟨r, keys, cols, body, ks, δ, k, c, x, hvd, he, hδ, hks, hk, hc, rfl⟩
  -- The tuple of a decision of `var` relation `r` at keys `k` is in the model.
  have htuple : ∀ r keys cols body, Decl.var r keys cols body ∈ P.decls → ∀ δ, P.dom keys body = some δ →
      ∀ k', (k'.map SymVal.data ++ (List.range cols.length).map (decisionValue r k') ∈ I r ↔
        ∃ μ, Sat σ I δ μ ∧ keys.map μ = k'.map .data) := by
    intro r keys cols body hvd δ hδ k'
    obtain ⟨δ', hδ', hset⟩ := hvset (r, keys, cols, body) (mem_varDecls.mpr hvd)
    simp only at hδ' hset
    rw [hδ] at hδ'; cases hδ'
    have hset' : I r = VarSet σ I r keys cols.length δ := hset
    rw [hset']
    constructor
    · rintro ⟨k, hkμ, he⟩
      have h2 := List.append_inj' he (by simp)
      rwa [map_data_inj h2.1]
    · intro h; exact ⟨k', h, rfl⟩
  have hkind : ∀ (p : DecVar × DecKind), (match p.2 with
      | .real => True
      | .integer => ∃ n : ℤ, σ p.1 = n
      | .binary => σ p.1 = 0 ∨ σ p.1 = 1) ↔ KindHolds p.2 (σ p.1) := by
    rintro ⟨x, k⟩; cases k <;> rfl
  refine ⟨⟨fun ⟨hmd, hmr⟩ => ?_, fun hsat => ?_⟩, fun o ho l hl => ?_⟩
  · -- The model's rows imply the program.
    refine ⟨fun p hp => ?_, fun r keys cols body hvd δ hδ ν k hsat hk => ?_, fun r keys δ cond hrd ν hsat => ?_⟩
    · obtain ⟨⟨r0, k0, c0⟩, kd⟩ := p
      obtain ⟨r, keys, cols, body, hvd, hrel, hcol, hmem⟩ := hp
      simp only at hrel hcol hmem; subst hrel
      refine (hkind _).mpr ?_
      obtain ⟨ks, hks⟩ := hcov _ ((mem_varDecls (v := (r0, keys, cols, body))).mpr hvd)
      obtain ⟨-, δ, hδ, hks_iff⟩ := hdec _ hks
      simp only at hδ hks_iff
      have hkey := (htuple r0 keys cols body hvd δ hδ k0).mp hmem
      obtain ⟨⟨x, kind⟩, hc, hck⟩ : ∃ xk, cols[c0]? = some xk ∧ xk.2 = kd := by
        rw [List.getElem?_map] at hcol
        cases h : cols[c0]? with
        | none => simp [h] at hcol
        | some xk => simp only [h, Option.map_some, Option.some.injEq] at hcol; exact ⟨xk, rfl, hcol⟩
      simp only at hck; subst hck
      have hd : Decision.mk r0 k0 c0 kind (bodyRows ST body (decisionEnv r0 keys cols k0)) ∈
          (model P strata fuel).decisions := by
        rw [hmdec, List.mem_flatMap]
        exact ⟨_, hks, mem_decisionsOf.mpr ⟨k0, (hks_iff _).mpr hkey, c0, x, kind, hc, rfl⟩⟩
      exact (hmd _ hd).2
    · obtain ⟨hsafe, hfree, hne, -, -⟩ := verifiedS_var hVS hvd
      obtain ⟨ks, hks⟩ := hcov _ ((mem_varDecls (v := (r, keys, cols, body))).mpr hvd)
      obtain ⟨-, δ', hδ', hks_iff⟩ := hdec _ hks
      simp only at hδ' hks_iff
      rw [hδ] at hδ'; cases hδ'
      have hkk : k ∈ ks := (hks_iff k).mpr ⟨ν, hsat, hk⟩
      obtain ⟨⟨x, kind⟩, hc⟩ : ∃ xk, cols[0]? = some xk := by
        cases cols with
        | nil => exact absurd rfl hne
        | cons xk _ => exact ⟨xk, rfl⟩
      have hd : Decision.mk r k 0 kind (bodyRows ST body (decisionEnv r keys cols k)) ∈
          (model P strata fuel).decisions := by
        rw [hmdec, List.mem_flatMap]
        exact ⟨_, hks, mem_decisionsOf.mpr ⟨k, hkk, 0, x, kind, hc, rfl⟩⟩
      obtain ⟨rs, hrs, hhold⟩ := (hmd _ hd).1
      have hmean := decision_correct hT hsafe hfree hk hrs σ
      rw [hTI'] at hmean
      exact hmean.mp hhold
    · obtain ⟨hsafe, hfree, hsδ⟩ := verifiedS_require hVS hrd
      have hu0 := hUr _ hrd
      obtain ⟨ks, hks, hmemi⟩ := (requirementOf_spec (ST := ST)).2 rfl hu0
      have hrows : ∀ k ∈ ks, ∃ o, instanceRows ST cond (instanceEnv keys k) = .ok o := by
        intro k hk
        have hi := hmemi k hk
        have : Instance.mk r k (instanceRows ST cond (instanceEnv keys k)) ∈ (model P strata fuel).requirements := by rw [hmreq, List.mem_flatMap]; exact ⟨_, hrd, hi⟩
        exact hE.2 _ this
      have hreq := requirement_correct hT hsafe hsδ hfree hks hrows σ
      rw [hTI'] at hreq
      refine hreq.mp (fun k hk => ?_) ν hsat
      have hi := hmemi k hk
      have : Instance.mk r k (instanceRows ST cond (instanceEnv keys k)) ∈ (model P strata fuel).requirements := by rw [hmreq, List.mem_flatMap]; exact ⟨_, hrd, hi⟩
      exact hmr _ this
  · -- The program implies the model's rows.
    obtain ⟨hint, hbnd, hreqs⟩ := hsat
    refine ⟨fun d hd => ?_, fun i hi => ?_⟩
    · obtain ⟨r, keys, cols, body, ks, δ, k, c, x, hvd, he, hδ, hks, hk, hc, hdeq⟩ := hdecs d hd
      obtain ⟨hsafe, hfree, -, -, -⟩ := verifiedS_var hVS hvd
      obtain ⟨μ, hμ, hkμ⟩ := (hks k).mp hk
      obtain ⟨o, ho⟩ := hE.1 d hd
      rw [hdeq] at ho
      simp only at ho
      have hmean := decision_correct hT hsafe hfree hkμ ho σ
      rw [hTI'] at hmean
      have hb := hbnd r keys cols body hvd δ hδ μ k hμ hkμ
      refine ⟨?_, ?_⟩
      · rw [hdeq]
        cases o with
        | none => exact absurd hb hmean
        | some rs => exact ⟨rs, ho, hmean.mpr hb⟩
      · have hp : ((⟨r, k, c⟩ : DecVar), d.kind) ∈ P.decisions I := by
          refine ⟨r, keys, cols, body, hvd, rfl, ?_, (htuple r keys cols body hvd δ hδ k).mpr ⟨μ, hμ, hkμ⟩⟩
          simp [List.getElem?_map, hc]
        have := (hkind _).mp (hint _ hp)
        rw [hdeq]; exact this
    · rw [hmreq, List.mem_flatMap] at hi
      obtain ⟨dcl, hdcl, hi⟩ := hi
      obtain ⟨r, keys, δ, cond, ks, rfl, hks, k, hk, rfl⟩ := (requirementOf_spec (ST := ST)).1 i hi
      obtain ⟨hsafe, hfree, hsδ⟩ := verifiedS_require hVS hdcl
      have hrows : ∀ k ∈ ks, ∃ o, instanceRows ST cond (instanceEnv keys k) = .ok o := by
        intro k hk
        have hi' := ((requirementOf_spec (ST := ST)).2 rfl (hUr _ hdcl))
        obtain ⟨ks', hks', hmemi⟩ := hi'
        rw [hks] at hks'; cases hks'
        have : Instance.mk r k (instanceRows ST cond (instanceEnv keys k)) ∈ (model P strata fuel).requirements := by
          rw [hmreq, List.mem_flatMap]; exact ⟨_, hdcl, hmemi k hk⟩
        exact hE.2 _ this
      have hreq := requirement_correct hT hsafe hsδ hfree hks hrows σ
      rw [hTI'] at hreq
      exact hreq.mpr (hreqs r keys δ cond hdcl) k hk
  · -- Objectives.
    obtain ⟨dcl, hdcl, ho⟩ := List.mem_filterMap.mp ho
    cases dcl with
    | objective sense r result body =>
      simp only [objectiveOf, Option.some.injEq] at ho
      subst ho
      obtain ⟨hsafe, hres⟩ := verifiedS_objective hVS hdcl
      obtain ⟨t, h1, h2, h3⟩ := objective_correct hT hsafe hres hl σ
      rw [hTI'] at h1 h2
      exact ⟨sense, result, body, hdcl, t, h1, h2, h3⟩
    | _ => simp [objectiveOf] at ho

end

end Mica.Sym
