import Mica.ExecSym
import Mica.Semantics
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The symbolic evaluator computes the specification (quantifier-free part)

Relates `Mica.Sym` (computable, affine forms as lists) to `Sat` (affine
forms as `Mica.Affine`, finitely supported functions):

* `Lin.toAffine`: a well-formed `Lin` (no repeated variable, no zero
  coefficient) denotes an `Affine`; `add`, `smul`, `sub` are `+`, `•`, `-`,
  and `Lin.same` is equality of the denoted forms (`same_iff`);
* `symBinS_spec`, `compareS_spec`, `evalTermS_spec`: symbolic arithmetic,
  comparisons and terms are `symBin`, `symCompare`, `evalTerm`;
* `dnf_qf`: on formulas without quantifiers and aggregates, an assignment
  satisfies some alternative of `dnf` exactly when it satisfies the formula
  (`Sat` over the tables' interpretation `sinterp`); a negation is
  `negDnf`, complemented rows distributed (`negDnf_holds`);
* `dnf_sound`: on formulas without negation and aggregates (quantifiers
  allowed), an assignment satisfying some alternative satisfies the formula;
* `conjunction_spec`: the rows emitted for a conjunctive body (a `var`
  body's bounds) hold exactly when some alternative does; `instance_sound`,
  `instance_exact` combine these. `normalize_spec`: a requirement instance's
  emitted alternatives hold exactly when its disjunction does.

Hypotheses: the tables are well formed (`STables.WF`; `Sym.model` builds them
from decision variables and evaluated values). Candidates and emitted rows
are checked well formed at run time (`SV.wfb`, `conjunction`).

`Mica.ExecSymFull` extends these to every `safe` formula (quantifiers and
aggregates over decision values included), and `Mica.ExecSymModel` to the
pieces the model is assembled from.
-/

namespace Mica.Sym

open Mica Exec

noncomputable section

def DV.toDec (x : DV) : DecVar := ⟨x.rel, x.keys, x.col⟩

theorem DV.toDec_injective : Function.Injective DV.toDec := by
  rintro ⟨r, k, c⟩ ⟨r', k', c'⟩ h
  simp only [DV.toDec, DecVar.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h; rfl

def termsF (ts : List (DV × Rat)) : DecVar →₀ ℚ := (ts.map fun p => Finsupp.single p.1.toDec p.2).sum

def Lin.toAffine (l : Lin) : Affine := (l.c, termsF l.ts)

/-- No repeated variable, no zero coefficient. -/
def Lin.WF (l : Lin) : Prop := (l.ts.map (·.1)).Nodup ∧ ∀ p ∈ l.ts, p.2 ≠ 0

def SV.toSym : SV → SymVal
  | .data v => .data v
  | .lin l => .affine l.toAffine

def SV.WF : SV → Prop
  | .data _ => True
  | .lin l => l.WF

theorem termsF_nil : termsF [] = 0 := rfl

theorem termsF_cons (p : DV × Rat) (ts) : termsF (p :: ts) = Finsupp.single p.1.toDec p.2 + termsF ts := by
  simp [termsF]

theorem termsF_append (ts us) : termsF (ts ++ us) = termsF ts + termsF us := by
  simp [termsF]

/-- A variable without an entry has coefficient 0. -/
theorem termsF_apply_of_not_mem {ts : List (DV × Rat)} {x : DV} (hx : x ∉ ts.map (·.1)) :
    termsF ts x.toDec = 0 := by
  induction ts with
  | nil => rfl
  | cons q ts ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hx
    rw [termsF_cons, Finsupp.add_apply, Finsupp.single_apply, if_neg, ih hx.2]
    · simp
    · intro h; exact hx.1 (DV.toDec_injective h).symm

/-- With distinct variables, the coefficient of `x` is its entry. -/
theorem termsF_apply_of_mem {ts : List (DV × Rat)} (hn : (ts.map (·.1)).Nodup) {p : DV × Rat}
    (hp : p ∈ ts) : termsF ts p.1.toDec = p.2 := by
  induction ts with
  | nil => cases hp
  | cons q ts ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rw [termsF_cons, Finsupp.add_apply]
    rcases List.mem_cons.mp hp with rfl | hp
    · have : termsF ts p.1.toDec = 0 :=
        termsF_apply_of_not_mem fun h => hn.1 (by simpa using h)
      simp [this]
    · rw [ih hn.2 hp, Finsupp.single_apply, if_neg]; · simp
      intro h
      exact hn.1 ⟨p, hp, (DV.toDec_injective h).symm⟩

/-- Well-formed terms denote 0 only when empty. -/
theorem termsF_eq_zero {ts : List (DV × Rat)} (hn : (ts.map (·.1)).Nodup) (hz : ∀ p ∈ ts, p.2 ≠ 0) :
    termsF ts = 0 ↔ ts = [] := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  cases ts with
  | nil => rfl
  | cons p ts =>
    have := termsF_apply_of_mem hn (List.mem_cons_self ..)
    rw [h] at this
    exact absurd this.symm (hz p (List.mem_cons_self ..))

theorem termsF_filter_ne {ts : List (DV × Rat)} (x : DV) (p : Rat) (hn : (ts.map (·.1)).Nodup)
    (hx : (x, p) ∈ ts) : termsF (ts.filter (·.1 ≠ x)) = termsF ts - Finsupp.single x.toDec p := by
  induction ts with
  | nil => cases hx
  | cons q ts ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp hx with rfl | hx
    · have hf : ts.filter (fun r => !decide (r.1 = x)) = ts := List.filter_eq_self.mpr fun r hr => by
        simp only [Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
        intro he; exact hn.1 ⟨r, hr, he⟩
      simp [List.filter_cons, hf, termsF_cons]
    · have hq : q.1 ≠ x := fun he => hn.1 ⟨(x, p), hx, he.symm⟩
      simp only [List.filter_cons, ne_eq, hq, not_false_eq_true, decide_true, ↓reduceIte, termsF_cons,
        ih hn.2 hx]
      abel

theorem termsF_map_update {ts : List (DV × Rat)} (x : DV) (p q : Rat) (hn : (ts.map (·.1)).Nodup)
    (hx : (x, p) ∈ ts) :
    termsF (ts.map fun r => if r.1 = x then (x, r.2 + q) else r) = termsF ts + Finsupp.single x.toDec q := by
  induction ts with
  | nil => cases hx
  | cons s ts ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    by_cases hs : s.1 = x
    · have hm : ∀ r ∈ ts, (fun r : DV × Rat => if r.1 = x then (x, r.2 + q) else r) r = r :=
        fun r hr => by simp only; rw [if_neg (fun he => hn.1 ⟨r, hr, he.trans hs.symm⟩)]
      rw [List.map_cons, List.map_congr_left hm, List.map_id', termsF_cons, termsF_cons, if_pos hs,
        Finsupp.single_add, hs]
      abel
    · have hx' : (x, p) ∈ ts := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd (by rw [← h]) hs
        · exact h
      rw [List.map_cons, termsF_cons, termsF_cons, if_neg hs, ih hn.2 hx']
      abel

theorem addTerm_spec {ts : List (DV × Rat)} (x : DV) (q : Rat) (hn : (ts.map (·.1)).Nodup)
    (hz : ∀ p ∈ ts, p.2 ≠ 0) :
    termsF (Lin.addTerm ts x q) = termsF ts + Finsupp.single x.toDec q ∧
      ((Lin.addTerm ts x q).map (·.1)).Nodup ∧ ∀ p ∈ Lin.addTerm ts x q, p.2 ≠ 0 := by
  unfold Lin.addTerm
  by_cases hq : q = 0
  · subst hq; simp only [↓reduceIte, Finsupp.single_zero, add_zero]; exact ⟨trivial, hn, hz⟩
  rw [if_neg hq]
  cases hf : ts.find? (·.1 = x) with
  | none =>
    have hx : x ∉ ts.map (·.1) := by
      simp only [List.mem_map, not_exists, not_and]
      intro p hp he
      have := List.find?_eq_none.mp hf p hp
      simp [he] at this
    refine ⟨by rw [termsF_append, termsF_cons, termsF_nil, add_zero], ?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨hn, List.nodup_singleton _, ?_⟩
      intro a ha b hb; simp only [List.mem_singleton] at hb; subst hb; exact fun he => hx (he ▸ ha)
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact hz p hp
      · simp only [List.mem_singleton] at hp; subst hp; exact hq
  | some s =>
    obtain ⟨y, p⟩ := s
    have hm := List.mem_of_find?_eq_some hf
    have hy : y = x := by simpa using List.find?_some hf
    subst hy
    simp only
    by_cases hpq : p + q = 0
    · rw [if_pos hpq, termsF_filter_ne y p hn hm]
      refine ⟨?_, ?_, fun r hr => hz r (List.mem_of_mem_filter hr)⟩
      · have : q = -p := by linarith
        subst this; rw [Finsupp.single_neg]; abel
      · exact hn.sublist (List.filter_sublist.map _)
    · rw [if_neg hpq, termsF_map_update y p q hn hm]
      refine ⟨rfl, ?_, ?_⟩
      · have : (ts.map fun r : DV × Rat => if r.1 = y then (y, r.2 + q) else r).map (·.1) =
            ts.map (·.1) := by
          rw [List.map_map]; congr 1; funext r; simp only [Function.comp]; split <;> simp_all
        rw [this]; exact hn
      · intro r hr
        obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
        by_cases he : r0.1 = y
        · simp only [he, ↓reduceIte]
          have h1 := termsF_apply_of_mem hn hr0
          have h2 := termsF_apply_of_mem hn hm
          rw [he] at h1; simp only at h2
          rw [← h1, h2]; exact hpq
        · simp only [he, ↓reduceIte]; exact hz r0 hr0

theorem Lin.WF.const (q : Rat) : (Lin.const q).WF := ⟨List.nodup_nil, fun _ h => by cases h⟩

theorem Lin.WF.var (x : DV) : (Lin.var x).WF :=
  ⟨List.nodup_singleton _, fun p hp => by simp [Lin.var] at hp; subst hp; simp⟩

theorem foldl_addTerm (us ts : List (DV × Rat)) (hn : (ts.map (·.1)).Nodup) (hz : ∀ p ∈ ts, p.2 ≠ 0) :
    let r := us.foldl (fun acc (p : DV × Rat) => Lin.addTerm acc p.1 p.2) ts
    termsF r = termsF ts + termsF us ∧ (r.map (·.1)).Nodup ∧ ∀ p ∈ r, p.2 ≠ 0 := by
  induction us generalizing ts with
  | nil => simp only [List.foldl_nil, termsF_nil, add_zero]; exact ⟨trivial, hn, hz⟩
  | cons u us ih =>
    obtain ⟨h1, h2, h3⟩ := addTerm_spec u.1 u.2 hn hz
    obtain ⟨k1, k2, k3⟩ := ih _ h2 h3
    refine ⟨?_, k2, k3⟩
    simp only [List.foldl_cons]
    rw [k1, h1, termsF_cons]; abel

theorem Lin.add_spec {a b : Lin} (ha : a.WF) : (a.add b).toAffine = a.toAffine + b.toAffine ∧ (a.add b).WF := by
  obtain ⟨h1, h2, h3⟩ := foldl_addTerm b.ts a.ts ha.1 ha.2
  exact ⟨Prod.ext rfl h1, h2, h3⟩

theorem Lin.smul_spec {a : Lin} (k : Rat) (ha : a.WF) : (a.smul k).toAffine = k • a.toAffine ∧ (a.smul k).WF := by
  unfold Lin.smul
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte, zero_smul]; exact ⟨rfl, Lin.WF.const 0⟩
  rw [if_neg hk]
  refine ⟨Prod.ext rfl ?_, ?_, ?_⟩
  · show termsF (a.ts.map fun p => (p.1, k * p.2)) = k • termsF a.ts
    induction a.ts with
    | nil => simp [termsF_nil]
    | cons p ts ih => simp only [List.map_cons, termsF_cons, ih, smul_add, Finsupp.smul_single, smul_eq_mul]
  · show ((a.ts.map fun p => (p.1, k * p.2)).map (·.1)).Nodup
    rw [List.map_map]; exact ha.1
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact mul_ne_zero hk (ha.2 q hq)

theorem Lin.sub_spec {a b : Lin} (ha : a.WF) (hb : b.WF) :
    (a.sub b).toAffine = a.toAffine - b.toAffine ∧ (a.sub b).WF := by
  obtain ⟨s1, s2⟩ := Lin.smul_spec (-1) hb
  obtain ⟨a1, a2⟩ := Lin.add_spec (b := b.smul (-1)) ha
  refine ⟨?_, a2⟩
  show (a.add (b.smul (-1))).toAffine = _
  rw [a1, s1, neg_one_smul, sub_eq_add_neg]

theorem Lin.isConst_iff {a : Lin} (ha : a.WF) : a.isConst = true ↔ a.toAffine.2 = 0 := by
  simp only [Lin.isConst, List.isEmpty_iff, Lin.toAffine]
  exact (termsF_eq_zero ha.1 ha.2).symm

/-- `same` is equality of the denoted affine forms. -/
theorem Lin.same_iff {a b : Lin} (ha : a.WF) (hb : b.WF) : a.same b = true ↔ a.toAffine = b.toAffine := by
  obtain ⟨d1, d2⟩ := Lin.sub_spec ha hb
  simp only [Lin.same, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff]
  rw [← termsF_eq_zero d2.1 d2.2, ← sub_eq_zero (a := a.toAffine)]
  rw [← d1]
  constructor
  · rintro ⟨h1, h2⟩; exact Prod.ext h1 h2
  · intro h; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-! ## Values and terms -/

theorem Lin.toAffine_const (q : Rat) : (Lin.const q).toAffine = (q, 0) := rfl

theorem SV.lin?_spec {u : SV} (hu : u.WF) :
    (u.lin?).map Lin.toAffine = u.toSym.affine? ∧ ∀ l, u.lin? = some l → l.WF := by
  cases u with
  | data v =>
    refine ⟨?_, fun l hl => ?_⟩
    · simp only [SV.lin?, SV.toSym, SymVal.affine?, Option.map_map]; rfl
    · simp only [SV.lin?, Option.map_eq_some_iff] at hl
      obtain ⟨q, -, rfl⟩ := hl; exact Lin.WF.const q
  | lin l => exact ⟨rfl, fun l' h => by cases h; exact hu⟩

theorem SV.same_iff {u w : SV} (hu : u.WF) (hw : w.WF) : u.same w = true ↔ u.toSym = w.toSym := by
  cases u <;> cases w <;> simp only [SV.same, SV.toSym, beq_iff_eq, SymVal.data.injEq, SymVal.affine.injEq,
    reduceCtorEq, Bool.false_eq_true]
  exact Lin.same_iff hu hw

theorem SV.beq_iff {u w : SV} (hu : u.WF) (hw : w.WF) : (u == w) = true ↔ u.toSym = w.toSym :=
  SV.same_iff hu hw

theorem SV.list_beq_iff : ∀ {l l' : List SV}, (∀ v ∈ l, v.WF) → (∀ v ∈ l', v.WF) →
    ((l == l') = true ↔ l.map SV.toSym = l'.map SV.toSym)
  | [], [], _, _ => by simp
  | [], _ :: _, _, _ => by simp
  | _ :: _, [], _, _ => by simp
  | u :: l, w :: l', h, h' => by
    simp only [List.cons_beq_cons, Bool.and_eq_true, List.map_cons, List.cons.injEq]
    rw [SV.beq_iff (h u (List.mem_cons_self ..)) (h' w (List.mem_cons_self ..)),
      SV.list_beq_iff (fun v hv => h v (List.mem_cons_of_mem _ hv)) (fun v hv => h' v (List.mem_cons_of_mem _ hv))]

/-- The affine branch of `symBin`. -/
def affBin (op : BinOp) (a b : Affine) : Option SymVal :=
  match op with
  | .add => pure (.affine (a + b))
  | .sub => pure (.affine (a - b))
  | .mul => if a.2 = 0 then pure (.affine (a.1 • b)) else if b.2 = 0 then pure (.affine (b.1 • a)) else none
  | .div => if b.2 = 0 ∧ b.1 ≠ 0 then pure (.affine (b.1⁻¹ • a)) else none
  | .rem => none

theorem symBin_aff (op : BinOp) (u w : SymVal) (h : ¬ ((∃ a, u = .data a) ∧ ∃ b, w = .data b)) :
    symBin op u w = (u.affine?).bind fun a => (w.affine?).bind fun b => affBin op a b := by
  cases u <;> cases w <;> first | (exfalso; exact h ⟨⟨_, rfl⟩, _, rfl⟩) | rfl

theorem linBin_spec (op : BinOp) {a b : Lin} (ha : a.WF) (hb : b.WF) :
    (linBin op a b).map SV.toSym = affBin op a.toAffine b.toAffine ∧ ∀ v, linBin op a b = some v → v.WF := by
  cases op with
  | add =>
    obtain ⟨h1, h2⟩ := Lin.add_spec (b := b) ha
    exact ⟨by simp [linBin, affBin, pure, SV.toSym, h1], fun v hv => by cases hv; exact h2⟩
  | sub =>
    obtain ⟨h1, h2⟩ := Lin.sub_spec ha hb
    exact ⟨by simp [linBin, affBin, pure, SV.toSym, h1], fun v hv => by cases hv; exact h2⟩
  | mul =>
    have ca := Lin.isConst_iff ha
    have cb := Lin.isConst_iff hb
    by_cases hca : a.isConst = true
    · obtain ⟨h1, h2⟩ := Lin.smul_spec a.c hb
      have h0 : a.toAffine.2 = 0 := ca.mp hca
      refine ⟨?_, fun v hv => ?_⟩
      · simp only [linBin, affBin, hca, h0, ↓reduceIte, pure, Option.map_some, SV.toSym, h1]; rfl
      · simp only [linBin, hca, ↓reduceIte, Option.some.injEq] at hv; subst hv; exact h2
    · have h0 : a.toAffine.2 ≠ 0 := fun h => hca (ca.mpr h)
      by_cases hcb : b.isConst = true
      · obtain ⟨h1, h2⟩ := Lin.smul_spec b.c ha
        have hb0 : b.toAffine.2 = 0 := cb.mp hcb
        refine ⟨?_, fun v hv => ?_⟩
        · simp only [linBin, affBin, hca, hcb, h0, hb0, Bool.false_eq_true, ↓reduceIte, pure, Option.map_some,
            SV.toSym, h1]; rfl
        · simp only [linBin, hca, hcb, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv; subst hv; exact h2
      · have hb0 : b.toAffine.2 ≠ 0 := fun h => hcb (cb.mpr h)
        simp only [linBin, affBin, hca, hcb, h0, hb0, Bool.false_eq_true, ↓reduceIte, Option.map_none]
        exact ⟨by first | trivial | rfl, fun v hv => by cases hv⟩
  | div =>
    have cb := Lin.isConst_iff hb
    by_cases hcb : b.isConst = true ∧ b.c ≠ 0
    · obtain ⟨h1, h2⟩ := Lin.smul_spec b.c⁻¹ ha
      have hb0 : b.toAffine.2 = 0 ∧ b.toAffine.1 ≠ 0 := ⟨cb.mp hcb.1, hcb.2⟩
      refine ⟨?_, fun v hv => ?_⟩
      · simp only [linBin, affBin, hcb, hb0, ne_eq, not_false_eq_true, and_self, ↓reduceIte, pure,
          Option.map_some, SV.toSym, h1]; rfl
      · simp only [linBin, hcb, ne_eq, not_false_eq_true, and_self, ↓reduceIte, Option.some.injEq] at hv
        subst hv; exact h2
    · have hb0 : ¬ (b.toAffine.2 = 0 ∧ b.toAffine.1 ≠ 0) := fun h => hcb ⟨cb.mpr h.1, h.2⟩
      simp only [linBin, affBin, hcb, hb0, ↓reduceIte, Option.map_none]
      exact ⟨by first | trivial | rfl, fun v hv => by cases hv⟩
  | rem => exact ⟨rfl, fun v hv => by cases hv⟩

theorem symBinS_spec (op : BinOp) {u w : SV} (hu : u.WF) (hw : w.WF) :
    (symBinS op u w).map SV.toSym = symBin op u.toSym w.toSym ∧ ∀ v, symBinS op u w = some v → v.WF := by
  have aff : ∀ (u w : SV), u.WF → w.WF → ¬ ((∃ a, u.toSym = .data a) ∧ ∃ b, w.toSym = .data b) →
      symBinS op u w = ((u.lin?).bind fun a => (w.lin?).bind fun b => linBin op a b) →
      (symBinS op u w).map SV.toSym = symBin op u.toSym w.toSym ∧ ∀ v, symBinS op u w = some v → v.WF := by
    intro u w hu hw hn he
    rw [he, symBin_aff op _ _ hn]
    obtain ⟨hu1, hu2⟩ := SV.lin?_spec hu
    obtain ⟨hw1, hw2⟩ := SV.lin?_spec hw
    rw [← hu1, ← hw1]
    cases hlu : u.lin? with
    | none => simp
    | some a =>
      cases hlw : w.lin? with
      | none => simp
      | some b =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]
        exact linBin_spec op (hu2 a hlu) (hw2 b hlw)
  cases u with
  | data a =>
    cases w with
    | data b =>
      refine ⟨?_, fun v hv => ?_⟩
      · simp only [symBinS, symBin, SV.toSym, Option.map_map]; rfl
      · simp only [symBinS, Option.map_eq_some_iff] at hv; obtain ⟨_, -, rfl⟩ := hv; trivial
    | lin b => exact aff _ _ hu hw (by rintro ⟨-, b', hb'⟩; cases hb') rfl
  | lin a =>
    cases w with
    | data b => exact aff _ _ hu hw (by rintro ⟨⟨a', ha'⟩, -⟩; cases ha') rfl
    | lin b => exact aff _ _ hu hw (by rintro ⟨⟨a', ha'⟩, -⟩; cases ha') rfl

/-! ## Comparisons -/

/-- `r` holds under `σ`. -/
def Row.holds (σ : Assignment) (r : Row) : Prop := r.op.holds (compare (r.lhs.toAffine.eval σ) 0) = true

/-- Some alternative holds under `σ`. -/
def Dnf.holds (σ : Assignment) (d : Dnf) : Prop := ∃ alt ∈ d, ∀ r ∈ alt, r.holds σ

theorem Affine.eval_sub (σ : Assignment) (a b : Affine) : (a - b).eval σ = a.eval σ - b.eval σ := by
  simp only [Affine.eval, Prod.fst_sub, Prod.snd_sub]
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _)]
  ring

theorem compare_sub_zero (x y : ℚ) : compare (x - y) 0 = compare x y := by
  rcases lt_trichotomy x y with h | h | h
  · rw [compare_lt_iff_lt.mpr h, compare_lt_iff_lt.mpr (by linarith)]
  · subst h; rw [sub_self, compare_eq_iff_eq.mpr rfl, compare_eq_iff_eq.mpr rfl]
  · rw [compare_gt_iff_gt.mpr h, compare_gt_iff_gt.mpr (by linarith)]

theorem ratCompare_eq (x y : ℚ) : ratCompare x y = compare x y := by
  unfold ratCompare
  split_ifs with h1 h2
  · exact (compare_lt_iff_lt.mpr h1).symm
  · exact (compare_eq_iff_eq.mpr h2).symm
  · exact (compare_gt_iff_gt.mpr (lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2))).symm

theorem Lin.eval_of_const {d : Lin} (hd : d.ts = []) (σ : Assignment) : d.toAffine.eval σ = d.c := by
  simp [Lin.toAffine, Affine.eval, hd, termsF_nil]

theorem symCompare_aff (σ : Assignment) (u w : SymVal) (h : ¬ ((∃ a, u = .data a) ∧ ∃ b, w = .data b)) :
    symCompare σ u w = (u.affine?).bind fun a => (w.affine?).bind fun b => some (compare (a.eval σ) (b.eval σ)) := by
  cases u <;> cases w <;> first | (exfalso; exact h ⟨⟨_, rfl⟩, _, rfl⟩) | rfl

theorem compareS_spec (σ : Assignment) (op : CmpOp) {u w : SV} (hu : u.WF) (hw : w.WF) :
    Dnf.holds σ (compareS op u w) ↔ ∃ o, symCompare σ u.toSym w.toSym = some o ∧ op.holds o = true := by
  have aff : ¬ ((∃ a, u.toSym = .data a) ∧ ∃ b, w.toSym = .data b) →
      compareS op u w = (match u.lin?, w.lin? with
        | some a, some b =>
          let d := a.sub b
          if d.isConst then (if op.holds (ratCompare d.c 0) then [[]] else []) else [[⟨d, op⟩]]
        | _, _ => []) →
      (Dnf.holds σ (compareS op u w) ↔ ∃ o, symCompare σ u.toSym w.toSym = some o ∧ op.holds o = true) := by
    intro hn he
    rw [he, symCompare_aff σ _ _ hn]
    obtain ⟨hu1, hu2⟩ := SV.lin?_spec hu
    obtain ⟨hw1, hw2⟩ := SV.lin?_spec hw
    rw [← hu1, ← hw1]
    cases hlu : u.lin? with
    | none => simp [Dnf.holds]
    | some a =>
      cases hlw : w.lin? with
      | none => simp [Dnf.holds]
      | some b =>
        obtain ⟨d1, d2⟩ := Lin.sub_spec (hu2 a hlu) (hw2 b hlw)
        have key : compare (a.toAffine.eval σ) (b.toAffine.eval σ) = compare ((a.sub b).toAffine.eval σ) 0 := by
          rw [d1, Affine.eval_sub, compare_sub_zero]
        simp only [Option.map_some, Option.bind_some, Option.some.injEq, exists_eq_left', key]
        by_cases hc : (a.sub b).isConst = true
        · have hts : (a.sub b).ts = [] := List.isEmpty_iff.mp hc
          rw [Lin.eval_of_const hts, ← ratCompare_eq]
          simp only [hc, ↓reduceIte]
          split_ifs with ho <;> simp [Dnf.holds, ho]
        · simp only [hc, Bool.false_eq_true, ↓reduceIte, Dnf.holds, List.mem_singleton, forall_eq,
            exists_eq_left, Row.holds]
  cases u with
  | data a =>
    cases w with
    | data b =>
      simp only [compareS, SV.toSym, symCompare]
      cases compareValues a b with
      | none => simp [Dnf.holds]
      | some o => by_cases ho : op.holds o = true <;> simp [Dnf.holds, ho]
    | lin b => exact aff (by rintro ⟨-, b', hb'⟩; cases hb') rfl
  | lin a =>
    cases w with
    | data b => exact aff (by rintro ⟨⟨a', ha'⟩, -⟩; cases ha') rfl
    | lin b => exact aff (by rintro ⟨⟨a', ha'⟩, -⟩; cases ha') rfl

/-! ## Terms -/

/-- Every value of `ν` is well formed. -/
def SEnv.WF (ν : SEnv) : Prop := ∀ x v, ν x = some v → v.WF

theorem evalTermS_spec {ν : SEnv} (hν : ν.WF) {μ : Env} :
    ∀ t : Term, (∀ z ∈ t.vars, some (μ z) = (ν z).map SV.toSym) →
      (evalTermS ν t).map SV.toSym = evalTerm μ t ∧ ∀ v, evalTermS ν t = some v → v.WF
  | .var x, h => by
    have := h x (by simp [Term.vars])
    refine ⟨by simp only [evalTermS, evalTerm]; exact this.symm, fun v hv => hν x v hv⟩
  | .const c, _ => ⟨rfl, fun v hv => by cases hv; trivial⟩
  | .bin op a b, h => by
    obtain ⟨ha1, ha2⟩ := evalTermS_spec hν a fun z hz => h z (by simp [Term.vars, hz])
    obtain ⟨hb1, hb2⟩ := evalTermS_spec hν b fun z hz => h z (by simp [Term.vars, hz])
    simp only [evalTermS, evalTerm]
    cases hea : evalTermS ν a with
    | none => rw [hea] at ha1; simp at ha1; simp [← ha1]
    | some u =>
      cases heb : evalTermS ν b with
      | none => rw [heb] at hb1; simp at hb1; simp [← hb1]
      | some w =>
        rw [hea] at ha1; rw [heb] at hb1
        simp only [Option.map_some] at ha1 hb1
        simp only [Option.bind_eq_bind, Option.bind_some, ← ha1, ← hb1]
        exact symBinS_spec op (ha2 u hea) (hb2 w heb)
  | .app f a, h => by
    obtain ⟨ha1, -⟩ := evalTermS_spec hν a fun z hz => h z (by simpa [Term.vars] using hz)
    simp only [evalTermS, evalTerm]
    cases hea : evalTermS ν a with
    | none => rw [hea] at ha1; simp at ha1; simp [← ha1]
    | some u =>
      rw [hea] at ha1; simp only [Option.map_some] at ha1
      simp only [Option.bind_eq_bind, Option.bind_some, ← ha1]
      cases u with
      | data v =>
        refine ⟨by simp only [Option.map_map]; rfl, fun r hr => ?_⟩
        simp only [Option.map_eq_some_iff] at hr; obtain ⟨_, -, rfl⟩ := hr; trivial
      | lin l => exact ⟨rfl, fun r hr => by cases hr⟩
  | .test t a b, h => by
    obtain ⟨ha1, -⟩ := evalTermS_spec hν a fun z hz => h z (by simp [Term.vars, hz])
    obtain ⟨hb1, -⟩ := evalTermS_spec hν b fun z hz => h z (by simp [Term.vars, hz])
    simp only [evalTermS, evalTerm]
    cases hea : evalTermS ν a with
    | none => rw [hea] at ha1; simp at ha1; simp [← ha1]
    | some u =>
      cases heb : evalTermS ν b with
      | none => rw [heb] at hb1; simp at hb1; simp [← hb1]
      | some w =>
        rw [hea] at ha1; rw [heb] at hb1
        simp only [Option.map_some] at ha1 hb1
        simp only [Option.bind_eq_bind, Option.bind_some, ← ha1, ← hb1]
        cases u <;> cases w <;> first
          | (refine ⟨by simp only [Option.map_map]; rfl, fun r hr => ?_⟩
             simp only [Option.map_eq_some_iff] at hr; obtain ⟨_, -, rfl⟩ := hr; trivial)
          | exact ⟨rfl, fun r hr => by cases hr⟩

/-! ## Formulas -/

/-- No quantifiers and no aggregates. -/
def _root_.Mica.Formula.QF : Formula → Prop
  | .ex .. | .reduce .. => False
  | .and φ ψ | .or φ ψ => φ.QF ∧ ψ.QF
  | .not φ => φ.QF
  | _ => True

/-- The interpretation of symbolic tables. -/
def sinterp (T : STables) : Interp := fun r => {t | ∃ row ∈ T r, t = row.map SV.toSym}

/-- Every value in the tables is well formed. -/
def STables.WF (T : STables) : Prop := ∀ r, ∀ row ∈ T r, ∀ v ∈ row, SV.WF v

theorem evalArgsS_spec {ν : SEnv} (hν : ν.WF) {μ : Env} :
    ∀ args : List Arg, (∀ z, Arg.var z ∈ args → some (μ z) = (ν z).map SV.toSym) →
      ∃ ts, args.mapM (evalArgS ν) = some ts ∧ ts.map SV.toSym = args.map (evalArg μ) ∧ ∀ v ∈ ts, v.WF
  | [], _ => ⟨[], rfl, rfl, fun _ h => by cases h⟩
  | a :: as, h => by
    obtain ⟨ts, h1, h2, h3⟩ := evalArgsS_spec hν as fun z hz => h z (List.mem_cons_of_mem _ hz)
    cases a with
    | var x =>
      have hx := h x (List.mem_cons_self ..)
      cases hv : ν x with
      | none => rw [hv] at hx; cases hx
      | some v =>
        rw [hv] at hx
        refine ⟨v :: ts, by simp [List.mapM_cons, evalArgS, hv, h1], ?_, ?_⟩
        · simp only [List.map_cons, h2, evalArg, Option.map_some, Option.some.injEq] at hx ⊢; rw [hx]
        · intro w hw; rcases List.mem_cons.mp hw with rfl | hw
          · exact hν x w hv
          · exact h3 w hw
    | const c =>
      refine ⟨.data c :: ts, by simp [List.mapM_cons, evalArgS, h1], by simp [h2, evalArg, SV.toSym], ?_⟩
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw
      · trivial
      · exact h3 w hw

theorem Dnf.holds_nil (σ : Assignment) : ¬ Dnf.holds σ [] := fun ⟨_, h, _⟩ => by cases h

theorem Dnf.holds_true (σ : Assignment) : Dnf.holds σ [[]] := ⟨[], List.mem_singleton_self _, fun _ h => by cases h⟩

theorem Dnf.holds_append (σ : Assignment) (l r : Dnf) : Dnf.holds σ (l ++ r) ↔ Dnf.holds σ l ∨ Dnf.holds σ r := by
  simp only [Dnf.holds, List.mem_append]
  constructor
  · rintro ⟨alt, h | h, hr⟩
    · exact .inl ⟨alt, h, hr⟩
    · exact .inr ⟨alt, h, hr⟩
  · rintro (⟨alt, h, hr⟩ | ⟨alt, h, hr⟩)
    · exact ⟨alt, .inl h, hr⟩
    · exact ⟨alt, .inr h, hr⟩

theorem Dnf.holds_product (σ : Assignment) (l r : Dnf) :
    Dnf.holds σ (l.flatMap fun a => r.map (a ++ ·)) ↔ Dnf.holds σ l ∧ Dnf.holds σ r := by
  simp only [Dnf.holds, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩
    exact ⟨⟨a, ha, fun x hx => h x (List.mem_append_left _ hx)⟩, ⟨b, hb, fun x hx => h x (List.mem_append_right _ hx)⟩⟩
  · rintro ⟨⟨a, ha, h1⟩, ⟨b, hb, h2⟩⟩
    refine ⟨a ++ b, ⟨a, ha, b, hb, rfl⟩, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact h1 x hx
    · exact h2 x hx

theorem Dnf.holds_of_empty (σ : Assignment) {d : Dnf} (h : d.any (·.isEmpty) = true) : Dnf.holds σ d := by
  obtain ⟨a, ha, he⟩ := List.any_eq_true.mp h
  exact ⟨a, ha, fun x hx => by simp [List.isEmpty_iff.mp he] at hx⟩

theorem CmpOp.complement_holds (op : CmpOp) (o : Ordering) : op.complement.holds o = !op.holds o := by
  cases op <;> cases o <;> rfl

theorem Row.holds_complement (σ : Assignment) (r : Row) : r.complement.holds σ ↔ ¬ r.holds σ := by
  simp only [Row.holds, Row.complement]
  rw [CmpOp.complement_holds]
  cases r.op.holds (compare (r.lhs.toAffine.eval σ) 0) <;> simp

theorem Dnf.holds_complements (σ : Assignment) (a : List Row) :
    Dnf.holds σ (a.map fun r => [r.complement]) ↔ ∃ r ∈ a, ¬ r.holds σ := by
  simp only [Dnf.holds, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, h⟩
    exact ⟨r, hr, (Row.holds_complement σ r).mp (h _ (List.mem_singleton_self _))⟩
  · rintro ⟨r, hr, hn⟩
    exact ⟨_, ⟨r, hr, rfl⟩, fun x hx => by
      rw [List.mem_singleton.mp hx]; exact (Row.holds_complement σ r).mpr hn⟩

/-- `negDnf` is negation, under every assignment. -/
theorem negDnf_holds (σ : Assignment) : ∀ d : Dnf, Dnf.holds σ (negDnf d) ↔ ¬ Dnf.holds σ d
  | [] => ⟨fun _ => Dnf.holds_nil σ, fun _ => Dnf.holds_true σ⟩
  | a :: rest => by
    rw [negDnf, Dnf.holds_product, Dnf.holds_complements, negDnf_holds σ rest]
    constructor
    · rintro ⟨⟨r, hr, hn⟩, hrest⟩ ⟨alt, halt, hall⟩
      rcases List.mem_cons.mp halt with rfl | halt
      · exact hn (hall r hr)
      · exact hrest ⟨alt, halt, hall⟩
    · intro h
      refine ⟨?_, fun ⟨alt, halt, hall⟩ => h ⟨alt, List.mem_cons_of_mem _ halt, hall⟩⟩
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      exact h ⟨a, List.mem_cons_self .., hc⟩

/-- On formulas without quantifiers and aggregates, an assignment satisfies
some alternative of `dnf` exactly when it satisfies the formula: the rows
the oracle emits are the formula, under every assignment. -/
theorem dnf_qf (σ : Assignment) {T : STables} (hT : T.WF) :
    ∀ φ : Formula, φ.QF → ∀ (ν : SEnv) (μ : Env), ν.WF → (∀ z ∈ φ.free, some (μ z) = (ν z).map SV.toSym) →
      ∀ d, dnf T φ ν = .ok d → (Dnf.holds σ d ↔ Sat σ (sinterp T) φ μ)
  | .tt, _, ν, μ, _, _, d, h => by
    simp only [dnf, pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨fun _ => trivial, fun _ => Dnf.holds_true σ⟩
  | .atom r args, _, ν, μ, hν, hμ, d, h => by
    obtain ⟨ts, h1, h2, h3⟩ := evalArgsS_spec hν args fun z hz => hμ z (by
      simp only [Formula.free, List.mem_filterMap]; exact ⟨_, hz, rfl⟩)
    simp only [dnf, h1, pure, Except.pure, Except.ok.injEq] at h; subst h
    simp only [Sat, sinterp, Set.mem_setOf_eq, ← h2]
    constructor
    · intro hd
      have : (T r).any (· == ts) = true := by
        by_contra hn; simp only [Bool.not_eq_true] at hn; rw [hn] at hd; exact Dnf.holds_nil σ hd
      obtain ⟨row, hrow, he⟩ := List.any_eq_true.mp this
      exact ⟨row, hrow, ((SV.list_beq_iff (hT r row hrow) h3).mp he).symm⟩
    · rintro ⟨row, hrow, he⟩
      have : (T r).any (· == ts) = true :=
        List.any_eq_true.mpr ⟨row, hrow, (SV.list_beq_iff (hT r row hrow) h3).mpr he.symm⟩
      rw [this]; exact Dnf.holds_true σ
  | .bind x e, _, ν, μ, hν, hμ, d, h => by
    obtain ⟨he1, he2⟩ := evalTermS_spec hν e fun z hz => hμ z (by simp [Formula.free, hz])
    have hx := hμ x (by simp [Formula.free])
    simp only [Sat]
    cases hv : ν x with
    | none => rw [hv] at hx; cases hx
    | some w =>
      rw [hv] at hx
      cases hu : evalTermS ν e with
      | none =>
        simp only [dnf, hu, hv, pure, Except.pure, Except.ok.injEq] at h; subst h
        rw [hu] at he1
        simp only [Option.map_none] at he1
        rw [← he1]; exact ⟨fun hd => absurd hd (Dnf.holds_nil σ), fun h => by cases h⟩
      | some u =>
        simp only [dnf, hu, hv, pure, Except.pure, Except.ok.injEq] at h; subst h
        rw [hu] at he1
        simp only [Option.map_some] at he1
        rw [← he1, hx, Option.map_some, Option.some.injEq, ← SV.beq_iff (he2 u hu) (hν x w hv)]
        cases (u == w) <;> simp [Dnf.holds_nil, Dnf.holds_true]
  | .cmp op a b, _, ν, μ, hν, hμ, d, h => by
    obtain ⟨ha1, ha2⟩ := evalTermS_spec hν a fun z hz => hμ z (by simp [Formula.free, hz])
    obtain ⟨hb1, hb2⟩ := evalTermS_spec hν b fun z hz => hμ z (by simp [Formula.free, hz])
    simp only [Sat]
    cases hu : evalTermS ν a with
    | none =>
      simp only [dnf, hu, pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [hu] at ha1; simp only [Option.map_none] at ha1
      refine ⟨fun hd => absurd hd (Dnf.holds_nil σ), ?_⟩
      rintro ⟨u, w, o, hau, -⟩; rw [← ha1] at hau; cases hau
    | some u =>
      cases hw : evalTermS ν b with
      | none =>
        simp only [dnf, hu, hw, pure, Except.pure, Except.ok.injEq] at h; subst h
        rw [hw] at hb1; simp only [Option.map_none] at hb1
        refine ⟨fun hd => absurd hd (Dnf.holds_nil σ), ?_⟩
        rintro ⟨u, w, o, -, hbw, -⟩; rw [← hb1] at hbw; cases hbw
      | some w =>
        simp only [dnf, hu, hw, pure, Except.pure, Except.ok.injEq] at h; subst h
        rw [hu] at ha1; rw [hw] at hb1
        simp only [Option.map_some] at ha1 hb1
        rw [compareS_spec σ op (ha2 u hu) (hb2 w hw), ← ha1, ← hb1]
        constructor
        · rintro ⟨o, h1, h2⟩; exact ⟨_, _, o, rfl, rfl, h1, h2⟩
        · rintro ⟨u', w', o, h1, h2, h3, h4⟩
          cases h1; cases h2; exact ⟨o, h3, h4⟩
  | .and φ ψ, hq, ν, μ, hν, hμ, d, h => by
    simp only [dnf, bind, Except.bind] at h
    cases hl : dnf T φ ν with
    | error e => rw [hl] at h; cases h
    | ok l =>
      rw [hl] at h
      have ih1 := dnf_qf σ hT φ hq.1 ν μ hν (fun z hz => hμ z (by simp [Formula.free, hz])) l hl
      simp only [Sat]
      by_cases he : l.isEmpty = true
      · simp only [he, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
        have : l = [] := List.isEmpty_iff.mp he
        subst this
        exact ⟨fun hd => absurd hd (Dnf.holds_nil σ), fun hs => absurd (ih1.mpr hs.1) (Dnf.holds_nil σ)⟩
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : dnf T ψ ν with
        | error e => rw [hr] at h; cases h
        | ok r =>
          rw [hr] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          have ih2 := dnf_qf σ hT ψ hq.2 ν μ hν (fun z hz => hμ z (by simp [Formula.free, hz])) r hr
          rw [Dnf.holds_product, ih1, ih2]
  | .or φ ψ, hq, ν, μ, hν, hμ, d, h => by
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
        have ih1 := dnf_qf σ hT φ hq.1 ν μ hν (fun z hz => hμ z (by simp [Formula.free, hz])) l hl
        have ih2 := dnf_qf σ hT ψ hq.2 ν μ hν (fun z hz => hμ z (by simp [Formula.free, hz])) r hr
        simp only [Sat]
        rw [Dnf.holds_append, ih1, ih2]
  | .not φ, hq, ν, μ, hν, hμ, d, h => by
    simp only [dnf, bind, Except.bind] at h
    cases hl : dnf T φ ν with
    | error e => rw [hl] at h; cases h
    | ok l =>
      rw [hl] at h
      have ih := dnf_qf σ hT φ hq ν μ hν (fun z hz => hμ z (by simpa [Formula.free] using hz)) l hl
      simp only [Sat]
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      rw [negDnf_holds, ih]
  | .ex .., hq, _, _, _, _, _, _ => hq.elim
  | .reduce .., hq, _, _, _, _, _, _ => hq.elim

/-! ## Existential quantifiers: soundness -/

/-- Without negation and aggregates. -/
def _root_.Mica.Formula.Pos : Formula → Prop
  | .not _ | .reduce .. => False
  | .and φ ψ | .or φ ψ => φ.Pos ∧ ψ.Pos
  | .ex _ φ => φ.Pos
  | _ => True

theorem Lin.wfb_spec {l : Lin} (h : l.wfb = true) : l.WF := by
  simp only [Lin.wfb, Bool.and_eq_true, List.all_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨by simpa using h.1, h.2⟩

theorem SV.wfb_spec {v : SV} (h : v.wfb = true) : v.WF := by
  cases v with
  | data _ => trivial
  | lin l => exact Lin.wfb_spec h

theorem mapM_ok {f : α → Except ε β} : ∀ {l : List α} {ds : List β}, l.mapM f = .ok ds → ∀ b ∈ ds, ∃ a ∈ l, f a = .ok b
  | [], ds, h, b, hb => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; cases hb
  | a :: l, ds, h, b, hb => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hf : f a with
    | error e => rw [hf] at h; cases h
    | ok b' =>
      rw [hf] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok bs =>
        rw [hl] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨a, List.mem_cons_self .., hf⟩
        · obtain ⟨a', ha', h'⟩ := mapM_ok hl b hb
          exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem SEnv.WF.supd {ν : SEnv} (hν : ν.WF) {x : Var} {v : SV} (hv : v.WF) : (supd ν x (some v)).WF := by
  intro y w hy
  simp only [Mica.Sym.supd] at hy
  split at hy
  · cases hy; exact hv
  · exact hν y w hy

theorem uniqBy_mem {eq : α → α → Bool} : ∀ {l : List α} {a : α}, a ∈ uniqBy eq l → a ∈ l
  | [], _, h => by cases h
  | b :: l, a, h => by
    simp only [uniqBy] at h
    split at h
    · exact List.mem_cons_of_mem _ (uniqBy_mem h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (uniqBy_mem h)

/-- Soundness for formulas without negation and aggregates: an assignment
that satisfies some alternative of `dnf` satisfies the formula, whatever the
candidates of its quantifiers are. -/
theorem dnf_sound (σ : Assignment) {T : STables} (hT : T.WF) :
    ∀ φ : Formula, φ.Pos → ∀ (ν : SEnv) (μ : Env), ν.WF → (∀ z ∈ φ.free, some (μ z) = (ν z).map SV.toSym) →
      ∀ d, dnf T φ ν = .ok d → Dnf.holds σ d → Sat σ (sinterp T) φ μ
  | .tt, _, ν, μ, hν, hμ, d, h, hd => (dnf_qf σ hT .tt trivial ν μ hν hμ d h).mp hd
  | .atom r args, _, ν, μ, hν, hμ, d, h, hd => (dnf_qf σ hT (.atom r args) trivial ν μ hν hμ d h).mp hd
  | .bind x e, _, ν, μ, hν, hμ, d, h, hd => (dnf_qf σ hT (.bind x e) trivial ν μ hν hμ d h).mp hd
  | .cmp op a b, _, ν, μ, hν, hμ, d, h, hd => (dnf_qf σ hT (.cmp op a b) trivial ν μ hν hμ d h).mp hd
  | .and φ ψ, hp, ν, μ, hν, hμ, d, h, hd => by
    simp only [dnf, bind, Except.bind] at h
    cases hl : dnf T φ ν with
    | error e => rw [hl] at h; cases h
    | ok l =>
      rw [hl] at h
      by_cases he : l.isEmpty = true
      · simp only [he, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
        exact absurd hd (Dnf.holds_nil σ)
      · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
        cases hr : dnf T ψ ν with
        | error e => rw [hr] at h; cases h
        | ok r =>
          rw [hr] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          obtain ⟨h1, h2⟩ := (Dnf.holds_product σ l r).mp hd
          exact ⟨dnf_sound σ hT φ hp.1 ν μ hν (fun z hz => hμ z (by simp [Formula.free, hz])) l hl h1,
            dnf_sound σ hT ψ hp.2 ν μ hν (fun z hz => hμ z (by simp [Formula.free, hz])) r hr h2⟩
  | .or φ ψ, hp, ν, μ, hν, hμ, d, h, hd => by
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
        rcases (Dnf.holds_append σ l r).mp hd with h1 | h2
        · exact .inl (dnf_sound σ hT φ hp.1 ν μ hν (fun z hz => hμ z (by simp [Formula.free, hz])) l hl h1)
        · exact .inr (dnf_sound σ hT ψ hp.2 ν μ hν (fun z hz => hμ z (by simp [Formula.free, hz])) r hr h2)
  | .ex x φ, hp, ν, μ, hν, hμ, d, h, hd => by
    simp only [Sat]
    by_cases hx : φ.free.contains x = true
    · simp only [dnf, hx, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
      cases hc : svals T x φ (supd ν x none) with
      | error e => rw [hc] at h; cases h
      | ok cs =>
        rw [hc] at h
        simp only at h
        cases hm : (uniqBy (· == ·) (cs.filter SV.wfb)).mapM fun v => dnf T φ (supd ν x (some v)) with
        | error e => rw [hm] at h; cases h
        | ok ds =>
          rw [hm] at h
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          obtain ⟨alt, halt, hrows⟩ := hd
          obtain ⟨dv, hdv, haltv⟩ := List.mem_flatten.mp halt
          obtain ⟨v, hvmem, hv⟩ := mapM_ok hm dv hdv
          have hwf : v.WF := SV.wfb_spec (List.mem_filter.mp (uniqBy_mem hvmem)).2
          refine ⟨v.toSym, dnf_sound σ hT φ hp (supd ν x (some v)) (Function.update μ x v.toSym)
            (hν.supd hwf) (fun z hz => ?_) dv hv ⟨alt, haltv, hrows⟩⟩
          by_cases hzx : z = x
          · subst hzx; simp [Mica.Sym.supd]
          · simp only [Function.update, hzx, ↓reduceDIte, Mica.Sym.supd, ↓reduceIte]
            exact hμ z (by simp only [Formula.free, List.mem_filter]; exact ⟨hz, by simpa using hzx⟩)
    · simp only [dnf, hx, Bool.not_false, ↓reduceIte] at h
      refine ⟨μ x, ?_⟩
      rw [Function.update_eq_self]
      refine dnf_sound σ hT φ hp (supd ν x none) μ (fun y w hy => ?_) (fun z hz => ?_) d h hd
      · simp only [Mica.Sym.supd] at hy; split at hy
        · cases hy
        · exact hν y w hy
      · have hzx : z ≠ x := fun he => hx (by simpa [he] using hz)
        simp only [Mica.Sym.supd, hzx, ↓reduceIte]
        exact hμ z (by simp only [Formula.free, List.mem_filter]; exact ⟨hz, by simpa using hzx⟩)
  | .not _, hp, _, _, _, _, _, _, _ => hp.elim
  | .reduce .., hp, _, _, _, _, _, _, _ => hp.elim

/-! ## Instances -/

theorem Row.holds_of_same {σ : Assignment} {a b : Row} (ha : a.lhs.WF) (hb : b.lhs.WF) (h : a.same b = true) :
    a.holds σ ↔ b.holds σ := by
  simp only [Row.same, Bool.and_eq_true, beq_iff_eq] at h
  simp only [Row.holds, h.1, (Lin.same_iff ha hb).mp h.2]

theorem uniqBy_cover {eq : α → α → Bool} : ∀ {l : List α} {a : α}, a ∈ l → ∃ b ∈ uniqBy eq l, a = b ∨ eq a b = true
  | [], _, h => by cases h
  | c :: l, a, h => by
    simp only [uniqBy]
    rcases List.mem_cons.mp h with rfl | h
    · split
      · next hc =>
        obtain ⟨b, hb, he⟩ := List.any_eq_true.mp hc
        exact ⟨b, hb, .inr he⟩
      · exact ⟨a, List.mem_cons_self .., .inl rfl⟩
    · obtain ⟨b, hb, he⟩ := uniqBy_cover (eq := eq) h
      split
      · exact ⟨b, hb, he⟩
      · exact ⟨b, List.mem_cons_of_mem _ hb, he⟩

/-- The rows of an instance are its formula: an assignment satisfies every
row exactly when it satisfies some alternative; `none` (a false instance)
when no alternative exists. -/
theorem conjunction_spec (σ : Assignment) {d : Dnf} {rows : Option (List Row)} (h : conjunction d = .ok rows) :
    match rows with
    | some rs => (∀ r ∈ rs, r.holds σ) ↔ Dnf.holds σ d
    | none => d = [] := by
  unfold conjunction at h
  by_cases hw : (d.all fun a => a.all (·.lhs.wfb)) = true
  · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have wf : ∀ a ∈ d, ∀ r ∈ a, r.lhs.WF := fun a ha r hr =>
      Lin.wfb_spec (List.all_eq_true.mp (List.all_eq_true.mp hw a ha) r hr)
    by_cases he : d.any (·.isEmpty) = true
    · simp only [he, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
      exact ⟨fun _ => Dnf.holds_of_empty σ he, fun _ r hr => by cases hr⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
      cases d with
      | nil => simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; rfl
      | cons a rest =>
        simp only at h
        by_cases hs : rest.all (rowsSame a ·) = true
        · simp only [hs, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
          have wa := wf a (List.mem_cons_self ..)
          -- Every row of an alternative is the same as one of `a`'s, and back.
          have cover : ∀ b ∈ a :: rest, (∀ r ∈ b, ∃ r' ∈ a, r.same r' = true) ∧ ∀ r ∈ a, ∃ r' ∈ b, r.same r' = true := by
            intro b hb
            rcases List.mem_cons.mp hb with rfl | hb
            · exact ⟨fun r hr => ⟨r, hr, by simp [Row.same, Lin.same_iff (wa r hr) (wa r hr)]⟩,
                fun r hr => ⟨r, hr, by simp [Row.same, Lin.same_iff (wa r hr) (wa r hr)]⟩⟩
            · have := List.all_eq_true.mp hs b hb
              simp only [rowsSame, Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at this
              refine ⟨fun r hr => ?_, this.1⟩
              obtain ⟨r', hr', he⟩ := this.2 r hr
              exact ⟨r', hr', he⟩
          constructor
          · intro hall
            refine ⟨a, List.mem_cons_self .., fun r hr => ?_⟩
            obtain ⟨b, hb, hrb⟩ := uniqBy_cover (eq := Row.same) hr
            rcases hrb with rfl | hrb
            · exact hall _ hb
            · exact (Row.holds_of_same (wa r hr) (wa b (uniqBy_mem hb)) hrb).mpr (hall b hb)
          · rintro ⟨b, hb, hrows⟩ r hr
            have hra := uniqBy_mem hr
            obtain ⟨r', hr', he⟩ := (cover b hb).2 r hra
            exact (Row.holds_of_same (wa r hra) (wf b hb r' hr') he).mpr (hrows r' hr')
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
  · simp only [hw, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h

/-- The alternatives of a requirement instance (`normalize`) hold exactly
when the instance's disjunction does. -/
theorem normalize_spec (σ : Assignment) {d d' : Dnf} (h : normalize d = .ok d') :
    Dnf.holds σ d' ↔ Dnf.holds σ d := by
  unfold normalize at h
  by_cases hw : (d.all fun a => a.all (·.lhs.wfb)) = true
  · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have wf : ∀ a ∈ d, ∀ r ∈ a, r.lhs.WF := fun a ha r hr =>
      Lin.wfb_spec (List.all_eq_true.mp (List.all_eq_true.mp hw a ha) r hr)
    by_cases he : d.any (·.isEmpty) = true
    · simp only [he, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
      exact ⟨fun _ => Dnf.holds_of_empty σ he, fun _ => Dnf.holds_true σ⟩
    · simp only [he, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [Dnf.holds, List.mem_map]
      constructor
      · rintro ⟨_, ⟨a, ha, rfl⟩, hall⟩
        refine ⟨a, ha, fun r hr => ?_⟩
        obtain ⟨b, hb, hrb⟩ := uniqBy_cover (eq := Row.same) hr
        rcases hrb with rfl | hrb
        · exact hall _ hb
        · exact (Row.holds_of_same (wf a ha r hr) (wf a ha b (uniqBy_mem hb)) hrb).mpr (hall b hb)
      · rintro ⟨a, ha, hall⟩
        exact ⟨_, ⟨a, ha, rfl⟩, fun r hr => hall r (uniqBy_mem hr)⟩
  · simp only [hw, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h

/-- The rows the oracle emits for a requirement instance without negation
and aggregates imply its body, under every assignment. -/
theorem instance_sound (σ : Assignment) {T : STables} (hT : T.WF) {φ : Formula} (hp : φ.Pos) {ν : SEnv}
    {μ : Env} (hν : ν.WF) (hμ : ∀ z ∈ φ.free, some (μ z) = (ν z).map SV.toSym) {d : Dnf}
    (hd : dnf T φ ν = .ok d) {rs : List Row} (hc : conjunction d = .ok (some rs))
    (h : ∀ r ∈ rs, r.holds σ) : Sat σ (sinterp T) φ μ :=
  dnf_sound σ hT φ hp ν μ hν hμ d hd ((conjunction_spec σ hc).mp h)

/-- …and without quantifiers they are the body exactly; a false instance
(`none`) is false under every assignment. -/
theorem instance_exact (σ : Assignment) {T : STables} (hT : T.WF) {φ : Formula} (hq : φ.QF) {ν : SEnv}
    {μ : Env} (hν : ν.WF) (hμ : ∀ z ∈ φ.free, some (μ z) = (ν z).map SV.toSym) {d : Dnf}
    (hd : dnf T φ ν = .ok d) {rows : Option (List Row)} (hc : conjunction d = .ok rows) :
    match rows with
    | some rs => (∀ r ∈ rs, r.holds σ) ↔ Sat σ (sinterp T) φ μ
    | none => ¬ Sat σ (sinterp T) φ μ := by
  have hspec := conjunction_spec σ hc
  have hq' := dnf_qf σ hT φ hq ν μ hν hμ d hd
  cases rows with
  | some rs => exact hspec.trans hq'
  | none =>
    intro hs
    have hh := hq'.mpr hs
    simp only at hspec
    rw [hspec] at hh
    exact Dnf.holds_nil σ hh

end

end Mica.Sym
