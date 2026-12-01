import Neon.BigM
import Neon.ExecSymRun
import Mathlib.Data.Rat.Floor
import Mathlib.Data.List.ReduceOption

/-!
# The big-M lowering is the model

Relates `Neon.Sym.lower` to `ModelHolds` (`Neon.ExecSymRun`):

* `closeRow_spec`, `closeDnf_spec`: closed rows hold exactly when the rows
  do, for assignments integral on integer decisions;
* `range_spec`, `propagate_spec`: within a box, a sum of terms is within its
  range, and bound propagation keeps every assignment that satisfies the rows
  it propagates over in the box;
* `relaxRow_spec`, `lowerInstance_sound`, `lowerInstance_complete`: within
  the box, a relaxed row holds when its indicator is off and is the row when
  it is on, so an instance's lowered rows hold for some indicator values
  exactly when some alternative does;
* `lower_correct`: an assignment satisfies the model exactly when some
  indicator values make it satisfy the lowered program;
* `optimal_correct`: an optimal solution of the lowered program is an
  optimal assignment of the program (`Program.Optimal`), and every optimal
  assignment of the program is one, given what the oracle reports itself.
-/

namespace Neon.Sym

open Neon Exec

/-! ## Rows -/

/-- `Σ q·x` under `v`. -/
def Bnd.act (v : α → ℚ) (r : Bnd α) : ℚ := (r.terms.map fun p => p.2 * v p.1).sum

def Bnd.holds (v : α → ℚ) (r : Bnd α) : Prop :=
  (∀ l, r.lo = some l → l ≤ r.act v) ∧ ∀ h, r.hi = some h → r.act v ≤ h

/-- `Σ q·x` of terms under `v`. -/
def sumT (v : α → ℚ) (ts : List (α × ℚ)) : ℚ := (ts.map fun p => p.2 * v p.1).sum

theorem Bnd.not_false (v : α → ℚ) : ¬ (Bnd.false : Bnd α).holds v := by
  intro h
  have := h.1 1 rfl
  simp [Bnd.act, Bnd.false] at this
  norm_num at this

/-- The values of decisions under an assignment. -/
def dval (σ : Assignment) (x : DV) : ℚ := σ x.toDec

/-- The values of the lowered program's columns. -/
def MVar.val (σ : Assignment) (z : Nat × Nat → ℚ) : MVar → ℚ
  | .dec x => σ x.toDec
  | .ind j t => z (j, t)

theorem sumT_lift (v : DV → ℚ) (w : MVar → ℚ) (hw : ∀ x, w (.dec x) = v x) (ts : List (DV × ℚ)) :
    sumT w (ts.map fun p => (MVar.dec p.1, p.2)) = sumT v ts := by
  simp [sumT, Function.comp_def, hw]

theorem Bnd.holds_lift (v : DV → ℚ) (w : MVar → ℚ) (hw : ∀ x, w (.dec x) = v x) (r : Bnd DV) :
    r.lift.holds w ↔ r.holds v := by
  have := sumT_lift v w hw r.terms
  simp only [sumT] at this
  simp only [Bnd.holds, Bnd.act, Bnd.lift, this]

theorem sumT_erase [DecidableEq α] (v : α → ℚ) {ts : List (α × ℚ)} {p : α × ℚ} (hp : p ∈ ts) :
    sumT v ts = p.2 * v p.1 + sumT v (ts.erase p) := by
  simp only [sumT]
  rw [((List.perm_cons_erase hp).map _).sum_eq]
  simp

theorem termsF_sum (σ : Assignment) :
    ∀ ts : List (DV × ℚ), (termsF ts).sum (fun x c => c * σ x) = sumT (dval σ) ts
  | [] => by simp [termsF_nil, sumT]
  | p :: ts => by
    rw [termsF_cons, Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.sum_single_index (zero_mul _), termsF_sum σ ts]
    simp [sumT, dval]

theorem Lin.eval_sumT (l : Lin) (σ : Assignment) : l.toAffine.eval σ = l.c + sumT (dval σ) l.ts := by
  simp only [Affine.eval, Lin.toAffine]
  rw [termsF_sum]

theorem CmpOp.holds_compare (op : CmpOp) (q : ℚ) : op.holds (compare q 0) = true ↔ match op with
    | .eq => q = 0 | .ne => q ≠ 0 | .lt => q < 0 | .le => q ≤ 0 | .gt => 0 < q | .ge => 0 ≤ q := by
  cases op <;> simp [CmpOp.holds, compare_lt_iff_lt, compare_gt_iff_gt, not_lt]

theorem Row.holds_iff (σ : Assignment) (r : Row) : r.holds σ ↔
    let q := r.lhs.c + sumT (dval σ) r.lhs.ts
    match r.op with
    | .eq => q = 0 | .ne => q ≠ 0 | .lt => q < 0 | .le => q ≤ 0 | .gt => 0 < q | .ge => 0 ≤ q := by
  simp only [Row.holds, Lin.eval_sumT]
  exact CmpOp.holds_compare _ _

/-! ## Lists -/

theorem mapM_forall₂ {f : α → Except ε β} : ∀ {l : List α} {ds : List β}, l.mapM f = .ok ds →
    List.Forall₂ (fun a b => f a = .ok b) l ds
  | [], ds, h => by
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h; subst h; exact .nil
  | a :: l, ds, h => by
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
        exact .cons hf (mapM_forall₂ hl)

theorem optionMapM_forall₂ {f : α → Option β} : ∀ {l : List α} {ds : List β}, l.mapM f = some ds →
    List.Forall₂ (fun a b => f a = some b) l ds
  | [], ds, h => by simp at h; subst h; exact .nil
  | a :: l, ds, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hf : f a with
    | none => simp [hf] at h
    | some b =>
      cases hl : l.mapM f with
      | none => simp [hf, hl] at h
      | some bs =>
        simp [hf, hl] at h; subst h
        exact .cons hf (optionMapM_forall₂ hl)

theorem optionMapM_none {f : α → Option β} : ∀ {l : List α}, l.mapM f = none → ∃ a ∈ l, f a = none
  | [], h => by simp at h
  | a :: l, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at h
    cases hf : f a with
    | none => exact ⟨a, List.mem_cons_self .., hf⟩
    | some b =>
      cases hl : l.mapM f with
      | none =>
        obtain ⟨a', ha', h'⟩ := optionMapM_none hl
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
      | some bs => simp [hf, hl] at h

theorem forall₂_right {R : α → β → Prop} : ∀ {l : List α} {ds : List β}, List.Forall₂ R l ds →
    ∀ b ∈ ds, ∃ a ∈ l, R a b
  | _, _, .nil, _, hb => by cases hb
  | a :: _, _, .cons h hs, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self .., h⟩
    · obtain ⟨a', ha', h'⟩ := forall₂_right hs b hb
      exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩

theorem forall₂_left {R : α → β → Prop} : ∀ {l : List α} {ds : List β}, List.Forall₂ R l ds →
    ∀ a ∈ l, ∃ b ∈ ds, R a b
  | _, _, .nil, _, ha => by cases ha
  | _, b :: _, .cons h hs, a, ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨b, List.mem_cons_self .., h⟩
    · obtain ⟨b', hb', h'⟩ := forall₂_left hs a ha
      exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

theorem forall₂_getElem? {R : α → β → Prop} : ∀ {l : List α} {ds : List β}, List.Forall₂ R l ds →
    ∀ (i : Nat) a, l[i]? = some a → ∃ b, ds[i]? = some b ∧ R a b
  | _, _, .nil, _, _, h => by simp at h
  | _, b :: _, .cons h hs, 0, a, ha => by simp at ha; subst ha; exact ⟨b, rfl, h⟩
  | _, _ :: _, .cons _ hs, i + 1, a, ha => by simpa using forall₂_getElem? hs i a (by simpa using ha)

theorem forall₂_getElem?_right {R : α → β → Prop} : ∀ {l : List α} {ds : List β}, List.Forall₂ R l ds →
    ∀ (i : Nat) b, ds[i]? = some b → ∃ a, l[i]? = some a ∧ R a b
  | _, _, .nil, _, _, h => by simp at h
  | a :: _, _, .cons h hs, 0, b, hb => by simp at hb; subst hb; exact ⟨a, rfl, h⟩
  | _ :: _, _ :: _, .cons _ hs, i + 1, b, hb => by simpa using forall₂_getElem?_right hs i b (by simpa using hb)

/-! ## Closing rows -/

/-- `v` is integral on the integer decisions of `kind`. -/
def Integral (kind : DV → DecKind) (v : DV → ℚ) : Prop := ∀ x, kind x ≠ .real → ∃ n : ℤ, v x = n

theorem den_dvd_lcmDen : ∀ {ts : List (DV × ℚ)} {p : DV × ℚ}, p ∈ ts → p.2.den ∣ lcmDen ts
  | q :: ts, p, hp => by
    simp only [lcmDen, List.foldr_cons]
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.dvd_lcm_left _ _
    · exact (den_dvd_lcmDen hp).trans (Nat.dvd_lcm_right _ _)

theorem lcmDen_pos : ∀ ts : List (DV × ℚ), 0 < lcmDen ts
  | [] => by simp [lcmDen]
  | q :: ts => by
    simp only [lcmDen, List.foldr_cons]
    exact Nat.lcm_pos q.2.den_pos (lcmDen_pos ts)

theorem int_of_den_dvd {q : ℚ} {d : ℕ} (h : q.den ∣ d) : ∃ n : ℤ, (d : ℚ) * q = n := by
  obtain ⟨e, rfl⟩ := h
  refine ⟨e * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num q]
  ring

/-- `d·Σ q·x` is an integer when `d` clears the coefficients' denominators
and the decisions are integral. -/
theorem scaled_int (v : DV → ℚ) (d : ℕ) :
    ∀ ts : List (DV × ℚ), (∀ p ∈ ts, p.2.den ∣ d ∧ ∃ m : ℤ, v p.1 = m) → ∃ n : ℤ, (d : ℚ) * sumT v ts = n
  | [], _ => ⟨0, by simp [sumT]⟩
  | p :: ts, h => by
    obtain ⟨n, hn⟩ := scaled_int v d ts fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨hd, m, hm⟩ := h p (List.mem_cons_self ..)
    obtain ⟨k, hk⟩ := int_of_den_dvd hd
    refine ⟨k * m + n, ?_⟩
    have : sumT v (p :: ts) = p.2 * v p.1 + sumT v ts := by simp [sumT]
    rw [this, mul_add, hn, hm, ← mul_assoc, hk]
    push_cast; ring

theorem closeRow_spec {kind : DV → DecKind} {v : DV → ℚ} (hI : Integral kind v) {r : Row}
    {o : Option (List (Bnd DV))} (h : closeRow kind r = .ok o) (σ : Assignment) (hv : v = dval σ) :
    r.holds σ ↔ match o with
      | none => True
      | some cs => ∃ c ∈ cs, c.holds v := by
  subst hv
  obtain ⟨⟨c, ts⟩, op⟩ := r
  rw [Row.holds_iff]
  simp only
  have hact : ∀ lo hi, (⟨ts, lo, hi⟩ : Bnd DV).holds (dval σ) ↔
      (∀ l, lo = some l → l ≤ sumT (dval σ) ts) ∧ ∀ h, hi = some h → sumT (dval σ) ts ≤ h := fun _ _ => Iff.rfl
  unfold closeRow at h
  simp only at h
  by_cases he : ts.isEmpty = true
  · have hts : ts = [] := List.isEmpty_iff.mp he
    subst hts
    simp only [he, ↓reduceIte, ratCompare_eq, pure, Except.pure, Except.ok.injEq] at h
    have hs : sumT (dval σ) ([] : List (DV × ℚ)) = 0 := by simp [sumT]
    rw [hs, add_zero]
    have hc := CmpOp.holds_compare op c
    split at h <;> subst h
    · simp only [iff_true]; exact hc.mp (by assumption)
    · simp only [List.not_mem_nil, false_and, exists_false, iff_false]
      intro h'; exact (by assumption : ¬ _) (hc.mpr h')
  · simp only [he, Bool.false_eq_true, ↓reduceIte] at h
    cases op with
    | le =>
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [List.mem_singleton, exists_eq_left, hact, reduceCtorEq, false_implies, implies_true,
        true_and, Option.some.injEq, forall_eq']
      constructor <;> intro <;> linarith
    | ge =>
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [List.mem_singleton, exists_eq_left, hact, reduceCtorEq, false_implies, implies_true,
        and_true, Option.some.injEq, forall_eq']
      constructor <;> intro <;> linarith
    | eq =>
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [List.mem_singleton, exists_eq_left, hact, Option.some.injEq, forall_eq']
      constructor
      · intro h; constructor <;> linarith
      · intro h; linarith [h.1, h.2]
    | lt | gt | ne =>
      by_cases hk : (ts.all fun p => kind p.1 != .real) = true
      · simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hd := lcmDen_pos ts
        set d := lcmDen ts with hdd
        have hdq : (0 : ℚ) < d := by exact_mod_cast hd
        obtain ⟨n, hn⟩ := scaled_int (dval σ) d ts fun p hp =>
          ⟨den_dvd_lcmDen hp, hI p.1 (by simpa using List.all_eq_true.mp hk p hp)⟩
        set S := sumT (dval σ) ts
        have hS : S = n / d := by rw [eq_div_iff hdq.ne']; linarith
        simp only [pure, Except.pure, Except.ok.injEq] at h
        first
        | (subst h
           simp only [List.mem_singleton, exists_eq_left, hact, reduceCtorEq, false_implies, implies_true,
             true_and, and_true, Option.some.injEq, forall_eq']
           first
           | (rw [le_div_iff₀ hdq, mul_comm, hn]
              constructor
              · intro hlt
                have : (n : ℚ) < d * -c := by nlinarith
                have := Int.lt_ceil.mpr this
                exact_mod_cast (by omega : n ≤ ⌈(d : ℚ) * -c⌉ - 1)
              · intro hle
                have : n ≤ ⌈(d : ℚ) * -c⌉ - 1 := by exact_mod_cast hle
                have : n < ⌈(d : ℚ) * -c⌉ := by omega
                have := Int.lt_ceil.mp this
                nlinarith)
           | (rw [div_le_iff₀ hdq, mul_comm S, hn]
              constructor
              · intro hgt
                have : (d : ℚ) * -c < n := by nlinarith
                have := Int.floor_lt.mpr this
                exact_mod_cast (by omega : ⌊(d : ℚ) * -c⌋ + 1 ≤ n)
              · intro hle
                have : ⌊(d : ℚ) * -c⌋ + 1 ≤ n := by exact_mod_cast hle
                have : ⌊(d : ℚ) * -c⌋ < n := by omega
                have := Int.floor_lt.mp this
                nlinarith))
        | (split at h <;> subst h
           · rename_i hden
             have hs : (((d : ℚ) * -c).num : ℚ) = (d : ℚ) * -c := Rat.intCast_num_of_den_eq_one hden
             set k := ((d : ℚ) * -c).num
             simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
               exists_eq_left, hact, reduceCtorEq, false_implies, implies_true, true_and, and_true,
               Option.some.injEq, forall_eq']
             rw [le_div_iff₀ hdq, div_le_iff₀ hdq, mul_comm S, hn, ← hs]
             constructor
             · intro hne
               have : (n : ℚ) ≠ k := by intro he'; apply hne; rw [hs] at he'; nlinarith
               have : n ≠ k := by exact_mod_cast this
               rcases lt_or_gt_of_ne this with h' | h'
               · left; exact_mod_cast (by omega : n ≤ k - 1)
               · right; exact_mod_cast (by omega : k + 1 ≤ n)
             · rintro (h' | h') heq
               · have : n ≤ k - 1 := by exact_mod_cast h'
                 have : (n : ℚ) = k := by rw [hs]; nlinarith
                 have : n = k := by exact_mod_cast this
                 omega
               · have : k + 1 ≤ n := by exact_mod_cast h'
                 have : (n : ℚ) = k := by rw [hs]; nlinarith
                 have : n = k := by exact_mod_cast this
                 omega
           · rename_i hden
             simp only [iff_true]
             intro heq
             apply hden
             have : (d : ℚ) * -c = n := by nlinarith
             rw [this]; exact Rat.den_intCast n)
      · simp only [hk, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h

/-- An alternative holds exactly when one of its closed alternatives does. -/
theorem closeAlt_spec {kind : DV → DecKind} {σ : Assignment} (hI : Integral kind (dval σ)) :
    ∀ {alt : List Row} {cl : List (List (Bnd DV))}, closeAlt kind alt = .ok cl →
      ((∀ r ∈ alt, r.holds σ) ↔ ∃ c ∈ cl, ∀ b ∈ c, b.holds (dval σ))
  | [], cl, h => by
    simp only [closeAlt, pure, Except.pure, Except.ok.injEq] at h; subst h
    simp
  | r :: rs, cl, h => by
    simp only [closeAlt, bind, Except.bind] at h
    cases hrest : closeAlt kind rs with
    | error e => rw [hrest] at h; cases h
    | ok rest =>
      rw [hrest] at h
      simp only at h
      cases hr : closeRow kind r with
      | error e => rw [hr] at h; cases h
      | ok o =>
        rw [hr] at h
        have ih := closeAlt_spec hI hrest
        have hrow := closeRow_spec hI hr σ rfl
        cases o with
        | none =>
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          simp only at hrow
          rw [List.forall_mem_cons, ← ih]; simp [hrow]
        | some cs =>
          simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          simp only at hrow
          rw [List.forall_mem_cons, hrow, ih]
          simp only [List.mem_flatMap, List.mem_map]
          constructor
          · rintro ⟨⟨c, hc, hch⟩, e, he, heh⟩
            refine ⟨c :: e, ⟨c, hc, e, he, rfl⟩, fun b hb => ?_⟩
            rcases List.mem_cons.mp hb with rfl | hb
            exacts [hch, heh b hb]
          · rintro ⟨_, ⟨c, hc, e, he, rfl⟩, hall⟩
            exact ⟨⟨c, hc, hall c (List.mem_cons_self ..)⟩, e, he, fun b hb => hall b (List.mem_cons_of_mem _ hb)⟩

/-- A disjunction holds exactly when one of its closed alternatives does. -/
theorem closeDnf_spec {kind : DV → DecKind} {σ : Assignment} (hI : Integral kind (dval σ)) {d : Dnf}
    {cl : List (List (Bnd DV))} (h : closeDnf kind d = .ok cl) :
    Dnf.holds σ d ↔ ∃ c ∈ cl, ∀ b ∈ c, b.holds (dval σ) := by
  simp only [closeDnf, bind, Except.bind] at h
  cases hm : d.mapM (closeAlt kind) with
  | error e => rw [hm] at h; cases h
  | ok ds =>
    rw [hm] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have h2 := mapM_forall₂ hm
    simp only [Dnf.holds, List.mem_flatten]
    constructor
    · rintro ⟨a, ha, hall⟩
      obtain ⟨cl, hcl, hok⟩ := forall₂_left h2 a ha
      obtain ⟨c, hc, hch⟩ := (closeAlt_spec hI hok).mp hall
      exact ⟨c, ⟨cl, hcl, hc⟩, hch⟩
    · rintro ⟨c, ⟨cl, hcl, hc⟩, hch⟩
      obtain ⟨a, ha, hok⟩ := forall₂_right h2 cl hcl
      exact ⟨a, ha, (closeAlt_spec hI hok).mpr ⟨c, hc, hch⟩⟩

theorem boundRows_chain {kind : DV → DecKind} {σ : Assignment} (hI : Integral kind (dval σ)) :
    ∀ {rs : List Row} {os : List (Option (List (Bnd DV)))} {ds : List (List (Bnd DV))},
      List.Forall₂ (fun r o => closeRow kind r = .ok o) rs os →
      List.Forall₂ (fun o d => boundRows o = .ok d) os ds →
      ((∀ r ∈ rs, r.holds σ) ↔ ∀ d ∈ ds, ∀ c ∈ d, c.holds (dval σ))
  | [], _, _, h1, h2 => by cases h1; cases h2; simp
  | r :: rs, _, _, h1, h2 => by
    obtain _ | @⟨_, o, _, os, hr, t1⟩ := h1
    obtain _ | @⟨_, d, _, ds, hd, t2⟩ := h2
    rw [List.forall_mem_cons, List.forall_mem_cons, boundRows_chain hI t1 t2, closeRow_spec hI hr σ rfl]
    refine and_congr_left fun _ => ?_
    rcases o with _ | _ | ⟨c, _ | ⟨c', cs⟩⟩ <;>
      simp only [boundRows, pure, Except.pure, Except.ok.injEq, throw, throwThe, MonadExceptOf.throw,
        reduceCtorEq] at hd <;> subst hd
    · simp
    · simpa using Bnd.not_false (dval σ)
    · simp

/-- A decision's closed bounds hold exactly when its rows do. -/
theorem decisionRows_spec {kind : DV → DecKind} {σ : Assignment} (hI : Integral kind (dval σ))
    {rows : Except String (Option (List Row))} {cs : List (Bnd DV)} (h : decisionRows kind rows = .ok cs) :
    RowsHold σ rows ↔ ∀ c ∈ cs, c.holds (dval σ) := by
  unfold decisionRows at h
  cases rows with
  | error e => simp [bind, Except.bind] at h
  | ok o =>
    simp only [bind, Except.bind] at h
    cases o with
    | none =>
      simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
      simp only [RowsHold, List.mem_singleton, forall_eq]
      constructor
      · rintro ⟨rs, h, _⟩; cases h
      · intro h; exact absurd h (Bnd.not_false _)
    | some rs =>
      simp only at h
      cases hc : rs.mapM (closeRow kind) with
      | error e => rw [hc] at h; cases h
      | ok os =>
        rw [hc] at h; simp only at h
        cases hd : os.mapM boundRows with
        | error e => rw [hd] at h; cases h
        | ok ds =>
          rw [hd] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
          have := boundRows_chain hI (mapM_forall₂ hc) (mapM_forall₂ hd)
          simp only [RowsHold, Except.ok.injEq, Option.some.injEq, exists_eq_left', List.mem_flatten]
          rw [this]
          constructor
          · rintro h c ⟨d, hd, hc⟩; exact h d hd c hc
          · intro h d hd c hc; exact h c ⟨d, hd, hc⟩

/-! ## Boxes -/

/-- `v` is within the bounds of `B`. -/
def Box.Has (B : Box) (v : DV → ℚ) : Prop :=
  ∀ x, (∀ l, (B x).1 = some l → l ≤ v x) ∧ ∀ h, (B x).2 = some h → v x ≤ h

theorem termRange_spec {B : Box} {v : DV → ℚ} (hB : B.Has v) (p : DV × ℚ) :
    (∀ m, (termRange B p).1 = some m → m ≤ p.2 * v p.1) ∧ ∀ M, (termRange B p).2 = some M → p.2 * v p.1 ≤ M := by
  obtain ⟨hl, hh⟩ := hB p.1
  unfold termRange
  split_ifs with hp hn
  · constructor
    · intro m hm
      obtain ⟨l, hl', rfl⟩ := Option.map_eq_some_iff.mp hm
      exact mul_le_mul_of_nonneg_left (hl l hl') hp.le
    · intro M hM
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hM
      exact mul_le_mul_of_nonneg_left (hh u hu) hp.le
  · constructor
    · intro m hm
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp hm
      exact mul_le_mul_of_nonpos_left (hh u hu) hn.le
    · intro M hM
      obtain ⟨l, hl', rfl⟩ := Option.map_eq_some_iff.mp hM
      exact mul_le_mul_of_nonpos_left (hl l hl') hn.le
  · have : p.2 = 0 := le_antisymm (not_lt.mp hp) (not_lt.mp hn)
    simp [this]

theorem addOpt_some {a b : Option ℚ} {s : ℚ} (h : addOpt a b = some s) : ∃ x y, a = some x ∧ b = some y ∧ s = x + y := by
  rcases a with _ | x <;> rcases b with _ | y <;> simp only [addOpt, reduceCtorEq, Option.some.injEq] at h
  exact ⟨x, y, rfl, rfl, h.symm⟩

theorem range_cons (B : Box) (p : DV × ℚ) (ts : List (DV × ℚ)) :
    range B (p :: ts) = (addOpt (termRange B p).1 (range B ts).1, addOpt (termRange B p).2 (range B ts).2) := rfl

/-- Within `B`, a sum of terms is within its range. -/
theorem range_spec {B : Box} {v : DV → ℚ} (hB : B.Has v) : ∀ ts : List (DV × ℚ),
    (∀ m, (range B ts).1 = some m → m ≤ sumT v ts) ∧ ∀ M, (range B ts).2 = some M → sumT v ts ≤ M
  | [] => by simp [range, sumT]
  | p :: ts => by
    have ih := range_spec hB ts
    have hp := termRange_spec hB p
    have hs : sumT v (p :: ts) = p.2 * v p.1 + sumT v ts := by simp [sumT]
    rw [range_cons, hs]
    constructor
    · intro m hm
      obtain ⟨x, y, hx, hy, rfl⟩ := addOpt_some hm
      linarith [hp.1 x hx, ih.1 y hy]
    · intro M hM
      obtain ⟨x, y, hx, hy, rfl⟩ := addOpt_some hM
      linarith [hp.2 x hx, ih.2 y hy]

theorem maxLo_spec {a b : Option ℚ} {q : ℚ} (ha : ∀ l, a = some l → l ≤ q) (hb : ∀ l, b = some l → l ≤ q) :
    ∀ l, maxLo a b = some l → l ≤ q := by
  intro l hl
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [maxLo, reduceCtorEq, Option.some.injEq] at hl <;> subst hl
  · exact hb _ rfl
  · exact ha _ rfl
  · exact max_le (ha _ rfl) (hb _ rfl)

theorem minHi_spec {a b : Option ℚ} {q : ℚ} (ha : ∀ h, a = some h → q ≤ h) (hb : ∀ h, b = some h → q ≤ h) :
    ∀ h, minHi a b = some h → q ≤ h := by
  intro h hh
  rcases a with _ | a <;> rcases b with _ | b <;> simp only [minHi, reduceCtorEq, Option.some.injEq] at hh <;> subst hh
  · exact hb _ rfl
  · exact ha _ rfl
  · exact le_min (ha _ rfl) (hb _ rfl)

theorem fromHi_spec {B : Box} {v : DV → ℚ} (hB : B.Has v) {r : Bnd DV} (hr : r.holds v) {p : DV × ℚ}
    (hp : p ∈ r.terms) (h0 : p.2 ≠ 0) : ∀ q, fromHi B r p = some q → p.2 * v p.1 ≤ q * p.2 := by
  intro q hq
  unfold fromHi at hq
  split at hq
  · rename_i h m hh hm
    simp only [Option.some.injEq] at hq; subst hq
    have hact : r.act v = p.2 * v p.1 + sumT v (r.terms.erase p) := sumT_erase v hp
    have := (range_spec hB (r.terms.erase p)).1 m hm
    have := hr.2 h hh
    rw [div_mul_cancel₀ _ h0]
    linarith
  · cases hq

theorem fromLo_spec {B : Box} {v : DV → ℚ} (hB : B.Has v) {r : Bnd DV} (hr : r.holds v) {p : DV × ℚ}
    (hp : p ∈ r.terms) (h0 : p.2 ≠ 0) : ∀ q, fromLo B r p = some q → q * p.2 ≤ p.2 * v p.1 := by
  intro q hq
  unfold fromLo at hq
  split at hq
  · rename_i l m hl hm
    simp only [Option.some.injEq] at hq; subst hq
    have hact : r.act v = p.2 * v p.1 + sumT v (r.terms.erase p) := sumT_erase v hp
    have := (range_spec hB (r.terms.erase p)).2 m hm
    have := hr.1 l hl
    rw [div_mul_cancel₀ _ h0]
    linarith
  · cases hq

/-- The bounds a row implies hold for every assignment within `B` that
satisfies it. -/
theorem implied_spec {kind : DV → DecKind} {B : Box} {v : DV → ℚ} (hB : B.Has v) (hI : Integral kind v)
    {r : Bnd DV} (hr : r.holds v) {p : DV × ℚ} (hp : p ∈ r.terms) (h0 : p.2 ≠ 0) :
    (∀ l, (implied kind B r p).1 = some l → l ≤ v p.1) ∧ ∀ h, (implied kind B r p).2 = some h → v p.1 ≤ h := by
  have hH := fromHi_spec hB hr hp h0
  have hL := fromLo_spec hB hr hp h0
  have lo : ∀ l, (if 0 < p.2 then fromLo B r p else fromHi B r p) = some l → l ≤ v p.1 := by
    intro l hl
    split_ifs at hl with hpos
    · have := hL l hl; nlinarith
    · have hneg : p.2 < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
      have := hH l hl; nlinarith
  have hi : ∀ h, (if 0 < p.2 then fromHi B r p else fromLo B r p) = some h → v p.1 ≤ h := by
    intro h hh
    split_ifs at hh with hpos
    · have := hH h hh; nlinarith
    · have hneg : p.2 < 0 := lt_of_le_of_ne (not_lt.mp hpos) h0
      have := hL h hh; nlinarith
  unfold implied
  by_cases hk : kind p.1 = .real
  · simp only [hk, ↓reduceIte]; exact ⟨lo, hi⟩
  · simp only [hk, ↓reduceIte]
    obtain ⟨n, hn⟩ := hI p.1 hk
    constructor
    · intro l hl
      obtain ⟨l', hl', rfl⟩ := Option.map_eq_some_iff.mp hl
      rw [hn]; exact_mod_cast Int.ceil_le.mpr (hn ▸ lo l' hl')
    · intro h hh
      obtain ⟨h', hh', rfl⟩ := Option.map_eq_some_iff.mp hh
      rw [hn]; exact_mod_cast Int.le_floor.mpr (hn ▸ hi h' hh')

theorem tighten_spec {kind : DV → DecKind} {v : DV → ℚ} (hI : Integral kind v) {r : Bnd DV} (hr : r.holds v)
    {p : DV × ℚ} (hp : p ∈ r.terms) {acc : Box × Bool} (hB : acc.1.Has v) : (tighten kind r acc p).1.Has v := by
  unfold tighten
  simp only
  split_ifs with h0 hnew
  · exact hB
  · exact hB
  · have himp := implied_spec hB hI hr hp h0
    intro x
    by_cases hx : x = p.1
    · subst hx
      simp only [↓reduceIte]
      exact ⟨maxLo_spec (hB p.1).1 himp.1, minHi_spec (hB p.1).2 himp.2⟩
    · simp only [hx, ↓reduceIte]
      exact hB x

theorem foldl_tighten_spec {kind : DV → DecKind} {v : DV → ℚ} (hI : Integral kind v) {r : Bnd DV}
    (hr : r.holds v) : ∀ (ps : List (DV × ℚ)), (∀ p ∈ ps, p ∈ r.terms) → ∀ acc : Box × Bool, acc.1.Has v →
      (ps.foldl (tighten kind r) acc).1.Has v
  | [], _, _, h => h
  | p :: ps, hps, _, h =>
    foldl_tighten_spec hI hr ps (fun q hq => hps q (List.mem_cons_of_mem _ hq)) _
      (tighten_spec hI hr (hps p (List.mem_cons_self ..)) h)

theorem pass_spec {kind : DV → DecKind} {v : DV → ℚ} (hI : Integral kind v) {rows : List (Bnd DV)}
    (hrows : ∀ r ∈ rows, r.holds v) {B : Box} (hB : B.Has v) : (pass kind rows B).1.Has v := by
  unfold pass
  suffices ∀ rs : List (Bnd DV), (∀ r ∈ rs, r.holds v) → ∀ acc : Box × Bool, acc.1.Has v →
      (rs.foldl (fun acc r => r.terms.foldl (tighten kind r) acc) acc).1.Has v from this rows hrows _ hB
  intro rs
  induction rs with
  | nil => intro _ _ h; exact h
  | cons r rs ih =>
    intro hrs acc h
    simp only [List.foldl_cons]
    exact ih (fun q hq => hrs q (List.mem_cons_of_mem _ hq)) _
      (foldl_tighten_spec hI (hrs r (List.mem_cons_self ..)) r.terms (fun _ h => h) acc h)

/-- Bound propagation keeps every assignment that satisfies the rows. -/
theorem propagate_spec {kind : DV → DecKind} {v : DV → ℚ} (hI : Integral kind v) {rows : List (Bnd DV)}
    (hrows : ∀ r ∈ rows, r.holds v) : ∀ (fuel : Nat) {B : Box}, B.Has v → (propagate kind rows fuel B).Has v
  | 0, _, hB => hB
  | n + 1, B, hB => by
    have hp := pass_spec hI hrows hB
    unfold propagate
    simp only
    split_ifs
    · exact propagate_spec hI hrows n hp
    · exact hp

theorem kindBox_spec {kind : DV → DecKind} {v : DV → ℚ} (hbin : ∀ x, kind x = .binary → v x = 0 ∨ v x = 1) :
    (kindBox kind).Has v := by
  intro x
  unfold kindBox
  split_ifs with hk
  · rcases hbin x hk with h | h <;> simp [h]
  · simp

/-! ## Big-M -/

theorem act_side (v : DV → ℚ) {w : MVar → ℚ} (hw : ∀ x, w (.dec x) = v x) (r : Bnd DV) (z : MVar) (k : ℚ)
    (lo hi : Option ℚ) : (⟨r.lift.terms ++ [(z, k)], lo, hi⟩ : Bnd MVar).act w = r.act v + k * w z := by
  have := sumT_lift v w hw r.terms
  simp only [sumT] at this
  simp only [Bnd.act, Bnd.lift, List.map_append, List.sum_append, this, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]

theorem excludes_spec {B : Box} {v : DV → ℚ} (hB : B.Has v) {r : Bnd DV} (h : excludes B r = true) :
    ¬ r.holds v := by
  have hr := range_spec hB r.terms
  intro hh
  unfold excludes at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · split at h
    · rename_i hi m hhi hm
      have := hr.1 m hm; have := hh.2 hi hhi
      have : hi < m := of_decide_eq_true h
      change r.act v ≤ hi at *; simp only [Bnd.act, sumT] at *; linarith
    · cases h
  · split at h
    · rename_i lo m hlo hm
      have := hr.2 m hm; have := hh.1 lo hlo
      have : m < lo := of_decide_eq_true h
      simp only [Bnd.act, sumT] at *; linarith
    · cases h

theorem upperSide_spec {B : Box} {v : DV → ℚ} (hB : B.Has v) {z : MVar} {r : Bnd DV} {ss : List (Bnd MVar)}
    (h : upperSide B z r = .ok ss) {w : MVar → ℚ} (hw : ∀ x, w (.dec x) = v x) :
    (w z = 0 → ∀ s ∈ ss, s.holds w) ∧
      (w z = 1 → ((∀ hi, r.hi = some hi → r.act v ≤ hi) ↔ ∀ s ∈ ss, s.holds w)) := by
  have hr := range_spec hB r.terms
  unfold upperSide at h
  split at h
  · rename_i hhi
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp [hhi]
  · rename_i hi m hhi hm
    have hle : r.act v ≤ m := by have := hr.2 m hm; simpa [Bnd.act, sumT] using this
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    split_ifs with hmh
    · simp only [List.not_mem_nil, false_implies, implies_true, iff_true, hhi, Option.some.injEq,
        forall_eq']
      exact ⟨trivial, fun _ => le_trans hle hmh⟩
    · simp only [List.mem_singleton, forall_eq, hhi, Option.some.injEq, forall_eq']
      simp only [Bnd.holds, reduceCtorEq, false_implies, implies_true, true_and, Option.some.injEq, forall_eq',
        act_side v hw]
      constructor
      · intro hz; rw [hz]; linarith
      · intro hz; rw [hz]; constructor <;> intro <;> linarith
  · simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h

theorem lowerSide_spec {B : Box} {v : DV → ℚ} (hB : B.Has v) {z : MVar} {r : Bnd DV} {ss : List (Bnd MVar)}
    (h : lowerSide B z r = .ok ss) {w : MVar → ℚ} (hw : ∀ x, w (.dec x) = v x) :
    (w z = 0 → ∀ s ∈ ss, s.holds w) ∧
      (w z = 1 → ((∀ lo, r.lo = some lo → lo ≤ r.act v) ↔ ∀ s ∈ ss, s.holds w)) := by
  have hr := range_spec hB r.terms
  unfold lowerSide at h
  split at h
  · rename_i hlo
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    simp [hlo]
  · rename_i lo m hlo hm
    have hle : m ≤ r.act v := by have := hr.1 m hm; simpa [Bnd.act, sumT] using this
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    split_ifs with hml
    · simp only [List.not_mem_nil, false_implies, implies_true, iff_true, hlo, Option.some.injEq,
        forall_eq']
      exact ⟨trivial, fun _ => le_trans hml hle⟩
    · simp only [List.mem_singleton, forall_eq, hlo, Option.some.injEq, forall_eq']
      simp only [Bnd.holds, reduceCtorEq, false_implies, implies_true, and_true, Option.some.injEq, forall_eq',
        act_side v hw]
      constructor
      · intro hz; rw [hz]; linarith
      · intro hz; rw [hz]; constructor <;> intro <;> linarith
  · simp only [throw, throwThe, MonadExceptOf.throw] at h; cases h

/-- Within `B`, a row's relaxed sides hold when its indicator is off and are
the row when it is on; an excluded row does not hold. -/
theorem relaxRow_spec {B : Box} {v : DV → ℚ} (hB : B.Has v) {z : MVar} {r : Bnd DV}
    {o : Option (List (Bnd MVar))} (h : relaxRow B z r = .ok o) :
    (o = none → ¬ r.holds v) ∧ ∀ ss, o = some ss → ∀ w : MVar → ℚ, (∀ x, w (.dec x) = v x) →
      (w z = 0 → ∀ s ∈ ss, s.holds w) ∧ (w z = 1 → (r.holds v ↔ ∀ s ∈ ss, s.holds w)) := by
  unfold relaxRow at h
  split_ifs at h with hx
  · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    exact ⟨fun _ => excludes_spec hB hx, fun _ h => by cases h⟩
  · simp only [bind, Except.bind] at h
    cases hu : upperSide B z r with
    | error e => rw [hu] at h; cases h
    | ok us =>
      rw [hu] at h
      cases hl : lowerSide B z r with
      | error e => rw [hl] at h; cases h
      | ok ls =>
        rw [hl] at h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        refine ⟨fun h => (by cases h), fun ss hss w hw => ?_⟩
        simp only [Option.some.injEq] at hss; subst hss
        have hU := upperSide_spec hB hu hw
        have hL := lowerSide_spec hB hl hw
        simp only [List.mem_append]
        constructor
        · intro hz s hs
          rcases hs with hs | hs
          exacts [hU.1 hz s hs, hL.1 hz s hs]
        · intro hz
          rw [Bnd.holds, and_comm, (hU.2 hz), (hL.2 hz)]
          simp only [or_imp, forall_and]

theorem forall₂_comp {R : α → β → Prop} {S : β → γ → Prop} {T : α → γ → Prop}
    (hc : ∀ a b c, R a b → S b c → T a c) :
    ∀ {l : List α} {m : List β} {n : List γ}, List.Forall₂ R l m → List.Forall₂ S m n → List.Forall₂ T l n
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h1 t1, .cons h2 t2 => .cons (hc _ _ _ h1 h2) (forall₂_comp hc t1 t2)

theorem relax_chain {B : Box} {v : DV → ℚ} (hB : B.Has v) {z : MVar} {w : MVar → ℚ}
    (hw : ∀ x, w (.dec x) = v x) : ∀ {alt : List (Bnd DV)} {xs : List (List (Bnd MVar))},
      List.Forall₂ (fun r x => relaxRow B z r = .ok (some x)) alt xs →
      (w z = 0 → ∀ s ∈ xs.flatten, s.holds w) ∧
        (w z = 1 → ((∀ r ∈ alt, r.holds v) ↔ ∀ s ∈ xs.flatten, s.holds w))
  | _, _, .nil => by simp
  | _, _, .cons h t => by
    have ih := relax_chain hB hw t
    have hr := (relaxRow_spec hB h).2 _ rfl w hw
    simp only [List.flatten_cons, List.mem_append, List.forall_mem_cons]
    constructor
    · intro hz s hs
      rcases hs with hs | hs
      exacts [hr.1 hz s hs, ih.1 hz s hs]
    · intro hz
      rw [hr.2 hz, ih.2 hz]
      simp only [or_imp, forall_and]

/-- Within `B`, an alternative's relaxed rows hold when its indicator is off
and are the alternative when it is on; an excluded alternative does not
hold. -/
theorem relaxAlt_spec {B : Box} {v : DV → ℚ} (hB : B.Has v) {z : MVar} {alt : List (Bnd DV)}
    {o : Option (List (Bnd MVar))} (h : relaxAlt B z alt = .ok o) :
    (o = none → ¬ ∀ r ∈ alt, r.holds v) ∧ ∀ ss, o = some ss → ∀ w : MVar → ℚ, (∀ x, w (.dec x) = v x) →
      (w z = 0 → ∀ s ∈ ss, s.holds w) ∧ (w z = 1 → ((∀ r ∈ alt, r.holds v) ↔ ∀ s ∈ ss, s.holds w)) := by
  simp only [relaxAlt, bind, Except.bind] at h
  cases hm : alt.mapM (relaxRow B z) with
  | error e => rw [hm] at h; cases h
  | ok rs =>
    rw [hm] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have h1 := mapM_forall₂ hm
    cases hx : rs.mapM id with
    | none =>
      refine ⟨fun _ hall => ?_, fun ss h => by simp at h⟩
      obtain ⟨o, ho, hno⟩ := optionMapM_none hx
      obtain ⟨r, hr, hrok⟩ := forall₂_right h1 o ho
      simp only [id] at hno; subst hno
      exact (relaxRow_spec hB hrok).1 rfl (hall r hr)
    | some xs =>
      refine ⟨fun h => (by simp at h), fun ss hss w hw => ?_⟩
      simp only [Option.map_some, Option.some.injEq] at hss; subst hss
      have h2 := optionMapM_forall₂ hx
      exact relax_chain hB hw (forall₂_comp (fun r o x (h : relaxRow B z r = .ok o) (h' : id o = some x) => by
        simp only [id] at h'; subst h'; exact h) h1 h2)

theorem kept_spec {B : Box} {j : Nat} {alts : List (List (Bnd DV))}
    {ks : List (Nat × List (Bnd DV) × List (Bnd MVar))} (h : kept B j alts = .ok ks) :
    (∀ k ∈ ks, alts[k.1]? = some k.2.1 ∧ relaxAlt B (.ind j k.1) k.2.1 = .ok (some k.2.2)) ∧
    ∀ (t : Nat) a, alts[t]? = some a → ∃ o, relaxAlt B (.ind j t) a = .ok o ∧ ∀ s, o = some s → (t, a, s) ∈ ks := by
  simp only [kept, bind, Except.bind] at h
  cases hm : alts.zipIdx.mapM (keptOne B j) with
  | error e => rw [hm] at h; cases h
  | ok ls =>
    rw [hm] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
    have h1 := mapM_forall₂ hm
    have hone : ∀ p l, keptOne B j p = .ok l → ∃ o, relaxAlt B (.ind j p.2) p.1 = .ok o ∧
        l = o.map fun s => (p.2, p.1, s) := by
      intro p l hp
      simp only [keptOne, bind, Except.bind] at hp
      cases hr : relaxAlt B (.ind j p.2) p.1 with
      | error e => rw [hr] at hp; cases hp
      | ok o =>
        rw [hr] at hp
        simp only [pure, Except.pure, Except.ok.injEq] at hp
        exact ⟨o, rfl, hp.symm⟩
    constructor
    · intro k hk
      rw [List.reduceOption_mem_iff] at hk
      obtain ⟨p, hp, hpk⟩ := forall₂_right h1 _ hk
      obtain ⟨o, ho, hl⟩ := hone p _ hpk
      cases o with
      | none => simp at hl
      | some s =>
        simp only [Option.map_some, Option.some.injEq] at hl; subst hl
        exact ⟨List.mk_mem_zipIdx_iff_getElem?.mp hp, ho⟩
    · intro t a ha
      obtain ⟨l, hl, hpl⟩ := forall₂_left h1 (a, t) (List.mk_mem_zipIdx_iff_getElem?.mpr ha)
      obtain ⟨o, ho, rfl⟩ := hone _ _ hpl
      refine ⟨o, ho, fun s hs => ?_⟩
      subst hs
      exact List.reduceOption_mem_iff.mpr hl

theorem coupling_act (w : MVar → ℚ) (j : Nat) (ks : List (Nat × List (Bnd DV) × List (Bnd MVar))) (lo hi : Option ℚ) :
    (⟨ks.map fun k => (MVar.ind j k.1, 1), lo, hi⟩ : Bnd MVar).act w = (ks.map fun k => w (.ind j k.1)).sum := by
  simp [Bnd.act, Function.comp_def]

theorem lowerInstance_one {B : Box} {j : Nat} {a : List (Bnd DV)} {inds : List (Nat × Nat)}
    {rows : List (Bnd MVar)} (h : lowerInstance B j [a] = .ok (inds, rows)) {v : DV → ℚ} {w : MVar → ℚ}
    (hw : ∀ x, w (.dec x) = v x) (hrows : ∀ s ∈ rows, s.holds w) : ∀ b ∈ a, b.holds v := by
  unfold lowerInstance at h
  by_cases he : [a].any (·.isEmpty) = true
  · simp only [List.any_cons, List.any_nil, Bool.or_false, List.isEmpty_iff] at he
    subst he; simp
  · simp only [he, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro b hb
    exact (Bnd.holds_lift v w hw b).mp (hrows _ (List.mem_map_of_mem hb))

/-- Lowered rows that hold for binary indicators give an alternative that
holds, within `B`. -/
theorem lowerInstance_sound {B : Box} {v : DV → ℚ} (hB : B.Has v) {j : Nat} {alts : List (List (Bnd DV))}
    {inds : List (Nat × Nat)} {rows : List (Bnd MVar)} (h : lowerInstance B j alts = .ok (inds, rows))
    {w : MVar → ℚ} (hw : ∀ x, w (.dec x) = v x) (hbin : ∀ i ∈ inds, w (.ind i.1 i.2) = 0 ∨ w (.ind i.1 i.2) = 1)
    (hrows : ∀ s ∈ rows, s.holds w) : ∃ c ∈ alts, ∀ b ∈ c, b.holds v := by
  by_cases he : alts.any (·.isEmpty) = true
  · obtain ⟨c, hc, hce⟩ := List.any_eq_true.mp he
    refine ⟨c, hc, fun b hb => ?_⟩
    rw [List.isEmpty_iff.mp hce] at hb; cases hb
  rcases alts with _ | ⟨a, _ | ⟨a', rest⟩⟩
  · simp only [lowerInstance, List.any_nil, Bool.false_eq_true, ↓reduceIte, pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact absurd (hrows _ (List.mem_singleton_self _)) (Bnd.not_false w)
  · exact ⟨a, List.mem_singleton_self _, lowerInstance_one h hw hrows⟩
  · set alts := a :: a' :: rest with halts
    unfold lowerInstance at h
    simp only [he, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hk : kept B j alts with
    | error e => rw [hk] at h; cases h
    | ok ks =>
      rw [hk] at h
      have hK := kept_spec hk
      have mem : ∀ k ∈ ks, k.2.1 ∈ alts := fun k hk' => List.mem_of_getElem? (hK.1 k hk').1
      by_cases hs : ks.any (·.2.2.isEmpty) = true
      · obtain ⟨k, hk', hke⟩ := List.any_eq_true.mp hs
        refine ⟨k.2.1, mem k hk', ?_⟩
        have hr := (relaxAlt_spec hB (hK.1 k hk').2).2 _ rfl (fun m => if m = .ind j k.1 then 1 else w m)
          (fun x => by simp [hw])
        rw [List.isEmpty_iff.mp hke] at hr
        exact (hr.2 (by simp)).mpr (fun _ h => by cases h)
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        rcases ks with _ | ⟨k, _ | ⟨k', ks'⟩⟩
        · simp only [pure, Except.pure] at h
          obtain ⟨-, rfl⟩ := h
          exact absurd (hrows _ (List.mem_singleton_self _)) (Bnd.not_false w)
        · simp only [pure, Except.pure] at h
          obtain ⟨-, rfl⟩ := h
          refine ⟨k.2.1, mem k (List.mem_singleton_self _), fun b hb => ?_⟩
          exact (Bnd.holds_lift v w hw b).mp (hrows _ (List.mem_map_of_mem hb))
        · set ks := k :: k' :: ks' with hks
          simp only [pure, Except.pure] at h
          obtain ⟨rfl, rfl⟩ := h
          have hc := (hrows _ (List.mem_append_right _ (List.mem_singleton_self _))).1 1 rfl
          rw [coupling_act] at hc
          have : ∃ k ∈ ks, w (.ind j k.1) = 1 := by
            by_contra hno
            push Not at hno
            have : (ks.map fun k => w (.ind j k.1)).sum = 0 := by
              apply List.sum_eq_zero
              intro x hx
              obtain ⟨k, hk', rfl⟩ := List.mem_map.mp hx
              rcases hbin (j, k.1) (List.mem_map_of_mem hk') with h0 | h1
              · exact h0
              · exact absurd h1 (hno k hk')
            linarith
          obtain ⟨k, hk', hz⟩ := this
          refine ⟨k.2.1, mem k hk', ?_⟩
          have hr := (relaxAlt_spec hB (hK.1 k hk').2).2 _ rfl w hw
          exact (hr.2 hz).mpr fun s hs =>
            hrows s (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k, hk', hs⟩))

/-- When an alternative holds within `B`, the lowered rows hold with the
indicator of one alternative on and the others off. -/
theorem lowerInstance_complete {B : Box} {v : DV → ℚ} (hB : B.Has v) {j : Nat} {alts : List (List (Bnd DV))}
    {inds : List (Nat × Nat)} {rows : List (Bnd MVar)} (h : lowerInstance B j alts = .ok (inds, rows))
    (hold : ∃ c ∈ alts, ∀ b ∈ c, b.holds v) :
    ∃ t0 : Nat, ∀ w : MVar → ℚ, (∀ x, w (.dec x) = v x) → (∀ t, w (.ind j t) = if t = t0 then 1 else 0) →
      ∀ s ∈ rows, s.holds w := by
  by_cases he : alts.any (·.isEmpty) = true
  · simp only [lowerInstance, he, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨0, fun _ _ _ _ h => by cases h⟩
  obtain ⟨c, hc, hch⟩ := hold
  rcases alts with _ | ⟨a, _ | ⟨a', rest⟩⟩
  · cases hc
  · simp only [lowerInstance, he, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq,
      Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    rw [List.mem_singleton.mp hc] at hch
    refine ⟨0, fun w hw _ s hs => ?_⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
    exact (Bnd.holds_lift v w hw b).mpr (hch b hb)
  · set alts := a :: a' :: rest with halts
    unfold lowerInstance at h
    simp only [he, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at h
    cases hk : kept B j alts with
    | error e => rw [hk] at h; cases h
    | ok ks =>
      rw [hk] at h
      have hK := kept_spec hk
      obtain ⟨t0, ht0⟩ := List.mem_iff_getElem?.mp hc
      obtain ⟨o, ho, hos⟩ := hK.2 t0 c ht0
      cases o with
      | none => exact absurd hch ((relaxAlt_spec hB ho).1 rfl)
      | some s0 =>
      have hmem := hos s0 rfl
      by_cases hs : ks.any (·.2.2.isEmpty) = true
      · simp only [hs, ↓reduceIte, pure, Except.pure] at h
        obtain ⟨-, rfl⟩ := h
        exact ⟨0, fun _ _ _ _ h => by cases h⟩
      · simp only [hs, Bool.false_eq_true, ↓reduceIte] at h
        rcases ks with _ | ⟨k, _ | ⟨k', ks'⟩⟩
        · cases hmem
        · simp only [pure, Except.pure] at h
          obtain ⟨-, rfl⟩ := h
          obtain rfl := List.mem_singleton.mp hmem
          refine ⟨0, fun w hw _ s hs => ?_⟩
          obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs
          exact (Bnd.holds_lift v w hw b).mpr (hch b hb)
        · set ks := k :: k' :: ks' with hks
          simp only [pure, Except.pure] at h
          obtain ⟨-, rfl⟩ := h
          refine ⟨t0, fun w hw hz s hs => ?_⟩
          rcases List.mem_append.mp hs with hs | hs
          · obtain ⟨k, hk', hs⟩ := List.mem_flatMap.mp hs
            have hr := (relaxAlt_spec hB (hK.1 k hk').2).2 _ rfl w hw
            by_cases hkt : k.1 = t0
            · have hz1 : w (.ind j k.1) = 1 := by simp [hz, hkt]
              have : k.2.1 = c := by
                have := (hK.1 k hk').1
                rw [hkt, ht0] at this
                exact (Option.some.inj this).symm
              rw [this] at hr
              exact (hr.2 hz1).mp hch s hs
            · have hz0 : w (.ind j k.1) = 0 := by simp [hz, hkt]
              exact hr.1 hz0 s hs
          · rw [List.mem_singleton.mp hs]
            refine ⟨fun l hl => ?_, fun _ h => by cases h⟩
            simp only [Option.some.injEq] at hl; subst hl
            rw [coupling_act]
            have h1 : (1 : ℚ) = w (.ind j t0) := by simp [hz]
            rw [h1]
            apply List.single_le_sum
            · intro x hx
              obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
              rw [hz]; split_ifs <;> norm_num
            · exact List.mem_map.mpr ⟨_, hmem, rfl⟩

/-! ## The lowered program -/

/-- `σ` and indicator values `z` satisfy the lowered program: integrality,
binary indicators, every row. -/
def MILP.Holds (σ : Assignment) (z : Nat × Nat → ℚ) (M : MILP) : Prop :=
  (∀ p ∈ M.decisions, KindHolds p.2 (σ p.1.toDec)) ∧ (∀ i ∈ M.indicators, z i = 0 ∨ z i = 1) ∧
    ∀ r ∈ M.rows, r.holds (MVar.val σ z)

theorem kindOf_spec {m : Model} {σ : Assignment}
    (hk : ∀ d ∈ m.decisions, KindHolds d.kind (σ ⟨d.rel, d.keys, d.col⟩)) :
    Integral (kindOf m) (dval σ) ∧ ∀ x, kindOf m x = .binary → dval σ x = 0 ∨ dval σ x = 1 := by
  have key : ∀ x, kindOf m x ≠ .real → KindHolds (kindOf m x) (dval σ x) := by
    intro x hx
    unfold kindOf at *
    cases hf : m.decisions.find? (fun d => d.dv == x) with
    | none => simp [hf] at hx
    | some d =>
      simp only [Option.map_some, Option.getD_some]
      have hd := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [beq_iff_eq] at hp
      subst hp
      exact hk d hd
  constructor
  · intro x hx
    have := key x hx
    cases h : kindOf m x with
    | real => exact absurd h hx
    | integer => rw [h] at this; exact this
    | binary =>
      rw [h] at this
      rcases this with h0 | h1
      exacts [⟨0, by simp [h0]⟩, ⟨1, by simp [h1]⟩]
  · intro x hx
    have := key x (by rw [hx]; decide)
    rw [hx] at this; exact this

theorem lower_ok {m : Model} {fuel : Nat} {M : MILP} (h : lower m fuel = .ok M) :
    ∃ drows alts inst,
      List.Forall₂ (fun d dr => decisionRows (kindOf m) d.rows = .ok dr) m.decisions drows ∧
      List.Forall₂ (fun i al => ∃ d, i.rows = .ok d ∧ closeDnf (kindOf m) d = .ok al) m.requirements alts ∧
      List.Forall₂ (fun p e => lowerInstance (propagate (kindOf m) (unconditional drows alts) fuel
        (kindBox (kindOf m))) p.2 p.1 = .ok e) alts.zipIdx inst ∧
      M = { decisions := m.decisions.map fun d => (d.dv, d.kind)
            indicators := inst.flatMap (·.1)
            rows := drows.flatten.map Bnd.lift ++ inst.flatMap (·.2) } := by
  simp only [lower, bind, Except.bind] at h
  split at h
  · cases h
  rename_i drows hd
  split at h
  · cases h
  rename_i alts ha
  split at h
  · cases h
  rename_i inst hi
  simp only [pure, Except.pure, Except.ok.injEq] at h
  refine ⟨drows, alts, inst, mapM_forall₂ hd, ?_, mapM_forall₂ hi, h.symm⟩
  refine forall₂_comp (fun i b c hok (hbc : b = c) => ?_) (mapM_forall₂ ha) (List.forall₂_same.mpr fun _ _ => rfl)
  subst hbc
  cases hr : i.rows with
  | error e => simp [hr] at hok
  | ok d => simp only [hr] at hok; exact ⟨d, rfl, hok⟩

/-- An assignment satisfies the model exactly when some indicator values
make it satisfy the lowered program. -/
theorem lower_correct {m : Model} {fuel : Nat} {M : MILP} (h : lower m fuel = .ok M) (σ : Assignment) :
    ModelHolds σ m ↔ ∃ z, M.Holds σ z := by
  obtain ⟨drows, alts, inst, hD, hA, hJ, rfl⟩ := lower_ok h
  set kind := kindOf m
  set B := propagate kind (unconditional drows alts) fuel (kindBox kind) with hBdef
  have hkinds : (∀ p ∈ (m.decisions.map fun d => (d.dv, d.kind)),
      KindHolds p.2 (σ p.1.toDec)) ↔ ∀ d ∈ m.decisions, KindHolds d.kind (σ ⟨d.rel, d.keys, d.col⟩) := by
    simp [DV.toDec, Decision.dv]
  have hbox : (∀ d ∈ m.decisions, KindHolds d.kind (σ ⟨d.rel, d.keys, d.col⟩)) →
      (∀ u ∈ unconditional drows alts, u.holds (dval σ)) → B.Has (dval σ) := fun hk hu =>
    propagate_spec (kindOf_spec hk).1 hu fuel (kindBox_spec (kindOf_spec hk).2)
  have hunc : ∀ (P : Bnd DV → Prop), (∀ dr ∈ drows, ∀ c ∈ dr, P c) →
      (∀ (a : List (Bnd DV)), [a] ∈ alts → ∀ c ∈ a, P c) → ∀ u ∈ unconditional drows alts, P u := by
    intro P hdr hone u hu
    simp only [unconditional, List.mem_append, List.mem_flatten, List.mem_flatMap] at hu
    rcases hu with ⟨dr, hdr', hu⟩ | ⟨al, hal', hu⟩
    · exact hdr dr hdr' u hu
    · rcases al with _ | ⟨a, _ | ⟨a', rest⟩⟩
      · simp at hu
      · exact hone a hal' u hu
      · simp at hu
  have hw : ∀ z x, MVar.val σ z (.dec x) = dval σ x := fun _ _ => rfl
  constructor
  · rintro ⟨hdec, hreq⟩
    have hk : ∀ d ∈ m.decisions, KindHolds d.kind (σ ⟨d.rel, d.keys, d.col⟩) := fun d hd => (hdec d hd).2
    have hI := (kindOf_spec hk).1
    have hdr : ∀ dr ∈ drows, ∀ c ∈ dr, c.holds (dval σ) := by
      intro dr hdr
      obtain ⟨d, hd, hok⟩ := forall₂_right hD dr hdr
      exact (decisionRows_spec hI hok).mp (hdec d hd).1
    have hal : ∀ al ∈ alts, ∃ c ∈ al, ∀ b ∈ c, b.holds (dval σ) := by
      intro al hal
      obtain ⟨i, hi, dd, hrows, hok⟩ := forall₂_right hA al hal
      obtain ⟨d', hd', hdh⟩ := hreq i hi
      rw [hrows] at hd'; cases hd'
      exact (closeDnf_spec hI hok).mp hdh
    have hB := hbox hk (hunc _ hdr fun a ha c hc => by
      obtain ⟨c', hc', hch⟩ := hal _ ha
      rw [List.mem_singleton.mp hc'] at hch
      exact hch c hc)
    classical
    let P : Nat → Nat → Prop := fun j t0 => ∀ al (e : List (Nat × Nat) × List (Bnd MVar)), alts[j]? = some al →
      lowerInstance B j al = .ok e → ∀ w : MVar → ℚ, (∀ x, w (.dec x) = dval σ x) →
        (∀ t, w (.ind j t) = if t = t0 then 1 else 0) → ∀ s ∈ e.2, s.holds w
    let T : Nat → Nat := fun j => if hex : ∃ t0, P j t0 then hex.choose else 0
    refine ⟨fun i => if i.2 = T i.1 then 1 else 0, hkinds.mpr hk, fun i _ => by dsimp only; split_ifs <;> simp, ?_⟩
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      obtain ⟨dr, hdr', hc'⟩ := List.mem_flatten.mp hc
      exact (Bnd.holds_lift (dval σ) _ (hw _) c).mpr (hdr dr hdr' c hc')
    · obtain ⟨e, he, hre⟩ := List.mem_flatMap.mp hr
      obtain ⟨⟨al, j⟩, hp, hok⟩ := forall₂_right hJ e he
      have hj : alts[j]? = some al := List.mk_mem_zipIdx_iff_getElem?.mp hp
      obtain ⟨inds, rows⟩ := e
      have hex : ∃ t0, P j t0 := by
        obtain ⟨t0, ht0⟩ := lowerInstance_complete hB hok (hal al (List.mem_of_getElem? hj))
        refine ⟨t0, fun al' e' hj' hok' => ?_⟩
        rw [hj] at hj'; cases hj'
        rw [hok] at hok'; cases hok'
        exact ht0
      have hT : T j = hex.choose := by simp [T, hex]
      exact hex.choose_spec al _ hj hok _ (hw _) (fun t => by simp [MVar.val, hT]) r hre
  · rintro ⟨z, hk', hz, hrows⟩
    have hk := hkinds.mp hk'
    have hI := (kindOf_spec hk).1
    have hdr : ∀ dr ∈ drows, ∀ c ∈ dr, c.holds (dval σ) := fun dr hdr c hc =>
      (Bnd.holds_lift _ _ (hw z) c).mp
        (hrows _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_flatten.mpr ⟨dr, hdr, hc⟩))))
    have hinst : ∀ e ∈ inst, ∀ s ∈ e.2, s.holds (MVar.val σ z) := fun e he s hs =>
      hrows s (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hs⟩))
    have hB := hbox hk (hunc _ hdr fun a ha c hc => by
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp ha
      obtain ⟨e, he, hok⟩ := forall₂_left hJ ([a], j) (List.mk_mem_zipIdx_iff_getElem?.mpr hj)
      obtain ⟨inds, rows⟩ := e
      exact lowerInstance_one hok (hw z) (hinst _ he) c hc)
    refine ⟨fun d hd => ?_, fun i hi => ?_⟩
    · obtain ⟨dr, hdr', hok⟩ := forall₂_left hD d hd
      exact ⟨(decisionRows_spec hI hok).mpr (hdr dr hdr'), hk d hd⟩
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hi
      obtain ⟨al, hal, dd, hrows', hok⟩ := forall₂_getElem? hA j i hj
      obtain ⟨e, he, hlok⟩ := forall₂_left hJ (al, j) (List.mk_mem_zipIdx_iff_getElem?.mpr hal)
      obtain ⟨inds, rows⟩ := e
      have hbin : ∀ i ∈ inds, MVar.val σ z (.ind i.1 i.2) = 0 ∨ MVar.val σ z (.ind i.1 i.2) = 1 :=
        fun i hi => hz i (List.mem_flatMap.mpr ⟨_, he, hi⟩)
      have := lowerInstance_sound hB hlok (hw z) hbin (hinst _ he)
      exact ⟨dd, hrows', (closeDnf_spec hI hok).mpr this⟩

/-! ## Optimality -/

/-- `(σ, z)` is an optimal solution of the lowered program for objective
`obj` in direction `sense`. -/
def MILP.Optimal (M : MILP) (obj : Lin) (sense : Sense) (σ : Assignment) (z : Nat × Nat → ℚ) : Prop :=
  M.Holds σ z ∧ ∀ σ' z', M.Holds σ' z' → match sense with
    | .minimize => obj.toAffine.eval σ ≤ obj.toAffine.eval σ'
    | .maximize => obj.toAffine.eval σ' ≤ obj.toAffine.eval σ

/-- With one objective declaration for `r`, its value is unique. -/
theorem objectiveIs_unique {P : Program} {strata : List (Set Rel)} {r : Rel} {σ : Assignment} {q q' : ℚ}
    (hone : ∀ s s' res res' body body', .objective s r res body ∈ P.decls →
      .objective s' r res' body' ∈ P.decls → res = res' ∧ body = body')
    (h : P.ObjectiveIs strata r σ q) (h' : P.ObjectiveIs strata r σ q') : q = q' := by
  obtain ⟨s, res, body, hd, t, ht, ⟨ν, hν⟩, hq⟩ := h
  obtain ⟨s', res', body', hd', t', ht', -, hq'⟩ := h'
  obtain ⟨rfl, rfl⟩ := hone s s' res res' body body' hd hd'
  have : t = t' := (ht ν hν).symm.trans (ht' ν hν)
  subst this
  rw [hq] at hq'
  exact Option.some.inj hq'

/-- The optimal solutions of the lowered program are the optimal assignments
of the program, given what the oracle reports itself and one declaration of
the objective. -/
theorem optimal_correct {P : Program} {strata : List (List Rel)} {fuel fuel' : Nat} {M : MILP}
    (hR : (run P strata fuel).unverified = []) (hdiv : (run P strata fuel).diverged = false)
    (hM : (model P strata fuel).unverified = []) (hU : (model P strata fuel).unsupported = [])
    (hE : NoErrors (model P strata fuel)) (hL : lower (model P strata fuel) fuel' = .ok M)
    {o : Objective} (ho : o ∈ (model P strata fuel).objectives) {l : Lin} (hl : o.value = .ok l)
    (hone : ∀ s s' res res' body body', .objective s o.rel res body ∈ P.decls →
      .objective s' o.rel res' body' ∈ P.decls → res = res' ∧ body = body')
    (σ : Assignment) :
    (∃ z, M.Optimal l o.sense σ z) ↔ P.Optimal (strata.map toSet) o.rel o.sense σ := by
  have hc := model_correct hR hdiv hM hU hE
  have sat : ∀ σ, P.Satisfies (strata.map toSet) σ ↔ ∃ z, M.Holds σ z := fun σ =>
    (hc σ).1.symm.trans (lower_correct hL σ)
  have obj : ∀ σ, P.ObjectiveIs (strata.map toSet) o.rel σ (l.toAffine.eval σ) := fun σ => (hc σ).2 o ho l hl
  constructor
  · rintro ⟨z, hz, hopt⟩
    refine ⟨(sat σ).mpr ⟨z, hz⟩, _, obj σ, fun σ' q' hs' hq' => ?_⟩
    obtain ⟨z', hz'⟩ := (sat σ').mp hs'
    have := hopt σ' z' hz'
    rw [← objectiveIs_unique hone (obj σ') hq']
    exact this
  · rintro ⟨hs, q, hq, hbest⟩
    obtain ⟨z, hz⟩ := (sat σ).mp hs
    rw [objectiveIs_unique hone hq (obj σ)] at hbest
    exact ⟨z, hz, fun σ' z' hz' => hbest σ' _ ((sat σ').mpr ⟨z', hz'⟩) (obj σ')⟩

end Neon.Sym
