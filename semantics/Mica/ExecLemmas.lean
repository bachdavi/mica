import Mica.Reach
import Mica.Exec
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.String.Basic

/-!
# Lemmas about the executable semantics

Bookkeeping for `Mica.ExecCorrect`: lifting data valuations, agreement on
variables, the list helpers of `Mica.Exec` (`uniq`, `subsets`,
`contributions`, `assignments`), and executable aggregates against their
set specifications (`AggRel`, `AggDefined`) on contribution lists without
repeats.
-/

namespace Mica.Exec

open Mica

noncomputable section

/-! ## Valuations -/

/-- A partial data valuation as a valuation of the semantics. -/
def lift (ν : DEnv) : PEnv := fun x => (ν x).map .data

/-- The interpretation of finite tables. -/
def tablesInterp (T : Tables) : Interp := fun r => {t | ∃ row ∈ T r, t = row.map .data}

/-- `μ` is `ν` on `S`. -/
def Agrees (S : List Var) (ν : DEnv) (μ : PEnv) : Prop := ∀ z ∈ S, μ z = lift ν z

theorem lift_upd (ν : DEnv) (x : Var) (o : Option Value) :
    lift (upd ν x o) = Function.update (lift ν) x (o.map .data) := by
  funext y; by_cases h : y = x
  · subst h; simp [lift, upd]
  · simp [lift, upd, h]

theorem update_update_comm {μ : PEnv} {x y : Var} (h : x ≠ y) (v w : Option SymVal) :
    Function.update (Function.update μ x v) y w = Function.update (Function.update μ y w) x v :=
  Function.update_comm h v w μ

theorem update_update_comm' {μ : Env} {x y : Var} (h : x ≠ y) (v w : SymVal) :
    Function.update (Function.update μ x v) y w = Function.update (Function.update μ y w) x v :=
  Function.update_comm h v w μ

theorem evalTermD_lift (ν : DEnv) : ∀ t, evalTermP (lift ν) t = (evalTermD ν t).map .data
  | .var _ => rfl
  | .const _ => rfl
  | .bin op a b => by
    simp only [evalTermP, evalTermD, evalTermD_lift ν a, evalTermD_lift ν b]
    cases evalTermD ν a <;> cases evalTermD ν b <;> simp [symBin]
  | .app f a => by
    simp only [evalTermP, evalTermD, evalTermD_lift ν a]
    cases evalTermD ν a <;> simp
  | .test t a b => by
    simp only [evalTermP, evalTermD, evalTermD_lift ν a, evalTermD_lift ν b]
    cases evalTermD ν a <;> cases evalTermD ν b <;> simp

theorem evalTermsD_lift (ν : DEnv) (ts : List Term) :
    evalTermsP (lift ν) ts = (ts.mapM (evalTermD ν)).map (List.map .data) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalTermsP, List.mapM_cons] at ih ⊢
    rw [evalTermD_lift, ih]
    cases evalTermD ν t <;> cases ts.mapM (evalTermD ν) <;> simp

theorem evalArgs_lift (ν : DEnv) (args : List Arg) :
    args.mapM (evalArgP (lift ν)) = (args.mapM (evalArgD ν)).map (List.map .data) := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    have h : evalArgP (lift ν) a = (evalArgD ν a).map .data := by cases a <;> rfl
    simp only [List.mapM_cons, h, ih]
    cases evalArgD ν a <;> cases as.mapM (evalArgD ν) <;> simp

theorem evalTermP_congr {μ μ' : PEnv} : ∀ (t : Term), (∀ z ∈ t.vars, μ z = μ' z) →
    evalTermP μ t = evalTermP μ' t
  | .var x, h => h x (by simp [Term.vars])
  | .const _, _ => rfl
  | .bin op a b, h => by
    simp only [evalTermP]
    rw [evalTermP_congr a fun z hz => h z (by simp [Term.vars, hz]),
      evalTermP_congr b fun z hz => h z (by simp [Term.vars, hz])]
  | .app f a, h => by
    simp only [evalTermP]
    rw [evalTermP_congr a fun z hz => h z (by simpa [Term.vars] using hz)]
  | .test t a b, h => by
    simp only [evalTermP]
    rw [evalTermP_congr a fun z hz => h z (by simp [Term.vars, hz]),
      evalTermP_congr b fun z hz => h z (by simp [Term.vars, hz])]

theorem evalTermsP_congr {μ μ' : PEnv} (ts : List Term) (h : ∀ z ∈ ts.flatMap Term.vars, μ z = μ' z) :
    evalTermsP μ ts = evalTermsP μ' ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [evalTermsP, List.mapM_cons] at ih ⊢
    rw [evalTermP_congr t fun z hz => h z (by simp [hz]),
      ih fun z hz => h z (by simp only [List.flatMap_cons, List.mem_append]; exact .inr hz)]

def argVars (args : List Arg) : List Var := args.filterMap fun | .var x => some x | .const _ => none

theorem evalArgsP_congr {μ μ' : PEnv} (args : List Arg) (h : ∀ z ∈ argVars args, μ z = μ' z) :
    args.mapM (evalArgP μ) = args.mapM (evalArgP μ') := by
  induction args with
  | nil => rfl
  | cons a as ih =>
    have ha : evalArgP μ a = evalArgP μ' a := by
      cases a with
      | var x => exact h x (by simp [argVars])
      | const _ => rfl
    have hs : ∀ z ∈ argVars as, μ z = μ' z := fun z hz => h z (by
      cases a <;> simp_all [argVars])
    simp only [List.mapM_cons, ha, ih hs]

/-- Agreement through `lift`: `μ` is `ν` on the variables of `t`. -/
theorem evalTermP_agrees {ν : DEnv} {μ : PEnv} {t : Term} (h : Agrees t.vars ν μ) :
    evalTermP μ t = (evalTermD ν t).map .data := by
  rw [evalTermP_congr t h, evalTermD_lift]

theorem map_data_injective : Function.Injective (List.map SymVal.data) :=
  List.map_injective_iff.mpr fun _ _ h => by cases h; rfl

theorem mem_tablesInterp {T : Tables} {r : Rel} {row : List Value} :
    row.map .data ∈ tablesInterp T r ↔ row ∈ T r := by
  constructor
  · rintro ⟨row', h, he⟩; rwa [map_data_injective he]
  · exact fun h => ⟨row, h, rfl⟩

/-! ## Three values -/

theorem K.and_t {a b : K} : a.and b = .t ↔ a = .t ∧ b = .t := by cases a <;> cases b <;> decide
theorem K.and_f {a b : K} : a.and b = .f ↔ a = .f ∨ b = .f := by cases a <;> cases b <;> decide
theorem K.not_t {a : K} : a.not = .t ↔ a = .f := by cases a <;> decide
theorem K.not_f {a : K} : a.not = .f ↔ a = .t := by cases a <;> decide

/-- Strict disjunction, as `k3` computes it in report mode. -/
theorem K.strictOr_t {a b : K} : (if a == .u || b == .u then K.u else a.or b) = .t ↔
    (a = .t ∨ b = .t) ∧ (a = .t ∨ a = .f) ∧ (b = .t ∨ b = .f) := by
  cases a <;> cases b <;> decide

theorem K.strictOr_f {a b : K} : (if a == .u || b == .u then K.u else a.or b) = .f ↔ a = .f ∧ b = .f := by
  cases a <;> cases b <;> decide

theorem foldl_and_t (l : List Agg) (f : Agg → K) : ∀ acc : K,
    l.foldl (fun acc a => acc.and (f a)) acc = .t ↔ acc = .t ∧ ∀ a ∈ l, f a = .t := by
  induction l with
  | nil => simp
  | cons a l ih => intro acc; simp [ih, K.and_t, and_assoc]

theorem foldl_and_f (l : List Agg) (f : Agg → K) : ∀ acc : K,
    l.foldl (fun acc a => acc.and (f a)) acc = .f ↔ acc = .f ∨ ∃ a ∈ l, f a = .f := by
  induction l with
  | nil => simp
  | cons a l ih => intro acc; simp [ih, K.and_f, or_assoc]

/-! ## Lists -/

theorem mem_uniq [DecidableEq α] {a : α} : ∀ {l : List α}, a ∈ uniq l ↔ a ∈ l
  | [] => by simp [uniq]
  | b :: l => by
    unfold uniq; split
    · rw [mem_uniq]; constructor
      · exact fun h => List.mem_cons_of_mem _ h
      · intro h
        rcases List.mem_cons.mp h with rfl | h
        · rwa [← mem_uniq]
        · exact h
    · simp [mem_uniq]

theorem nodup_uniq [DecidableEq α] : ∀ l : List α, (uniq l).Nodup
  | [] => List.nodup_nil
  | b :: l => by
    unfold uniq; split
    · exact nodup_uniq l
    · exact List.nodup_cons.mpr ⟨‹_›, nodup_uniq l⟩

theorem mem_subsets {S : List α} : ∀ {l : List α}, S ∈ subsets l ↔ S.Sublist l
  | [] => by simp [subsets]
  | a :: l => by
    simp only [subsets, List.mem_append, List.mem_map, mem_subsets, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨r, h, rfl⟩)
      · exact .inl h
      · exact .inr ⟨r, rfl, h⟩
    · rintro (h | ⟨r, rfl, h⟩)
      · exact .inl h
      · exact .inr ⟨r, h, rfl⟩

theorem mem_contributions {envs : List DEnv} {p : DEnv → Bool} {a : Agg} {l : List Value} :
    l ∈ contributions envs p a ↔ ∃ ε ∈ envs, p ε = true ∧ a.args.mapM (evalTermD ε) = some l := by
  simp only [contributions, mem_uniq, List.mem_filterMap]
  constructor
  · rintro ⟨ε, h, he⟩
    split at he
    · exact ⟨ε, h, ‹_›, he⟩
    · cases he
  · rintro ⟨ε, h, hp, he⟩
    exact ⟨ε, h, by simp [hp, he]⟩

theorem nodup_contributions (envs : List DEnv) (p : DEnv → Bool) (a : Agg) :
    (contributions envs p a).Nodup := nodup_uniq _

/-! ## Assignments -/

theorem assignments_cons {m T x rest φ u ν} :
    assignments m T (x :: rest) φ u ν =
      (if u then none :: (vals m T x φ ν).eraseDups.map some else (vals m T x φ ν).eraseDups.map some).flatMap
        fun v => assignments m T rest φ u (upd ν x v) := by
  rw [assignments]

theorem assignments_nil {m T φ u ν} : assignments m T [] φ u ν = [ν] := by rw [assignments]

/-- An assignment changes only the enumerated variables, and defines them
unless undefinedness is enumerated. -/
theorem assignments_sound {m : Bool} {T : Tables} {φ : Formula} : ∀ (vs : List Var) (u : Bool) (ν ε : DEnv),
    ε ∈ assignments m T vs φ u ν → (∀ z, z ∉ vs → ε z = ν z) ∧ (u = false → ∀ z ∈ vs, (ε z).isSome)
  | [], u, ν, ε, h => by
    rw [assignments_nil] at h; simp at h; subst h; simp
  | x :: rest, u, ν, ε, h => by
    rw [assignments_cons] at h
    obtain ⟨v, hv, hε⟩ := List.mem_flatMap.mp h
    obtain ⟨h1, h2⟩ := assignments_sound rest u _ ε hε
    refine ⟨fun z hz => ?_, fun hu z hz => ?_⟩
    · rw [h1 z (fun h => hz (List.mem_cons_of_mem _ h))]
      simp [upd, show z ≠ x from fun h => hz (h ▸ List.mem_cons_self)]
    · by_cases hr : z ∈ rest
      · exact h2 hu z hr
      · have hzx : z = x := by simp at hz; tauto
        subst hzx
        rw [h1 z hr]
        subst hu
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_map] at hv
        obtain ⟨w, -, rfl⟩ := hv
        simp [upd]

theorem mem_assignments_cons {m T x rest φ u ν ε} {v : Option Value}
    (hv : v = none ∧ u = true ∨ ∃ w, v = some w ∧ w ∈ vals m T x φ ν)
    (h : ε ∈ assignments m T rest φ u (upd ν x v)) : ε ∈ assignments m T (x :: rest) φ u ν := by
  rw [assignments_cons]
  refine List.mem_flatMap.mpr ⟨v, ?_, h⟩
  rcases hv with ⟨rfl, rfl⟩ | ⟨w, rfl, hw⟩
  · simp
  · have : some w ∈ (vals m T x φ ν).eraseDups.map some := List.mem_map.mpr ⟨w, List.mem_eraseDups.mpr hw, rfl⟩
    cases u <;> simp_all

/-! ## Aggregates over contribution lists -/

/-- The contributions `L` as a set of semantic tuples. -/
def img (L : List (List Value)) : Set (List SymVal) := {c | ∃ l ∈ L, c = l.map .data}

theorem mem_img {L : List (List Value)} {l : List Value} : l.map .data ∈ img L ↔ l ∈ L := by
  constructor
  · rintro ⟨l', h, he⟩; rwa [map_data_injective he]
  · exact fun h => ⟨l, h, rfl⟩

theorem img_eq_image (L : List (List Value)) :
    img L = List.map SymVal.data '' (↑L.toFinset : Set (List Value)) := by
  ext c; simp [img, eq_comm]

theorem img_finite (L : List (List Value)) : (img L).Finite := by
  rw [img_eq_image]; exact (Finset.finite_toSet _).image _

theorem img_ncard {L : List (List Value)} (h : L.Nodup) : (img L).ncard = L.length := by
  rw [img_eq_image, Set.ncard_image_of_injective _ map_data_injective, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup h]

theorem img_nonempty {L : List (List Value)} : (img L).Nonempty ↔ L ≠ [] := by
  constructor
  · rintro ⟨c, l, h, -⟩ rfl; simp at h
  · intro h; obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil L h; exact ⟨_, l, hl, rfl⟩

theorem contributionValue_map (l : List Value) :
    contributionValue (l.map .data) = (contributionValueD l).map (·, 0) := by
  simp only [contributionValue, contributionValueD, List.getLast?_map]
  cases l.getLast? with
  | none => rfl
  | some v => simp only [Option.map_some, Option.bind_some, SymVal.affine?]

theorem sum_pairs (L : List (List Value)) (f : List Value → ℚ) :
    (L.map fun l => ((f l, 0) : Affine)).sum = ((L.map f).sum, 0) := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [ih]

theorem finsum_img {L : List (List Value)} (h : L.Nodup) :
    ∑ᶠ c ∈ img L, (contributionValue c).getD 0 = ((totalD L : ℚ), 0) := by
  rw [img_eq_image, finsum_mem_image (map_data_injective.injOn), finsum_mem_coe_finset,
    List.sum_toFinset _ h]
  simp only [contributionValue_map]
  have : (fun l => ((contributionValueD l).map (·, (0 : DecVar →₀ ℚ))).getD 0) =
      fun l => (((contributionValueD l).getD 0 : ℚ), (0 : DecVar →₀ ℚ)) := by
    funext l; cases contributionValueD l <;> rfl
  rw [this, sum_pairs]; rfl

/-- Data contributions are not symbolic. -/
theorem not_symbolic_img (L : List (List Value)) : ¬ Symbolic (img L) := by
  rintro ⟨c, ⟨l, -, rfl⟩, w, hw⟩
  rw [List.getLast?_map] at hw
  cases l.getLast? <;> simp at hw

theorem totalIsC_img {ty : AggTy} (L : List (List Value)) (total : Affine) (r : SymVal) :
    TotalIsC ty (img L) total r ↔ TotalIs ty total r := by
  simp [TotalIsC, not_symbolic_img]

theorem ratAbs_eq (q : Rat) : ratAbs q = |q| := by
  unfold ratAbs; split
  · exact (abs_of_neg ‹_›).symm
  · exact (abs_of_nonneg (not_lt.mp ‹_›)).symm

theorem floatInRange_iff (t : FloatTy) (q : ℚ) : floatInRange t q = true ↔ FloatInRange t q := by
  simp [floatInRange, FloatInRange, ratAbs_eq]

theorem totalIs_iff {ty : AggTy} (hty : ty ≠ .symbolic) (q : ℚ) (r : SymVal) :
    TotalIs ty (q, 0) r ↔ ∃ s, r = .data s ∧ totalIsD ty q s = true := by
  cases ty with
  | symbolic => exact absurd rfl hty
  | data t =>
    cases t with simp only [TotalIs, totalIsD]
    | int t =>
      constructor
      · rintro ⟨-, hd, v, hv, rfl⟩; exact ⟨v, rfl, by simp [hd, hv]⟩
      · rintro ⟨s, rfl, h⟩; simp only [Bool.and_eq_true, beq_iff_eq] at h; exact ⟨by simp, h.1, s, h.2, rfl⟩
    | float t =>
      constructor
      · rintro ⟨-, hr, b, hb, rfl⟩
        exact ⟨.float t b, rfl, by simp [(floatInRange_iff t q).mpr hr, hb]⟩
      · rintro ⟨s, rfl, h⟩
        simp only [Bool.and_eq_true, beq_iff_eq, Option.map_eq_some_iff] at h
        obtain ⟨hr, b, hb, rfl⟩ := h
        exact ⟨by simp, (floatInRange_iff t q).mp hr, b, hb, rfl⟩
    | string => simp
    | bool => simp

theorem totalDefined_iff {ty : AggTy} (hty : ty ≠ .symbolic) (q : ℚ) :
    TotalDefined ty (q, 0) ↔ totalDefinedD ty q = true := by
  cases ty with
  | symbolic => exact absurd rfl hty
  | data t =>
    cases t <;> simp [TotalDefined, totalDefinedD, Option.isSome_iff_exists, floatInRange_iff]

theorem numeric_iff (a : Agg) (L : List (List Value)) :
    (a.kind.numeric = true → ∀ c ∈ img L, (contributionValue c).isSome) ↔ numericD a L = true := by
  simp only [numericD, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · intro h
    by_cases hk : a.kind.numeric = true
    · refine .inr fun l hl => ?_
      have := h hk _ ⟨l, hl, rfl⟩
      rw [contributionValue_map] at this; simpa using this
    · exact .inl (by simpa using hk)
  · rintro (hk | h) hk' c ⟨l, hl, rfl⟩
    · rw [hk] at hk'; cases hk'
    · rw [contributionValue_map]; simpa using h l hl

/-! ## Statistics -/

theorem mergeSort_rat_perm {l l' : List ℚ} (h : l.Perm l') :
    l.mergeSort (fun a b => decide (a ≤ b)) = l'.mergeSort (fun a b => decide (a ≤ b)) := by
  have := congrArg (fun s : Multiset ℚ => s.sort (· ≤ ·)) (Multiset.coe_eq_coe.mpr h)
  simpa [Multiset.coe_sort] using this

theorem mergeSort_string_perm {l l' : List String} (h : l.Perm l') :
    l.mergeSort (fun a b => decide (a ≤ b)) = l'.mergeSort (fun a b => decide (a ≤ b)) := by
  have := congrArg (fun s : Multiset String => s.sort (· ≤ ·)) (Multiset.coe_eq_coe.mpr h)
  simpa [Multiset.coe_sort] using this

/-- A statistic does not depend on the order of its contributions. -/
theorem statResult_perm (s : Stat) {L L' : List (List Value)} (h : L.Perm L') :
    statResult s L = statResult s L' := by
  have h1 : sortedFloats L = sortedFloats L' := by
    unfold sortedFloats lastRats; rw [mergeSort_rat_perm (h.filterMap _)]
  have h2 : sortedStrs L = sortedStrs L' := by
    unfold sortedStrs lastStrs; rw [mergeSort_string_perm (h.filterMap _)]
  unfold statResult
  rw [h1, h2]

theorem statRelD_perm (s : Stat) {L L' : List (List Value)} (h : L.Perm L') (v : Value) :
    statRelD s L v = statRelD s L' v := by
  cases s <;> simp only [statRelD, argRelD_perm _ h, statResult_perm _ h]

theorem statDefinedD_perm (s : Stat) {L L' : List (List Value)} (h : L.Perm L') :
    statDefinedD s L = statDefinedD s L' := by
  simp only [statDefinedD, statResult_perm s h]

/-- Lists of distinct contributions with the same set are permutations. -/
theorem perm_of_img_eq {L L' : List (List Value)} (hL : L.Nodup) (hL' : L'.Nodup) (h : img L = img L') :
    L.Perm L' :=
  (List.perm_ext_iff_of_nodup hL hL').mpr fun l => by rw [← mem_img, ← mem_img, h]

theorem statRel_iff (s : Stat) {L : List (List Value)} (hL : L.Nodup) (r : SymVal) :
    StatRel s (img L) r ↔ ∃ v, r = .data v ∧ statRelD s L v = true := by
  constructor
  · rintro ⟨L', hL', himg, v, rfl, hv⟩
    exact ⟨v, rfl, by rw [statRelD_perm s (perm_of_img_eq hL hL' himg)]; exact hv⟩
  · rintro ⟨v, rfl, hv⟩
    exact ⟨L, hL, rfl, v, rfl, hv⟩

theorem statDefined_iff (s : Stat) {L : List (List Value)} (hL : L.Nodup) :
    (∃ L' : List (List Value), L'.Nodup ∧ img L = {c | ∃ l ∈ L', c = l.map .data} ∧ statDefinedD s L' = true) ↔
      statDefinedD s L = true := by
  constructor
  · rintro ⟨L', hL', himg, hv⟩
    rw [statDefinedD_perm s (perm_of_img_eq hL hL' himg)]; exact hv
  · exact fun hv => ⟨L, hL, rfl, hv⟩

theorem extremum_iff (ord : Ordering) (L : List (List Value)) (r : SymVal) :
    Extremum ord (img L) r ↔ ∃ s, r = .data s ∧ extremumD ord L s = true := by
  simp only [Extremum, extremumD, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq]
  apply exists_congr; intro s
  apply and_congr_right; rintro rfl
  apply and_congr
  · constructor
    · rintro ⟨c, ⟨l, hl, rfl⟩, h⟩
      rw [List.getLast?_map] at h
      refine ⟨l, hl, ?_⟩
      cases hg : l.getLast? <;> simp_all
    · rintro ⟨l, hl, h⟩
      exact ⟨_, ⟨l, hl, rfl⟩, by rw [List.getLast?_map, h]; rfl⟩
  · constructor
    · intro h l hl
      obtain ⟨w, hw, hc⟩ := h _ ⟨l, hl, rfl⟩
      rw [List.getLast?_map] at hw
      cases hg : l.getLast? with
      | none => simp [hg] at hw
      | some w' =>
        simp only [hg, Option.map_some, Option.some.injEq, SymVal.data.injEq] at hw
        subst hw; simpa using hc
    · rintro h c ⟨l, hl, rfl⟩
      have := h l hl
      rw [List.getLast?_map]
      cases hg : l.getLast? with
      | none => simp [hg] at this
      | some w => simp only [hg] at this; exact ⟨w, rfl, by simpa using this⟩

theorem aggRel_iff {a : Agg} (hty : a.ty ≠ .symbolic) {L : List (List Value)} (hL : L.Nodup) (r : SymVal) :
    AggRel a (img L) r ↔ ∃ s, r = .data s ∧ aggRelD a L s = true := by
  unfold AggRel aggRelD
  rw [numeric_iff]
  simp only [img_finite, true_and, Bool.and_eq_true]
  cases hk : a.kind <;> simp only
  · -- sum
    rw [totalIsC_img, finsum_img hL, totalIs_iff hty]
    constructor
    · rintro ⟨hn, s, rfl, h⟩; exact ⟨s, rfl, hn, h⟩
    · rintro ⟨s, rfl, hn, h⟩; exact ⟨hn, s, rfl, h⟩
  · -- count
    rw [img_ncard hL]
    constructor
    · rintro ⟨hn, rfl⟩; exact ⟨_, rfl, hn, by simp⟩
    · rintro ⟨s, rfl, hn, h⟩; simp only [beq_iff_eq] at h; exact ⟨hn, by rw [h]⟩
  · -- min
    rw [extremum_iff]
    constructor
    · rintro ⟨hn, s, rfl, h⟩; exact ⟨s, rfl, hn, h⟩
    · rintro ⟨s, rfl, hn, h⟩; exact ⟨hn, s, rfl, h⟩
  · -- max
    rw [extremum_iff]
    constructor
    · rintro ⟨hn, s, rfl, h⟩; exact ⟨s, rfl, hn, h⟩
    · rintro ⟨s, rfl, hn, h⟩; exact ⟨hn, s, rfl, h⟩
  · -- avg
    rw [totalIsC_img, finsum_img hL, img_ncard hL, img_nonempty, Prod.smul_mk, smul_zero, smul_eq_mul,
      ← div_eq_inv_mul, totalIs_iff hty]
    have he : ∀ s, ((!L.isEmpty && totalIsD a.ty (totalD L / L.length) s) = true) ↔
        L ≠ [] ∧ totalIsD a.ty (totalD L / L.length) s = true := by
      intro s; cases L <;> simp
    constructor
    · rintro ⟨hn, hne, s, rfl, h⟩; exact ⟨s, rfl, hn, (he s).mpr ⟨hne, h⟩⟩
    · rintro ⟨s, rfl, hn, h⟩; obtain ⟨hne, h⟩ := (he s).mp h; exact ⟨hn, hne, s, rfl, h⟩
  · -- statistics
    rw [statRel_iff _ hL]
    constructor
    · rintro ⟨hn, s, rfl, h⟩; exact ⟨s, rfl, hn, h⟩
    · rintro ⟨s, rfl, hn, h⟩; exact ⟨hn, s, rfl, h⟩

theorem aggDefined_iff {a : Agg} (hty : a.ty ≠ .symbolic) {L : List (List Value)} (hL : L.Nodup) :
    AggDefined a (img L) ↔ aggDefinedD a L = true := by
  unfold AggDefined aggDefinedD
  rw [numeric_iff]
  simp only [img_finite, true_and, Bool.and_eq_true]
  cases hk : a.kind <;> simp only [and_true, not_symbolic_img, false_or]
  · rw [finsum_img hL, totalDefined_iff hty]
  · rw [finsum_img hL, img_ncard hL, img_nonempty, Prod.smul_mk, smul_zero, smul_eq_mul,
      ← div_eq_inv_mul, totalDefined_iff hty]
    simp only [Bool.or_eq_true, List.isEmpty_iff]
    constructor
    · rintro ⟨hn, h⟩; refine ⟨hn, ?_⟩; by_cases he : L = [] <;> simp_all
    · rintro ⟨hn, h | h⟩ <;> refine ⟨hn, ?_⟩
      · intro hne; exact absurd h hne
      · exact fun _ => h
  · rw [statDefined_iff _ hL]

/-- Every value of an aggregate is among its candidates. -/
theorem mem_aggCands {a : Agg} {L : List (List Value)} {s : Value} (h : aggRelD a L s = true)
    {Cs : List (List (List Value))} (hL : L ∈ Cs) : s ∈ aggCands a Cs := by
  simp only [aggCands, List.mem_flatMap, List.mem_append]
  refine ⟨L, hL, ?_⟩
  simp only [aggRelD, Bool.and_eq_true] at h
  obtain ⟨hn, h⟩ := h
  have hv : aggValueD a L = some s ∨ s ∈ L.filterMap List.getLast? ∨
      s ∈ L.filterMap (fun c => (last2 c).map (·.1)) := by
    unfold aggValueD
    simp only [hn, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hk : a.kind <;> simp only [hk] at h
    · left
      cases hty : a.ty with
      | symbolic => simp [totalIsD, hty] at h
      | data t =>
        simp only [hty] at h ⊢
        cases t <;> simp_all [totalIsD]
    · left; simp only [beq_iff_eq] at h; simp [h]
    · right; left
      simp only [extremumD, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨⟨l, hl, he⟩, -⟩ := h
      exact List.mem_filterMap.mpr ⟨l, hl, he⟩
    · right; left
      simp only [extremumD, Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at h
      obtain ⟨⟨l, hl, he⟩, -⟩ := h
      exact List.mem_filterMap.mpr ⟨l, hl, he⟩
    · left
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at h
      obtain ⟨hne, h⟩ := h
      have : L.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      cases hty : a.ty with
      | symbolic => simp [totalIsD, hty] at h
      | data t =>
        simp only [hty] at h ⊢
        cases t <;> simp_all [totalIsD]
    · rename_i st
      cases st with
      | argmin => right; right; exact argRelD_mem (by simpa [statRelD] using h)
      | argmax => right; right; exact argRelD_mem (by simpa [statRelD] using h)
      | quantile p => left; exact statValueD_of_statRelD (by simp) (by simp) h
      | stddev => left; exact statValueD_of_statRelD (by simp) (by simp) h
      | stringAgg sep => left; exact statValueD_of_statRelD (by simp) (by simp) h
  rcases hv with hv | hv
  · exact .inl (by simp [hv])
  · exact .inr hv

/-- A contribution set between `TC` and `PC` is `TC` plus some of the rest. -/
theorem between_img {TC PC : List (List Value)} (_hT : TC ⊆ PC) {C : Set (List SymVal)}
    (h1 : img TC ⊆ C) (h2 : C ⊆ img PC) :
    ∃ S, S.Sublist (PC.filter (· ∉ TC)) ∧ C = img (TC ++ S) := by
  classical
  refine ⟨(PC.filter (· ∉ TC)).filter fun l => decide (l.map .data ∈ C), List.filter_sublist, ?_⟩
  ext c; constructor
  · intro hc
    obtain ⟨l, hl, rfl⟩ := h2 hc
    by_cases ht : l ∈ TC
    · exact ⟨l, List.mem_append_left _ ht, rfl⟩
    · exact ⟨l, List.mem_append_right _ (by simp [hl, ht, hc]), rfl⟩
  · rintro ⟨l, hl, rfl⟩
    rcases List.mem_append.mp hl with h | h
    · exact h1 ⟨l, h, rfl⟩
    · simp only [List.mem_filter, decide_eq_true_eq] at h; exact h.2

theorem nodup_between {TC PC S : List (List Value)} (hT : TC.Nodup) (hP : PC.Nodup)
    (hS : S.Sublist (PC.filter (· ∉ TC))) : (TC ++ S).Nodup := by
  refine List.nodup_append.mpr ⟨hT, (hP.filter _).sublist hS, ?_⟩
  intro l hl l' hl' he
  subst he
  have := (hS.subset hl')
  simp only [List.mem_filter, decide_eq_true_eq] at this
  exact this.2 hl

end

end Mica.Exec
