import Mica.Check
import Mica.Program

/-!
# Sugar and its meaning

Surface Mica has constructs with no core counterpart: `_`, entity fields
(`t.f`), `orelse` defaults (of call arguments, fields and reducers), and the
changes `insert`, `remove` and `update`. Elaboration lowers them to core
formulas. This file states the formulas and proves what they mean, read off
the interpretation directly:

* `sat_pattern`: a call with wildcards holds when some row matches its
  other arguments (`Matches`, by column: `matches_iff`);
* `sat_local`, `sat_record`, `sat_projection`, `projection_unique`: local
  bindings, keyed reads and projections, including compound keys;
* `FieldIs`, `sat_field`, `field_unique`: `t.f` is field `f` of the row of
  the entity whose key is `t`, and with the entity's key there is one;
* `sat_callElse`: `r(k, v orelse d)` is the call where `r` has a row for `k`,
  and `v = d` where it has none;
* `sat_reduceElse`: `agg { ... } orelse d` is the aggregate of a group with
  contributions, and `d` for a group without;
* `sat_changed`: a changed relation holds
  `(base \ remove \ updated keys) ∪ (update of base keys) ∪ insert`.

A `forall` over an entity ranges over its keys: the pattern with the key
column bound and every other column a wildcard, as the filter of
`Mica.Check.all`.
-/

namespace Mica

noncomputable section

variable {σ : Assignment} {I : Interp}

/-! ## Quantifier blocks -/

/-- `exists ys { φ }` holds when some valuation that differs at most at `ys`
satisfies `φ`. -/
theorem sat_exs : ∀ (ys : List Var) (φ : Formula) (ν : Env),
    Sat σ I (Formula.exs ys φ) ν ↔ ∃ ν', (∀ y, y ∉ ys → ν' y = ν y) ∧ Sat σ I φ ν'
  | [], φ, ν => by
    refine ⟨fun h => ⟨ν, fun _ _ => rfl, h⟩, ?_⟩
    rintro ⟨ν', h, hs⟩
    have : ν' = ν := funext fun y => h y (by simp)
    rw [this] at hs; exact hs
  | y :: ys, φ, ν => by
    show (∃ v, Sat σ I (Formula.exs ys φ) (Function.update ν y v)) ↔ _
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨ν', h, hs⟩ := (sat_exs ys φ _).mp hv
      refine ⟨ν', fun z hz => ?_, hs⟩
      rw [h z fun hm => hz (List.mem_cons_of_mem _ hm)]
      have hzy : z ≠ y := fun e => hz (e ▸ List.mem_cons_self ..)
      simp [Function.update, hzy]
    · rintro ⟨ν', h, hs⟩
      refine ⟨ν' y, (sat_exs ys φ _).mpr ⟨ν', fun z hz => ?_, hs⟩⟩
      by_cases e : z = y
      · subst e; simp
      · simp only [Function.update, e, dite_false]
        exact h z (by simp [e, hz])

theorem sat_conj : ∀ (l : List Formula) (ν : Env), Sat σ I (Formula.conj l) ν ↔ ∀ φ ∈ l, Sat σ I φ ν
  | [], _ => by simp [Formula.conj, Sat]
  | φ :: l, ν => by simp [Formula.conj, Sat, sat_conj l ν]

/-- A disjunction of formulas (false for none). -/
def Formula.disj : List Formula → Formula
  | [] => .not .tt
  | φ :: rest => .or φ (Formula.disj rest)

theorem sat_disj : ∀ (l : List Formula) (ν : Env), Sat σ I (Formula.disj l) ν ↔ ∃ φ ∈ l, Sat σ I φ ν
  | [], _ => by simp [Formula.disj, Sat]
  | φ :: l, ν => by simp [Formula.disj, Sat, sat_disj l ν]

/-! ## Wildcards -/

/-- The wildcard an argument is, among the variables `ys`. -/
def Arg.wild (ys : List Var) : Arg → Option Var
  | .var y => if y ∈ ys then some y else none
  | .const _ => none

/-- The wildcards among `args`. -/
def wilds (ys : List Var) (args : List Arg) : List Var := args.filterMap (Arg.wild ys)

/-- `row` matches `args` at `ν`: it has their values, except at wildcards. -/
def Matches (ys : List Var) (ν : Env) (args : List Arg) (row : List SymVal) : Prop :=
  List.Forall₂ (fun a v => (∃ y, Arg.wild ys a = some y) ∨ evalArg ν a = v) args row

theorem wild_eq_some {ys : List Var} {a : Arg} {y : Var} : Arg.wild ys a = some y ↔ a = .var y ∧ y ∈ ys := by
  cases a with
  | const c => simp [Arg.wild]
  | var z =>
    simp only [Arg.wild, Arg.var.injEq]
    constructor
    · intro h
      split at h
      · cases h; exact ⟨rfl, ‹_›⟩
      · cases h
    · rintro ⟨rfl, hy⟩; simp [hy]

theorem mem_wilds {ys : List Var} {args : List Arg} {y : Var} : y ∈ wilds ys args ↔ Arg.var y ∈ args ∧ y ∈ ys := by
  simp only [wilds, List.mem_filterMap, wild_eq_some]
  constructor
  · rintro ⟨a, ha, rfl, hy⟩; exact ⟨ha, hy⟩
  · rintro ⟨ha, hy⟩; exact ⟨_, ha, rfl, hy⟩

theorem forall₂_map_self {α β : Type} {P : α → β → Prop} {f : α → β} : ∀ l : List α,
    (∀ a ∈ l, P a (f a)) → List.Forall₂ P l (l.map f)
  | [], _ => .nil
  | a :: l, h =>
    .cons (h a (List.mem_cons_self ..)) (forall₂_map_self l fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- A row that matches is the tuple of the arguments at some valuation of
the wildcards. -/
theorem exists_env {ys : List Var} {ν : Env} : ∀ {args : List Arg} {row : List SymVal},
    Matches ys ν args row → (wilds ys args).Nodup →
    ∃ ν' : Env, (∀ y, y ∉ wilds ys args → ν' y = ν y) ∧ args.map (evalArg ν') = row
  | [], [], .nil, _ => ⟨ν, fun _ _ => rfl, rfl⟩
  | a :: args, v :: row, .cons h hrest, hn => by
    cases hw : Arg.wild ys a with
    | none =>
      have hws : wilds ys (a :: args) = wilds ys args := by simp [wilds, hw]
      rw [hws] at hn ⊢
      obtain ⟨ν', h1, h2⟩ := exists_env hrest hn
      refine ⟨ν', h1, ?_⟩
      have hv : evalArg ν a = v := by
        rcases h with ⟨y, hy⟩ | h
        · rw [hw] at hy; cases hy
        · exact h
      have ha : evalArg ν' a = evalArg ν a := by
        cases a with
        | const c => rfl
        | var x =>
          refine h1 x fun hm => ?_
          have := wild_eq_some.mpr ⟨rfl, (mem_wilds.mp hm).2⟩
          rw [hw] at this; cases this
      simp only [List.map_cons, h2, ha, hv]
    | some y =>
      obtain ⟨rfl, hy⟩ := wild_eq_some.mp hw
      have hws : wilds ys (Arg.var y :: args) = y :: wilds ys args := by simp [wilds, hw]
      rw [hws] at hn ⊢
      obtain ⟨hnot, hn'⟩ := List.nodup_cons.mp hn
      obtain ⟨ν', h1, h2⟩ := exists_env hrest hn'
      refine ⟨Function.update ν' y v, fun z hz => ?_, ?_⟩
      · have hzy : z ≠ y := fun e => hz (e ▸ List.mem_cons_self ..)
        simp only [Function.update, hzy, dite_false]
        exact h1 z fun hm => hz (List.mem_cons_of_mem _ hm)
      · have hargs : args.map (evalArg (Function.update ν' y v)) = args.map (evalArg ν') := by
          refine List.map_congr_left fun b hb => ?_
          cases b with
          | const c => rfl
          | var z =>
            have hzy : z ≠ y := fun e => hnot (mem_wilds.mpr ⟨e ▸ hb, hy⟩)
            simp [evalArg, Function.update, hzy]
        simp only [List.map_cons, hargs, h2]
        simp [evalArg]

/-- A call with wildcards (`_`, each a fresh variable quantified around the
call) holds when some row matches its other arguments. -/
theorem sat_pattern {ys : List Var} {r : Rel} {args : List Arg} {ν : Env} (hw : (wilds ys args).Nodup) :
    Sat σ I (Formula.exs ys (.atom r args)) ν ↔ ∃ row ∈ I r, Matches ys ν args row := by
  rw [sat_exs]
  constructor
  · rintro ⟨ν', h, hs⟩
    refine ⟨_, hs, forall₂_map_self args fun a _ => ?_⟩
    cases a with
    | const c => exact .inr rfl
    | var x =>
      by_cases hx : x ∈ ys
      · exact .inl ⟨x, wild_eq_some.mpr ⟨rfl, hx⟩⟩
      · exact .inr (h x hx).symm
  · rintro ⟨row, hrow, hm⟩
    obtain ⟨ν', h1, h2⟩ := exists_env hm hw
    refine ⟨ν', fun y hy => h1 y fun hm => hy (mem_wilds.mp hm).2, ?_⟩
    show args.map (evalArg ν') ∈ I r
    rw [h2]; exact hrow

/-- Matching, column by column: the row has the call's width and the value
of every argument that is no wildcard. -/
theorem matches_iff {ys : List Var} {ν : Env} : ∀ {args : List Arg} {row : List SymVal},
    Matches ys ν args row ↔
      row.length = args.length ∧
        ∀ (i : Nat) (a : Arg), args[i]? = some a → Arg.wild ys a = none → row[i]? = some (evalArg ν a)
  | [], row => by
    constructor
    · intro h; cases h; simp
    · rintro ⟨h, -⟩
      have : row = [] := List.length_eq_zero_iff.mp h
      subst this; exact .nil
  | a :: args, row => by
    constructor
    · intro h
      cases h with
      | cons h hrest =>
        obtain ⟨hlen, hall⟩ := matches_iff.mp hrest
        refine ⟨by simp [hlen], fun i b hb hwb => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hb ⊢
          subst hb
          rcases h with ⟨y, hy⟩ | h
          · rw [hwb] at hy; cases hy
          · exact h.symm
        | succ i =>
          simp only [List.getElem?_cons_succ] at hb ⊢
          exact hall i b hb hwb
    · rintro ⟨hlen, hall⟩
      cases row with
      | nil => simp at hlen
      | cons v row =>
        refine .cons ?_ (matches_iff.mpr ⟨by simpa using hlen, fun i b hb hwb => ?_⟩)
        · cases hw : Arg.wild ys a with
          | some y => exact .inl ⟨y, rfl⟩
          | none =>
            have := hall 0 a (by simp) hw
            simp only [List.getElem?_cons_zero, Option.some.injEq] at this
            exact .inr this.symm
        · have := hall (i + 1) b (by simpa using hb) hwb
          simpa using this

/-! ## Entity fields -/

/-- `x` is field `col` of the row of `E` whose key (column `key`) is `t`. -/
def FieldIs (I : Interp) (E : Rel) (key col : Nat) (t x : SymVal) : Prop :=
  ∃ row ∈ I E, row[key]? = some t ∧ row[col]? = some x

/-- `t.f`, lowered to an existential call of `E` with the key
column `t`, the field's column `x` and every other column a wildcard, is the
field of the row of `E` with the key `t` (rows of `E` have its width). -/
theorem sat_field {E : Rel} {ys : List Var} {args : List Arg} {key col : Nat} {t x : Var} {ν : Env}
    (hw : (wilds ys args).Nodup) (hkey : args[key]? = some (.var t)) (hcol : args[col]? = some (.var x))
    (ht : t ∉ ys) (hx : x ∉ ys)
    (hothers : ∀ (i : Nat) (a : Arg), args[i]? = some a → i ≠ key → i ≠ col → ∃ y, Arg.wild ys a = some y)
    (hwidth : ∀ row ∈ I E, row.length = args.length) :
    Sat σ I (Formula.exs ys (.atom E args)) ν ↔ FieldIs I E key col (ν t) (ν x) := by
  have hwt : Arg.wild ys (.var t) = none := by simp [Arg.wild, ht]
  have hwx : Arg.wild ys (.var x) = none := by simp [Arg.wild, hx]
  rw [sat_pattern hw]
  constructor
  · rintro ⟨row, hrow, hm⟩
    obtain ⟨-, hall⟩ := matches_iff.mp hm
    exact ⟨row, hrow, hall key _ hkey hwt, hall col _ hcol hwx⟩
  · rintro ⟨row, hrow, hk, hc⟩
    refine ⟨row, hrow, matches_iff.mpr ⟨hwidth row hrow, fun i a ha hwa => ?_⟩⟩
    by_cases hik : i = key
    · subst hik; rw [hkey] at ha; cases ha; exact hk
    · by_cases hic : i = col
      · subst hic; rw [hcol] at ha; cases ha; exact hc
      · obtain ⟨y, hy⟩ := hothers i a ha hik hic
        rw [hwa] at hy; cases hy

/-- No two rows of `S` share the key at `cols` (`SharedKey`). -/
def KeyUnique {α : Type} (cols : List Nat) (S : Set (List α)) : Prop := ∀ k, ¬ SharedKey cols S k

/-- With the entity's key, a field has one value. -/
theorem field_unique {E : Rel} {key col : Nat} {t x x' : SymVal} (hu : KeyUnique [key] (I E))
    (h : FieldIs I E key col t x) (h' : FieldIs I E key col t x') : x = x' := by
  obtain ⟨row, hrow, hk, hc⟩ := h
  obtain ⟨row', hrow', hk', hc'⟩ := h'
  by_cases he : row' = row
  · subst he; rw [hc] at hc'; exact Option.some.inj hc'
  · exact absurd ⟨row, hrow, row', hrow', he, by simp [hk'], by simp [hk]⟩ (hu [some t])

/-! ## Local bindings and keyed records -/

/-- At a use site, a fresh `let x = e` binds the value in the outer
environment. An undefined term supplies no witness. Unused locals generate
no binding; a use in a branch is scoped under its guard. -/
theorem sat_local {x : Var} {e : Term} {body : Formula} {ν : Env} (fresh : x ∉ e.vars) :
    Sat σ I (.ex x (.and (.bind x e) body)) ν ↔
      ∃ v, evalTerm ν e = some v ∧ Sat σ I body (Function.update ν x v) := by
  simp only [Sat, Function.update_self]
  apply exists_congr
  intro v
  rw [evalTerm_env_congr (ν := Function.update ν x v) (ν' := ν) e fun z hz =>
    Function.update_of_ne (show z ≠ x from fun h => fresh (h ▸ hz)) _ _]

/-- `let (x, y) = r[k]; body` and a record local with two named fields
bind the same tuple. The result variables are fresh for the key arguments.
The empty key list covers scalar reads. -/
theorem sat_record {r : Rel} {keys : List Arg} {fields : List Var} {body : Formula} {ν : Env}
    (fresh : ∀ x ∈ fields, Arg.var x ∉ keys) :
    Sat σ I (Formula.exs fields (.and (.atom r (keys ++ fields.map Arg.var)) body)) ν ↔
      ∃ μ, (∀ x, x ∉ fields → μ x = ν x) ∧
        keys.map (evalArg ν) ++ fields.map μ ∈ I r ∧ Sat σ I body μ := by
  rw [sat_exs]
  apply exists_congr
  intro μ
  apply and_congr_right
  intro h
  have hk : keys.map (evalArg μ) = keys.map (evalArg ν) := by
    apply List.map_congr_left
    intro a ha
    cases a with
    | const => rfl
    | var x => exact h x fun hx => fresh x hx ha
  simp only [Sat, List.map_append, hk, List.map_map]
  rfl

/-- Project a result column from the row at a (possibly composite) key.
Indices refer to flattened columns, as in `SharedKey`. -/
def Projection (I : Interp) (r : Rel) (keys : List Nat) (k : List (Option SymVal))
    (col : Nat) (v : SymVal) : Prop :=
  ∃ row ∈ I r, keys.map (row[·]?) = k ∧ row[col]? = some v

/-- `r[k].f` uses an atom with fresh wildcards for all unused fields.
`layout` states which columns carry the keys and the requested result. -/
theorem sat_projection {r : Rel} {ys : List Var} {args : List Arg} {ν : Env}
    {keys : List Nat} {col : Nat} {field : Arg}
    (hw : (wilds ys args).Nodup) (hf : args[col]? = some field)
    (layout : ∀ i a, args[i]? = some a → (Arg.wild ys a = none ↔ i ∈ keys ∨ i = col))
    (width : ∀ row ∈ I r, row.length = args.length) :
    Sat σ I (Formula.exs ys (.atom r args)) ν ↔
      Projection I r keys (keys.map fun i => args[i]?.map (evalArg ν)) col (evalArg ν field) := by
  rw [sat_pattern hw]
  constructor
  · rintro ⟨row, hr, hm⟩
    obtain ⟨len, h⟩ := matches_iff.mp hm
    refine ⟨row, hr, List.map_congr_left ?_, h col field hf ((layout _ _ hf).mpr (.inr rfl))⟩
    intro i hi
    cases ha : args[i]? with
    | none => exact List.getElem?_eq_none (by rw [len]; exact List.getElem?_eq_none_iff.mp ha)
    | some a => exact h i a ha ((layout _ _ ha).mpr (.inl hi))
  · rintro ⟨row, hr, hk, hc⟩
    refine ⟨row, hr, matches_iff.mpr ⟨width row hr, fun i a ha hwa => ?_⟩⟩
    rcases (layout _ _ ha).mp hwa with hi | rfl
    · simpa [ha] using List.map_inj_left.mp hk i hi
    · rw [hf] at ha; cases ha; exact hc

theorem projection_unique {r : Rel} {keys : List Nat} {k : List (Option SymVal)}
    {col : Nat} {v w : SymVal} (hu : KeyUnique keys (I r))
    (h : Projection I r keys k col v) (h' : Projection I r keys k col w) : v = w := by
  obtain ⟨row, hr, hk, hv⟩ := h
  obtain ⟨other, ho, hk', hw⟩ := h'
  have eq : other = row := by
    by_contra ne
    exact hu k ⟨row, hr, other, ho, ne, hk', hk⟩
  subst other
  exact Option.some.inj (hv.symm.trans hw)

/-! ## `orelse` defaults -/

/-- `r(k, v orelse d)`: the call `value`, or where `witness` (the call with
the defaulted arguments as wildcards) finds no row, the defaults `fallback`
(`v = d`). A field's `t.f orelse d` is the same on its entity. -/
def Formula.callElse (ys : List Var) (r : Rel) (args : List Arg) (ys' : List Var) (args' : List Arg)
    (fallback : Formula) : Formula :=
  .or (Formula.exs ys (.atom r args)) (.and (.not (Formula.exs ys' (.atom r args'))) fallback)

/-- A defaulted call holds for the values of a matching row, and for the
defaults where no row matches the other arguments. -/
theorem sat_callElse {ys ys' : List Var} {r : Rel} {args args' : List Arg} {fallback : Formula} {ν : Env}
    (hw : (wilds ys args).Nodup) (hw' : (wilds ys' args').Nodup) :
    Sat σ I (Formula.callElse ys r args ys' args' fallback) ν ↔
      (∃ row ∈ I r, Matches ys ν args row) ∨
        ((¬ ∃ row ∈ I r, Matches ys' ν args' row) ∧ Sat σ I fallback ν) := by
  simp only [Formula.callElse, Sat, sat_pattern hw, sat_pattern hw']

/-- `agg { value for locals where body } orelse d`: the aggregate where the
group has contributions, else `fallback` (`result = d`). -/
def Formula.reduceElse (locals : List Var) (body : Formula) (aggs : List Agg) (fallback : Formula) : Formula :=
  .or (.and (Formula.exs locals body) (.reduce locals body aggs))
    (.and (.not (Formula.exs locals body)) fallback)

/-- A reducer with `orelse` is the aggregate of a group with a member, and
the default for a group with none. -/
theorem sat_reduceElse {locals : List Var} {body : Formula} {aggs : List Agg} {fallback : Formula} {ν : Env} :
    Sat σ I (Formula.reduceElse locals body aggs fallback) ν ↔
      ((∃ ν', (∀ y, y ∉ locals → ν' y = ν y) ∧ Sat σ I body ν') ∧ Sat σ I (.reduce locals body aggs) ν) ∨
        ((¬ ∃ ν', (∀ y, y ∉ locals → ν' y = ν y) ∧ Sat σ I body ν') ∧ Sat σ I fallback ν) := by
  simp only [Formula.reduceElse, Sat, sat_exs]

/-! ## Changes -/

/-- The definition of a changed relation over the head variables `xs`:
its base without the removed rows and the rows whose key an update has,
the updates of keys the base has, and the inserts. `kargs` is the head with
every column that is no key a wildcard of `os`: the rows with the head's
key. -/
def Formula.changed (base : Rel) (removes updates inserts : List Rel) (xs os : List Var) (kargs : List Arg) :
    Formula :=
  let head := xs.map Arg.var
  Formula.disj (
    Formula.conj (.atom base head :: ((removes.map fun r => .not (.atom r head)) ++
      updates.map fun u => .not (Formula.exs os (.atom u kargs)))) ::
    ((updates.map fun u => .and (.atom u head) (Formula.exs os (.atom base kargs))) ++
      inserts.map fun i => .atom i head))

/-- A changed relation holds `(base \ remove \ updated keys) ∪ (update of
base keys) ∪ insert`: a row of the base that no `remove` holds and whose
key no `update` has, a row of an `update` whose key the base has, or a row
of an `insert`. -/
theorem sat_changed {base : Rel} {removes updates inserts : List Rel} {xs os : List Var} {kargs : List Arg}
    {ν : Env} (hw : (wilds os kargs).Nodup) :
    Sat σ I (Formula.changed base removes updates inserts xs os kargs) ν ↔
      (xs.map ν ∈ I base ∧ (∀ r ∈ removes, xs.map ν ∉ I r) ∧
        ∀ u ∈ updates, ¬ ∃ row ∈ I u, Matches os ν kargs row) ∨
      (∃ u ∈ updates, xs.map ν ∈ I u ∧ ∃ row ∈ I base, Matches os ν kargs row) ∨
      ∃ i ∈ inserts, xs.map ν ∈ I i := by
  have hhead : (xs.map Arg.var).map (evalArg ν) = xs.map ν := by
    rw [List.map_map]; rfl
  simp only [Formula.changed, sat_disj, List.mem_cons, List.mem_append, List.mem_map]
  constructor
  · rintro ⟨φ, (rfl | ⟨u, hu, rfl⟩ | ⟨i, hi, rfl⟩), hs⟩
    · left
      rw [sat_conj] at hs
      refine ⟨?_, fun r hr => ?_, fun u hu => ?_⟩
      · have := hs _ (List.mem_cons_self ..)
        simpa only [Sat, hhead] using this
      · have := hs (.not (.atom r (xs.map Arg.var)))
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨r, hr, rfl⟩)))
        simpa only [Sat, hhead] using this
      · have := hs (.not (Formula.exs os (.atom u kargs)))
          (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.mpr ⟨u, hu, rfl⟩)))
        simpa only [Sat, sat_pattern hw] using this
    · right; left
      refine ⟨u, hu, ?_⟩
      simpa only [Sat, hhead, sat_pattern hw] using hs
    · right; right
      exact ⟨i, hi, by simpa only [Sat, hhead] using hs⟩
  · rintro (⟨hb, hr, hu⟩ | ⟨u, hu, hin, hbase⟩ | ⟨i, hi, hin⟩)
    · refine ⟨_, .inl rfl, ?_⟩
      rw [sat_conj]
      intro φ hφ
      rcases List.mem_cons.mp hφ with rfl | hφ
      · simpa only [Sat, hhead] using hb
      · rcases List.mem_append.mp hφ with hφ | hφ
        · obtain ⟨r, hr', rfl⟩ := List.mem_map.mp hφ
          simpa only [Sat, hhead] using hr r hr'
        · obtain ⟨u, hu', rfl⟩ := List.mem_map.mp hφ
          simpa only [Sat, sat_pattern hw] using hu u hu'
    · refine ⟨_, .inr (.inl ⟨u, hu, rfl⟩), ?_⟩
      simpa only [Sat, hhead, sat_pattern hw] using And.intro hin hbase
    · exact ⟨_, .inr (.inr ⟨i, hi, rfl⟩), by simpa only [Sat, hhead] using hin⟩

end

end Mica
