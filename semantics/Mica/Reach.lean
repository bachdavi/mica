import Mica.Program

/-!
# Reaching undefined operations

A partial operation without a result (overflow, division by zero, a non-finite
float, an inexact conversion, an aggregate total out of range) has no tuple:
that is the meaning of a program (decision 1, `Sat`). Silently missing rows
are rarely intended, so implementations *report* where a program reaches an
undefined operation, and a strict mode refuses such programs. This file defines
"reaches", and shows that the report never changes a result.

## Undefined values

The report reads a formula at a *partial* valuation `ν : PEnv`, where a
variable may be undefined (`none`): the value of an expression without a
result. A definition `x = e` whose `e` has no result is undefined exactly
where `x` is; everything computed from an undefined value is undefined too:

* a comparison or definition with an undefined side is undefined;
* an aggregate whose groups, contributions or total are undefined is
  undefined where its result is undefined, and at the results it could take
  if each undefined member were in or out; any other result is false (like
  a definition `x = e`: no value of `x` but the possible ones is true). This
  keeps the quantifiers decidable by finitely many candidates;
* a call with an undefined argument is false: relations hold values only.
  Elaboration makes a variable with a positive call a test, never a
  definition (`Mica.Syntax`), so this only affects negated calls, which then
  hold.

## Three values

Formulas are true, false, or undefined:

* `φ and ψ` is false when either side is false, even if the other is
  undefined: a conjunct guards a partial operation (`y != 0 and q = x / y`),
  wherever it is written. A conjunct that uses the undefined value does not
  guard it.
* `φ or ψ` is undefined when either side is: both branches are evaluated.
* `not` swaps true and false and keeps undefined.
* `exists x { φ }` is undefined when some value makes `φ` undefined, false
  when every value (or undefinedness) makes it false, and true otherwise:
  every witness is evaluated, and a true one does not hide an undefined one.

Conjunction and disjunction stay commutative, so evaluation order does not
change the report. This is what an evaluator that runs a conjunction's other
conditions before its partial operations reaches.

## Reached definitions

The three values alone miss one case: a conjunct that is false only because
it reads an undefined variable hides that variable's definition. In
`exists y { r(y) and y = to_i64(0.5) and (s(y) or t(y)) }` the definition
`y = to_i64(0.5)` has no value, so `s(y) or t(y)` is false (a call with an
undefined argument), which makes the conjunction false and the definition
guarded. But the guard reads `y`: an evaluator must run the definition before
it, and does reach the undefined conversion. So a definition `x = e` is also
*reached* at a valuation where `e` is undefined and none of its guards is
false (`Formula.ReachesDef`). Its guards are the conjuncts around it (of every
enclosing `and`, through `exists`, `not`, `or` branches and aggregate bodies)
that read neither `x` nor a variable defined from `x` (`guardOf`).

A conjunct that does read `x` cannot run before the definition, but its calls
can, and sometimes must: in `((a(x) and z > 1) or b(x)) and z = 6 / x` nothing
else supplies `x`, so an evaluator enumerates the `x` of `a` and `b` and
computes `z` for those. So the candidates of such a conjunct
(`Formula.candidates`: its calls, definitions and aggregates that do not read
`x`, without its comparisons and negations) are guards too, and the division
is reached at an `x = 0` of `a` or `b`, in whichever order the conjuncts are
written. This is a separate clause of the report: `Tru`/`Fls`, and so the
meaning, are unchanged.

A program reaches an undefined operation when some declaration body is
undefined at some valuation, or reaches a definition without a value, under
some assignment of the decisions (`Program.ReachesUndefined`): this depends on
the data alone.

`Tru`/`Fls` agree with `Sat` at total valuations wherever they are defined
(`agree`). Hence a program that reaches no undefined operation has the same
model under every reading of undefinedness (`Program.sat_iff_tru_of_total`),
and the strict mode is sound: it refuses programs, never changes their
meaning.

Separately, a requirement instance whose body is false under every assignment
makes the model infeasible before solving (`Program.TriviallyFalse`); reporting
it explains infeasibility caused by missing or undefined data, such as a bound
on an empty sum.
-/

namespace Mica

noncomputable section

variable {σ : Assignment}

/-- A valuation where variables may be undefined. -/
abbrev PEnv := Var → Option SymVal

def evalTermP (ν : PEnv) : Term → Option SymVal
  | .var x => ν x
  | .const v => some (.data v)
  | .bin op a b => do symBin op (← evalTermP ν a) (← evalTermP ν b)
  | .app f a => do
    match ← evalTermP ν a with
    | .data v => (fn f v).map .data
    | .affine _ => none
  | .test t a b => do
    match ← evalTermP ν a, ← evalTermP ν b with
    | .data u, .data w => (strTest t u w).map .data
    | _, _ => none

def evalArgP (ν : PEnv) : Arg → Option SymVal
  | .var x => ν x
  | .const v => some (.data v)

def evalTermsP (ν : PEnv) (ts : List Term) : Option (List SymVal) := ts.mapM (evalTermP ν)

theorem evalTermP_some (ν : Env) : evalTermP (some ∘ ν) = evalTerm ν := by
  funext t
  induction t with
  | var _ => rfl
  | const _ => rfl
  | bin op a b iha ihb => simp [evalTermP, evalTerm, iha, ihb]
  | app f a ih =>
    simp only [evalTermP, evalTerm, ih]; congr
  | test t a b iha ihb =>
    simp only [evalTermP, evalTerm, iha, ihb]; congr

theorem evalTermsP_some (ν : Env) (ts : List Term) : evalTermsP (some ∘ ν) ts = evalTerms ν ts := by
  simp [evalTermsP, evalTerms, evalTermP_some]

theorem evalArgsP_some (ν : Env) (args : List Arg) :
    args.mapM (evalArgP (some ∘ ν)) = some (args.map (evalArg ν)) := by
  induction args with
  | nil => rfl
  | cons a as ih => cases a <;> simp_all [List.mapM_cons, evalArgP, evalArg]

theorem update_some (ν : Env) (x : Var) (v : SymVal) :
    Function.update (some ∘ ν) x (some v) = some ∘ Function.update ν x v := by
  funext y; by_cases h : y = x <;> simp [Function.update, h]

/-- The total of a numeric aggregate has a value at the result type. -/
def TotalDefined (ty : AggTy) (total : Affine) : Prop :=
  match ty with
  | .symbolic => True
  | .data (.int t) => ∃ v, checkInt t total.1.num = some v
  | .data (.float t) => FloatInRange t total.1
  | .data _ => True

/-- Aggregate `a` has a value (or none, for `min` of nothing) over the
contributions `C`: finitely many, numeric where needed, total in range. -/
def AggDefined (a : Agg) (C : Set (List SymVal)) : Prop :=
  C.Finite ∧ (a.kind.numeric = true → ∀ c ∈ C, (contributionValue c).isSome) ∧
  match a.kind with
  | .stat s => ∃ L : List (List Value), L.Nodup ∧ C = {c | ∃ l ∈ L, c = l.map .data} ∧ statDefinedD s L = true
  | .sum => Symbolic C ∨ TotalDefined a.ty (∑ᶠ c ∈ C, (contributionValue c).getD 0)
  | .avg => C.Nonempty → Symbolic C ∨ TotalDefined a.ty ((C.ncard : ℚ)⁻¹ • ∑ᶠ c ∈ C, (contributionValue c).getD 0)
  | .count | .min | .max => True

theorem totalDefined_of_totalIs {ty : AggTy} {total : Affine} {r : SymVal}
    (h : TotalIs ty total r) : TotalDefined ty total := by
  cases ty with
  | symbolic => trivial
  | data t =>
    cases t <;> simp only [TotalIs, TotalDefined] at h ⊢ <;>
      first | exact h.2.2.imp (fun _ h => h.1) | exact h.2.1

theorem totalDefined_of_totalIsC {ty : AggTy} {C : Set (List SymVal)} {total : Affine} {r : SymVal}
    (h : TotalIsC ty C total r) : Symbolic C ∨ TotalDefined ty total := by
  by_cases hs : Symbolic C
  · exact .inl hs
  · exact .inr (totalDefined_of_totalIs (h.2 hs))

theorem aggDefined_of_aggRel {a : Agg} {C : Set (List SymVal)} {r : SymVal}
    (h : AggRel a C r) : AggDefined a C := by
  obtain ⟨hf, hc, hk⟩ := h
  refine ⟨hf, hc, ?_⟩
  revert hk
  cases a.kind <;> simp only
  · exact totalDefined_of_totalIsC
  · exact fun _ => trivial
  · exact fun _ => trivial
  · exact fun _ => trivial
  · exact fun h _ => totalDefined_of_totalIsC h.2
  · rintro ⟨L, hL, hC, v, -, hv⟩
    exact ⟨L, hL, hC, statDefinedD_of_statRelD hv⟩

/-- `ν'` differs from `ν` at most in `locals`. -/
def Group (locals : List Var) (ν ν' : PEnv) : Prop := ∀ y, y ∉ locals → ν' y = ν y

/-- The contributions of `a` from the group members of `ν` with defined
locals where `P` holds. -/
def Contribs (P : PEnv → Prop) (locals : List Var) (ν : PEnv) (a : Agg) : Set (List SymVal) :=
  {c | ∃ ν', Group locals ν ν' ∧ (∀ y ∈ locals, (ν' y).isSome) ∧ P ν' ∧ evalTermsP ν' a.args = some c}

mutual

/-- `φ` is true at `ν`. -/
def Tru (σ : Assignment) (I : Interp) : Formula → PEnv → Prop
  | .tt, _ => True
  | .atom r args, ν => ∃ t, args.mapM (evalArgP ν) = some t ∧ t ∈ I r
  | .bind x e, ν => ∃ u, evalTermP ν e = some u ∧ ν x = some u
  | .cmp op a b, ν => ∃ u w o, evalTermP ν a = some u ∧ evalTermP ν b = some w ∧
      symCompare σ u w = some o ∧ op.holds o = true
  | .and φ ψ, ν => Tru σ I φ ν ∧ Tru σ I ψ ν
  | .or φ ψ, ν => (Tru σ I φ ν ∨ Tru σ I ψ ν) ∧ (Tru σ I φ ν ∨ Fls σ I φ ν) ∧ (Tru σ I ψ ν ∨ Fls σ I ψ ν)
  | .not φ, ν => Fls σ I φ ν
  | .ex x φ, ν => (∃ v, Tru σ I φ (Function.update ν x (some v))) ∧
      ∀ v, Tru σ I φ (Function.update ν x v) ∨ Fls σ I φ (Function.update ν x v)
  | .reduce locals body aggs, ν => ∀ a ∈ aggs,
      (∀ y ∈ outer locals body a, (ν y).isSome) ∧
      (∀ ν', Group locals ν ν' → (Tru σ I body ν' ∧ (evalTermsP ν' a.args).isSome) ∨ Fls σ I body ν') ∧
      AggDefined a (Contribs (Tru σ I body) locals ν a) ∧
      ∃ s, ν a.result = some s ∧ AggRel a (Contribs (Tru σ I body) locals ν a) s

/-- `φ` is false at `ν`. -/
def Fls (σ : Assignment) (I : Interp) : Formula → PEnv → Prop
  | .tt, _ => False
  | .atom r args, ν => ∀ t, args.mapM (evalArgP ν) = some t → t ∉ I r
  | .bind x e, ν => (∃ u, evalTermP ν e = some u ∧ ν x ≠ some u) ∨ (evalTermP ν e = none ∧ ν x ≠ none)
  | .cmp op a b, ν => ∃ u w o, evalTermP ν a = some u ∧ evalTermP ν b = some w ∧
      symCompare σ u w = some o ∧ op.holds o = false
  | .and φ ψ, ν => Fls σ I φ ν ∨ Fls σ I ψ ν
  | .or φ ψ, ν => Fls σ I φ ν ∧ Fls σ I ψ ν
  | .not φ, ν => Tru σ I φ ν
  | .ex x φ, ν => ∀ v, Fls σ I φ (Function.update ν x v)
  | .reduce locals body aggs, ν => ∃ a ∈ aggs,
      (¬ (∀ y ∈ outer locals body a, (ν y).isSome) ∧ ν a.result ≠ none) ∨
      ((∀ y ∈ outer locals body a, (ν y).isSome) ∧
        ((∃ s, ν a.result = some s ∧ ¬ ∃ C, Contribs (Tru σ I body) locals ν a ⊆ C ∧
            C ⊆ Contribs (fun ν' => ¬ Fls σ I body ν') locals ν a ∧ AggRel a C s) ∨
         (ν a.result = none ∧
           (∀ ν', Group locals ν ν' → (Tru σ I body ν' ∧ (evalTermsP ν' a.args).isSome) ∨ Fls σ I body ν') ∧
           AggDefined a (Contribs (Tru σ I body) locals ν a))))

end

/-- `φ` is undefined at `ν`: evaluating it reaches an undefined operation. -/
def Formula.Undef (σ : Assignment) (I : Interp) (φ : Formula) (ν : PEnv) : Prop :=
  ¬ Tru σ I φ ν ∧ ¬ Fls σ I φ ν

/-! ## Agreement with `Sat` -/

/-- At a total valuation, where the three-valued reading is defined it is
`Sat`. -/
theorem agree {I : Interp} :
    ∀ (φ : Formula) (ν : Env), (Tru σ I φ (some ∘ ν) → Sat σ I φ ν) ∧ (Fls σ I φ (some ∘ ν) → ¬ Sat σ I φ ν)
  | .tt, _ => ⟨fun _ => trivial, fun h => h.elim⟩
  | .atom r args, ν => by
    simp only [Tru, Fls, Sat, evalArgsP_some, Option.some.injEq, exists_eq_left', forall_eq']
    exact ⟨id, id⟩
  | .bind x e, ν => by
    simp only [Tru, Fls, Sat, evalTermP_some, Function.comp, ne_eq, Option.some.injEq, reduceCtorEq,
      not_false_eq_true, and_true]
    refine ⟨fun ⟨u, hu, hx⟩ => hx ▸ hu, ?_⟩
    rintro (⟨u, hu, hx⟩ | hn) hs
    · rw [hs] at hu; exact hx (Option.some.inj hu)
    · rw [hs] at hn; cases hn
  | .cmp op a b, ν => by
    simp only [Tru, Fls, Sat, evalTermP_some]
    refine ⟨id, ?_⟩
    rintro ⟨u, w, o, ha, hb, hc, hf⟩ ⟨u', w', o', ha', hb', hc', ht⟩
    rw [ha] at ha'; cases ha'
    rw [hb] at hb'; cases hb'
    rw [hc] at hc'; cases hc'
    rw [hf] at ht; cases ht
  | .and φ ψ, ν => by
    have h1 := agree (I := I) φ ν; have h2 := agree (I := I) ψ ν
    exact ⟨fun h => ⟨h1.1 h.1, h2.1 h.2⟩,
      fun h hs => h.elim (fun h => h1.2 h hs.1) (fun h => h2.2 h hs.2)⟩
  | .or φ ψ, ν => by
    have h1 := agree (I := I) φ ν; have h2 := agree (I := I) ψ ν
    exact ⟨fun h => h.1.elim (fun h => .inl (h1.1 h)) (fun h => .inr (h2.1 h)),
      fun h hs => hs.elim (h1.2 h.1) (h2.2 h.2)⟩
  | .not φ, ν => by
    have h := agree (I := I) φ ν
    exact ⟨h.2, fun ht hs => hs (h.1 ht)⟩
  | .ex x φ, ν => by
    have h := fun v => agree (I := I) φ (Function.update ν x v)
    refine ⟨fun ⟨⟨v, hv⟩, _⟩ => ⟨v, (h v).1 (by rwa [← update_some])⟩, fun hf ⟨v, hv⟩ => ?_⟩
    exact (h v).2 (by have := hf (some v); rwa [update_some] at this) hv
  | .reduce locals body aggs, ν => by
    have hb := fun ν' => agree (I := I) body ν'
    -- A member with defined locals of a total valuation is total.
    have total : ∀ ν', Group locals (some ∘ ν) ν' → (∀ y ∈ locals, (ν' y).isSome) →
        ∃ μ : Env, ν' = some ∘ μ ∧ ∀ y, y ∉ locals → μ y = ν y := by
      intro ν' hl hd
      refine ⟨fun y => (ν' y).getD (ν y), ?_, fun y hy => by simp [hl y hy]⟩
      funext y
      by_cases hy : y ∈ locals
      · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hd y hy); simp [hv]
      · simp [hl y hy]
    have tc_sub : ∀ a : Agg, Contribs (Tru σ I body) locals (some ∘ ν) a ⊆ contributions σ I locals body a ν := by
      rintro a c ⟨ν', hl, hd, ht, he⟩
      obtain ⟨μ, rfl, hμ⟩ := total ν' hl hd
      exact ⟨μ, hμ, (hb μ).1 ht, by rwa [evalTermsP_some] at he⟩
    have sub_pc : ∀ a : Agg, contributions σ I locals body a ν ⊆
        Contribs (fun ν' => ¬ Fls σ I body ν') locals (some ∘ ν) a := by
      rintro a c ⟨μ, hl, hs, he⟩
      exact ⟨some ∘ μ, fun y hy => by simp [hl y hy], fun _ _ => rfl, fun hf => (hb μ).2 hf hs,
        by rwa [evalTermsP_some]⟩
    -- With every member true or false, the true and the satisfied
    -- contributions coincide.
    have same : ∀ a : Agg, (∀ ν', Group locals (some ∘ ν) ν' →
        (Tru σ I body ν' ∧ (evalTermsP ν' a.args).isSome) ∨ Fls σ I body ν') →
        Contribs (Tru σ I body) locals (some ∘ ν) a = contributions σ I locals body a ν := by
      intro a hdef
      refine (tc_sub a).antisymm fun c hc => ?_
      obtain ⟨ν', hl, hd, hn, he⟩ := sub_pc a hc
      exact ⟨ν', hl, hd, ((hdef ν' hl).resolve_right hn).1, he⟩
    refine ⟨fun h => ?_, fun h hs => ?_⟩
    · rw [sat_reduce]; intro a ha
      obtain ⟨-, hdef, -, s, hs, hrel⟩ := h a ha
      simp only [Function.comp, Option.some.injEq] at hs
      rw [← same a hdef, hs]; exact hrel
    · obtain ⟨a, ha, h⟩ := h
      have hrel := (sat_reduce.mp hs) a ha
      rcases h with ⟨hn, -⟩ | ⟨-, ⟨s, hs', hn⟩ | ⟨hn, -⟩⟩
      · exact hn fun y _ => rfl
      · simp only [Function.comp, Option.some.injEq] at hs'
        exact hn ⟨_, tc_sub a, sub_pc a, hs' ▸ hrel⟩
      · simp at hn

theorem tru_sat {I : Interp} {φ : Formula} {ν : Env} : Tru σ I φ (some ∘ ν) → Sat σ I φ ν := (agree φ ν).1

theorem fls_not_sat {I : Interp} {φ : Formula} {ν : Env} : Fls σ I φ (some ∘ ν) → ¬ Sat σ I φ ν :=
  (agree φ ν).2

/-- At a total valuation a formula is never both true and false. -/
theorem not_tru_and_fls {I : Interp} {φ : Formula} {ν : Env} :
    ¬ (Tru σ I φ (some ∘ ν) ∧ Fls σ I φ (some ∘ ν)) :=
  fun ⟨ht, hf⟩ => fls_not_sat hf (tru_sat ht)

/-- Where a formula is not undefined, `Sat` is its truth. -/
theorem sat_iff_tru {I : Interp} {φ : Formula} {ν : Env} (h : ¬ φ.Undef σ I (some ∘ ν)) :
    Sat σ I φ ν ↔ Tru σ I φ (some ∘ ν) := by
  refine ⟨fun hs => ?_, tru_sat⟩
  by_contra ht
  exact fls_not_sat (by by_contra hf; exact h ⟨ht, hf⟩) hs

/-! ## Undefinedness and guards -/

/-- A comparison with an undefined side is undefined. -/
theorem undef_cmp_of_undefined {I : Interp} {op a b} {ν : PEnv} (h : evalTermP ν a = none) :
    (Formula.cmp op a b).Undef σ I ν := by
  constructor <;> rintro ⟨u, w, o, ha, -⟩ <;> simp [h] at ha

/-- …in particular one that uses an undefined variable. -/
theorem undef_cmp_of_var {I : Interp} {op x b} {ν : PEnv} (h : ν x = none) :
    (Formula.cmp op (.var x) b).Undef σ I ν :=
  undef_cmp_of_undefined h

/-- Negation does not hide undefinedness. -/
theorem undef_not {I : Interp} {φ} {ν : PEnv} : (Formula.not φ).Undef σ I ν ↔ φ.Undef σ I ν := by
  simp only [Formula.Undef, Tru, Fls]; exact and_comm

/-- A definition by an undefined expression is undefined where its variable
is. -/
theorem undef_bind_of_undefined {I : Interp} {x e} {ν : PEnv} (h : evalTermP ν e = none) (hx : ν x = none) :
    (Formula.bind x e).Undef σ I ν := by
  constructor
  · rintro ⟨u, hu, -⟩; simp [h] at hu
  · rintro (⟨u, hu, -⟩ | ⟨-, hn⟩)
    · simp [h] at hu
    · exact hn hx

/-- A false conjunct guards the other, on either side. -/
theorem not_undef_and_of_fls {I : Interp} {φ ψ} {ν : PEnv} (h : Fls σ I φ ν ∨ Fls σ I ψ ν) :
    ¬ (Formula.and φ ψ).Undef σ I ν :=
  fun he => he.2 h

/-- Both branches of a disjunction are evaluated: an undefined one makes it
undefined. -/
theorem undef_or_of_undef {I : Interp} {φ ψ} {ν : PEnv} (h : φ.Undef σ I ν) :
    (Formula.or φ ψ).Undef σ I ν :=
  ⟨fun ht => ht.2.1.elim h.1 h.2, fun hf => h.2 hf.1⟩

/-- Every witness is evaluated: one undefined witness makes the quantifier
undefined, even if another is true. -/
theorem undef_ex_of_undef {I : Interp} {x φ} {ν : PEnv} {v : Option SymVal}
    (h : φ.Undef σ I (Function.update ν x v)) : (Formula.ex x φ).Undef σ I ν :=
  ⟨fun ht => (ht.2 v).elim h.1 h.2, fun hf => h.2 (hf v)⟩

/-- An undefined conjunct makes the conjunction undefined unless the other
conjunct is false. -/
theorem undef_and_of_undef {I : Interp} {φ ψ} {ν : PEnv} (h : φ.Undef σ I ν) (hψ : ¬ Fls σ I ψ ν) :
    (Formula.and φ ψ).Undef σ I ν :=
  ⟨fun ht => h.1 ht.1, fun hf => hf.elim h.2 hψ⟩

/-- Conjunction is commutative for undefinedness: evaluation order does not
change the report. -/
theorem undef_and_comm {I : Interp} {φ ψ} {ν : PEnv} :
    (Formula.and φ ψ).Undef σ I ν ↔ (Formula.and ψ φ).Undef σ I ν := by
  simp only [Formula.Undef, Tru, Fls, and_comm, or_comm]

theorem undef_or_comm {I : Interp} {φ ψ} {ν : PEnv} :
    (Formula.or φ ψ).Undef σ I ν ↔ (Formula.or ψ φ).Undef σ I ν := by
  simp only [Formula.Undef, Tru, Fls]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨fun h => h1 ?_, fun h => h2 ?_⟩ <;>
    first | exact ⟨h.1.symm, h.2.2, h.2.1⟩ | exact ⟨h.2, h.1⟩

/-- An aggregate grouped by an undefined value is undefined where its result
is (and false where its result is defined, like a definition). -/
theorem undef_reduce_of_outer {I : Interp} {locals body} {a : Agg} {ν : PEnv} {y : Var}
    (hy : y ∈ outer locals body a) (hn : ν y = none) (hr : ν a.result = none) :
    (Formula.reduce locals body [a]).Undef σ I ν := by
  constructor
  · intro h; have := (h a (by simp)).1 y hy; simp [hn] at this
  · rintro ⟨a', ha', h⟩
    simp only [List.mem_singleton] at ha'; subst ha'
    rcases h with ⟨-, hr'⟩ | ⟨ho, -⟩
    · exact hr' hr
    · have := ho y hy; simp [hn] at this

/-! ## Instance domains -/

/-- The existential closure of a formula is false only where it is. -/
theorem fls_of_fls_exs {I : Interp} {φ : Formula} : ∀ (xs : List Var) {ν : PEnv},
    Fls σ I (Formula.exs xs φ) ν → Fls σ I φ ν
  | [], _, h => h
  | x :: xs, ν, h => by
    have := fls_of_fls_exs xs (h (ν x))
    rwa [Function.update_eq_self] at this

/-- Undefinedness only arises inside the instance domain: where the domain is
false, so is the body. -/
theorem fls_of_dom {varKeys : Rel → Option Nat} {data : Rel → Prop} [DecidablePred data] {keys : List Var}
    {I : Interp} :
    ∀ {φ δ : Formula} {ν : PEnv}, φ.dom varKeys data keys = some δ → Fls σ I δ ν → Fls σ I φ ν
  | .tt, δ, ν, h, hf => by simp [Formula.dom] at h; subst h; exact hf
  | .atom r args, δ, ν, h, hf => by
    unfold Formula.dom at h
    split at h
    · cases h; exact hf
    · split at h <;> cases h
      · exact fls_of_fls_exs _ hf
      · exact hf.elim
  | .bind x e, δ, ν, h, hf => by
    unfold Formula.dom at h; split at h <;> (cases h; first | exact hf | exact hf.elim)
  | .cmp op a b, δ, ν, h, hf => by
    unfold Formula.dom at h; split at h <;> (cases h; first | exact hf | exact hf.elim)
  | .and φ ψ, δ, ν, h, hf => by
    simp only [Formula.dom, Option.bind_eq_bind] at h
    cases hφ : φ.dom varKeys data keys <;> cases hψ : ψ.dom varKeys data keys <;> simp_all
    subst h
    exact hf.elim (fun h => .inl (fls_of_dom hφ h)) (fun h => .inr (fls_of_dom hψ h))
  | .or φ ψ, δ, ν, h, hf => by
    unfold Formula.dom at h
    split at h
    · cases h; exact hf
    · split at h
      · cases h; exact hf.elim
      · cases h
  | .not φ, δ, ν, h, hf => by
    unfold Formula.dom at h; split at h <;> (cases h; first | exact hf | exact hf.elim)
  | .ex x φ, δ, ν, h, hf => by
    simp only [Formula.dom] at h
    cases hφ : φ.dom varKeys data keys <;> simp_all
    subst h
    exact fun v => fls_of_dom hφ (hf v)
  | .reduce .., δ, ν, h, hf => by
    unfold Formula.dom at h; split at h <;> (cases h; first | exact hf | exact hf.elim)

theorem fls_of_instDom {varKeys : Rel → Option Nat} {data : Rel → Prop} [DecidablePred data]
    {keys : List Var} {I : Interp} {φ δ : Formula} {ν : PEnv} (h : φ.instDom varKeys data keys = some δ)
    (hf : Fls σ I δ ν) : Fls σ I φ ν :=
  let ⟨_, h⟩ := instDom_spec h; fls_of_dom h hf

/-! ## Programs -/

/-- The environment of a `var` body at data keys `k`: the columns are their
decision variables. -/
def varEnv (r : Rel) (cols : List (Var × DecKind)) (k : List Value) (ν : Env) : Env :=
  fun x => match (cols.map Prod.fst).idxOf? x with
    | some c => decisionValue r k c
    | none => ν x

/-- `φ` reaches a definition `x = e` whose `e` has no value: at some valuation
`e` is undefined and none of the definition's guards is false. -/
def Formula.ReachesDef (σ : Assignment) (I : Interp) (φ : Formula) : Prop :=
  ∃ g ∈ φ.reachedDefs, ∃ ν : PEnv, evalTermP ν g.2 = none ∧ ¬ Fls σ I g.1 ν

/-- A declaration reaches an undefined operation under `σ` when its body is
undefined at some valuation or reaches a definition without a value. A `var`
body is read with its columns as decision variables, at the data keys of its
instance domain. -/
def Decl.Undef (P : Program) (σ : Assignment) (I : Interp) : Decl → Prop
  | .defn _ _ body | .objective _ _ _ body =>
    (∃ ν, body.Undef σ I ν) ∨ body.ReachesDef σ I
  | .require _ _ dom cond | .check _ _ dom cond =>
    (∃ ν, (dom.and cond).Undef σ I ν) ∨ (dom.and cond).ReachesDef σ I
  | .facts .. => False
  | .var r keys cols body => ∃ δ ν k, P.dom keys body = some δ ∧ Sat σ I δ ν ∧
      keys.map ν = k.map .data ∧ body.Undef σ I (some ∘ varEnv r cols k ν)

/-- The program reaches an undefined operation, for some assignment of its
decisions. -/
def Program.ReachesUndefined (P : Program) (strata : List (Set Rel)) : Prop :=
  ∃ σ, ∃ d ∈ P.decls, d.Undef P σ (P.interp σ strata)

/-- A program is total when it reaches no undefined operation. -/
def Program.Total (P : Program) (strata : List (Set Rel)) : Prop := ¬ P.ReachesUndefined strata

open Classical in
/-- Strict mode: the model of a total program, nothing otherwise. -/
def Program.strict (P : Program) (strata : List (Set Rel)) : Option (Assignment → Prop) :=
  if P.Total strata then some (P.Satisfies strata) else none

/-- Strict mode never changes a result: what it returns is the model. -/
theorem Program.strict_sound {P : Program} {strata : List (Set Rel)} {S : Assignment → Prop}
    (h : P.strict strata = some S) : S = P.Satisfies strata := by
  unfold Program.strict at h; split at h <;> simp_all

theorem Program.strict_total {P : Program} {strata : List (Set Rel)} (h : P.Total strata) :
    P.strict strata = some (P.Satisfies strata) := by
  simp [Program.strict, h]

/-- In a total program, every rule and objective body, and every requirement
(its domain and condition), under every assignment and total valuation, is
true or false, and `Sat` is its truth: the partial-operations-as-relations
reading of `Sat` is never consulted on an undefined value. -/
theorem Program.sat_iff_tru_of_total {P : Program} {strata : List (Set Rel)} (h : P.Total strata)
    (σ : Assignment) {body : Formula}
    (hd : (∃ r ps, .defn r ps body ∈ P.decls) ∨
      (∃ r keys δ cond, .require r keys δ cond ∈ P.decls ∧ body = δ.and cond) ∨
      (∃ s r res, .objective s r res body ∈ P.decls)) (ν : Env) :
    Sat σ (P.interp σ strata) body ν ↔ Tru σ (P.interp σ strata) body (some ∘ ν) := by
  refine sat_iff_tru fun he => h ?_
  rcases hd with ⟨r, ps, hm⟩ | ⟨r, keys, δ, cond, hm, rfl⟩ | ⟨s, r, res, hm⟩
  · exact ⟨σ, _, hm, .inl ⟨_, he⟩⟩
  · exact ⟨σ, _, hm, .inl ⟨_, he⟩⟩
  · exact ⟨σ, _, hm, .inl ⟨_, he⟩⟩

/-- …and so is every `var` body (its bounds) at the instances it is read at. -/
theorem Program.sat_iff_tru_var_of_total {P : Program} {strata : List (Set Rel)} (h : P.Total strata)
    (σ : Assignment) {r keys cols body} (hm : .var r keys cols body ∈ P.decls) {δ : Formula}
    (hδ : P.dom keys body = some δ) {ν : Env} {k : List Value}
    (hs : Sat σ (P.interp σ strata) δ ν) (hk : keys.map ν = k.map .data) :
    Sat σ (P.interp σ strata) body (varEnv r cols k ν) ↔
      Tru σ (P.interp σ strata) body (some ∘ varEnv r cols k ν) :=
  sat_iff_tru fun he => h ⟨σ, _, hm, δ, ν, k, hδ, hs, hk, he⟩

/-! ## Trivially false requirement instances -/

/-- Instance `ν` of requirement `r` is false under every assignment: its
domain holds and its condition does not, whatever the decisions are. -/
def Program.TriviallyFalse (P : Program) (strata : List (Set Rel)) (r : Rel) (ν : Env) : Prop :=
  ∃ keys δ cond, .require r keys δ cond ∈ P.decls ∧
    ∀ σ, Sat σ (P.interp σ strata) δ ν ∧ ¬ Sat σ (P.interp σ strata) cond ν

/-- A trivially false instance makes the model infeasible. -/
theorem Program.infeasible_of_triviallyFalse {P : Program} {strata : List (Set Rel)} {r : Rel} {ν : Env}
    (h : P.TriviallyFalse strata r ν) (σ : Assignment) : ¬ P.Satisfies strata σ := by
  obtain ⟨keys, δ, cond, hm, hf⟩ := h
  intro hs
  exact (hf σ).2 (hs.2.2 r keys δ cond hm ν (hf σ).1)

/-- The bounds of decision `r` at data keys `k` hold under no assignment. -/
def Program.TriviallyFalseBounds (P : Program) (strata : List (Set Rel)) (r : Rel) (ν : Env)
    (k : List Value) : Prop :=
  ∃ keys cols body δ, .var r keys cols body ∈ P.decls ∧ P.dom keys body = some δ ∧ keys.map ν = k.map .data ∧
    ∀ σ, Sat σ (P.interp σ strata) δ ν ∧ ¬ Sat σ (P.interp σ strata) body (varEnv r cols k ν)

theorem Program.infeasible_of_triviallyFalseBounds {P : Program} {strata : List (Set Rel)} {r : Rel}
    {ν : Env} {k : List Value} (h : P.TriviallyFalseBounds strata r ν k) (σ : Assignment) :
    ¬ P.Satisfies strata σ := by
  obtain ⟨keys, cols, body, δ, hm, hδ, hk, hf⟩ := h
  intro hs
  exact (hf σ).2 (hs.2.1 r keys cols body hm δ hδ ν k (hf σ).1 hk)

end

end Mica
