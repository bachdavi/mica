import Mica.Syntax

/-!
# Statistics of data

`argmin`, `argmax`, `median`, `quantile`, `stddev` and `stringAgg`
(`Mica.Stat`) over the distinct contributions of a group, as lists of data
values (the reducer's `for` variables, then its value terms).

* `argmin { result, criterion for ... }`: the result of a contribution no other
  betters: a lesser criterion, or the same criterion and a lesser result.
* `quantile { value, p for ... }` (the median is `p = 0.5`): the values as `f64`
  in ascending order, interpolated linearly between the ranks around
  `p * (n - 1)`, computed in `f64`.
* `stddev`: the sample standard deviation (divisor `n - 1`) of the values
  as `f64`, summed in ascending order; none for one contribution.
* `stringAgg { value, separator for ... }`: the values in ascending order joined
  by the separator.

A value that is not finite does not exist (`StatResult.undefined`). Every
function here depends on the contributions as a multiset only
(`argRelD_perm`, and `Mica.Exec.statRelD_perm` for the sorted ones), so a
statistic is a function of the set of distinct contributions, whatever order
an evaluator finds them in.
-/

namespace Mica

/-- The last two values of a contribution: an `argmin`'s result and
criterion. -/
def last2 (c : List Value) : Option (Value × Value) :=
  match c.reverse with
  | criterion :: result :: _ => some (result, criterion)
  | _ => none

/-- `x` betters `y`: its criterion is on the `ord` side, or the same with a
lesser result. -/
def argBetter (ord : Ordering) (x y : Value × Value) : Bool :=
  compareValues x.2 y.2 == some ord ||
    (compareValues x.2 y.2 == some .eq && compareValues x.1 y.1 == some .lt)

/-- `v` is the result of a contribution of `L` that none betters. -/
def argRelD (ord : Ordering) (L : List (List Value)) (v : Value) : Bool :=
  L.any fun c => match last2 c with
    | some p => p.1 == v && L.all fun d => match last2 d with
      | some q => !argBetter ord q p
      | none => false
    | none => false

/-- The numeric last values, exactly. -/
def lastRats (L : List (List Value)) : List Rat :=
  L.filterMap fun c => c.getLast?.bind Value.toRat

/-- The string last values. -/
def lastStrs (L : List (List Value)) : List String :=
  L.filterMap fun c => match c.getLast? with
    | some (.str s) => some s
    | _ => none

/-- The string last values, ascending. -/
def sortedStrs (L : List (List Value)) : List String := (lastStrs L).mergeSort fun a b => decide (a ≤ b)

/-- A number as `f64`, rounded to nearest. -/
def toF64 (q : Rat) : Float :=
  match nearestBits .f64 q with
  | some b => Float.ofBits b
  | none => 0 / 0

/-- The numeric last values as `f64`, ascending. -/
def sortedFloats (L : List (List Value)) : List Float :=
  ((lastRats L).mergeSort fun a b => decide (a ≤ b)).map toF64

/-- Linear interpolation between the ranks around `p * (n - 1)`. -/
def quantileF (p : Float) (xs : List Float) : Float :=
  let rank := p * (xs.length - 1).toFloat
  let lower := rank.floor.toUInt64.toNat
  let upper := min (lower + 1) (xs.length - 1)
  let fraction := rank - rank.floor
  xs.getD lower 0 + (xs.getD upper 0 - xs.getD lower 0) * fraction

/-- The sample standard deviation, summing in the order of `xs`. -/
def stddevF (xs : List Float) : Float :=
  let count := xs.length.toFloat
  let mean := xs.foldl (· + ·) 0 / count
  let squares := xs.foldl (fun acc x => acc + (x - mean) * (x - mean)) 0
  Float.sqrt (squares / (count - 1))

inductive StatResult where
  | value (v : Value)
  /-- No contributions: no value, like `min` of nothing. -/
  | empty
  /-- Contributions, but no value: a result that is not finite, a deviation
  of one contribution. -/
  | undefined

def floatResult (x : Float) : StatResult :=
  match ofFloat x with
  | some v => .value v
  | none => .undefined

/-- The value of a statistic that is a function of its contributions
(`argmin` and `argmax` are relations: `argRelD`). -/
def statResult (s : Stat) (L : List (List Value)) : StatResult :=
  match s with
  | .argmin | .argmax => .empty
  | .quantile p =>
    if (sortedFloats L).isEmpty then .empty else floatResult (quantileF (Float.ofBits p) (sortedFloats L))
  | .stddev =>
    if (sortedFloats L).isEmpty then .empty
    else if (sortedFloats L).length = 1 then .undefined
    else floatResult (stddevF (sortedFloats L))
  | .stringAgg sep =>
    if (sortedStrs L).isEmpty then .empty else .value (.str (sep.intercalate (sortedStrs L)))

/-- `v` is the value of statistic `s` over the distinct contributions `L`. -/
def statRelD (s : Stat) (L : List (List Value)) (v : Value) : Bool :=
  match s with
  | .argmin => argRelD .lt L v
  | .argmax => argRelD .gt L v
  | s => match statResult s L with
    | .value w => w == v
    | _ => false

/-- Statistic `s` has a value over `L`, or none for want of contributions. -/
def statDefinedD (s : Stat) (L : List (List Value)) : Bool :=
  match statResult s L with
  | .undefined => false
  | _ => true

/-- The value of a statistic that is a function of its contributions. -/
def statValueD (s : Stat) (L : List (List Value)) : Option Value :=
  match statResult s L with
  | .value v => some v
  | _ => none

theorem argRelD_perm (ord : Ordering) {L L' : List (List Value)} (h : L.Perm L') (v : Value) :
    argRelD ord L v = argRelD ord L' v := by
  have hall : ∀ g : List Value → Bool, L.all g = L'.all g := fun g => h.all_eq
  simp only [argRelD, hall, h.any_eq]

/-- A statistic with a value is defined. -/
theorem statDefinedD_of_statRelD {s : Stat} {L : List (List Value)} {v : Value} (h : statRelD s L v = true) :
    statDefinedD s L = true := by
  cases s <;> simp only [statRelD, statDefinedD] at h ⊢
  · simp [statResult]
  · simp [statResult]
  all_goals (split at h <;> simp_all)

theorem statValueD_of_statRelD {s : Stat} {L : List (List Value)} {v : Value}
    (hs : s ≠ .argmin) (hs' : s ≠ .argmax) (h : statRelD s L v = true) : statValueD s L = some v := by
  cases s <;> simp only [statRelD, statValueD] at h ⊢
  · exact absurd rfl hs
  · exact absurd rfl hs'
  all_goals (split at h <;> simp_all)

/-- An `argmin`'s value is the result of one of its contributions. -/
theorem argRelD_mem {ord : Ordering} {L : List (List Value)} {v : Value} (h : argRelD ord L v = true) :
    v ∈ L.filterMap fun c => (last2 c).map (·.1) := by
  simp only [argRelD, List.any_eq_true] at h
  obtain ⟨c, hc, h⟩ := h
  refine List.mem_filterMap.mpr ⟨c, hc, ?_⟩
  cases hl : last2 c with
  | none => simp [hl] at h
  | some p => simp only [hl, Bool.and_eq_true, beq_iff_eq] at h; simp [h.1]

end Mica
