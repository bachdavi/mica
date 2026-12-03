import Mica.ExecSym
import Mathlib.Data.Rat.Floor

/-!
# Big-M lowering of the solver model

`Mica.Sym.model` states each requirement instance as a disjunction of
conjunctions of rows (`Dnf`), with strict and `!=` rows. Solvers take a
mixed-integer linear program instead: closed rows `lo ≤ Σ q·x ≤ hi` over
decision and binary indicator columns. `lower` computes one:

* every row is closed (`closeRow`): `<=`, `>=`, `=` as they are; a strict or
  `!=` row over integer decisions only is tightened through the least common
  denominator `D` of its coefficients (`D·Σ q·x` is an integer), `!=`
  splitting its alternative in two; over a continuous decision it is an
  error. A constant row decides;
* decision bounds and instances with one alternative are rows as stated
  (the *unconditional* rows); bound propagation over them (`propagate`) gives
  a box of the decisions, the bounds of every assignment satisfying them;
* an instance with several alternatives gets an indicator column `(j, t)`
  per alternative `t` (instance `j`) the box does not exclude, each of its
  rows relaxed by `M` times the indicator being off (`relaxRow`), `M` the
  row's largest violation within the box, and one row that some indicator
  is on. A row the box implies needs no relaxed row; an alternative the box
  implies makes the instance hold, and one the box excludes is dropped. A
  side the box does not bound is an error (no `M` exists).

`Mica.BigMCorrect` proves that an assignment satisfies the model exactly
when some indicator values make it satisfy the lowered program
(`lower_correct`), so optimal solutions of both are the optimal assignments
of the program (`optimal_correct`).

Lifetimes: everything is persistent (no mutation).
-/

namespace Mica.Sym

open Mica

/-- `lo ≤ Σ q·x ≤ hi`; a missing side is unbounded. -/
structure Bnd (α : Type) where
  terms : List (α × Rat)
  lo : Option Rat
  hi : Option Rat
  deriving Repr

/-- The row that never holds: `1 ≤ 0`. -/
def Bnd.false : Bnd α := ⟨[], some 1, none⟩

/-- A column of the lowered program: a decision, or the indicator of
alternative `t` of requirement instance `j`. -/
inductive MVar where
  | dec (x : DV)
  | ind (j t : Nat)
  deriving DecidableEq, Repr

def Bnd.lift (r : Bnd DV) : Bnd MVar := ⟨r.terms.map fun p => (.dec p.1, p.2), r.lo, r.hi⟩

/-! ## Closed rows -/

/-- The least common denominator of coefficients. -/
def lcmDen (ts : List (DV × Rat)) : Nat := ts.foldr (fun p d => Nat.lcm p.2.den d) 1

/-- `r` as closed rows, a disjunction: `none` when it always holds, `some []`
when it never does. A strict or `!=` row needs integer decisions
(`kind`). -/
def closeRow (kind : DV → DecKind) (r : Row) : Except String (Option (List (Bnd DV))) :=
  let ts := r.lhs.ts
  let b := -r.lhs.c
  if ts.isEmpty then pure (if r.op.holds (ratCompare r.lhs.c 0) then none else some []) else
  match r.op with
  | .le => pure (some [⟨ts, none, some b⟩])
  | .ge => pure (some [⟨ts, some b, none⟩])
  | .eq => pure (some [⟨ts, some b, some b⟩])
  | op =>
    if !ts.all (fun p => kind p.1 != .real) then throw "strict comparison over a continuous decision" else
    let d : Rat := lcmDen ts
    let s := d * b
    match op with
    | .lt => pure (some [⟨ts, none, some (((⌈s⌉ - 1 : Int) : Rat) / d)⟩])
    | .gt => pure (some [⟨ts, some (((⌊s⌋ + 1 : Int) : Rat) / d), none⟩])
    | _ => pure (if s.den = 1 then some [⟨ts, none, some ((s - 1) / d)⟩, ⟨ts, some ((s + 1) / d), none⟩] else none)

/-- An alternative's closed alternatives (`!=` splits). -/
def closeAlt (kind : DV → DecKind) : List Row → Except String (List (List (Bnd DV)))
  | [] => pure [[]]
  | r :: rs => do
    let rest ← closeAlt kind rs
    match ← closeRow kind r with
    | none => pure rest
    | some cs => pure (cs.flatMap fun c => rest.map (c :: ·))

def closeDnf (kind : DV → DecKind) (d : Dnf) : Except String (List (List (Bnd DV))) := do
  pure (← d.mapM (closeAlt kind)).flatten

/-- A decision bound's closed rows: none, false, or one row. -/
def boundRows : Option (List (Bnd DV)) → Except String (List (Bnd DV))
  | none => pure []
  | some [] => pure [.false]
  | some [c] => pure [c]
  | some _ => throw "disjunctive bound"

/-- The closed rows of a decision's bounds (a conjunction): `Bnd.false` for
an instance where the body is false. -/
def decisionRows (kind : DV → DecKind) (rows : Except String (Option (List Row))) :
    Except String (List (Bnd DV)) := do
  match ← rows with
  | none => pure [.false]
  | some rs => do
    let cs ← rs.mapM (closeRow kind)
    let ds ← cs.mapM boundRows
    pure ds.flatten

/-! ## Bounds -/

/-- Bounds of each decision; `none` is unbounded. -/
abbrev Box := DV → Option Rat × Option Rat

def addOpt : Option Rat → Option Rat → Option Rat
  | some a, some b => some (a + b)
  | _, _ => none

/-- Bounds of `q·x` within `B`. -/
def termRange (B : Box) (p : DV × Rat) : Option Rat × Option Rat :=
  if 0 < p.2 then ((B p.1).1.map (p.2 * ·), (B p.1).2.map (p.2 * ·))
  else if p.2 < 0 then ((B p.1).2.map (p.2 * ·), (B p.1).1.map (p.2 * ·))
  else (some 0, some 0)

/-- Bounds of `Σ q·x` within `B`. -/
def range (B : Box) (ts : List (DV × Rat)) : Option Rat × Option Rat :=
  ts.foldr (fun p acc => (addOpt (termRange B p).1 acc.1, addOpt (termRange B p).2 acc.2)) (some 0, some 0)

/-- The larger of two lower bounds. -/
def maxLo : Option Rat → Option Rat → Option Rat
  | some a, some b => some (max a b)
  | some a, none | none, some a => some a
  | none, none => none

/-- The smaller of two upper bounds. -/
def minHi : Option Rat → Option Rat → Option Rat
  | some a, some b => some (min a b)
  | some a, none | none, some a => some a
  | none, none => none

/-- The bound on `q·x` that the upper side of row `r` implies through its
term `p = (x, q)`, the others within `B`, divided by `q`. -/
def fromHi (B : Box) (r : Bnd DV) (p : DV × Rat) : Option Rat :=
  match r.hi, (range B (r.terms.erase p)).1 with
  | some h, some m => some ((h - m) / p.2)
  | _, _ => none

/-- Likewise from the lower side. -/
def fromLo (B : Box) (r : Bnd DV) (p : DV × Rat) : Option Rat :=
  match r.lo, (range B (r.terms.erase p)).2 with
  | some l, some m => some ((l - m) / p.2)
  | _, _ => none

/-- The bounds of `x` that row `r` implies through its term `p = (x, q)`,
the others within `B`; rounded for an integer decision. -/
def implied (kind : DV → DecKind) (B : Box) (r : Bnd DV) (p : DV × Rat) : Option Rat × Option Rat :=
  let lo := if 0 < p.2 then fromLo B r p else fromHi B r p
  let hi := if 0 < p.2 then fromHi B r p else fromLo B r p
  if kind p.1 = .real then (lo, hi) else (lo.map fun l => ((⌈l⌉ : Int) : Rat), hi.map fun h => ((⌊h⌋ : Int) : Rat))

/-- Tighten `x`'s bounds with what row `r` implies through `p`; `true` when
they changed. -/
def tighten (kind : DV → DecKind) (r : Bnd DV) (acc : Box × Bool) (p : DV × Rat) : Box × Bool :=
  let B := acc.1
  if p.2 = 0 then acc else
  let b := implied kind B r p
  let new := (maxLo (B p.1).1 b.1, minHi (B p.1).2 b.2)
  if new = B p.1 then acc else (fun y => if y = p.1 then new else B y, true)

/-- One pass over the rows. -/
def pass (kind : DV → DecKind) (rows : List (Bnd DV)) (B : Box) : Box × Bool :=
  rows.foldl (fun acc r => r.terms.foldl (tighten kind r) acc) (B, false)

/-- Passes until nothing changes, at most `fuel`. -/
def propagate (kind : DV → DecKind) (rows : List (Bnd DV)) : Nat → Box → Box
  | 0, B => B
  | n + 1, B =>
    let res := pass kind rows B
    if res.2 then propagate kind rows n res.1 else res.1

/-- Bounds of the decision kinds: a binary decision is within `[0, 1]`. -/
def kindBox (kind : DV → DecKind) : Box := fun x =>
  if kind x = .binary then (some 0, some 1) else (none, none)

/-! ## Big-M -/

/-- `B` excludes row `r`: its range within `B` misses the row's bounds. -/
def excludes (B : Box) (r : Bnd DV) : Bool :=
  (match r.hi, (range B r.terms).1 with
    | some h, some m => decide (h < m)
    | _, _ => false) ||
  (match r.lo, (range B r.terms).2 with
    | some l, some m => decide (m < l)
    | _, _ => false)

/-- The upper side `Σ ≤ h` of row `r` relaxed with indicator `z`:
`Σ + (m - h)·z ≤ m`, `m` the largest `Σ` within `B`; none when `B` implies
it. -/
def upperSide (B : Box) (z : MVar) (r : Bnd DV) : Except String (List (Bnd MVar)) :=
  match r.hi, (range B r.terms).2 with
  | none, _ => pure []
  | some h, some m => pure (if m ≤ h then [] else [⟨r.lift.terms ++ [(z, m - h)], none, some m⟩])
  | some _, none => throw "an alternative constrains a decision without a finite bound"

/-- The lower side `Σ ≥ l` relaxed: `Σ + (m - l)·z ≥ m`, `m` the least `Σ`
within `B`. -/
def lowerSide (B : Box) (z : MVar) (r : Bnd DV) : Except String (List (Bnd MVar)) :=
  match r.lo, (range B r.terms).1 with
  | none, _ => pure []
  | some l, some m => pure (if l ≤ m then [] else [⟨r.lift.terms ++ [(z, m - l)], some m, none⟩])
  | some _, none => throw "an alternative constrains a decision without a finite bound"

/-- Row `r` of an alternative with indicator `z`, within the box `B`: `none`
when `B` excludes it, else its relaxed sides. -/
def relaxRow (B : Box) (z : MVar) (r : Bnd DV) : Except String (Option (List (Bnd MVar))) :=
  if excludes B r then pure none else do
  pure (some ((← upperSide B z r) ++ (← lowerSide B z r)))

/-- An alternative's relaxed rows; `none` when `B` excludes it. -/
def relaxAlt (B : Box) (z : MVar) (alt : List (Bnd DV)) : Except String (Option (List (Bnd MVar))) := do
  let rs ← alt.mapM (relaxRow B z)
  pure ((rs.mapM id).map List.flatten)

/-- Alternative `p = (rows, t)` of instance `j`: index, rows, relaxed rows;
`none` when `B` excludes it. -/
def keptOne (B : Box) (j : Nat) (p : List (Bnd DV) × Nat) :
    Except String (Option (Nat × List (Bnd DV) × List (Bnd MVar))) := do
  pure ((← relaxAlt B (.ind j p.2) p.1).map fun s => (p.2, p.1, s))

/-- The alternatives `B` does not exclude. -/
def kept (B : Box) (j : Nat) (alts : List (List (Bnd DV))) :
    Except String (List (Nat × List (Bnd DV) × List (Bnd MVar))) := do
  pure (← alts.zipIdx.mapM (keptOne B j)).reduceOption

/-- The indicators and rows of requirement instance `j` with closed
alternatives `alts`. -/
def lowerInstance (B : Box) (j : Nat) (alts : List (List (Bnd DV))) :
    Except String (List (Nat × Nat) × List (Bnd MVar)) :=
  if alts.any (·.isEmpty) then pure ([], []) else
  match alts with
  | [] => pure ([], [Bnd.false])
  | [a] => pure ([], a.map Bnd.lift)
  | _ => do
    let ks ← kept B j alts
    if ks.any (·.2.2.isEmpty) then pure ([], []) else
    match ks with
    | [] => pure ([], [Bnd.false])
    | [(_, a, _)] => pure ([], a.map Bnd.lift)
    | _ => pure (ks.map fun k => (j, k.1),
        ks.flatMap (·.2.2) ++ [⟨ks.map fun k => (MVar.ind j k.1, 1), some 1, none⟩])

/-- A mixed-integer linear program: the decisions with their kinds, binary
indicators, and closed rows. -/
structure MILP where
  decisions : List (DV × DecKind)
  indicators : List (Nat × Nat)
  rows : List (Bnd MVar)

/-- The decision variable of a decision. -/
def Decision.dv (d : Decision) : DV := ⟨d.rel, d.keys, d.col⟩

/-- The kind of decision `x` in `m` (`real` when it has none). -/
def kindOf (m : Model) (x : DV) : DecKind :=
  ((m.decisions.find? fun d => d.dv == x).map (·.kind)).getD .real

/-- The unconditional rows: decision bounds and instances with one alternative. -/
def unconditional (drows : List (List (Bnd DV))) (alts : List (List (List (Bnd DV)))) : List (Bnd DV) :=
  drows.flatten ++ alts.flatMap fun
    | [a] => a
    | _ => []

/-- The mixed-integer linear program of a model (module comment). -/
def lower (m : Model) (fuel : Nat := 20) : Except String MILP := do
  let kind := kindOf m
  let drows ← m.decisions.mapM fun d => decisionRows kind d.rows
  let alts ← m.requirements.mapM fun i => do closeDnf kind (← i.rows)
  let B := propagate kind (unconditional drows alts) fuel (kindBox kind)
  let inst ← alts.zipIdx.mapM fun p => lowerInstance B p.2 p.1
  pure { decisions := m.decisions.map fun d => (d.dv, d.kind)
         indicators := inst.flatMap (·.1)
         rows := drows.flatten.map Bnd.lift ++ inst.flatMap (·.2) }

end Mica.Sym
