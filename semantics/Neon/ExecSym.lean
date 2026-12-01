import Neon.Run

/-!
# Executable symbolic semantics (decision-dependent declarations)

A computable reading of `Sat` (decision 1) for declarations that read
decisions, over the data model `Neon.Exec.run` computes. Decision values are
exact affine forms over decision variables (`Lin`, decision 2), identified
syntactically and compared through an assignment `σ`.

Truth then depends on `σ`, and only through comparisons of affine forms. A
formula evaluates to a *disjunction of conjunctions of rows* (`Dnf`): `φ`
holds under `σ` iff some alternative has every row true under `σ`. Data
comparisons and comparisons whose difference is constant are decided on the
spot, so a decision-independent formula gives `[]` (false) or `[[]]` (true).
A negation is the negated disjunction distributed back into one (`negDnf`,
complementing rows: `<=` becomes `>`, `=` becomes `!=`), so strict and `!=`
rows occur; solvers get them over integral forms only (the engine's
concern).

The model of a program:

* a decision per key tuple of a `var` body's instance domain and column, with
  the rows its body imposes at that instance (bounds);
* a root per requirement instance (key tuple of its stated domain): its
  condition's alternatives (`normalize`), a disjunction `Neon.BigM` lowers
  with indicator variables (big-M); no alternative is a false instance;
* each objective's value: the affine form of its result, which must be the
  same at every valuation satisfying its body.

Outside the fragment solvers accept (disjunctive or negated bounds of a
`var` body, aggregates whose membership depends on decisions, objectives
without a unique value), the declaration is reported as unsupported. Instance domains (of a
`var` body, `Formula.instDom`: decision-independent calls, and the keys of
`var` calls where those leave a key unbound; of a requirement, the domain it
states) are evaluated over the data and the decided `var` relations, `var`
declarations in dependency order; a domain that leaves a key unbound (an
instance for every value of that key) is unsupported. Quantifiers range over
candidates as in `Neon.Exec` (without undefinedness: decision 1); a call
offers only values of rows that agree with its arguments already bound.
What is proven is stated in `Neon.ExecSymCorrect`, `Neon.ExecSymFull`,
`Neon.ExecSymModel` and `Neon.ExecSymRun` (`model_correct`: the whole
model). Declarations outside the proven fragment are listed as `unverified`.

An aggregate is symbolic (`AggTy.symbolic`) when one of its contributions
carries a decision value: the export types every aggregate by its data type.

Lifetimes: everything is persistent (no mutation).
-/

namespace Neon.Sym

open Neon Exec

/-- A decision variable: declaration, data keys, column. -/
structure DV where
  rel : Rel
  keys : List Value
  col : Nat
  deriving DecidableEq, Repr

/-- `c + Σ q·x` with no repeated variable and no zero coefficient. -/
structure Lin where
  c : Rat
  ts : List (DV × Rat)
  deriving Repr

def Lin.addTerm (ts : List (DV × Rat)) (x : DV) (q : Rat) : List (DV × Rat) :=
  if q = 0 then ts else
  match ts.find? (·.1 = x) with
  | some (_, p) =>
    if p + q = 0 then ts.filter (·.1 ≠ x) else ts.map fun r => if r.1 = x then (x, r.2 + q) else r
  | none => ts ++ [(x, q)]

def Lin.const (q : Rat) : Lin := ⟨q, []⟩
def Lin.var (x : DV) : Lin := ⟨0, [(x, 1)]⟩
def Lin.add (a b : Lin) : Lin := ⟨a.c + b.c, b.ts.foldl (fun acc (x, q) => Lin.addTerm acc x q) a.ts⟩
def Lin.smul (k : Rat) (a : Lin) : Lin :=
  if k = 0 then Lin.const 0 else ⟨k * a.c, a.ts.map fun (x, q) => (x, k * q)⟩
def Lin.sub (a b : Lin) : Lin := a.add (b.smul (-1))
def Lin.isConst (a : Lin) : Bool := a.ts.isEmpty
/-- Syntactic identity of affine forms (equal as `Neon.Affine`). -/
def Lin.same (a b : Lin) : Bool := let d := a.sub b; d.c == 0 && d.ts.isEmpty

/-- A value: data, or an affine form. -/
inductive SV where
  | data (v : Value)
  | lin (l : Lin)
  deriving Repr

/-- No repeated variable and no zero coefficient (`Lin.WF`); every value the
evaluator builds is well formed, candidates are checked. -/
def Lin.wfb (l : Lin) : Bool := (l.ts.map (·.1)).Nodup && l.ts.all (·.2 != 0)

def SV.wfb : SV → Bool
  | .data _ => true
  | .lin l => l.wfb

def SV.same : SV → SV → Bool
  | .data a, .data b => a == b
  | .lin a, .lin b => a.same b
  | _, _ => false

instance : BEq SV := ⟨SV.same⟩

/-- The affine form of a numeric value. -/
def SV.lin? : SV → Option Lin
  | .data v => v.toRat.map Lin.const
  | .lin l => some l

/-- Affine arithmetic (`symBin` on decision values). -/
def linBin (op : BinOp) (a b : Lin) : Option SV :=
  match op with
  | .add => some (.lin (a.add b))
  | .sub => some (.lin (a.sub b))
  | .mul =>
    if a.isConst then some (.lin (b.smul a.c))
    else if b.isConst then some (.lin (a.smul b.c)) else none
  | .div => if b.isConst ∧ b.c ≠ 0 then some (.lin (a.smul b.c⁻¹)) else none
  | .rem => none

/-- `symBin`. -/
def symBinS (op : BinOp) : SV → SV → Option SV
  | .data a, .data b => (binop op a b).map .data
  | u, w => do linBin op (← u.lin?) (← w.lin?)

abbrev SEnv := Var → Option SV
abbrev STables := Rel → List (List SV)

def supd (ν : SEnv) (x : Var) (v : Option SV) : SEnv := fun y => if y = x then v else ν y

def evalTermS (ν : SEnv) : Term → Option SV
  | .var x => ν x
  | .const v => some (.data v)
  | .bin op a b => do symBinS op (← evalTermS ν a) (← evalTermS ν b)
  | .app f a => do
    match ← evalTermS ν a with
    | .data v => (fn f v).map .data
    | .lin _ => none
  | .test t a b => do
    match ← evalTermS ν a, ← evalTermS ν b with
    | .data u, .data w => (strTest t u w).map .data
    | _, _ => none

def evalArgS (ν : SEnv) : Arg → Option SV
  | .var x => ν x
  | .const v => some (.data v)

/-- `lhs op 0` under an assignment. -/
structure Row where
  lhs : Lin
  op : CmpOp
  deriving Repr

def Row.same (a b : Row) : Bool := a.op == b.op && a.lhs.same b.lhs

/-- The comparison that holds exactly when `op` does not. -/
def _root_.Neon.CmpOp.complement : CmpOp → CmpOp
  | .eq => .ne | .ne => .eq | .lt => .ge | .ge => .lt | .le => .gt | .gt => .le

/-- The row that holds exactly when `r` does not (same left side). -/
def Row.complement (r : Row) : Row := ⟨r.lhs, r.op.complement⟩

/-- A disjunction of conjunctions of rows. -/
abbrev Dnf := List (List Row)

/-- The negation of a disjunction of conjunctions, again as one: some row of
every alternative fails, i.e. the product over the alternatives of the choice
of one complemented row. `[]` (false) negates to `[[]]` (true), and an empty
alternative (true) makes the negation `[]`. -/
def negDnf : Dnf → Dnf
  | [] => [[]]
  | a :: rest => (a.map fun r => [r.complement]).flatMap fun c => (negDnf rest).map (c ++ ·)

/-- `op` between `u` and `w` (`symCompare`): decided, a row, or never. -/
def compareS (op : CmpOp) : SV → SV → Dnf
  | .data a, .data b => match compareValues a b with
    | some o => if op.holds o then [[]] else []
    | none => []
  | u, w => match u.lin?, w.lin? with
    | some a, some b =>
      let d := a.sub b
      if d.isConst then (if op.holds (ratCompare d.c 0) then [[]] else []) else [[⟨d, op⟩]]
    | _, _ => []

def uniqBy (eq : α → α → Bool) : List α → List α
  | [] => []
  | a :: l => let r := uniqBy eq l; if r.any (eq a) then r else a :: r

def rowsSame (a b : List Row) : Bool := a.all (fun r => b.any r.same) && b.all (fun r => a.any r.same)

/-- `true`/`false` for a decision-independent formula. -/
def constTruth (d : Dnf) : Except String Bool :=
  if d.any (·.isEmpty) then pure true
  else if d.isEmpty then pure false
  else throw "aggregate or derived membership depends on decisions"

/-- Unbind `xs` (variables quantified inside, whose values in `ν` are stale). -/
def unbind (ν : SEnv) (xs : List Var) : SEnv := fun y => if xs.contains y then none else ν y

/-- A row agrees with the arguments bound at `ν`. -/
def rowMatches (ν : SEnv) (args : List Arg) (row : List SV) : Bool :=
  row.length == args.length && (args.zip row).all fun (a, v) => match a with
    | .const c => v == .data c
    | .var y => (ν y).all (· == v)

/-- The values `x` takes in a call of `φ`, in rows that agree with the
arguments already bound at `ν`. -/
def atomValsS (T : STables) (x : Var) : Formula → SEnv → List SV
  | .atom r args, ν =>
    let ν' := unbind ν [x]
    (args.zipIdx.filterMap fun (a, i) => if a = .var x then some i else none).flatMap fun i =>
      ((T r).filter (rowMatches ν' args)).filterMap (·[i]?)
  | .and φ ψ, ν | .or φ ψ, ν => atomValsS T x φ ν ++ atomValsS T x ψ ν
  | .not φ, ν => atomValsS T x φ ν
  | .ex y φ, ν => atomValsS T x φ (unbind ν [y])
  | .reduce locals φ _, ν => atomValsS T x φ (unbind ν locals)
  | _, _ => []

/-! ## Aggregates -/

def lastLin (c : List SV) : Option Lin := c.getLast?.bind SV.lin?

def totalS (C : List (List SV)) : Lin := C.foldl (fun acc c => acc.add ((lastLin c).getD (Lin.const 0))) (Lin.const 0)

/-- Some contribution carries a decision value. -/
def symbolicC (C : List (List SV)) : Bool := C.any fun c => match c.getLast? with
  | some (.lin _) => true
  | _ => false

def totalIsS (ty : AggTy) (sym : Bool) (q : Lin) (s : SV) : Bool :=
  if sym then s == .lin q else
  match ty with
  | .symbolic => s == .lin q
  | .data (.int t) => q.isConst && q.c.den == 1 && (checkInt t q.c.num).any (s == .data ·)
  | .data (.float t) => q.isConst && floatInRange t q.c && (nearestBits t q.c).any fun b => s == .data (.float t b)
  | _ => false

/-- The data of a list of values, if all are data. -/
def datas : List SV → Option (List Value)
  | [] => some []
  | .data v :: c => (datas c).map (v :: ·)
  | .lin _ :: _ => none

/-- The data of contributions, if all are data. -/
def datasAll : List (List SV) → Option (List (List Value))
  | [] => some []
  | c :: C => match datas c, datasAll C with
    | some l, some L => some (l :: L)
    | _, _ => none

/-- `AggRel` over distinct contributions. -/
def aggRelS (a : Agg) (C : List (List SV)) (s : SV) : Bool :=
  let sym := symbolicC C
  (!a.kind.numeric || C.all fun c => (lastLin c).isSome) && match a.kind with
    | .stat st => (match datasAll C, s with
      | some L, .data v => statRelD st L v
      | _, _ => false)
    | .count => s == .data (.u64 C.length)
    | .sum => totalIsS a.ty sym (totalS C) s
    | .avg => !C.isEmpty && totalIsS a.ty sym ((totalS C).smul (1 / (C.length : Rat))) s
    | .min | .max =>
      let ord : Ordering := if a.kind == .min then .lt else .gt
      match s with
      | .data v =>
        C.any (fun c => match c.getLast? with
          | some (.data w) => w == v
          | _ => false) &&
        C.all fun c => match c.getLast? with
          | some (.data w) => compareValues w v != some ord
          | _ => false
      | .lin _ => false

/-- Values a total `q` may have at type `ty` (`sym`: some contribution
carries a decision value). -/
def totalCands (ty : AggTy) (sym : Bool) (q : Lin) : List SV :=
  if sym || ty == .symbolic then [.lin q] else
  match ty with
  | .data (.int t) => if q.isConst && q.c.den == 1 then ((checkInt t q.c.num).map .data).toList else []
  | .data (.float t) => if q.isConst && floatInRange t q.c then ((nearestBits t q.c).map (.data ∘ .float t)).toList else []
  | _ => []

/-- Values a statistic may take over `C`: its value, or the result of a
contribution (an `@argmin`'s). -/
def statCandS (a : Agg) (C : List (List SV)) : List SV :=
  match a.kind, datasAll C with
  | .stat s, some L => ((statValueD s L).toList ++ L.filterMap fun c => (last2 c).map (·.1)).map SV.data
  | _, _ => []

/-- Values aggregate `a` may take over `C`. -/
def aggCandS (a : Agg) (C : List (List SV)) : List SV :=
  let sym := symbolicC C
  [.data (.u64 C.length)] ++ totalCands a.ty sym (totalS C) ++
    (if C.isEmpty then [] else totalCands a.ty sym ((totalS C).smul (1 / (C.length : Rat)))) ++
    C.filterMap List.getLast? ++ statCandS a C

/-- Distinct argument tuples of the members `defs`. -/
def contribS (defs : List SEnv) (a : Agg) : List (List SV) :=
  uniqBy (fun c d => c == d) (defs.filterMap fun ν' => a.args.mapM (evalTermS ν'))

/-- The members whose (decided) truth is `true`. -/
def defsOf (members : List SEnv) (truth : List Bool) : List SEnv :=
  (members.zip truth).filterMap fun (ν', b) => if b then some ν' else none

/-! ## Formulas -/

mutual

/-- `φ` at `ν` as a disjunction of conjunctions of rows. -/
def dnf (T : STables) : Formula → SEnv → Except String Dnf
  | .tt, _ => pure [[]]
  | .atom r args, ν =>
    match args.mapM (evalArgS ν) with
    | some t => pure (if (T r).any (· == t) then [[]] else [])
    | none => pure []
  | .bind x e, ν =>
    match evalTermS ν e, ν x with
    | some u, some w => pure (if u == w then [[]] else [])
    | _, _ => pure []
  | .cmp op a b, ν =>
    match evalTermS ν a, evalTermS ν b with
    | some u, some w => pure (compareS op u w)
    | _, _ => pure []
  | .and φ ψ, ν => do
    let l ← dnf T φ ν
    if l.isEmpty then return []
    let r ← dnf T ψ ν
    pure (l.flatMap fun a => r.map (a ++ ·))
  | .or φ ψ, ν => do pure ((← dnf T φ ν) ++ (← dnf T ψ ν))
  | .not φ, ν => do pure (negDnf (← dnf T φ ν))
  | .ex x φ, ν =>
    -- Candidates are computed with `x` unbound (a stale outer `x` would
    -- filter the rows of calls).
    if !φ.free.contains x then dnf T φ (supd ν x none) else do
    let cs ← svals T x φ (supd ν x none)
    let ds ← (uniqBy (· == ·) (cs.filter SV.wfb)).mapM fun v => dnf T φ (supd ν x (some v))
    pure ds.flatten
  | .reduce locals body aggs, ν => do
    let members ← sassign T (order locals body) body (unbind ν locals)
    let truth ← members.mapM fun ν' => do constTruth (← dnf T body ν')
    let defs := defsOf members truth
    pure (if aggs.all fun a => match ν a.result with
        | some s => aggRelS a (contribS defs a) s
        | none => false
      then [[]] else [])
termination_by φ _ => (sizeOf φ, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; simp +arith)

/-- Candidate values of `x` in `φ` at `ν` (`Neon.Exec.vals`). -/
def svals (T : STables) (x : Var) : Formula → SEnv → Except String (List SV)
  | .atom r args, ν => pure (atomValsS T x (.atom r args) ν)
  | .bind y e, ν => pure (if y = x then (evalTermS ν e).toList else [])
  | .and φ ψ, ν | .or φ ψ, ν => do pure ((← svals T x φ ν) ++ (← svals T x ψ ν))
  | .not φ, ν => svals T x φ ν
  | .ex y φ, ν =>
    if y = x then pure [] else
    -- A variable that does not occur needs no enumeration.
    if !φ.free.contains y then svals T x φ (supd ν y none) else do
    let cs ← svals T y φ (supd ν y none)
    let vs ← (none :: (uniqBy (· == ·) (cs.filter SV.wfb)).map some).mapM fun v => svals T x φ (supd ν y v)
    pure vs.flatten
  | .reduce locals body aggs, ν => do
    let members ← sassign T (order locals body) body (unbind ν locals)
    let truth ← members.mapM fun ν' => do constTruth (← dnf T body ν')
    let defs := defsOf members truth
    pure (atomValsS T x body (unbind ν locals) ++ aggs.flatMap fun a => if a.result = x then aggCandS a (contribS defs a) else [])
  | _, _ => pure []
termination_by φ _ => (sizeOf φ, 0)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; simp +arith)

/-- Every assignment of `vars` over their candidates, extending `ν`. -/
def sassign (T : STables) : List Var → Formula → SEnv → Except String (List SEnv)
  | [], _, ν => pure [ν]
  | x :: rest, φ, ν => do
    let cs ← svals T x φ (supd ν x none)
    let es ← (uniqBy (· == ·) (cs.filter SV.wfb)).mapM fun v => sassign T rest φ (supd ν x (some v))
    pure es.flatten
termination_by vars φ _ => (sizeOf φ, vars.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | (apply Prod.Lex.right; omega)
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.left; simp +arith)

end

/-- The valuations of `φ`'s free variables where it holds under every
assignment; an error when that depends on the assignment. -/
def holds (T : STables) (φ : Formula) : Except String (List SEnv) := do
  let envs ← sassign T (order φ.free.eraseDups φ) φ fun _ => none
  let truth ← envs.mapM fun ν => do constTruth (← dnf T φ ν)
  pure (defsOf envs truth)

/-- The rows of a body that must be a conjunction: `none` when it is false
under every assignment. -/
def conjunction (d : Dnf) : Except String (Option (List Row)) :=
  if !(d.all fun a => a.all (·.lhs.wfb)) then throw "ill-formed row" else
  if d.any (·.isEmpty) then pure (some [])
  else match d with
    | [] => pure none
    | a :: rest =>
      if rest.all (rowsSame a ·) then pure (some (uniqBy Row.same a))
      else throw "disjunctive constraint"

/-- The alternatives of a requirement instance: the rows checked well formed,
repeated rows of an alternative dropped, and `[[]]` (true) when some
alternative has no rows. `[]` is a false instance. -/
def normalize (d : Dnf) : Except String Dnf :=
  if !(d.all fun a => a.all (·.lhs.wfb)) then throw "ill-formed row" else
  if d.any (·.isEmpty) then pure [[]] else pure (d.map (uniqBy Row.same))

/-! ## Models -/

/-- The valuation of a requirement instance: its keys. -/
def instanceEnv (keys : List Var) (k : List Value) : SEnv := fun x => match keys.idxOf? x with
  | some i => (k[i]?).map .data
  | none => none

/-- The valuation of a `var` body at an instance: its columns are decision
variables, its keys data. -/
def decisionEnv (r : Rel) (keys : List Var) (cols : List (Var × DecKind)) (k : List Value) : SEnv :=
  fun x => match (cols.map Prod.fst).idxOf? x with
    | some c => some (.lin (.var ⟨r, k, c⟩))
    | none => instanceEnv keys k x

/-- The rows of a body at a valuation. -/
def bodyRows (T : STables) (body : Formula) (ν : SEnv) : Except String (Option (List Row)) := do
  conjunction (← dnf T body ν)

/-- The alternatives of a requirement's condition at a valuation. -/
def instanceRows (T : STables) (body : Formula) (ν : SEnv) : Except String Dnf := do
  normalize (← dnf T body ν)

/-- The value of an objective: the affine form of its result, unique among
the valuations where its body holds. -/
def objectiveValue (T : STables) (result : Var) (body : Formula) : Except String Lin := do
  let vs := uniqBy (· == ·) ((← holds T body).filterMap (· result))
  match vs with
  | [v] => match v.lin? with
    | some l => pure l
    | none => throw "objective value is not numeric"
  | [] => throw "objective has no value"
  | _ => throw "objective has several values"

structure Decision where
  rel : Rel
  keys : List Value
  col : Nat
  kind : DecKind
  /-- Rows of the `var` body at this instance (bounds). -/
  rows : Except String (Option (List Row))

structure Instance where
  rel : Rel
  keys : List Value
  /-- The instance's alternatives (`normalize`): it holds when every row of
  some alternative does; `[]` for a false instance. -/
  rows : Except String Dnf

structure Objective where
  rel : Rel
  sense : Sense
  value : Except String Lin

structure Model where
  decisions : List Decision
  requirements : List Instance
  objectives : List Objective
  /-- Declarations outside the supported fragment. -/
  unsupported : List String
  /-- Declarations (and strata) outside the verified fragment: the hypotheses
  of `Neon.Sym.model_correct` that the oracle checks at run time. -/
  unverified : List String

def dataEnv (ν : DEnv) : SEnv := fun x => (ν x).map .data

/-- The data keys of a valuation. -/
def instanceKey (keys : List Var) (ν : SEnv) : Except String (List Value) :=
  match keys.mapM ν with
  | some vs => match datas vs with
    | some k => pure k
    | none => throw "a key is bound to a decision"
  | none => throw "a key is not bound by the instance domain"

/-- Key tuples where the instance domain `δ` holds. Its truth does not depend
on the decisions (`requirement_instances_indep`), so it is decided over the symbolic
tables; an error when a key is not bound to data. -/
def instances (T : STables) (keys : List Var) (δ : Formula) : Except String (List (List Value)) :=
  if !(covers δ.free keys) then throw "keys are not bound by the instance domain" else do
  let ks ← (← holds T δ).mapM (instanceKey keys)
  pure (uniq ks)

def insertRowsS (rels : List (Rel × List (List SV))) (r : Rel) (rows : List (List SV)) :
    List (Rel × List (List SV)) × Bool :=
  let old := (rels.lookup r).getD []
  let new := uniqBy (· == ·) (rows.filter fun row => !old.any (· == row))
  if new.isEmpty then (rels, false) else ((r, old ++ new) :: rels.filter (·.1 ≠ r), true)

def lookupS (rels : List (Rel × List (List SV))) : STables := fun r => (rels.lookup r).getD []

/-- The head rows a rule derives from the tables `T`. -/
def headsS (T : STables) (ps : List Var) (body : Formula) : Except String (List (List SV)) := do
  pure ((← holds T body).filterMap fun ν => ps.mapM ν)

/-- One pass over the rules, every rule reading the tables `T` as they were
at the start of the pass; `true` when some relation grew. -/
def passS (T : STables) : List Exec.Rule → List (Rel × List (List SV)) × Bool →
    Except String (List (Rel × List (List SV)) × Bool)
  | [], acc => pure acc
  | (r, ps, body) :: rest, (next, changed) => do
    let (n', grew) := insertRowsS next r (← headsS T ps body)
    passS T rest (n', changed || grew)

/-- Rules of decision relations, to a fixpoint. -/
def saturateS (rules : List Exec.Rule) : Nat → List (Rel × List (List SV)) →
    Except String (List (Rel × List (List SV)))
  | 0, _ => throw "decision rules diverged"
  | n + 1, rels => do
    let (next, changed) ← passS (lookupS rels) rules (rels, false)
    if changed then saturateS rules n next else pure next

/-- A `var` declaration: relation, keys, columns, body. -/
abbrev VarDecl := Rel × List Var × List (Var × DecKind) × Formula

def varDecls (P : Program) : List VarDecl :=
  P.decls.filterMap fun
    | .var r keys cols body => some (r, keys, cols, body)
    | _ => none

/-- The rows of `var` relation `r` at the key tuples `ks`: keys, then one
decision variable per column. -/
def varRows (r : Rel) (n : Nat) (ks : List (List Value)) : List (List SV) :=
  ks.map fun k => k.map .data ++ (List.range n).map fun c => SV.lin (.var ⟨r, k, c⟩)

/-- The symbolic tables, the decided `var` declarations with their key
tuples, and what is unsupported. -/
structure SState where
  srels : List (Rel × List (List SV))
  decided : List (VarDecl × List (List Value))
  unsupported : List String

/-- Decide a `var` declaration: one decision per key tuple of its instance
domain and column. -/
def decideVar (P : Program) (decisions : List Rel) (st : SState) (v : VarDecl) : SState :=
  let (r, keys, cols, body) := v
  match body.instDom P.varKeys (fun s => s ∉ decisions) keys with
  | none => { st with unsupported := st.unsupported ++ [s!"{r} (no instance domain)"] }
  | some δ =>
    match instances (lookupS st.srels) keys δ with
    | .error e => { st with unsupported := st.unsupported ++ [s!"{r} ({e})"] }
    | .ok ks =>
      { srels := (insertRowsS st.srels r (varRows r cols.length ks)).1, decided := st.decided ++ [(v, ks)],
        unsupported := st.unsupported }

/-- The rules of the decision relations of a stratum. -/
def decisionRules (P : Program) (decisions : List Rel) (stratum : List Rel) : List Exec.Rule :=
  P.decls.filterMap fun
    | .defn r ps body => if r ∈ stratum ∧ r ∈ decisions then some (r, ps, body) else none
    | _ => none

/-- A stratum: its `var` declarations, then its decision rules to a fixpoint. -/
def stratumS (P : Program) (decisions : List Rel) (fuel : Nat) (st : SState) (stratum : List Rel) : SState :=
  let st := ((varDecls P).filter (·.1 ∈ stratum)).foldl (decideVar P decisions) st
  let rules := decisionRules P decisions stratum
  if rules.isEmpty then st else
  match saturateS rules fuel st.srels with
  | .ok next => { st with srels := next }
  | .error e => { st with unsupported := st.unsupported ++ rules.map fun (r, _, _) => s!"{r} ({e})" }

/-- The symbolic tables: data relations as `run` computes them, then the
decision relations stratum by stratum (`var` declarations outside every
stratum last). -/
def tablesS (P : Program) (strata : List (List Rel)) (fuel : Nat) : SState :=
  let decisions := decisionRels P
  let (rels, _) := final P strata fuel
  let st0 : SState := { srels := rels.map fun (r, rows) => (r, rows.map (·.map .data)), decided := [], unsupported := [] }
  let st1 := strata.foldl (stratumS P decisions fuel) st0
  ((varDecls P).filter fun v => !strata.any (v.1 ∈ ·)).foldl (decideVar P decisions) st1

/-! ## The verified fragment -/

/-- Strata of decision relations: each stratum holds only data or only
decision relations; a decision rule reads no later stratum and its own only
positively; a `var` instance domain reads only earlier strata. -/
def stratOkS (P : Program) (decisions : List Rel) : List (List Rel) → Bool
  | [] => true
  | s :: rest =>
    (s.all (· ∈ decisions) || s.all (· ∉ decisions)) &&
    (P.decls.all fun
      | .defn r _ body => !(r ∈ s && r ∈ decisions) ||
          (posIn s body && body.rels.all fun q => rest.all fun s' => q ∉ s')
      | .var r keys _ body => !(r ∈ s) ||
          match body.instDom P.varKeys (fun q => q ∉ decisions) keys with
          | some δ => δ.rels.all fun q => q ∉ s && rest.all fun s' => q ∉ s'
          | none => true
      | _ => true) &&
    stratOkS P decisions rest

/-- Every defined decision relation is in some stratum. -/
def stratCoversS (P : Program) (decisions : List Rel) (strata : List (List Rel)) : Bool :=
  P.decls.all fun d => match d.defines with
    | some r => r ∉ decisions || strata.any (r ∈ ·)
    | none => true

/-- Why a declaration the model reads is outside the verified fragment. -/
def unverifiedS (P : Program) (decisions : List Rel) : Decl → List String
  | .var r keys cols body =>
    (if safe body then [] else [s!"{r} (body is not safe)"]) ++
    (if covers (keys ++ cols.map Prod.fst) body.free then [] else [s!"{r} (body reads a variable that is not a key or column)"]) ++
    (if cols.isEmpty then [s!"{r} (no decision columns)"] else []) ++
    (if (P.decls.filter fun d => d.defines == some r).length == 1 then [] else [s!"{r} (defined more than once)"]) ++
    (match body.instDom P.varKeys (fun q => q ∉ decisions) keys with
      | some δ => if safeTop δ then [] else [s!"{r} (instance domain is not safe: {unsafeWhy δ})"]
      | none => [])
  | .defn r ps body =>
    if r ∉ decisions then [] else
      (if safeTop body then [] else [s!"{r} (body is not safe)"]) ++
      (if covers body.free ps then [] else [s!"{r} (head variables {ps} are not bound by the body)"])
  | .require r keys dom cond =>
    (if safe cond then [] else [s!"{r} (body is not safe)"]) ++
    (if covers keys cond.free then [] else [s!"{r} (body reads a variable that is not a key)"]) ++
    (if safeTop dom then [] else [s!"{r} (instance domain is not safe: {unsafeWhy dom})"])
  | .objective _ r result body =>
    (if safeTop body then [] else [s!"{r} (body is not safe)"]) ++
    (if body.free.contains result then [] else [s!"{r} (result is not bound by the body)"])
  | .facts .. | .check .. => []

/-- The decisions of a decided `var` declaration: one per key tuple and
column, each with the rows of the body at that key tuple. -/
def decisionsOf (ST : STables) (e : VarDecl × List (List Value)) : List Decision :=
  let ((r, keys, cols, body), ks) := e
  ks.flatMap fun k =>
    let rows := bodyRows ST body (decisionEnv r keys cols k)
    (cols.zipIdx).map fun ((_, kind), c) => ({ rel := r, keys := k, col := c, kind, rows } : Decision)

/-- A requirement's instances (the key tuples of its domain, each with the
rows of its condition), or why it is unsupported. -/
def requirementOf (ST : STables) : Decl → List Instance × List String
  | .require r keys dom cond =>
    match instances ST keys dom with
    | .error e => ([], [s!"{r} ({e})"])
    | .ok ks => (ks.map fun k => { rel := r, keys := k, rows := instanceRows ST cond (instanceEnv keys k) }, [])
  | _ => ([], [])

def objectiveOf (ST : STables) : Decl → Option Objective
  | .objective sense r result body => some { rel := r, sense, value := objectiveValue ST result body }
  | _ => none

/-- The model of `P` over its data. -/
def model (P : Program) (strata : List (List Rel)) (fuel : Nat := 10000) : Model :=
  let decisions := decisionRels P
  let st := tablesS P strata fuel
  let ST := lookupS st.srels
  let unverified :=
    (if stratOkS P decisions strata && stratCoversS P decisions strata then []
      else ["strata (not a stratification of the decision relations)"]) ++
    P.decls.flatMap (unverifiedS P decisions)
  { decisions := st.decided.flatMap (decisionsOf ST)
    requirements := P.decls.flatMap fun d => (requirementOf ST d).1
    objectives := P.decls.filterMap (objectiveOf ST)
    unsupported := st.unsupported ++ P.decls.flatMap fun d => (requirementOf ST d).2
    unverified }

end Neon.Sym
