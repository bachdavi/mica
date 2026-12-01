import Neon.Exec

/-!
# Executable programs (data fragment)

Evaluates the decision-independent part of a program: facts, rules of data
relations stratum by stratum to a fixpoint, and the report of `Neon.Reach`:

* the data declarations whose body is undefined somewhere (one example
  valuation each), and
* the instances of checks whose condition does not hold.

Relations and check instances follow decision 1 (`Sat`); the report
follows the three-valued reading. Requirements constrain decisions: the
model (`Neon.ExecSym`) holds their instances.

Declarations that read decisions are skipped and listed. Declarations outside
the verified fragment, and strata that are not a stratification, are listed
as `unverified`; without them, and without divergence, the report is the
specification (`Neon.RunCorrect`).
-/

namespace Neon.Exec

/-- Defined relations that read one of `acc` and are not in it. -/
def decisionStep (P : Program) (acc : List Rel) : List Rel :=
  P.decls.filterMap fun d => match d.defines with
    | some r => if r ∉ acc ∧ d.uses.any (· ∈ acc) then some r else none
    | none => none

/-- Relations that (transitively) read a decision relation. -/
def decisionRels (P : Program) : List Rel :=
  go (P.decls.length + 1) (P.decls.filterMap fun | .var r .. => some r | _ => none)
where
  go : Nat → List Rel → List Rel
    | 0, acc => acc
    | n + 1, acc =>
      let more := decisionStep P acc
      if more.isEmpty then acc else go n (acc ++ more.eraseDups)

structure Report where
  relations : List (Rel × List (List Value))
  /-- Declarations (by relation) that reach an undefined operation, with an
  example valuation of the body's free variables. -/
  undefined : List (Rel × List (Var × Option Value))
  /-- Failing instances of `check`s (integrity constraints on data), as key
  valuations (`checkFailures_sound`, `checkFailures_complete`). -/
  checkFailures : List (Rel × List (Var × Value))
  /-- Keys that two rows of a data relation with `key` columns share
  (`duplicateKeys_correct`). -/
  duplicateKeys : List (Rel × List (Option Value))
  /-- Declarations not evaluated because they read decisions. -/
  skipped : List Rel
  /-- Evaluated declarations outside the verified fragment: a body (or
  check domain) that is not `safe` or whose free variables are not
  limited (`Neon.ExecCorrect` covers only safe ones). -/
  unverified : List String
  /-- A recursive stratum did not reach its fixpoint within the fuel. -/
  diverged : Bool

def lookupTable (rels : List (Rel × List (List Value))) : Tables :=
  fun r => (rels.lookup r).getD []

/-- Why `φ` is not safe (the first offending quantifier), for diagnostics. -/
def unsafeReason : Formula → Option String
  | .and φ ψ | .or φ ψ => (unsafeReason φ).orElse fun _ => unsafeReason ψ
  | .not φ => unsafeReason φ
  | .ex x φ => (unsafeReason φ).orElse fun _ =>
    if (limited x φ && (srcVars x φ).all fun y => y != x && φ.free.contains y) || !φ.free.contains x then none
    else some s!"exists {x} is not limited"
  | .reduce locals body aggs => (unsafeReason body).orElse fun _ =>
    if !limitedInOrder body (order locals body) then some s!"locals {order locals body} are not limited in order"
    else if !(order locals body).isPerm locals then some "order is not a permutation"
    else if !(aggs.all fun a => a.ty != .symbolic && !locals.contains a.result &&
      !(outer locals body a).contains a.result) then some "aggregate result is read by its group"
    else none
  | _ => none

/-- `φ` is safe and its free variables are limited, in enumeration order. -/
def safeTop (φ : Formula) : Bool := safe φ && limitedInOrder φ (order φ.free.eraseDups φ)

/-- Why `φ` is not `safeTop`, for diagnostics. -/
def unsafeWhy (φ : Formula) : String :=
  (unsafeReason φ).getD s!"free variables {order φ.free.eraseDups φ} are not limited in order"

/-- Every valuation of `φ`'s free variables with its truth value, read
three-valued (`m`, undefinedness enumerated) or by decision 1. -/
def solutions (m : Bool) (T : Tables) (φ : Formula) : List (DEnv × K) :=
  (assignments m T (order φ.free.eraseDups φ) φ m fun _ => none).map fun ν => (ν, k3 m T φ ν)

/-- Relations by name, as lists of rows. -/
abbrev Rels := List (Rel × List (List Value))

def insertRows (rels : Rels) (r : Rel) (rows : List (List Value)) : Rels × Bool :=
  let old := (rels.lookup r).getD []
  let new := rows.filter (· ∉ old)
  if new.isEmpty then (rels, false)
  else ((r, old ++ new.eraseDups) :: rels.filter (·.1 ≠ r), true)

/-- A rule: head relation, head variables, body. -/
abbrev Rule := Rel × List Var × Formula

/-- The head tuples a rule derives from the tables `T` (decision 1). -/
def heads (T : Tables) (ps : List Var) (body : Formula) : List (List Value) :=
  (solutions false T body).filterMap fun (ν, k) => if k == .t then ps.mapM ν else none

/-- One pass over the rules, every rule reading the tables as they were at the
start of the pass; `true` when some relation grew. -/
def pass (rules : List Rule) (rels : Rels) : Rels × Bool :=
  let T := lookupTable rels
  rules.foldl (fun acc rule =>
    let (next, grew) := insertRows acc.1 rule.1 (heads T rule.2.1 rule.2.2)
    (next, acc.2 || grew)) (rels, false)

/-- Passes until one changes nothing (`true`), or the fuel runs out (`false`). -/
def saturate : Nat → List Rule → Rels → Rels × Bool
  | 0, _, rels => (rels, false)
  | n + 1, rules, rels =>
    let (next, changed) := pass rules rels
    if changed then saturate n rules next else (next, true)

/-- The rules of the data relations of a stratum. -/
def stratumRules (P : Program) (isData : Rel → Bool) (stratum : List Rel) : List Rule :=
  P.decls.filterMap fun
    | .defn r ps body => if r ∈ stratum ∧ isData r then some (r, ps, body) else none
    | _ => none

/-- Saturate each stratum in order; `true` when some stratum ran out of fuel. -/
def evalStrata (P : Program) (isData : Rel → Bool) (fuel : Nat) : List (List Rel) → Rels → Rels × Bool
  | [], rels => (rels, false)
  | stratum :: rest, rels =>
    let (next, converged) := saturate fuel (stratumRules P isData stratum) rels
    let (final, diverged) := evalStrata P isData fuel rest next
    (final, diverged || !converged)

/-- Add a declaration's literal rows. -/
def addFacts (rels : Rels) : Decl → Rels
  | .facts r rows => (insertRows rels r rows).1
  | _ => rels

/-- Every literal row. -/
def initFacts (P : Program) : Rels := P.decls.foldl addFacts []

/-- An example valuation where `φ` is undefined, if any. -/
def sample (T : Tables) (φ : Formula) : Option (List (Var × Option Value)) :=
  ((solutions true T φ).find? (·.2 == .u)).map fun (ν, _) => φ.free.eraseDups.map fun x => (x, ν x)

/-- A valuation where the reached definition `g` (guards, expression) has no
value and its guards are not false, if any. -/
def reachedAt (T : Tables) (g : Formula × Term) : Option DEnv :=
  let ψ := reachedScope g
  (assignments true T (order ψ.free.eraseDups ψ) ψ true fun _ => none).find? fun ε =>
    k3 true T g.1 ε != .f && (evalTermD ε g.2).isNone

/-- An example valuation where `φ` reaches a definition without a value. -/
def reachedSample (T : Tables) (φ : Formula) : Option (List (Var × Option Value)) :=
  φ.reachedDefs.findSome? fun g =>
    (reachedAt T g).map fun ε => (reachedScope g).free.eraseDups.map fun x => (x, ε x)

/-- An example valuation where `φ` is undefined or reaches a definition
without a value. -/
def undefinedSample (T : Tables) (φ : Formula) : Option (List (Var × Option Value)) :=
  (sample T φ).orElse fun _ => reachedSample T φ

/-- Check `r`'s instances (by its keys) where the domain `δ` holds and
the body does not. -/
def falseInstances (T : Tables) (r : Rel) (keys : List Var) (body δ : Formula) :
    List (Rel × List (Var × Value)) :=
  (solutions false T δ).filterMap fun (ν, k) =>
    if k == .t && k3 false T body ν == .f then (keys.mapM ν).map fun vals => (r, keys.zip vals) else none

/-- Every variable of `xs` is among `ys`. -/
def covers (ys xs : List Var) : Bool := xs.all ys.contains

/-- Why a declaration is outside the verified fragment, if it is. -/
def unverifiedOf (decisions : List Rel) (d : Decl) : List String :=
  let why (r : Rel) (φ : Formula) : List String :=
    if safeTop φ then [] else
      [s!"{r} ({unsafeWhy φ})"]
  let reached (r : Rel) (φ : Formula) : List String :=
    if φ.reachedDefs.all fun g => safeTop (reachedScope g) then [] else
      [s!"{r} (the guards of a definition do not limit its variables)"]
  match d with
  | .defn r ps body =>
    if r ∈ decisions then [] else
      why r body ++ reached r body ++
        if covers body.free ps then [] else [s!"{r} (head variables {ps} are not bound by the body)"]
  | .check r keys dom cond =>
    let body := dom.and cond
    if body.rels.any (· ∈ decisions) then [s!"{r} (a check reads decisions)"] else
      why r body ++ reached r body ++ why r dom ++
        if covers dom.free keys && covers dom.free body.free then [] else
          [s!"{r} (keys or free variables are not bound by the instance domain)"]
  | _ => []

/-- The undefined report entry of a declaration. -/
def undefinedOf (isData : Rel → Bool) (T : Tables) : Decl → Option (Rel × List (Var × Option Value))
  | .defn r _ body => if isData r then (undefinedSample T body).map (r, ·) else none
  | .check r _ dom cond =>
    if (dom.and cond).rels.any (!isData ·) then none else (undefinedSample T (dom.and cond)).map (r, ·)
  | _ => none

/-- The failing instances of a `check`: instances of its domain where its
condition does not hold. -/
def checkFalseOf (decisions : List Rel) (T : Tables) : Decl → List (Rel × List (Var × Value))
  | .check r keys dom cond =>
    if (dom.and cond).rels.any (· ∈ decisions) then [] else falseInstances T r keys (dom.and cond) dom
  | _ => []

/-- The keys (values at `cols`) that two distinct rows share. -/
def duplicateKeys (cols : List Nat) (rows : List (List Value)) : List (List (Option Value)) :=
  (rows.filter fun t => rows.any fun t' => t' != t && cols.map (t'[·]?) == cols.map (t[·]?)).map
    fun t => cols.map (t[·]?)

/-- The shared keys of a data relation with key columns. -/
def duplicatesOf (isData : Rel → Bool) (T : Tables) (key : Rel × List Nat) : List (Rel × List (Option Value)) :=
  if isData key.1 then (duplicateKeys key.2 (T key.1)).map (key.1, ·) else []

/-- The data relations at the end, and whether some stratum diverged. -/
def final (P : Program) (strata : List (List Rel)) (fuel : Nat) : Rels × Bool :=
  let decisions := decisionRels P
  evalStrata P (fun r => r ∉ decisions) fuel strata (initFacts P)

/-- Relations of `R` occur only positively, outside aggregates. -/
def posIn (R : List Rel) : Formula → Bool
  | .and φ ψ | .or φ ψ => posIn R φ && posIn R ψ
  | .ex _ φ => posIn R φ
  | .not φ | .reduce _ φ _ => φ.rels.all (· ∉ R)
  | _ => true

/-- Strata in order are disjoint, and a data rule reads no relation of a later
stratum and its own stratum only positively. -/
def stratOk (P : Program) (decisions : List Rel) : List (List Rel) → Bool
  | [] => true
  | s :: rest => (s.all fun r => rest.all fun s' => r ∉ s') &&
      (P.decls.all fun
        | .defn r _ body => !(r ∈ s && r ∉ decisions) ||
            (posIn s body && body.rels.all fun q => rest.all fun s' => q ∉ s')
        | _ => true) &&
      stratOk P decisions rest

/-- Every defined data relation is in some stratum. -/
def stratCovers (P : Program) (decisions : List Rel) (strata : List (List Rel)) : Bool :=
  P.decls.all fun d => match d.defines with
    | some r => r ∈ decisions || strata.any (r ∈ ·)
    | none => true

/-- Evaluate `P`'s data relations, stratum by stratum. -/
def run (P : Program) (strata : List (List Rel)) (fuel : Nat := 10000) : Report :=
  let decisions := decisionRels P
  let isData : Rel → Bool := fun r => r ∉ decisions
  let (rels, diverged) := final P strata fuel
  let T := lookupTable rels
  let undefined := P.decls.filterMap (undefinedOf isData T)
  let checkFailures := (P.decls.flatMap (checkFalseOf decisions T)).eraseDups
  let duplicateKeys := (P.keys.flatMap (duplicatesOf isData T)).eraseDups
  let skipped := P.decls.filterMap fun
    | .defn r .. => if isData r then none else some r
    | .require r .. => some r
    | .check .. => none
    | .var r .. => some r
    | .objective _ r .. => some r
    | .facts .. => none
  let unverified :=
    (if stratOk P decisions strata && stratCovers P decisions strata then []
      else ["strata (not a stratification of the data relations)"]) ++
    P.decls.flatMap (unverifiedOf decisions)
  let order := (P.decls.filterMap Decl.defines).eraseDups
  let relations := order.filterMap fun r => if isData r then some (r, lookupTable rels r) else none
  { relations, undefined, checkFailures, duplicateKeys, skipped, unverified, diverged }

end Neon.Exec
