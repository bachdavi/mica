import Lean.Data.Json
import Mica.BigM
import Mica.ExactDomain

/-!
# `mica-oracle`

Reads a core program as JSON from the file given as argument (or stdin) and
prints the report of
`Mica.Exec.run` as JSON. The format is written by
`test/integration/core_export.zig`:

```
program  := {"decls": [decl], "strata": [[rel]], "keys": [{"rel", "cols": [nat]}],
             "domains": [{"rel", "decision", "promised", "complete": bool}]}
decl     := {"defn": {"rel", "params": [var], "body": formula}}
          | {"facts": {"rel", "rows": [[value]]}}
          | {"var": {"rel", "keys": [var], "cols": [[var, kind]], "body"}}
          | {"require": {"rel", "keys": [var], "dom", "cond"}}
          | {"check": {"rel", "keys": [var], "dom", "cond"}}
          | {"objective": {"sense", "rel", "result": var, "body"}}
formula  := "tt" | {"atom": {"rel", "args": [arg]}} | {"bind": {"var", "term"}}
          | {"cmp": {"op", "lhs", "rhs"}} | {"and": [f, f]} | {"or": [f, f]}
          | {"not": f} | {"ex": {"var", "body"}}
          | {"reduce": {"locals": [var], "body", "aggs": [agg]}}
agg      := {"kind", "ty", "args": [term], "result": var}
term     := {"var": x} | {"const": value} | {"bin": {"op", "lhs", "rhs"}}
          | {"app": {"fn", "arg"}} | {"test": {"fn", "lhs", "rhs"}}
arg      := {"var": x} | {"const": value}
value    := {int: "n"} | {float: "bits"} | {"str": s} | {"bool": b}
int      := "u8" | "u32" | "u64" | "u128" | "i32" | "i64"
float    := "f32" | "f64"
```

Integers and float bits are decimal strings, so no value passes through a
JSON number.

Besides the report, the output has a `"model"` (`Mica.Sym.model`): the
decisions with the rows of their `var` body, each requirement instance's rows
(`null` for a false instance), each objective's affine value, and
declarations outside the supported fragment. Affine forms are `{"const", "terms": [{"rel", "keys", "col",
"coef"}]}`, rows `{"op", "lhs"}` meaning `lhs op 0`; numbers are the bits of
the nearest float.

The `"milp"` is the model lowered with big-M (`Mica.Sym.lower`), or
`{"error": why}`: the decisions with their kinds, the binary indicators
`[instance, alternative]`, and rows `{"terms": [{column, "coef"}], "lo",
"hi"}` meaning `lo ≤ Σ coef·column ≤ hi` (`null`: unbounded). A column is a
decision `{"rel", "keys", "col"}` or an indicator `{"ind": [instance,
alternative]}`.
-/

open Lean Mica

namespace Oracle

def field (j : Json) (k : String) : Except String Json := j.getObjVal? k

def str (j : Json) (k : String) : Except String String := do (← field j k).getStr?

def strs (j : Json) : Except String (List String) := do
  (← j.getArr?).toList.mapM (·.getStr?)

def natOf (s : String) : Except String Nat :=
  s.toNat?.elim (.error s!"not a natural number: {s}") .ok

def intOf (s : String) : Except String Int :=
  s.toInt?.elim (.error s!"not an integer: {s}") .ok

def intTys : List (String × IntTy) :=
  [("u8", .u8), ("u32", .u32), ("u64", .u64), ("u128", .u128), ("i32", .i32), ("i64", .i64)]

def floatTys : List (String × FloatTy) := [("f32", .f32), ("f64", .f64)]

def intName (t : IntTy) : String := ((intTys.find? (·.2 == t)).map (·.1)).getD "?"
def floatName (t : FloatTy) : String := ((floatTys.find? (·.2 == t)).map (·.1)).getD "?"

def value (j : Json) : Except String Value := do
  for (name, t) in intTys do
    if let .ok s := j.getObjValAs? String name then
      let n ← intOf s
      return ← (checkInt t n).elim (.error s!"{name} out of range: {s}") .ok
  for (name, t) in floatTys do
    if let .ok s := j.getObjValAs? String name then return .float t (UInt64.ofNat (← natOf s))
  if let .ok s := j.getObjValAs? String "str" then return .str s
  if let .ok b := j.getObjValAs? Bool "bool" then return .bool b
  throw s!"bad value: {j.compress}"

def binOp : String → Except String BinOp
  | "add" => pure .add | "sub" => pure .sub | "mul" => pure .mul | "div" => pure .div | "rem" => pure .rem
  | s => throw s!"bad operator: {s}"

def cmpOp : String → Except String CmpOp
  | "eq" => pure .eq | "ne" => pure .ne | "lt" => pure .lt | "le" => pure .le
  | "gt" => pure .gt | "ge" => pure .ge
  | s => throw s!"bad comparison: {s}"

def fnOf : String → Except String Fn
  | "sqrt" => pure .sqrt | "floor" => pure .floor | "sin" => pure .sin | "cos" => pure .cos
  | "asin" => pure .asin | "degrees_to_radians" => pure .degreesToRadians
  | "tan" => pure .tan | "acos" => pure .acos | "atan" => pure .atan | "exp" => pure .exp
  | "ln" => pure .ln | "log10" => pure .log10 | "ceil" => pure .ceil | "round" => pure .round
  | "trunc" => pure .trunc | "radians_to_degrees" => pure .radiansToDegrees
  | s =>
    if let some (_, t) := intTys.find? (fun (n, _) => s == "to_" ++ n) then pure (.toInt t)
    else if let some (_, t) := floatTys.find? (fun (n, _) => s == "to_" ++ n) then pure (.toFloat t)
    else throw s!"bad function: {s}"

def testOf : String → Except String StrTest
  | "contains" => pure .contains | "starts_with" => pure .startsWith | "ends_with" => pure .endsWith | "like" => pure .like
  | s => throw s!"bad string test: {s}"

partial def term (j : Json) : Except String Mica.Term := do
  if let .ok x := j.getObjValAs? String "var" then return .var x
  if let .ok v := field j "const" then return .const (← value v)
  if let .ok b := field j "bin" then
    return .bin (← binOp (← str b "op")) (← term (← field b "lhs")) (← term (← field b "rhs"))
  if let .ok a := field j "app" then return .app (← fnOf (← str a "fn")) (← term (← field a "arg"))
  if let .ok t := field j "test" then
    return .test (← testOf (← str t "fn")) (← term (← field t "lhs")) (← term (← field t "rhs"))
  throw s!"bad term: {j.compress}"

def arg (j : Json) : Except String Arg := do
  if let .ok x := j.getObjValAs? String "var" then return .var x
  if let .ok v := field j "const" then return .const (← value v)
  throw s!"bad argument: {j.compress}"

def tyOf : String → Except String AggTy
  | "string" => pure (.data .string) | "bool" => pure (.data .bool) | "symbolic" => pure .symbolic
  | s =>
    if let some (_, t) := intTys.find? (·.1 == s) then pure (.data (.int t))
    else if let some (_, t) := floatTys.find? (·.1 == s) then pure (.data (.float t))
    else throw s!"bad aggregate type: {s}"

/-- An aggregate's kind, with its parameter (a quantile, a separator). -/
def kindOf : String → Option Value → Except String AggKind
  | "sum", _ => pure .sum | "count", _ => pure .count | "min", _ => pure .min | "max", _ => pure .max
  | "avg", _ => pure .avg
  | "argmin", _ => pure (.stat .argmin) | "argmax", _ => pure (.stat .argmax)
  | "median", _ => pure (.stat (.quantile (0.5 : Float).toBits))
  | "quantile", some (.float .f64 p) => pure (.stat (.quantile p))
  | "stddev", _ => pure (.stat .stddev)
  | "stringAgg", some (.str sep) => pure (.stat (.stringAgg sep))
  | s, _ => throw s!"bad aggregate: {s}"

partial def formula (j : Json) : Except String Formula := do
  if j == "tt" then return .tt
  if let .ok a := field j "atom" then
    return .atom (← str a "rel") (← (← (← field a "args").getArr?).toList.mapM arg)
  if let .ok b := field j "bind" then return .bind (← str b "var") (← term (← field b "term"))
  if let .ok c := field j "cmp" then
    return .cmp (← cmpOp (← str c "op")) (← term (← field c "lhs")) (← term (← field c "rhs"))
  if let .ok p := field j "and" then
    let xs ← p.getArr?
    if h : xs.size = 2 then return .and (← formula xs[0]) (← formula xs[1])
  if let .ok p := field j "or" then
    let xs ← p.getArr?
    if h : xs.size = 2 then return .or (← formula xs[0]) (← formula xs[1])
  if let .ok f := field j "not" then return .not (← formula f)
  if let .ok e := field j "ex" then return .ex (← str e "var") (← formula (← field e "body"))
  if let .ok r := field j "reduce" then
    let aggs ← (← (← field r "aggs").getArr?).toList.mapM fun a => do
      let param ← match field a "param" with
        | .ok p => some <$> value p
        | .error _ => pure none
      pure ({ kind := ← kindOf (← str a "kind") param, ty := ← tyOf (← str a "ty"),
              args := ← (← (← field a "args").getArr?).toList.mapM term, result := ← str a "result" } : Agg)
    return .reduce (← strs (← field r "locals")) (← formula (← field r "body")) aggs
  throw s!"bad formula: {j.compress}"

def decKind : String → Except String DecKind
  | "continuous" => pure .real | "integer" => pure .integer | "binary" => pure .binary
  | s => throw s!"bad decision kind: {s}"

def decl (j : Json) : Except String Decl := do
  if let .ok d := field j "defn" then
    return .defn (← str d "rel") (← strs (← field d "params")) (← formula (← field d "body"))
  if let .ok d := field j "facts" then
    let rows ← (← (← field d "rows").getArr?).toList.mapM fun r => do (← r.getArr?).toList.mapM value
    return .facts (← str d "rel") rows
  if let .ok d := field j "var" then
    let cols ← (← (← field d "cols").getArr?).toList.mapM fun c => do
      let xs ← c.getArr?
      if h : xs.size = 2 then pure ((← xs[0].getStr?), (← decKind (← xs[1].getStr?)))
      else throw "bad decision column"
    return .var (← str d "rel") (← strs (← field d "keys")) cols (← formula (← field d "body"))
  if let .ok d := field j "require" then
    return .require (← str d "rel") (← strs (← field d "keys")) (← formula (← field d "dom")) (← formula (← field d "cond"))
  if let .ok d := field j "check" then
    return .check (← str d "rel") (← strs (← field d "keys")) (← formula (← field d "dom")) (← formula (← field d "cond"))
  if let .ok d := field j "objective" then
    let sense ← match ← str d "sense" with
      | "minimize" => pure Sense.minimize
      | "maximize" => pure Sense.maximize
      | s => throw s!"bad sense: {s}"
    return .objective sense (← str d "rel") (← str d "result") (← formula (← field d "body"))
  throw s!"bad declaration: {j.compress}"

def valueJson : Value → Json
  | .int t n => Json.mkObj [(intName t, toString n)]
  | .float t b => Json.mkObj [(floatName t, toString b.toNat)]
  | .str s => Json.mkObj [("str", s)]
  | .bool b => Json.mkObj [("bool", b)]

def failureJson (name : Rel) (keys : List Value) : Json :=
  Json.mkObj [("rel", name), ("keys", Json.arr (keys.map valueJson).toArray)]

def domainChecks (r : Exec.Report) (m : Sym.Model) (checks : Array Json) : Except String (List Json) := do
  let mut failures := []
  for check in checks do
    let label ← str check "rel"
    let promised ← str check "promised"
    let some expected := r.relations.lookup promised
      | throw s!"{label}: {promised} is not a data domain"
    let actual := m.decisionKeys (← str check "decision")
    let missing := if ← (← field check "complete").getBool? then
      Sym.domainFailures expected actual else Sym.domainFailures actual expected
    failures := missing.map (failureJson label) ++ failures
  return failures

def report (r : Exec.Report) (domains : List Json) : Json :=
  let failures := r.checkFailures.map fun (name, inst) => failureJson name (inst.map Prod.snd)
  Json.mkObj [
    ("relations", Json.mkObj (r.relations.map fun (name, rows) =>
      (name, Json.arr (rows.map fun row => Json.arr (row.map valueJson).toArray).toArray))),
    ("undefined", Json.arr (r.undefined.map fun (name, ex) => Json.mkObj [
      ("rel", name),
      ("example", Json.mkObj (ex.map fun (x, v) => (x, (v.map valueJson).getD Json.null)))]).toArray),
    ("check_failures", Json.arr (domains ++ failures).toArray),
    ("duplicate_keys", Json.arr (r.duplicateKeys.map fun (name, key) => Json.mkObj [
      ("rel", name),
      ("key", Json.arr (key.map fun v => (v.map valueJson).getD Json.null).toArray)]).toArray),
    ("skipped", Json.arr (r.skipped.map Json.str).toArray),
    ("unsafe", Json.arr (r.unverified.map Json.str).toArray),
    ("diverged", r.diverged)]

/-- A rational as the bits of its nearest float (`"inf"`/`"-inf"` out of range). -/
def ratJson (q : Rat) : Json :=
  match nearestFloatBits q with
  | some b => Json.str (toString b.toNat)
  | none => Json.str (if q < 0 then "-inf" else "inf")

def cmpName : CmpOp → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"

def linJson (l : Sym.Lin) : Json :=
  Json.mkObj [("const", ratJson l.c), ("terms", Json.arr (l.ts.map fun (x, q) => Json.mkObj [
    ("rel", x.rel), ("keys", Json.arr (x.keys.map valueJson).toArray), ("col", x.col), ("coef", ratJson q)]).toArray)]

def rowJson (r : Sym.Row) : Json := Json.mkObj [("op", cmpName r.op), ("lhs", linJson r.lhs)]

/-- `{"error": why}`, `null` (false), or the rows. -/
def rowsJson (rows : Except String (Option (List Sym.Row))) : Json :=
  match rows with
  | .error e => Json.mkObj [("error", e)]
  | .ok none => Json.null
  | .ok (some rs) => Json.arr (rs.map rowJson).toArray

/-- `{"error": why}`, or the alternatives (`[]`: false), each its rows. -/
def alternativesJson (alts : Except String Sym.Dnf) : Json :=
  match alts with
  | .error e => Json.mkObj [("error", e)]
  | .ok d => Json.arr (d.map fun a => Json.arr (a.map rowJson).toArray).toArray

def kindName : DecKind → String
  | .real => "continuous" | .integer => "integer" | .binary => "binary"

def modelJson (m : Sym.Model) : Json :=
  Json.mkObj [
    ("decisions", Json.arr (m.decisions.map fun d => Json.mkObj [
      ("rel", d.rel), ("keys", Json.arr (d.keys.map valueJson).toArray), ("col", d.col),
      ("kind", kindName d.kind), ("rows", rowsJson d.rows)]).toArray),
    ("requirements", Json.arr (m.requirements.map fun i => Json.mkObj [
      ("rel", i.rel), ("keys", Json.arr (i.keys.map valueJson).toArray), ("alternatives", alternativesJson i.rows)]).toArray),
    ("objectives", Json.arr (m.objectives.map fun o => Json.mkObj [
      ("rel", o.rel), ("sense", match o.sense with | .minimize => "minimize" | .maximize => "maximize"),
      ("value", match o.value with
        | .ok l => linJson l
        | .error e => Json.mkObj [("error", e)])]).toArray),
    ("unsupported", Json.arr (m.unsupported.map Json.str).toArray)]

def mvarJson : Sym.MVar → Json
  | .dec x => Json.mkObj [("rel", x.rel), ("keys", Json.arr (x.keys.map valueJson).toArray), ("col", x.col)]
  | .ind j t => Json.mkObj [("ind", Json.arr #[toJson j, toJson t])]

def boundJson : Option Rat → Json
  | none => Json.null
  | some q => ratJson q

def milpJson : Except String Sym.MILP → Json
  | .error e => Json.mkObj [("error", e)]
  | .ok M => Json.mkObj [
    ("decisions", Json.arr (M.decisions.map fun (x, k) => (mvarJson (.dec x)).setObjVal! "kind" (kindName k)).toArray),
    ("indicators", Json.arr (M.indicators.map fun (j, t) => Json.arr #[toJson j, toJson t]).toArray),
    ("rows", Json.arr (M.rows.map fun r => Json.mkObj [
      ("terms", Json.arr (r.terms.map fun (v, q) => (mvarJson v).setObjVal! "coef" (ratJson q)).toArray),
      ("lo", boundJson r.lo), ("hi", boundJson r.hi)]).toArray)]

def runJson (input : String) : Except String Json := do
  let j ← Json.parse input
  let decls ← (← (← field j "decls").getArr?).toList.mapM decl
  let strata ← (← (← field j "strata").getArr?).toList.mapM strs
  let keys ← match field j "keys" with
    | .ok ks => (← ks.getArr?).toList.mapM fun k => do
      pure ((← str k "rel"), ← (← (← field k "cols").getArr?).toList.mapM fun c => c.getNat?)
    | .error _ => pure []
  let P : Program := { decls, keys }
  let r := Exec.run P strata
  let m := Sym.model P strata
  let domains ← match field j "domains" with
    | .ok ds => domainChecks r m (← ds.getArr?)
    | .error _ => pure []
  -- Everything outside the verified fragment, data and model alike.
  return ((report { r with unverified := r.unverified ++ m.unverified } domains).setObjVal! "model" (modelJson m)).setObjVal!
    "milp" (milpJson (Sym.lower m))

end Oracle

def main (args : List String) : IO UInt32 := do
  let input ← match args with
    | [path] => IO.FS.readFile path
    | _ => do (← IO.getStdin).readToEnd
  match Oracle.runJson input with
  | .ok j => IO.println j.compress; return 0
  | .error e => IO.eprintln e; return 1
