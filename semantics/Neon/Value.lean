/-!
# Data values and partial operations

Neon has two numeric domains (decision 4 of the semantics):

* **Data** values: checked integers (`u8`, `u32`, `u64`, `u128`, `i32`,
  `i64`) and IEEE-754 floats (`f32`, `f64`) that are always finite.
  Arithmetic on data is partial: overflow, division by zero, a non-finite
  float, or an inexact conversion has *no* result.
* **Decision** values are exact affine forms over Rat (see `Neon.Symbolic`).
  Data floats enter them through `Value.toRat`, which is exact.

Partial operations return `Option`; the semantics reads them as relations
(decision 1): a formula that needs an undefined value is not satisfied by that
binding. Where a program reaches one is reported (`Neon.Reach`).
-/

namespace Neon

/-- Integer types, each the integers in `[min, bound)`. -/
inductive IntTy where
  | u8 | u32 | u64 | u128 | i32 | i64
  deriving DecidableEq, Repr

def IntTy.min : IntTy → Int
  | .u8 | .u32 | .u64 | .u128 => 0
  | .i32 => -(2 ^ 31)
  | .i64 => -(2 ^ 63)

/-- Exclusive upper bound. -/
def IntTy.bound : IntTy → Int
  | .u8 => 2 ^ 8
  | .u32 => 2 ^ 32
  | .u64 => 2 ^ 64
  | .u128 => 2 ^ 128
  | .i32 => 2 ^ 31
  | .i64 => 2 ^ 63

/-- IEEE-754 binary formats. -/
inductive FloatTy where
  | f32 | f64
  deriving DecidableEq, Repr

/-- Stored fraction bits. -/
def FloatTy.mantissa : FloatTy → Nat
  | .f32 => 23
  | .f64 => 52

/-- Exponent field bits. -/
def FloatTy.exponentBits : FloatTy → Nat
  | .f32 => 8
  | .f64 => 11

/-- Largest unbiased exponent, which is also the bias; the smallest normal
exponent is `1 - emax`. -/
def FloatTy.emax : FloatTy → Nat
  | .f32 => 127
  | .f64 => 1023

/-- Scalar types. -/
inductive Ty where
  | int (t : IntTy)
  | float (t : FloatTy)
  | string
  | bool
  deriving DecidableEq, Repr

@[match_pattern] abbrev Ty.i64 : Ty := .int .i64
@[match_pattern] abbrev Ty.u64 : Ty := .int .u64
@[match_pattern] abbrev Ty.f64 : Ty := .float .f64

/-- A data value. Integers hold their mathematical value (in their type's
range by construction). A float is stored as its IEEE-754 bits (an `f32` in
the low 32 bits), finite and with negative zero normalized to positive zero,
so equality is decidable and coincides with the implementation's set
semantics for tuples. -/
inductive Value where
  | int (t : IntTy) (n : Int)
  | float (t : FloatTy) (bits : UInt64)
  | str (s : String)
  | bool (b : Bool)
  deriving DecidableEq, Repr

@[match_pattern] abbrev Value.i64 (n : Int) : Value := .int .i64 n
@[match_pattern] abbrev Value.f64 (bits : UInt64) : Value := .float .f64 bits
abbrev Value.u64 (n : Nat) : Value := .int .u64 n

def Value.ty : Value → Ty
  | .int t _ => .int t
  | .float t _ => .float t
  | .str _ => .string
  | .bool _ => .bool

/-- Arithmetic on two scalars of the same type. `rem` is the integer
remainder of `div`. -/
inductive BinOp where
  | add | sub | mul | div | rem
  deriving DecidableEq, Repr

/-- Comparisons. Scalars of different types are never related. -/
inductive CmpOp where
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

/-- Builtin scalar functions (`std::math`, `std::numeric::to_<type>`). -/
inductive Fn where
  | sqrt | floor | sin | cos | asin | degreesToRadians
  | tan | acos | atan | exp | ln | log10 | ceil | round | trunc | radiansToDegrees
  | toInt (t : IntTy) | toFloat (t : FloatTy)
  deriving DecidableEq, Repr

/-- String tests (`std::string`), total on strings. -/
inductive StrTest where
  | contains | startsWith | endsWith | like
  deriving DecidableEq, Repr

def checkInt (t : IntTy) (n : Int) : Option Value :=
  if t.min ≤ n ∧ n < t.bound then some (.int t n) else none

abbrev checkI64 : Int → Option Value := checkInt .i64
abbrev checkU64 : Int → Option Value := checkInt .u64

def i64Max : Int := IntTy.i64.bound - 1

/-- The exact rational value of finite IEEE-754 bits of format `t` (sign,
biased exponent, fraction). Non-finite bit patterns are never stored in a
`Value`; for them the result is meaningless. -/
def bitsToRat (t : FloatTy) (b : UInt64) : Rat :=
  let n := b.toNat
  let negative := n / 2 ^ (t.mantissa + t.exponentBits) % 2 = 1
  let e : Nat := (n / 2 ^ t.mantissa) % 2 ^ t.exponentBits
  let m : Nat := n % 2 ^ t.mantissa
  -- value = significand * 2^(exponent - emax - mantissa)
  let significand : Rat := if e = 0 then (m : Rat) else (m : Rat) + 2 ^ t.mantissa
  let exponent : Int := (if e = 0 then (1 : Int) else (e : Int)) - t.emax - t.mantissa
  let magnitude : Rat :=
    if 0 ≤ exponent then significand * 2 ^ exponent.toNat
    else significand / 2 ^ (-exponent).toNat
  if negative then -magnitude else magnitude

/-- An `f64` result as a value: only finite results exist; -0 becomes +0. -/
def ofFloat (x : Float) : Option Value :=
  if x.isFinite then some (.f64 (if x == 0 then (0 : Float).toBits else x.toBits)) else none

/-- An `f32` result as a value: only finite results exist; -0 becomes +0. -/
def ofFloat32 (x : Float32) : Option Value :=
  if x.isFinite then some (.float .f32 (if x == 0 then 0 else x.toBits.toUInt64)) else none

/-- A numeric value as a Lean `Float` (f64), as math functions read it. -/
def Value.toFloat : Value → Option Float
  | .float .f64 b => some (Float.ofBits b)
  | .float .f32 b => some (Float32.ofBits b.toUInt32).toFloat
  | .int _ n => some (Float.ofInt n)
  | _ => none

/-- Exact rational value of a numeric data value. -/
def Value.toRat : Value → Option Rat
  | .int _ n => some n
  | .float t b => some (bitsToRat t b)
  | _ => none

/-- `rem` is integer-only (typing rejects it on floats); here it has no
finite result, so `ofFloat` gives none. -/
def floatBin : BinOp → Float → Float → Float
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .rem => fun _ _ => 0 / 0

def float32Bin : BinOp → Float32 → Float32 → Float32
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => (· / ·)
  | .rem => fun _ _ => 0 / 0

def intBin (check : Int → Option Value) : BinOp → Int → Int → Option Value
  | .add, a, b => check (a + b)
  | .sub, a, b => check (a - b)
  | .mul, a, b => check (a * b)
  | .div, a, b => if b = 0 then none else check (a.tdiv b)
  | .rem, a, b => if b = 0 then none else check (a.tmod b)

/-- Arithmetic, in the operands' common type. Integer division truncates
toward zero and the remainder takes the dividend's sign; floats compute in their own IEEE format. -/
def binop (op : BinOp) : Value → Value → Option Value
  | .int t a, .int t' b => if t = t' then intBin (checkInt t) op a b else none
  | .float .f64 a, .float .f64 b => ofFloat (floatBin op (Float.ofBits a) (Float.ofBits b))
  | .float .f32 a, .float .f32 b => ofFloat32 (float32Bin op (Float32.ofBits a.toUInt32) (Float32.ofBits b.toUInt32))
  | _, _ => none

/-- Order of rationals (core `Rat` has no `Ord`). -/
def ratCompare (a b : Rat) : Ordering :=
  if a < b then .lt else if a = b then .eq else .gt

/-- Order of two values of the same type; `none` across types. Floats are
finite, so their order is total. -/
def compareValues : Value → Value → Option Ordering
  | .int t a, .int t' b => if t = t' then some (compare a b) else none
  | .float t a, .float t' b => if t = t' then some (ratCompare (bitsToRat t a) (bitsToRat t b)) else none
  | .str a, .str b => some (compare a b)
  | .bool a, .bool b => some (compare a.toNat b.toNat)
  | _, _ => none

def CmpOp.holds : CmpOp → Ordering → Bool
  | .eq, o => o == .eq
  | .ne, o => o != .eq
  | .lt, o => o == .lt
  | .le, o => o != .gt
  | .gt, o => o == .gt
  | .ge, o => o != .lt

/-! ## Rounding -/

/-- `n / d` rounded to the nearest integer, ties to even. -/
def roundDiv (n d : Nat) : Nat :=
  let q := n / d
  let r := n % d
  if 2 * r < d then q else if 2 * r > d then q + 1 else if q % 2 = 0 then q else q + 1

/-- The float of format `t` nearest to `q`, ties to even, as bits; `none`
on overflow. Negative zero never results. This algorithm *is* the
specification of rounding an exact total to a float (`Neon.TotalIs`); that
it computes the IEEE-754 nearest float is not proven here. -/
def nearestBits (t : FloatTy) (q : Rat) : Option UInt64 :=
  if q = 0 then some 0 else
  let negative := q < 0
  let n := q.num.natAbs
  let d := q.den
  let emin : Int := 1 - (t.emax : Int)
  -- `e` with `2^e ≤ n/d < 2^(e+1)`.
  let e0 : Int := (Nat.log2 n : Int) - (Nat.log2 d : Int)
  let e : Int := if (if e0 ≥ 0 then n ≥ d * 2 ^ e0.toNat else n * 2 ^ (-e0).toNat ≥ d) then e0 else e0 - 1
  -- Scale to an integer significand: `n/d * 2^shift`.
  let shift : Int := if e < emin then (t.mantissa : Int) - emin else (t.mantissa : Int) - e
  let m := if shift ≥ 0 then roundDiv (n * 2 ^ shift.toNat) d else roundDiv n (d * 2 ^ (-shift).toNat)
  let bits : Option Nat :=
    if e < emin then some m -- subnormal (m = 2^mantissa rolls over into the smallest normal)
    else
      let (m, e) := if m = 2 ^ (t.mantissa + 1) then (2 ^ t.mantissa, e + 1) else (m, e)
      if e > t.emax then none else some (((e + t.emax).toNat <<< t.mantissa) ||| (m - 2 ^ t.mantissa))
  bits.map fun b => UInt64.ofNat (if negative then b ||| (1 <<< (t.mantissa + t.exponentBits)) else b)

/-- `nearestBits` for `f64`. -/
abbrev nearestFloatBits : Rat → Option UInt64 := nearestBits .f64

/-- `q` as a float of format `t`, if it is exactly one. -/
def exactFloat (t : FloatTy) (q : Rat) : Option Value :=
  (nearestBits t q).bind fun b => if bitsToRat t b = q then some (.float t b) else none

/-- `std::numeric::to_<type>`: defined exactly when the value is
representable in the target. -/
def fn : Fn → Value → Option Value
  | .toInt t, v => v.toRat.bind fun q => if q.den = 1 then checkInt t q.num else none
  | .toFloat t, v => v.toRat.bind (exactFloat t)
  | .sqrt, v => v.toFloat.bind fun x => ofFloat x.sqrt
  | .floor, v => v.toFloat.bind fun x => ofFloat x.floor
  | .sin, v => v.toFloat.bind fun x => ofFloat x.sin
  | .cos, v => v.toFloat.bind fun x => ofFloat x.cos
  | .asin, v => v.toFloat.bind fun x => ofFloat x.asin
  | .degreesToRadians, v => v.toFloat.bind fun x => ofFloat (x * (3.141592653589793 / 180))
  | .radiansToDegrees, v => v.toFloat.bind fun x => ofFloat (x * (180 / 3.141592653589793))
  | .tan, v => v.toFloat.bind fun x => ofFloat x.tan
  | .acos, v => v.toFloat.bind fun x => ofFloat x.acos
  | .atan, v => v.toFloat.bind fun x => ofFloat x.atan
  | .exp, v => v.toFloat.bind fun x => ofFloat x.exp
  | .ln, v => v.toFloat.bind fun x => ofFloat x.log
  | .log10, v => v.toFloat.bind fun x => ofFloat x.log10
  | .ceil, v => v.toFloat.bind fun x => ofFloat x.ceil
  -- Halves round away from zero (C `round`).
  | .round, v => v.toFloat.bind fun x => ofFloat x.round
  | .trunc, v => v.toFloat.bind fun x => ofFloat (if x < 0 then -(-x).floor else x.floor)

/-- SQL `LIKE`: `%` matches any sequence, `_` one character. -/
def likeChars : List Char → List Char → Bool
  | t, [] => t.isEmpty
  | t, '%' :: p => (List.range (t.length + 1)).any fun i => likeChars (t.drop i) p
  | _ :: t, '_' :: p => likeChars t p
  | c :: t, d :: p => c == d && likeChars t p
  | [], _ :: _ => false
termination_by t p => (p.length, t.length)
decreasing_by all_goals (simp_wf; omega)

def strTest : StrTest → Value → Value → Option Value
  | .contains, .str t, .str p => some (.bool ((t.splitOn p).length > 1 || p.isEmpty))
  | .startsWith, .str t, .str p => some (.bool (p.isPrefixOf t))
  | .endsWith, .str t, .str p => some (.bool (p.toList.isSuffixOf t.toList))
  | .like, .str t, .str p => some (.bool (likeChars t.toList p.toList))
  | _, _, _ => none

/-! ## Partial operations: basic facts -/

theorem binop_div_zero_i64 (a : Int) : binop .div (.i64 a) (.i64 0) = none := by
  simp [binop, intBin]

theorem binop_rem_zero_i64 (a : Int) : binop .rem (.i64 a) (.i64 0) = none := by
  simp [binop, intBin]

/-- The remainder takes the dividend's sign: `-7 % 3 = -1`. -/
theorem binop_rem_sign : binop .rem (.i64 (-7)) (.i64 3) = some (.i64 (-1)) := by
  decide

theorem binop_types_differ (op : BinOp) (n : Int) (b : UInt64) :
    binop op (.i64 n) (.f64 b) = none := rfl

theorem checkI64_none_of_gt {n : Int} (h : i64Max < n) : checkI64 n = none := by
  simp [checkI64, checkInt, i64Max] at *; omega

end Neon
