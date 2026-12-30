import GWBasic.Spec.Values

namespace GWBasic.Spec

open MBF

/-- INT rounds towards minus infinity and retains the operand type. -/
def Value.floor (v : Value) : Value := Id.run do
  if let .integer _ := v then return v
  let p := precision v.kind v.kind
  let x := magnitude v
  if x.e ≥ 128 + (p.width : Int) then return v
  let unit := 2 ^ (128 + (p.width : Int) + 8 - x.e).toNat
  let whole := x.m / unit + if v.negative && x.m % unit != 0 then 1 else 0
  return pack p v.negative (fromNat p whole)

namespace Power

/-- Keep 63 fraction bits between successive squarings. The leading
one is explicit. Only the two inputs and final result are MBF singles. -/
structure Binary where
  m : Nat
  e : Int

def product (a b : Binary) : Binary :=
  let v := a.m * b.m
  let carry := v ≥ 2^127
  ⟨v >>> (if carry then 64 else 63), a.e + b.e + if carry then 1 else 0⟩

def rootBits (n : Nat) : Nat → Nat → Nat
  | 0, m => m
  | i+1, m =>
    let x := m + 2^i
    rootBits n i (if x*x ≤ n then x else m)

def root (a : Binary) : Binary :=
  let n := a.m <<< (if a.e % 2 == 0 then 63 else 64)
  ⟨rootBits n 64 0, a.e / 2⟩

/-- An integer exponent uses MBF multiplication after every square, from
the most significant bit down. A single exponent follows a different
conversion path, even when it happens to contain a whole number. -/
def integer (base : Value) (n : Int) : Evaluation Value :=
  -- A warning belongs to this power operation. Its first overflowing
  -- product is the result. Never multiply or invert a saturated value.
  let rec go : Nat → Value → Evaluation Value
    | 0, acc => if n < 0 then applyOp .divide (.integer 1) acc else .ok acc
    | i+1, acc =>
      let (square, overflow) := Value.binary .times acc acc
      if overflow then .overflow (.ok square) else
      if n.natAbs.testBit i then
        let (next, overflow) := Value.binary .times square base
        if overflow then .overflow (.ok next) else go i next
      else go i square
  go (n.natAbs.log2+1) (Value.fromInteger .single 1)

def reciprocal (a : Binary) : Binary :=
  if a.m == 2^63 then ⟨a.m, -a.e⟩ else ⟨2^127 / a.m, -a.e-1⟩

/-- PC-BASIC converts a real power by truncating the base-two scale
towards zero before normalizing the significand. Below 2^23 this
discards one additional low bit. -/
def toSingle (negative : Bool) (x : Binary) : Evaluation Value := do
  let extra := if x.e < 23 then 1 else 0
  let m := (x.m >>> (40+extra)) <<< (8+extra)
  let (result, overflow) := finish .single negative ⟨m, x.e + 129⟩
  if overflow then return ← .overflow (.ok (largest .single false))
  return result

/-- Repeated squaring consumes the exponent from the least significant bit. -/
def whole (factor : Binary) (n : Nat) (acc : Binary) : Binary :=
  if h : n = 0 then acc else
  whole (product factor factor) (n / 2) (if n % 2 = 1 then product acc factor else acc)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

/-- Read the fractional bits from the most significant end. The first
one selects the square root, the second the fourth root and so on. -/
def fraction (bits : Nat) : Nat → Binary → Binary → Binary
  | 0, _, acc => acc
  | i+1, factor, acc =>
    let next := root factor
    fraction bits i next (if bits.testBit i then product acc next else acc)

def real (a b : Value) : Evaluation Value :=
  let am := magnitude a
  let bm := magnitude b
  if bm.m == 0 then .ok (Value.fromInteger .single 1) else
  if am.m == 0 then
    if b.negative then divZero .single false else .ok (.zero .single)
  else
    let n := (bm.m <<< (bm.e - 160).toNat) >>> (160 - bm.e).toNat
    let frac := if bm.e ≥ 160 then 0 else
      ((bm.m <<< 32) >>> (160 - bm.e).toNat) % 2^32
    if a.negative && (bm.e < 129 || frac != 0) then .error .illegal else
    let base : Binary := ⟨am.m <<< 32, am.e - 129⟩
    -- For a base different from ±1, 2^32 repetitions already put
    -- the answer outside the representable range of MBF singles.
    let acc := whole base (min n (2^32)) ⟨2^63, 0⟩
    let acc := if frac = 0 then acc else fraction frac 32 base acc
    let negative := a.negative && n % 2 == 1
    toSingle negative (if b.negative then reciprocal acc else acc)

/-- Integer powers stop at the first overflow, including conversion of
the base. For a real exponent each operand is converted independently,
with a warning and a saturated single on overflow. -/
def eval (x y : Value) : Evaluation Value :=
  match y with
  | .integer n =>
    match x.convert .single with
    | none => .overflow (.ok (largest .single x.negative))
    | some a => integer a n.toInt
  | _ => do
    let a ← x.coerceTo .single
    let b ← y.coerceTo .single
    real a b

end Power

/-- Display the rounded decimal significand in a fixed field. -/
def fixedField (value : Value) (places width : Nat) : String := Id.run do
  let (n, exponent) := match value with
    | .integer i => (i.toInt.natAbs, (0 : Int))
    | _ =>
      let p := precision value.kind value.kind
      let (digits, power) := decimalDigits p (magnitude value)
      (digits, power + 1 - (p.digits : Int))
  let shift := exponent + places
  let divisor := 10^(-shift).toNat
  let units := (n * 10^shift.toNat + divisor/2) / divisor
  let digits := (toString units).toList
  let digits := zeros (places + 1 - digits.length) ++ digits
  let point := digits.length - places
  let body := if places == 0 then String.ofList digits else
    String.ofList (digits.take point ++ ['.'] ++ digits.drop point)
  let result := (if value.negative && units != 0 then "-" else "") ++ body
  if result.length > width then return "%" ++ result
  return String.ofList (List.replicate (width - result.length) ' ') ++ result

end GWBasic.Spec
