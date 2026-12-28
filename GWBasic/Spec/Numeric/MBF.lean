/-! Microsoft Binary Format, using integer operations throughout.
The packed words have the same low-byte-first layout as GW-BASIC.
The exponent occupies the top byte. The high bit of the significand
is implicit and its slot stores the sign. An exponent of zero denotes zero. -/

namespace GWBasic.Spec

structure MBF32 where
  bits : UInt32
  deriving Repr, DecidableEq

structure MBF64 where
  bits : UInt64
  deriving Repr, DecidableEq

inductive NumericType where
  | integer | single | double
  deriving Repr, DecidableEq

inductive Value where
  | integer (n : Int16)
  | single (n : MBF32)
  | double (n : MBF64)
  deriving Repr, DecidableEq

namespace MBF

inductive Precision where
  | single | double
  deriving Repr, DecidableEq

def Precision.width : Precision → Nat
  | .single => 24
  | .double => 56

def Precision.digits : Precision → Nat
  | .single => 7
  | .double => 16

/-- The extra low byte retains fractional bits during decimal conversion.
A nonzero number represents m × 2^(e - 128 - width - 8). -/
structure Magnitude where
  m : Nat
  e : Int
  deriving Repr, DecidableEq

def unpack (p : Precision) (bits : Nat) : Magnitude :=
  let e := bits / 2^p.width
  let high := 2^(p.width - 1)
  if e == 0 then ⟨0, 0⟩ else ⟨(high + bits % high) * 256, e⟩

def sign (p : Precision) (bits : Nat) : Bool :=
  bits / 2^p.width != 0 && bits.testBit (p.width - 1)

/-- The input has already been rounded to the selected precision. -/
def pack (p : Precision) (negative : Bool) (x : Magnitude) : Value :=
  let high := 2^(p.width - 1)
  let bits := if x.m == 0 || x.e ≤ 0 then 0 else
    x.e.toNat * (2 * high) + (if negative then high else 0) + x.m / 256 % high
  match p with
  | .single => .single ⟨bits.toUInt32⟩
  | .double => .double ⟨bits.toUInt64⟩

/-- GW-BASIC first fits the integer coefficient to the significand,
discarding low bits. Decimal scaling follows that initial conversion. -/
def fromNat (p : Precision) (n : Nat) : Magnitude :=
  if n == 0 then ⟨0, 0⟩ else
    let size := n.log2 + 1
    let m := (n <<< (p.width - size)) >>> (size - p.width)
    ⟨m * 256, 128 + (size : Int)⟩

namespace Magnitude

/-- Shift and add 8x + 2x, retaining a sticky bit for the two discarded bits. -/
def timesTen (x : Magnitude) (p : Precision) : Magnitude :=
  let sum := x.m + x.m / 4
  let carry := sum ≥ 2^(p.width + 8)
  let m := if carry then sum / 2 else sum
  ⟨if x.m % 4 != 0 then m ||| 1 else m, x.e + if carry then 4 else 3⟩

/-- The strict comparison in MBF long division leaves an exact tie just
below the quotient. Removing three powers of two gives (4m - 1) / 5. -/
def divTen (x : Magnitude) (p : Precision) : Magnitude :=
  let m := (4 * x.m - 1) / 5
  if m < 2^(p.width + 7) then ⟨2 * m, x.e - 4⟩ else ⟨m, x.e - 3⟩

/-- Storage rounds ties to even. The decimal display routine rounds a
half upwards instead. A carry may advance the exponent. -/
def rounded (x : Magnitude) (p : Precision) (tiesEven : Bool) : Magnitude :=
  let whole := x.m / 256
  let tail := x.m % 256
  let up := tail > 128 || (tail == 128 && (!tiesEven || whole % 2 == 1))
  let m := whole + if up then 1 else 0
  if m ≥ 2^p.width then ⟨m * 128, x.e + 1⟩ else ⟨m * 256, x.e⟩

/-- Integer destinations round the absolute value before applying the sign. -/
def nearest (x : Magnitude) (p : Precision) : Nat :=
  let shift := x.e - 128 - p.width
  let scaled := (x.m <<< shift.toNat) >>> (-shift).toNat
  (scaled + 128) / 256

end Magnitude

def scale (p : Precision) (up : Bool) : Nat → Magnitude → Magnitude
  | 0, x => x
  | n + 1, x =>
    if x.e ≤ 0 || x.e > 255 then x
    else scale p up n (if up then x.timesTen p else x.divTen p)

def largest (p : Precision) (negative : Bool) : Value :=
  pack p negative ⟨(2^p.width - 1) * 256, 255⟩

/-- Round an arithmetic result to its storage precision. The Boolean
signals a recoverable overflow. -/
def finish (p : Precision) (negative : Bool) (x : Magnitude) : Value × Bool :=
  let y := x.rounded p true
  if y.e > 255 then (largest p negative, true)
  else (pack p negative y, false)

/-- The Boolean reports a nonfatal overflow while reading a literal.
The scanner emits a warning and stores the largest representable value. -/
def decimal (p : Precision) (coefficient : Nat) (power : Int) : Value × Bool :=
  -- PC-BASIC restores the implicit leading bit even for a zero coefficient.
  -- With a positive decimal power the first shift can make it nonzero.
  let raw := if coefficient == 0 && power > 0 then
      let start : Magnitude := ⟨2^(p.width + 7), 0⟩
      scale p true (power.toNat - 1) (start.timesTen p)
    else scale p (power ≥ 0) power.natAbs (fromNat p coefficient)
  let x := raw.rounded p true
  if raw.e ≤ 0 then (pack p false ⟨0, 0⟩, false)
  else if x.e > 255 then (largest p false, true)
  else (pack p false x, false)

end MBF
end GWBasic.Spec
