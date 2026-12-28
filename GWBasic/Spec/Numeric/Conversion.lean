import GWBasic.Spec.Numeric.MBF

namespace GWBasic.Spec

namespace Value

open MBF

def kind : Value → NumericType
  | .integer _ => .integer
  | .single _ => .single
  | .double _ => .double

def zero : NumericType → Value
  | .integer => .integer 0
  | .single => .single ⟨0⟩
  | .double => .double ⟨0⟩

def negative : Value → Bool
  | .integer n => n < 0
  | .single n => sign .single n.bits.toNat
  | .double n => sign .double n.bits.toNat

def negate : Value → Value
  | .integer n => if n == -32768 then pack .single false (fromNat .single 32768) else .integer (-n)
  | .single n => if n.bits >>> 24 == 0 then .single n else .single ⟨n.bits ^^^ 0x800000⟩
  | .double n => if n.bits >>> 56 == 0 then .double n else .double ⟨n.bits ^^^ 0x80000000000000⟩

def nearest (v : Value) : Int :=
  let magnitude := match v with
    | .integer n => n.toInt.natAbs
    | .single n => (unpack .single n.bits.toNat).nearest .single
    | .double n => (unpack .double n.bits.toNat).nearest .double
  if v.negative then -(magnitude : Int) else magnitude

def fromInteger (p : Precision) (n : Int16) :=
  pack p (n < 0) (fromNat p n.toInt.natAbs)

/-- Assignment and the explicit conversion functions use the same conversions.
A failed conversion leaves the destination unchanged. -/
def convert (dest : NumericType) (v : Value) : Option Value :=
  match dest, v with
  | .integer, .integer _ | .single, .single _ | .double, .double _ => some v
  | .integer, _ =>
    let n := v.nearest
    if -32768 ≤ n && n ≤ 32767 then some (.integer n.toInt16) else none
  | .single, .integer n => some (fromInteger .single n)
  | .double, .integer n => some (fromInteger .double n)
  | .double, .single n => some (.double ⟨n.bits.toUInt64 <<< 32⟩)
  | .single, .double n =>
    let x := unpack .double n.bits.toNat
    let y := Magnitude.rounded ⟨x.m / 2^32, x.e⟩ .single true
    if y.e > 255 then none else some (pack .single v.negative y)

end Value
end GWBasic.Spec
