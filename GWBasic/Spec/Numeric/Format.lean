import GWBasic.Spec.Numeric.Conversion

/-! PRINT and LIST share digit generation. LIST also spells out the
type when re-entering the digits alone would lose the precision. -/

namespace GWBasic.Spec

namespace MBF

def below (p : Precision) (power : Nat) : Magnitude :=
  let x := fromNat p (10^power)
  { x with m := x.m - 256 }

def greater (a b : Magnitude) :=
  a.e > b.e || (a.e == b.e && a.m > b.m)

def scaleDown (p : Precision) (upper : Magnitude) :
    Nat → Magnitude → Int → Magnitude × Int
  | 0, x, power => (x, power)
  | fuel + 1, x, power =>
    if greater x upper then scaleDown p upper fuel (x.divTen p) (power + 1)
    else (x, power)

def scaleUp (p : Precision) (lower : Magnitude) :
    Nat → Magnitude → Int → Magnitude × Int
  | 0, x, power => (x, power)
  | fuel + 1, x, power =>
    if greater lower x then scaleUp p lower fuel (x.timesTen p) (power - 1)
    else (x, power)

/-- Scale into the seven- or sixteen-digit interval. Even the smallest
nonzero double needs fewer than 56 decimal shifts. -/
def decimalDigits (p : Precision) (x : Magnitude) : Nat × Int :=
  let (smaller, power) := scaleDown p (below p p.digits) 56 x (p.digits - 1)
  let (scaled, power) := scaleUp p (below p (p.digits - 1)) 56 (smaller.rounded p false) power
  ((scaled.rounded p false).nearest p, power)

def zeros (n : Nat) := List.replicate n '0'

def fixed (digits : List Char) (point : Int) : String :=
  if point ≤ 0 then String.ofList ('.' :: zeros point.natAbs ++ digits)
  else if point.toNat ≥ digits.length then
    String.ofList (digits ++ zeros (point.toNat - digits.length))
  else String.ofList (digits.take point.toNat ++ '.' :: digits.drop point.toNat)

def scientific (p : Precision) (digits : List Char) (power : Int) : String :=
  let marker := if p == .single then "E" else "D"
  let sign := if power < 0 then "-" else "+"
  fixed digits 1 ++ marker ++ sign ++ (if power.natAbs < 10 then "0" else "") ++ toString power.natAbs

def render (p : Precision) (bits : Nat) (listing : Bool) : String :=
  let x := unpack p bits
  let suffix := if !listing then "" else if p == .single then "!" else "#"
  if x.m == 0 then "0" ++ suffix else
  let (n, power) := decimalDigits p x
  let raw := (toString n).toList
  let digits := zeros (p.digits - raw.length) ++ (raw.reverse.dropWhile (· == '0')).reverse
  if power ≥ p.digits || (digits.length : Int) - power > p.digits + 1 then
    scientific p digits power
  else
    let body := fixed digits (power + 1)
    if p == .single && (digits.length : Int) > power + 1 then body else body ++ suffix

end MBF

namespace Value

def magnitudeText (v : Value) (listing := false) : String :=
  match v with
  | .integer n => toString n.toInt.natAbs
  | .single n => MBF.render .single n.bits.toNat listing
  | .double n => MBF.render .double n.bits.toNat listing

def text (v : Value) : String := (if v.negative then "-" else " ") ++ v.magnitudeText ++ " "

def integerRow (v : Value) : Bool := v.magnitudeText.toList.all Char.isDigit

end Value
end GWBasic.Spec
