import GWBasic.Spec.Numeric.Conversion

/-! Numeric addition and subtraction. The MBF significands carry eight
extra bits until the result has been normalized and rounded. -/

namespace GWBasic.Spec

inductive AddOp where
  | plus | minus
  deriving Repr, DecidableEq

namespace MBF.Add

/-- While aligning the smaller operand, retain whether we dropped a one.
This distinguishes a true half from a value just above it. -/
def align (m distance : Nat) : Nat × Bool :=
  if distance ≥ 64 then (0, m != 0)
  else (m / 2^distance, m % 2^distance != 0)

def sum (p : Precision) (e : Nat) (a b : Nat) (lost : Bool) : Magnitude :=
  let carry := a + b ≥ 2^(p.width + 8)
  let m := if carry then (a+b)/2 else a+b
  ⟨if lost && m % 2 == 0 then m+1 else m, if carry then (e : Int)+1 else e⟩

/-- The extra guard bits in a subtraction follow the PC-BASIC
compatibility rule for a remainder just above the halfway point. -/
def difference (a b : Nat) (lost : Bool) : Nat :=
  if b < 128 || (b == 128 && !lost) then a else
  let m := a - b
  if 128 ≤ m % 512 && m % 512 < 192 && m % 32 != 0 then m - 128 else m

/-- Cancellation can expose leading zeros. There are at most 64 bits
to shift before the leading bit is restored or the exponent runs out. -/
def normalize (p : Precision) : Nat → Nat → Nat → Magnitude
  | 0, _, _ => ⟨0, 0⟩
  | fuel+1, e, m =>
    if m == 0 || e == 0 then ⟨0, 0⟩
    else if m < 2^(p.width + 7) then normalize p fuel (e-1) (2*m)
    else ⟨m, e⟩

def combine (p : Precision) (a b : Magnitude) (subtract : Bool) : Magnitude :=
  let (m, lost) := align b.m (a.e.toNat - b.e.toNat)
  if subtract then normalize p 64 a.e.toNat (difference a.m m lost)
  else sum p a.e.toNat a.m m lost

def finish (p : Precision) (negative : Bool) (x : Magnitude) : Value × Bool :=
  let y := x.rounded p true
  if y.e > 255 then (largest p negative, true)
  else (pack p negative y, false)

def ordered (p : Precision) (a b : Magnitude) (negA negB : Bool) :=
  if a.e < b.e || (a.e == b.e && a.m < b.m) then
    finish p negB (combine p b a (negB != negA))
  else finish p negA (combine p a b (negA != negB))

def precision (a b : NumericType) : Precision :=
  if a == .double || b == .double then .double else .single

def dest : Precision → NumericType
  | .single => .single
  | .double => .double

def promote (p : Precision) (v : Value) := (v.convert (dest p)).getD v

def magnitude : Value → Magnitude
  | .single f => unpack .single f.bits.toNat
  | .double f => unpack .double f.bits.toNat
  | .integer n => fromNat .single n.toInt.natAbs

def floating (op : AddOp) (p : Precision) (left right : Value) : Value × Bool :=
  let a := promote p left
  let b := promote p right
  ordered p (magnitude a) (magnitude b) a.negative
    (if op == .minus then !b.negative else b.negative)

end MBF.Add

/-- Keep a fitting signed 16-bit result. Compute the difference directly
so subtracting −32768 never requires its negation to fit in an Int16.
For out-of-range results use single precision, as in PC-BASIC. -/
def Value.add (op : AddOp) (left right : Value) : Value × Bool :=
  match left, right with
  | .integer a, .integer b =>
    let n := if op == .minus then a.toInt - b.toInt else a.toInt + b.toInt
    if -32768 ≤ n ∧ n ≤ 32767 then
      (.integer n.toInt16, false)
    else MBF.Add.floating op .single left right
  | _, _ => MBF.Add.floating op (MBF.Add.precision left.kind right.kind) left right

end GWBasic.Spec
