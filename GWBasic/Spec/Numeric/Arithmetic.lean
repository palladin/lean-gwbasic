import GWBasic.Spec.Numeric.Addition
import GWBasic.Spec.Numeric.Multiplication
import GWBasic.Spec.Numeric.Conversion

namespace GWBasic.Spec

inductive BinaryOp where
  | plus | minus | times
  deriving Repr, DecidableEq

namespace MBF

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

/-- Both operands widen to the same precision before the operation. -/
def floating (op : BinaryOp) (p : Precision) (left right : Value) : Value × Bool :=
  let a := promote p left
  let b := promote p right
  if op = .times then
    finish p (a.negative != b.negative) (Product.multiply p (magnitude a) (magnitude b))
  else
    Add.ordered p (magnitude a) (magnitude b) a.negative
      (if op == .minus then !b.negative else b.negative)

end MBF

def BinaryOp.integer (op : BinaryOp) (a b : Int16) : Int :=
  match op with
  | .plus => a.toInt + b.toInt
  | .minus => a.toInt - b.toInt
  | .times => a.toInt * b.toInt

/-- Keep a fitting signed 16-bit result. Compute the difference directly
so subtracting −32768 never requires its negation to fit in an Int16.
For out-of-range results use single precision, as in GW-BASIC. -/
def Value.binary (op : BinaryOp) (left right : Value) : Value × Bool :=
  match left, right with
  | .integer a, .integer b =>
    let n := op.integer a b
    if -32768 ≤ n ∧ n ≤ 32767 then
      (.integer n.toInt16, false)
    else MBF.floating op .single left right
  | _, _ => MBF.floating op (MBF.precision left.kind right.kind) left right

end GWBasic.Spec
