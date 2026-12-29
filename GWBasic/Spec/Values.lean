import GWBasic.Spec.Syntax
import GWBasic.Spec.Numeric.Division

/-! Numeric evaluation and scalar storage for the text interpreter. -/

namespace GWBasic.Spec

def Diagnostic.text : Diagnostic → String
  | .syntaxError => "Syntax error"
  | .missing => "Missing operand"
  | .undefinedLine => "Undefined line number"
  | .illegal => "Illegal function call"
  | .typeMismatch => "Type mismatch"
  | .memory => "Out of memory"
  | .overflow => "Overflow"
  | .stopped => "Break"
  | .file => "File not found"
  | .returnWithoutGoSub => "RETURN without GOSUB"
  | .forWithoutNext => "FOR without NEXT"
  | .nextWithoutFor => "NEXT without FOR"

abbrev Values := List (Variable × Value)

def Values.read (vars : Values) (name : Variable) : Value :=
  (vars.lookup name).getD (Value.zero name.kind)

/-- Replace one scalar after converting it to the destination type. -/
def Values.write (vars : Values) (name : Variable) (value : Value) : Values :=
  (name, value) :: vars.filter (·.1 != name)

/-- An integer overflow aborts evaluation. Narrowing a double past the
single range prints a warning and continues with the signed maximum. -/
inductive Evaluation (α : Type) where
  | ok (value : α)
  | error (diagnostic : Diagnostic)
  | overflow (rest : Evaluation α)
  | divisionByZero (rest : Evaluation α)
  deriving Repr, DecidableEq

def Evaluation.bind (result : Evaluation α) (next : α → Evaluation β) : Evaluation β :=
  match result with
  | .ok value => next value
  | .error d => .error d
  | .overflow rest => .overflow (rest.bind next)
  | .divisionByZero rest => .divisionByZero (rest.bind next)

instance : Monad Evaluation where
  pure := .ok
  bind := Evaluation.bind

def Value.coerceTo (dest : NumericType) (value : Value) : Evaluation Value :=
  match value.convert dest with
  | some v => .ok v
  | none =>
    if dest == .single then .overflow (.ok (MBF.largest .single value.negative))
    else .error .overflow

def Value.combine (op : BinaryOp) (a b : Value) : Evaluation Value :=
  let (value, warning) := Value.binary op a b
  if warning then .overflow (.ok value) else .ok value

open MBF

def order (a b : Value) : Ordering :=
  let p := precision a.kind b.kind
  let x := magnitude (promote p a)
  let y := magnitude (promote p b)
  if a.negative != b.negative then if a.negative then .lt else .gt
  else
    let ord := (compare x.e y.e).then (compare x.m y.m)
    if a.negative then ord.swap else ord

def Relation.holds (rel : Relation) (ord : Ordering) : Bool :=
  match rel with
  | .lt => ord == .lt
  | .eq => ord == .eq
  | .gt => ord == .gt
  | .le => ord != .gt
  | .ge => ord != .lt
  | .ne => ord != .eq

def divZero (p : Precision) (negative : Bool) : Evaluation Value :=
  .divisionByZero (.ok (largest p negative))

/-- Round both operands to signed words before truncating the quotient.
The remainder keeps the dividend's sign, including for a negative divisor. -/
def integerDivide (remainder : Bool) (a b : Value) : Evaluation Value := do
  let some (.integer x) := a.convert .integer | .error .overflow
  let some (.integer y) := b.convert .integer | .error .overflow
  if y == 0 then return ← divZero .single (x < 0)
  let n := if remainder then x.toInt.tmod y.toInt else x.toInt.tdiv y.toInt
  if n > 32767 then .error .overflow else return .integer n.toInt16

def applyOp (op : Op) (a b : Value) : Evaluation Value :=
  match op with
  | .plus => Value.combine .plus a b
  | .minus => Value.combine .minus a b
  | .times => Value.combine .times a b
  | .divide =>
    let p := precision a.kind b.kind
    let x := magnitude (promote p a)
    let y := magnitude (promote p b)
    if y.m == 0 then divZero p a.negative else
    let (value, warning) := finish p (a.negative != b.negative) (divide p x y)
    if warning then .overflow (.ok value) else .ok value
  | .quotient => integerDivide false a b
  | .modulo => integerDivide true a b
  | .test rel => .ok (.integer (if rel.holds (order a b) then -1 else 0))

def Expr.eval (vars : Values) : Expr → Evaluation Value
  | .literal v => .ok v
  | .variable name => .ok (vars.read name)
  | .binary op left right => (left.eval vars).bind fun a =>
    (right.eval vars).bind (applyOp op a)
  | .negate operand => (operand.eval vars).bind fun v => .ok v.negate
  | .convert dest operand => (operand.eval vars).bind (Value.coerceTo dest)
  | .invalidAfter operand d => (operand.eval vars).bind fun _ => .error d

def assign (vars : Values) (name : Variable) (value : Value) : Evaluation Values :=
  (value.coerceTo name.kind).bind fun converted =>
    .ok (vars.write name converted)

end GWBasic.Spec
