import GWBasic.Spec.Syntax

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

abbrev Values := List (Variable × Value)

def Values.read (vars : Values) (name : Variable) : Value :=
  (vars.lookup name).getD (Value.zero name.kind)

/-- An integer overflow aborts evaluation. Narrowing a double past the
single range prints a warning and continues with the signed maximum. -/
inductive Evaluation (α : Type) where
  | ok (value : α)
  | error (diagnostic : Diagnostic)
  | overflow (rest : Evaluation α)
  deriving Repr, DecidableEq

def Evaluation.bind (result : Evaluation α) (next : α → Evaluation β) : Evaluation β :=
  match result with
  | .ok value => next value
  | .error d => .error d
  | .overflow rest => .overflow (rest.bind next)

def Value.coerceTo (dest : NumericType) (value : Value) : Evaluation Value :=
  match value.convert dest with
  | some v => .ok v
  | none =>
    if dest == .single then .overflow (.ok (MBF.largest .single value.negative))
    else .error .overflow

def Value.combine (op : BinaryOp) (a b : Value) : Evaluation Value :=
  let (value, warning) := Value.binary op a b
  if warning then .overflow (.ok value) else .ok value

def Expr.eval (vars : Values) : Expr → Evaluation Value
  | .literal v => .ok v
  | .variable name => .ok (vars.read name)
  | .binary op left right => (left.eval vars).bind fun a =>
    (right.eval vars).bind (Value.combine op a)
  | .negate operand => (operand.eval vars).bind fun v => .ok v.negate
  | .convert dest operand => (operand.eval vars).bind (Value.coerceTo dest)
  | .invalidAfter operand d => (operand.eval vars).bind fun _ => .error d

def assign (vars : Values) (name : Variable) (value : Value) : Evaluation Values :=
  (value.coerceTo name.kind).bind fun converted =>
    .ok ((name, converted) :: vars.filter (·.1 != name))

end GWBasic.Spec
