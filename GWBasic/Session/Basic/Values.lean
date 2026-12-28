import GWBasic.Session.Basic.Syntax

/-! Numeric evaluation and scalar storage for the text interpreter. -/

namespace GWBasic.Session.Basic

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

abbrev Values := List (Char × Int)

def Number.int (v : Number) : Int :=
  if v.negative then -(v.whole : Int) else v.whole

def Number.text (v : Number) : String :=
  let sign := if v.negative then "-" else " "
  let integer := if v.whole == 0 && !v.fraction.isEmpty then "" else toString v.whole
  let frac := if v.fraction.isEmpty then "" else "." ++ v.fraction
  sign ++ integer ++ frac ++ " "

def Number.negate (v : Number) : Number :=
  if v.whole == 0 && v.fraction.isEmpty then v
  else { v with negative := !v.negative }

def Expr.eval (vars : Values) : Expr → Number
  | .literal v => v
  | .variable name => Number.ofInt ((vars.lookup name).getD 0)
  | .negate operand => (operand.eval vars).negate

def assign (vars : Values) (name : Char) (v : Number) : Except Diagnostic Values := do
  unless v.fraction.isEmpty do throw .typeMismatch
  return (name, v.int) :: vars.filter (·.1 != name)

end GWBasic.Session.Basic
