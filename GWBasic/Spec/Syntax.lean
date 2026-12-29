import GWBasic.Spec.Numeric.Arithmetic
import GWBasic.Spec.Source

/-! The syntax of one executable statement. A numbered line stays in
token form until the interpreter reaches it, even after an edit. -/

namespace GWBasic.Spec

inductive Diagnostic where
  | syntaxError | missing | undefinedLine | illegal | typeMismatch | memory | overflow | stopped | file
  | returnWithoutGoSub | forWithoutNext | nextWithoutFor
  deriving Repr, DecidableEq

/-- A bare variable and its ! spelling select the same single-precision slot. -/
structure Variable where
  name : Char
  kind : NumericType := .single
  deriving Repr, DecidableEq

inductive Relation where
  | lt | eq | gt | le | ge | ne
  deriving Repr, DecidableEq

inductive Op where
  | plus | minus | times | divide | quotient | modulo
  | test (relation : Relation)
  deriving Repr, DecidableEq

inductive Expr where
  | literal (value : Value)
  | variable (var : Variable)
  | negate (operand : Expr)
  | binary (op : Op) (left right : Expr)
  | convert (dest : NumericType) (operand : Expr)
  /-- Finish evaluating the operand before reporting a malformed suffix. -/
  | invalidAfter (operand : Expr) (error : Diagnostic)
  deriving Repr, DecidableEq

/-- A dot in LIST or EDIT refers to the current line at execution time. -/
inductive LineRef where
  | number (line : Nat)
  | current
  deriving Repr, DecidableEq

structure LineRange where
  first : Option LineRef := none
  last : Option LineRef := none
  deriving Repr, DecidableEq

inductive PrintItem where
  | text (value : String)
  | number (expr : Expr)
  | comma
  | semicolon
  /-- A bad item ends the list. Earlier items must still be printed. -/
  | invalid (error : Diagnostic)
  deriving Repr, DecidableEq

inductive Statement where
  | assign (name : Variable) (value : Expr)
  | print (items : List PrintItem)
  | goTo (target : Nat)
  | run (start : Option Nat)
  | runExpression (arg : Expr)
  | list (range : LineRange)
  | edit (line : LineRef)
  | cls (mode : Option Expr)
  | new
  | finish
  | stop
  | system
  | input (args : Code)
  | forLoop (args : Code)
  | nextLoop (args : Code)
  | branch (args : Code)
  | otherwise
  | goSub (args : Code)
  | returnSub (args : Code)
  /-- Empty statements, comments and DATA fields have no effect when reached. -/
  | skip
  deriving Repr, DecidableEq

end GWBasic.Spec
