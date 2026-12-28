/-! The syntax of one executable statement. A numbered line stays in
token form until the interpreter reaches it, even after an edit. -/

namespace GWBasic.Session.Basic

inductive Diagnostic where
  | syntaxError | missing | undefinedLine | illegal | typeMismatch | memory | overflow | stopped | file
  deriving Repr, DecidableEq

/-- The current subset stores integer scalars and can print decimal
literals. Fractional digits are retained exactly, including leading zeros. -/
structure Number where
  negative : Bool
  whole : Nat
  fraction : String := ""
  deriving Repr, DecidableEq

def Number.ofInt (n : Int) : Number := ⟨n < 0, n.natAbs, ""⟩

inductive Expr where
  | literal (value : Number)
  | variable (name : Char)
  | negate (operand : Expr)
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
  | assign (name : Char) (value : Expr)
  | print (items : List PrintItem)
  | goTo (target : Nat)
  | run (start : Option Nat)
  | list (range : LineRange)
  | edit (line : LineRef)
  | cls (mode : Option Expr)
  | new
  | finish
  | stop
  | system
  /-- Empty statements, comments and DATA fields have no effect when reached. -/
  | skip
  deriving Repr, DecidableEq

end GWBasic.Session.Basic
