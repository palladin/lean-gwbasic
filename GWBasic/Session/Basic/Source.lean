/-! Editable source. A keyword occupies one storage unit. The original
text of strings, comments and DATA fields survives LIST and EDIT. -/

namespace GWBasic.Session.Basic

inductive Keyword where
  | print | goTo | run | list | new | edit | cls | finish | rem | stop | data | letVar | system
  deriving Repr, DecidableEq

def Keyword.spelling : Keyword → String
  | .print => "PRINT"
  | .goTo => "GOTO"
  | .run => "RUN"
  | .list => "LIST"
  | .new => "NEW"
  | .edit => "EDIT"
  | .cls => "CLS"
  | .finish => "END"
  | .rem => "REM"
  | .stop => "STOP"
  | .data => "DATA"
  | .letVar => "LET"
  | .system => "SYSTEM"

inductive Token where
  | keyword (word : Keyword)
  | char (c : Char)
  | hex
  | octal
  deriving Repr, DecidableEq

abbrev Code := List Token

def spaces (xs : Code) := xs.dropWhile (· == .char ' ')

def Token.digit? : Token → Option Nat
  | .char c => if c.isDigit then some (c.toNat - '0'.toNat) else none
  | _ => none

def wordChar (c : Char) := c.isAlpha || c.isDigit || c == '.'

private def needsSpace : Token → Bool
  | .char c => wordChar c
  | _ => true

def expand : Code → String
  | [] => ""
  | t :: ts =>
    let head := match t with
      | .char c => String.singleton c
      | .keyword k => k.spelling ++ if ts.head?.any needsSpace then " " else ""
      | .hex => "&H"
      | .octal => "&O"
    head ++ expand ts

structure Line where
  number : Nat
  body : Code
  deriving Repr, DecidableEq

def Line.text (line : Line) := s!"{line.number} {expand line.body}"

inductive Input where
  | blank
  | direct (body : Code)
  | edit (line : Line)
  | invalid
  deriving Repr, DecidableEq

end GWBasic.Session.Basic
