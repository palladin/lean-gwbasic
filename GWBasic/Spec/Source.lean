import GWBasic.Spec.Numeric.Format

/-! Editable source. A keyword occupies one storage unit. The original
text of strings, comments and DATA fields survives LIST and EDIT. -/

namespace GWBasic.Spec

inductive Keyword where
  | print | goTo | run | list | new | edit | cls | finish | rem | stop | data | letVar | system
  | cint | csng | cdbl
  | forLoop | nextLoop | input | branch | goSub | returnSub | otherwise
  | to | thenDo | stride | modulo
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
  | .cint => "CINT"
  | .csng => "CSNG"
  | .cdbl => "CDBL"
  | .forLoop => "FOR"
  | .nextLoop => "NEXT"
  | .input => "INPUT"
  | .branch => "IF"
  | .goSub => "GOSUB"
  | .returnSub => "RETURN"
  | .otherwise => "ELSE"
  | .to => "TO"
  | .thenDo => "THEN"
  | .stride => "STEP"
  | .modulo => "MOD"

inductive Token where
  | keyword (word : Keyword)
  | char (c : Char)
  | numeric (value : Value)
  | hex
  | octal
  deriving Repr, DecidableEq

abbrev Code := List Token

/-- Numeric tokens include a type marker and a little-endian payload. -/
def Token.size : Token → Nat
  | .numeric (.integer _) => 3
  | .numeric (.single _) => 5
  | .numeric (.double _) => 9
  | _ => 1

def spaces (xs : Code) := xs.dropWhile (· == .char ' ')

def Token.digit? : Token → Option Nat
  | .char c => if c.isDigit then some (c.toNat - '0'.toNat) else none
  | _ => none

def wordChar (c : Char) := c.isAlpha || c.isDigit || c == '.'

def needsSpace : Token → Bool
  | .char c => wordChar c
  | _ => true

def expand : Code → String
  | [] => ""
  | t :: ts =>
    let head := match t with
      | .char c => if c == ':' && ts.head? == some (.keyword .otherwise) then "" else String.singleton c
      | .keyword k => k.spelling ++ if ts.head?.any needsSpace then " " else ""
      | .numeric value => value.magnitudeText true
      | .hex => "&H"
      | .octal => "&O"
    head ++ expand ts

structure Line where
  number : Nat
  body : Code
  /-- Text mode retains the listing produced at tokenization. A reserved
  word occupies one slot but its spelling alone loses its boundaries. -/
  listing : Option String := none
  deriving Repr, DecidableEq

def Line.text (line : Line) :=
  let body := match line.listing with
    | some text => text
    | none => expand line.body
  s!"{line.number} {body}"

inductive Input where
  | blank
  | direct (body : Code)
  | edit (line : Line)
  | invalid
  | overflow (rest : Input)
  deriving Repr, DecidableEq

end GWBasic.Spec
