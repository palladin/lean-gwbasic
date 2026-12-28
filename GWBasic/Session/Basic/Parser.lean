import GWBasic.Session.Basic.Syntax
import GWBasic.Session.Basic.Tokenizer

/-! Parse just the statement at the cursor. The remaining tokens belong
to future steps, which a jump or END may bypass entirely. -/

namespace GWBasic.Session.Basic

namespace Parser

/- Numeric expressions -/

private def digit (base : Nat) (t : Token) : Option Nat := do
  let .char c := t | none
  let n ← if c.isDigit then some (c.toNat - '0'.toNat)
          else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
          else none
  guard (n < base)
  return n

private def unsigned (base : Nat) (n : Nat) : Code → Nat × Code
  | [] => (n, [])
  | .char ' ' :: rest => unsigned base n rest
  | t :: rest =>
    match digit base t with
    | some d => unsigned base (n * base + d) rest
    | none => (n, t :: rest)

private def based (base : Nat) (xs : Code) : Except Diagnostic (Expr × Code) := do
  let (n, tail) := unsigned base 0 xs
  if n ≥ 65536 then throw .overflow
  let signed := if n ≥ 32768 then (n : Int) - 65536 else (n : Int)
  return (.literal (Number.ofInt signed), tail)

private def optionalSuffix (c : Char) (xs : Code) : Code :=
  if xs.head? == some (.char c) then spaces xs.tail else xs

private def decimalValue (xs : Code) : Except Diagnostic (Expr × Code) := do
  let (n, tail) := unsigned 10 0 xs
  if n ≥ 2^64 then throw .overflow
  let rest := optionalSuffix '!' (optionalSuffix '%' tail)
  match rest with
  | .char '.' :: after =>
    let ds := after.takeWhile (·.digit?.isSome)
    let fraction := String.ofList (ds.filterMap fun | .char c => some c | _ => none)
    return (.literal ⟨false, n, fraction⟩, spaces (after.drop ds.length))
  | _ => return (.literal ⟨false, n, ""⟩, rest)

private def primary (tokens : Code) : Except Diagnostic (Expr × Code) :=
  match tokens with
  | .hex :: tail => based 16 tail
  | .octal :: tail => based 8 tail
  | .char '"' :: _ => .error .typeMismatch
  | .char c :: tail =>
    if c.isAlpha then .ok (.variable c, spaces tail)
    else if c.isDigit || c == '.' then decimalValue tokens
    else .error .syntaxError
  | _ => .error .syntaxError

/-- The current subset supports signed literals, variables and parentheses.
Leave the next item or separator for the caller. -/
def expression (tokens : Code) : Except Diagnostic (Expr × Code) := do
  let (expr, rest) ← match tokens with
    | [] => throw .missing
    | .char ' ' :: tail | .char '+' :: tail => expression tail
    | .char '-' :: tail =>
      let (operand, rest) ← expression tail
      pure (.negate operand, rest)
    | .char '(' :: tail =>
      let (operand, .char ')' :: rest) ← expression tail | throw .syntaxError
      pure (operand, spaces rest)
    | _ => primary tokens
  -- Binary arithmetic is outside the subset. A dangling operator has
  -- its own diagnostic in GW-BASIC.
  if let .char op :: tail := rest then
    if ['+', '-', '*', '/'].contains op then
      throw (if (spaces tail).isEmpty then .missing else .syntaxError)
  return (expr, rest)

private def singleExpression (tokens : Code) : Except Diagnostic Expr := do
  let (expr, []) ← expression tokens | throw .syntaxError
  return expr

/- PRINT consumes a sequence of values and separators. -/

private def printItems (args : Code) : List PrintItem :=
  loop args.length args
where
  -- Each item consumes at least one token.
  loop : Nat → Code → List PrintItem
    | _, [] => []
    | 0, _ => [.invalid .syntaxError]
    | n + 1, .char ';' :: rest => .semicolon :: loop n (spaces rest)
    | n + 1, .char ',' :: rest => .comma :: loop n (spaces rest)
    | n + 1, .char '"' :: rest =>
      let text := rest.takeWhile (· != .char '"')
      .text (expand text) :: loop n (spaces (rest.drop (text.length + 1)))
    | n + 1, tokens =>
      match expression tokens with
      | .ok (expr, rest) => .number expr :: loop n rest
      | .error d => [.invalid d]

/- Line references and ranges -/

private def lineRef (tokens : Code) : Option (LineRef × Code) :=
  match tokens with
  | .char '.' :: rest => some (.current, spaces rest)
  | _ => (lineNumber tokens).map fun (n, rest) => (.number n, spaces rest)

private def lineRange (args : Code) : Except Diagnostic LineRange := do
  if args.isEmpty then return {}
  let (first, rest) ← match args with
    | .char '-' :: _ => pure (none, args)
    | _ =>
      let some (line, tail) := lineRef args | throw .syntaxError
      pure (some line, tail)
  match rest with
  | [] => return { first, last := first }
  | .char '-' :: tail =>
    let tail := spaces tail
    if tail.isEmpty then return { first }
    let some (last, []) := lineRef tail | throw .syntaxError
    return { first, last := some last }
  | _ => throw .syntaxError

/- Statement forms -/

private def assignment (args : Code) : Except Diagnostic Statement := do
  let .char name :: rest := args | throw .syntaxError
  unless name.isAlpha do throw .syntaxError
  let .char '=' :: rhs := spaces rest | throw .syntaxError
  return .assign name (← singleExpression rhs)

private def runCommand (args : Code) : Except Diagnostic Statement := do
  match args with
  | [] => return .run none
  | .char '"' :: _ => throw .file
  | .char '.' :: _ => throw .syntaxError
  | _ =>
    if let some (n, _) := lineNumber args then return .run (some n)
    discard <| expression args
    throw .typeMismatch

private def editCommand (args : Code) : Except Diagnostic Statement := do
  if args.isEmpty then throw .undefinedLine
  let some (line, rest) := lineRef args | throw .illegal
  unless rest.isEmpty do throw .syntaxError
  return .edit line

private def standalone (statement : Statement) (args : Code) : Except Diagnostic Statement :=
  if args.isEmpty then .ok statement else .error .syntaxError

private def command (keyword : Keyword) (args : Code) : Except Diagnostic Statement := do
  match keyword with
  | .letVar => assignment args
  | .print => return .print (printItems args)
  | .goTo =>
    let some (target, _) := lineNumber args | throw .syntaxError
    return .goTo target
  | .run => runCommand args
  | .list => return .list (← lineRange args)
  | .edit => editCommand args
  | .cls =>
    if args.isEmpty then return .cls none
    return .cls (some (← singleExpression args))
  | .new => standalone .new args
  | .finish => standalone .finish args
  | .stop => standalone .stop args
  | .system => standalone .system args
  | .rem | .data => return .skip

private def skipSeparators (xs : Code) :=
  xs.dropWhile (fun t => t == .char ' ' || t == .char ':')

/-- A colon outside quotes ends the statement. An apostrophe starts a
separate comment step, except inside DATA. REM takes the entire line. -/
private def splitStatement (tokens : Code) : Code × Code :=
  match tokens with
  | [] | .char '\'' :: _ => ([], [])
  | .keyword .rem :: _ => (tokens, [])
  | _ => split (tokens.head? == some (.keyword .data)) false tokens
where
  split (inData quoted : Bool) : Code → Code × Code
    | [] => ([], [])
    | t :: tail =>
      if !quoted && t == .char ':' then ([], skipSeparators tail)
      else if !quoted && !inData && t == .char '\'' then ([], t :: tail)
      else
        let (body, rest) := split inData (if t == .char '"' then !quoted else quoted) tail
        (t :: body, rest)

end Parser

/-- Parse one statement and return the unparsed suffix of its line. -/
def parseStatement (tokens : Code) : Except Diagnostic (Statement × Code) := do
  let (body, rest) := Parser.splitStatement (Parser.skipSeparators tokens)
  let statement ← match body with
    | [] => pure .skip
    | .keyword k :: args => Parser.command k (spaces args)
    | _ => Parser.assignment body
  return (statement, rest)

end GWBasic.Session.Basic
