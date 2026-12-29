import GWBasic.Spec.Syntax
import GWBasic.Spec.Tokenizer

/-! Parse just the statement at the cursor. The remaining tokens belong
to future steps, which a jump or END may bypass entirely. -/

namespace GWBasic.Spec

namespace Parser

/- Numeric expressions -/

def digit (base : Nat) (t : Token) : Option Nat := do
  let .char c := t | none
  let n ← if c.isDigit then some (c.toNat - '0'.toNat)
          else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
          else none
  guard (n < base)
  return n

def unsigned (base : Nat) (n : Nat) : Code → Nat × Code
  | [] => (n, [])
  | .char ' ' :: rest => unsigned base n rest
  | t :: rest =>
    match digit base t with
    | some d => unsigned base (n * base + d) rest
    | none => (n, t :: rest)

def based (base : Nat) (xs : Code) : Except Diagnostic (Expr × Code) := do
  let (n, tail) := unsigned base 0 xs
  if n ≥ 65536 then throw .overflow
  return (.literal (.integer n.toInt16), tail)

/-- Only an adjacent suffix participates in the variable name. -/
def variableName (name : Char) (rest : Code) : Variable × Code :=
  match rest with
  | .char '%' :: tail => (⟨name, .integer⟩, spaces tail)
  | .char '#' :: tail => (⟨name, .double⟩, spaces tail)
  | .char '!' :: tail => (⟨name, .single⟩, spaces tail)
  | _ => (⟨name, .single⟩, spaces rest)

def primary (tokens : Code) : Except Diagnostic (Expr × Code) :=
  match tokens with
  | .numeric v :: tail => .ok (.literal v, spaces tail)
  | .hex :: tail => based 16 tail
  | .octal :: tail => based 8 tail
  | .char '"' :: _ => .error .typeMismatch
  | .char c :: tail =>
    if c.isAlpha then
      let (name, rest) := variableName c tail
      .ok (.variable name, rest)
    else if c.isDigit then
      let (n, rest) := unsigned 10 0 tokens
      if n < 32768 then .ok (.literal (.integer n.toInt16), rest) else .error .overflow
    else if c == '.' then .ok (.literal (.single ⟨0⟩), spaces tail)
    else .error .syntaxError
  | _ => .error .syntaxError

/-- A conversion can warn or fail before a later malformed token is
reached. A plain literal or variable has no such effect. -/
def rejectAfter (operand : Expr) (error : Diagnostic) : Except Diagnostic Expr :=
  match operand with
  | .literal _ | .variable _ => .error error
  | _ => .ok (.invalidAfter operand error)

/-- Level 0 is an operand. Each higher level folds the previous
one from the left. Spaces may separate the two comparison signs. -/
def operator? (level : Nat) (tokens : Code) : Option (Op × Code) :=
  match level, tokens with
  | 1, .char '*' :: tail => some (.times, tail)
  | 1, .char '/' :: tail => some (.divide, tail)
  | 2, .char '\\' :: tail => some (.quotient, tail)
  | 3, .keyword .modulo :: tail => some (.modulo, tail)
  | 4, .char '+' :: tail => some (.plus, tail)
  | 4, .char '-' :: tail => some (.minus, tail)
  | 5, .char c :: tail =>
    let rest := spaces tail
    match c, rest with
    | '<', .char '=' :: more | '=', .char '<' :: more => some (.test .le, more)
    | '>', .char '=' :: more | '=', .char '>' :: more => some (.test .ge, more)
    | '<', .char '>' :: more | '>', .char '<' :: more => some (.test .ne, more)
    | '<', _ => some (.test .lt, rest)
    | '=', _ => some (.test .eq, rest)
    | '>', _ => some (.test .gt, rest)
    | _, _ => none
  | _, _ => none

mutual
/-- Parse one operand, completing each conversion as its parenthesis closes. -/
def operand : Code → Except Diagnostic (Expr × Code)
  | [] => .error .missing
  | .char ' ' :: tail | .char '+' :: tail => operand tail
  | .char '-' :: tail => do
    let (arg, rest) ← operand tail
    return (.negate arg, rest)
  | .char '(' :: tail => do
    let (arg, rest) ← expression tail
    match rest with
    | .char ')' :: more => return (arg, spaces more)
    | _ => return (← rejectAfter arg .syntaxError, [])
  | .keyword k :: tail => do
    let dest ← match k with
      | .cint => pure NumericType.integer
      | .csng => pure NumericType.single
      | .cdbl => pure NumericType.double
      | _ => throw .syntaxError
    unless (spaces tail).head? == some (.char '(') do throw .syntaxError
    let (arg, rest) ← operand tail
    return (.convert dest arg, rest)
  | tokens => primary tokens
termination_by xs => (xs.length, 0)

/-- Each precedence level consumes complete operands of the tighter
level before folding its own operator chain from the left. -/
def level (n : Nat) (tokens : Code) : Except Diagnostic (Expr × Code) :=
  match n with
  | 0 => operand tokens
  | i+1 => do
    let (a, rest) ← level i tokens
    more i (spaces tokens).length a rest
termination_by (tokens.length, 2*n+1)
decreasing_by
  all_goals
    have h : (spaces tokens).length ≤ tokens.length := (List.dropWhile_suffix _).length_le
    simp_wf
    omega

def more (n limit : Nat) (a : Expr) (rest : Code) : Except Diagnostic (Expr × Code) := do
  let some (op, tail) := operator? (n+1) rest | return (a, rest)
  if _h : tail.length < limit then
    match level n tail with
    | .error d => return (← rejectAfter a d, [])
    | .ok (b, next) => more n tail.length (.binary op a b) next
  else return (← rejectAfter a .syntaxError, [])
termination_by (limit, 2*n+2)

def expression (tokens : Code) : Except Diagnostic (Expr × Code) :=
  level 5 tokens
termination_by (tokens.length, 12)
end

def singleExpression (tokens : Code) : Except Diagnostic Expr := do
  let (expr, rest) ← expression tokens
  if rest.isEmpty then return expr
  rejectAfter expr .syntaxError

/- PRINT consumes a sequence of values and separators. -/

def printItems (args : Code) : List PrintItem :=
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

def lineRef (tokens : Code) : Option (LineRef × Code) :=
  match tokens with
  | .char '.' :: rest => some (.current, spaces rest)
  | _ => (lineNumber tokens).map fun (n, rest) => (.number n, spaces rest)

def lineRange (args : Code) : Except Diagnostic LineRange := do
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

def assignment (args : Code) : Except Diagnostic Statement := do
  let .char name :: rest := args | throw .syntaxError
  unless name.isAlpha do throw .syntaxError
  let (name, tail) := variableName name rest
  let .char '=' :: rhs := tail | throw .syntaxError
  return .assign name (← singleExpression rhs)

def runCommand (args : Code) : Except Diagnostic Statement := do
  match args with
  | [] => return .run none
  | .char '"' :: _ => throw .file
  | .char '.' :: _ => throw .syntaxError
  | _ =>
    if let some (n, _) := lineNumber args then return .run (some n)
    let (arg, _) ← expression args
    return .runExpression arg

def editCommand (args : Code) : Except Diagnostic Statement := do
  if args.isEmpty then throw .undefinedLine
  let some (line, rest) := lineRef args | throw .illegal
  unless rest.isEmpty do throw .syntaxError
  return .edit line

def standalone (statement : Statement) (args : Code) : Except Diagnostic Statement :=
  if args.isEmpty then .ok statement else .error .syntaxError

def command (keyword : Keyword) (args : Code) : Except Diagnostic Statement := do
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
  | .input => return .input args
  | .forLoop => return .forLoop args
  | .nextLoop => return .nextLoop args
  | .branch => return .branch args
  | .otherwise => return .otherwise
  | .goSub => return .goSub args
  | .returnSub => return .returnSub args
  | .to | .thenDo | .stride | .modulo | .cint | .csng | .cdbl => throw .syntaxError

def skipSeparators (xs : Code) :=
  xs.dropWhile (fun t => t == .char ' ' || t == .char ':')

/-- GOSUB ignores text after the destination. A RETURN continues after
the first separator outside strings and comments. An apostrophe in
a DATA field is ordinary text. -/
def returnPoint (inData quoted : Bool) : Code → Code
  | [] => []
  | t :: tail =>
    if t == .keyword .rem then []
    else if t == .keyword .data then returnPoint true false tail
    else if t == .char '"' then returnPoint inData (!quoted) tail
    else if !quoted && t == .char ':' then skipSeparators tail
    else if !quoted && !inData && t == .char '\'' then t :: tail
    else returnPoint inData quoted tail

/-- A colon outside quotes ends the statement. An apostrophe starts a
separate comment step, except inside DATA. IF needs both arms and NEXT needs its exact position. -/
def splitStatement (tokens : Code) : Code × Code :=
  match tokens with
  | [] | .char '\'' :: _ => ([], [])
  | .keyword .rem :: _ | .keyword .branch :: _ | .keyword .nextLoop :: _ => (tokens, [])
  | .keyword .goSub :: tail =>
    (.keyword .goSub :: (split false false tail).1, returnPoint false false tail)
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

end GWBasic.Spec
