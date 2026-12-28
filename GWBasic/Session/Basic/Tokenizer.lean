import GWBasic.Session.Basic.Source

/-! Tokenize a line for storage or direct execution. No statement syntax
is checked here, so even a malformed line can be listed and edited. -/

namespace GWBasic.Session.Basic

def Keyword.read (name : String) : Option Keyword :=
  let all : List Keyword :=
    [.print, .goTo, .run, .list, .new, .edit, .cls, .finish, .rem, .stop, .data, .letVar, .system]
  all.find? (·.spelling == name)

namespace Tokenizer

/-- A colon ends a DATA field only outside quotes. Keep both quote marks. -/
private def dataFields (quoted : Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: tail =>
    if c == ':' && !quoted then ([], c :: tail)
    else
      let (xs, rest) := dataFields (if c == '"' then !quoted else quoted) tail
      (c :: xs, rest)

/-- Extract a decimal digit sequence, preserving trailing spaces for LIST. -/
private def digits : List Char → List Char × List Char
  | [] => ([], [])
  | c :: tail =>
    if c.isDigit then
      let (ds, rest) := digits tail
      (c :: ds, rest)
    else if c == ' ' then
      let (ds, rest) := digits tail
      if ds.isEmpty then ([], c :: tail) else (ds, rest)
    else ([], c :: tail)

private def decimal (source : List Char) : List Char × List Char :=
  let (whole, rest) := digits source
  let trimmed := whole.dropWhile (· == '0')
  let integer := if trimmed.isEmpty then ['0'] else trimmed
  match rest.dropWhile (· == ' ') with
  | '.' :: xs =>
    let (frac, tail) := digits xs
    let significant := (frac.reverse.dropWhile (· == '0')).reverse
    if significant.isEmpty then (integer ++ ['!'], tail)
    else (trimmed ++ '.' :: significant, tail)
  | _ => (integer, rest)

private def radix (source : List Char) : Token × List Char :=
  let (base, xs) := match source with
    | c :: xs =>
      if c.toUpper == 'H' then (Token.hex, xs)
      else if c.toUpper == 'O' then (.octal, xs)
      else (.octal, source)
    | [] => (.octal, [])
  let rest := xs.dropWhile (· == '0')
  let more := rest.head?.any fun c =>
    c.isDigit || (base == .hex && 'A' ≤ c.toUpper && c.toUpper ≤ 'F')
  (base, if xs != rest && !more then '0' :: rest else rest)

private def spacedGoto (rest : List Char) : Option (List Char) := do
  let ' ' :: more := rest | none
  let t :: o :: tail := more.dropWhile (· == ' ') | none
  guard (t.toUpper == 'T' && o.toUpper == 'O')
  guard (more.head? == some ' ' || !tail.head?.any wordChar)
  return tail

private def quoted (rest : List Char) : Code × List Char :=
  let text := rest.takeWhile (· != '"')
  let tail := rest.drop text.length
  let chars := '"' :: text ++ if tail.isEmpty then [] else ['"']
  (chars.map Token.char, tail.tail)

/-- Only a whole word can be a keyword. REM and DATA switch to literal
text, while GO TO accepts the spaced form of GOTO. -/
private def word (first : Char) (rest : List Char) : Code × List Char :=
  let chars := first :: rest.takeWhile wordChar
  let name := String.ofList (chars.map Char.toUpper)
  let tail := (first :: rest).drop chars.length
  match Keyword.read name with
  | some .rem => (.keyword .rem :: tail.map Token.char, [])
  | some .data =>
    let (fields, after) := dataFields false tail
    (.keyword .data :: fields.map Token.char, after)
  | some keyword => ([.keyword keyword], tail)
  | none =>
    match if name == "GO" then spacedGoto tail else none with
    | some after => ([.keyword .goTo], after)
    | none => (name.toList.map Token.char, tail)

/-- Consume the first character and return the tokens and unread text. -/
private def read (first : Char) (rest : List Char) : Code × List Char :=
  match first with
  | '\'' => ((first :: rest).map Token.char, [])
  | '"' => quoted rest
  | '?' => ([.keyword .print], rest)
  | '&' =>
    let (base, tail) := radix rest
    ([base], tail)
  | c =>
    if c.isAlpha then word c rest
    else if c.isDigit || (c == '.' && rest.head?.any Char.isDigit) then
      let (number, tail) := decimal (c :: rest)
      (number.map Token.char, tail)
    else ([.char c], rest)

/-- Each call to read consumes at least one character. -/
def scan (text : List Char) : Code :=
  let chars := (text.reverse.dropWhile (· == ' ')).reverse
  loop chars.length chars
where
  loop : Nat → List Char → Code
    | 0, _ | _, [] => []
    | n + 1, first :: rest =>
      let (tokens, tail) := read first rest
      tokens ++ loop n tail

end Tokenizer

/-- Tokenize a statement body, without a line number. -/
def tokenize (text : String) : Code := Tokenizer.scan text.toList

/-- A line reference can absorb embedded spaces. At 6553 it stops before
another digit. Editing rejects that digit, while a jump reads the target
and ignores the rest of the statement. -/
def lineNumber (xs : Code) : Option (Nat × Code) := do
  let c :: rest := xs | none
  return readMore (← c.digit?) rest rest
where
  -- Keep the suffix immediately after the last digit, so that spaces
  -- count as part of the number only when another digit follows.
  readMore (n : Nat) (rest afterDigit : Code) : Nat × Code :=
    if n ≥ 6553 then (n, afterDigit) else
    match rest with
    | [] => (n, afterDigit)
    | .char ' ' :: tail => readMore n tail afterDigit
    | x :: tail =>
      match x.digit? with
      | some d => readMore (10 * n + d) tail tail
      | none => (n, afterDigit)

/-- Classify an input line. A leading number makes the line an edit. -/
def parseInput (bytes : List UInt8) : Input :=
  let text := ((bytes.takeWhile (· != 0)).map (Char.ofNat ·.toNat)).dropWhile (· == ' ')
  if text.isEmpty then .blank else
  match lineNumber (text.map Token.char) with
  | none => .direct (Tokenizer.scan text)
  | some (number, rest) =>
    if (spaces rest).head?.any (·.digit?.isSome) then .invalid else
    let body := text.drop (text.length - rest.length)
    let source := if body.head? == some ' ' then body.tail else body
    .edit ⟨number, Tokenizer.scan source⟩

end GWBasic.Session.Basic
