import GWBasic.Spec.Numeric.Literal

/-! Tokenize a line for storage or direct execution. No statement syntax
is checked here, so even a malformed line can be listed and edited. -/

namespace GWBasic.Spec

def Keyword.all : List Keyword :=
  [.print, .goTo, .run, .list, .new, .edit, .cls, .finish, .rem, .stop, .data, .letVar,
   .cint, .csng, .cdbl, .system, .forLoop, .nextLoop, .input, .branch, .goSub, .returnSub,
   .otherwise, .to, .thenDo, .stride, .modulo]

def Keyword.read (name : String) : Option Keyword :=
  Keyword.all.find? (·.spelling == name)

def Keyword.expectsLine (k : Keyword) : Bool :=
  [.goTo, .edit, .list, .run].contains k

def Keyword.mayJump (k : Keyword) : Bool :=
  [.goSub, .returnSub, .otherwise, .thenDo].contains k

namespace Tokenizer

/-- A colon ends a DATA field only outside quotes. Keep both quote marks. -/
def dataFields (quoted : Bool) : List Char → List Char × List Char
  | [] => ([], [])
  | c :: tail =>
    if c == ':' && !quoted then ([], c :: tail)
    else
      let (xs, rest) := dataFields (if c == '"' then !quoted else quoted) tail
      (c :: xs, rest)

def radixDigit (base : Token) (c : Char) : Bool :=
  if base == .octal then '0' ≤ c && c ≤ '7'
  else c.isDigit || ('A' ≤ c.toUpper && c.toUpper ≤ 'F')

def radix (source : List Char) : Token × List Char :=
  let (base, xs) := match source with
    | c :: xs =>
      if c.toUpper == 'H' then (Token.hex, xs)
      else if c.toUpper == 'O' then (.octal, xs)
      else (.octal, source)
    | [] => (.octal, [])
  let rest := xs.dropWhile (· == '0')
  let more := rest.head?.any (radixDigit base)
  (base, if xs != rest && !more then '0' :: rest else rest)

def spacedGoto (rest : List Char) : Option (List Char) := do
  let ' ' :: more := rest | none
  let t :: o :: tail := more.dropWhile (· == ' ') | none
  guard (t.toUpper == 'T' && o.toUpper == 'O')
  guard (more.head? == some ' ' || !tail.head?.any wordChar)
  return tail

def quoted (rest : List Char) : Code × List Char :=
  let text := rest.takeWhile (· != '"')
  let tail := rest.drop text.length
  let chars := '"' :: text ++ if tail.isEmpty then [] else ['"']
  (chars.map Token.char, tail.tail)

/-- Only a whole word can be a keyword. REM and DATA switch to literal
text, while GO TO accepts the spaced form of GOTO. -/
def word (first : Char) (rest : List Char) : Code × List Char :=
  let chars := first :: rest.takeWhile wordChar
  let name := String.ofList (chars.map Char.toUpper)
  let tail := (first :: rest).drop chars.length
  match Keyword.read name with
  | some .rem => (.keyword .rem :: tail.map Token.char, [])
  | some .data =>
    let (fields, after) := dataFields false tail
    (.keyword .data :: fields.map Token.char, after)
  | some .otherwise => ([.char ':', .keyword .otherwise], tail)
  | some keyword => ([.keyword keyword], tail)
  | none =>
    match if name == "GO" then spacedGoto tail else none with
    | some after => ([.keyword .goTo], after)
    | none => (name.toList.map Token.char, tail)

/-- Consume the first character and return the tokens and unread text. -/
def read (first : Char) (rest : List Char) : Code × List Char :=
  match first with
  | '\'' => ((first :: rest).map Token.char, [])
  | '"' => quoted rest
  | '?' => ([.keyword .print], rest)
  | '&' =>
    let (base, tail) := radix rest
    let ds := tail.takeWhile (radixDigit base)
    (base :: ds.map (fun d => .char d.toUpper), tail.drop ds.length)
  | c => if c.isAlpha then word c rest else ([.char c], rest)

def trim (text : List Char) : List Char :=
  (text.reverse.dropWhile (· == ' ')).reverse

/-- In a line reference a dot stands on its own. Digits after it
begin another reference, as in LIST .005. -/
def chunk (target : Bool) (first : Char) (rest : List Char) : Code × List Char × Bool :=
  if first.isDigit || (!target && first == '.' && rest.head?.any Char.isDigit) then
    decimal target (first :: rest)
  else
    let (tokens, tail) := read first rest
    (tokens, tail, false)

/-- A spelled keyword selects a new mode. An unrecognized name
or the '?' shorthand leaves line-reference digits in text. Text-mode
keywords remain spelled out but end line-number mode like other keywords. -/
def nextMode (target : Bool) (first : Char) (tokens : Code) (tail : List Char := [])
    (reserved : List String := []) : Bool :=
  let destination := (tail.dropWhile (· == ' ')).head?.any Char.isDigit
  match tokens with
  | .keyword k :: _ =>
    if first == '?' then target else if k.mayJump then destination else k.expectsLine
  | .char ':' :: .keyword .otherwise :: _ => destination
  | .char ':' :: _ => false
  | _ =>
    if !reserved.isEmpty && first.isAlpha && reserved.contains (expand tokens) then false
    else target

def scanLine (text : List Char) (reserved : List String := []) : Code × Nat :=
  let chars := trim text
  loop reserved chars.length false chars
where
  loop (reserved : List String) : Nat → Bool → List Char → Code × Nat
    | 0, _, _ | _, _, [] => ([], 0)
    | n + 1, target, first :: rest =>
      let (tokens, tail, overflow) := chunk target first rest
      let (after, warnings) := loop reserved n (nextMode target first tokens tail reserved) tail
      (tokens ++ after, if overflow then warnings + 1 else warnings)

/-- A bare function stem (without its suffix or opening parenthesis)
and SEG print as ordinary names before a radix literal. -/
def separate (name : String) (next : Token) : Bool :=
  match next with
  | .hex | .octal => !["SEG","CHR","STRING","MID","STR","INKEY","SPC"].contains name
  | _ => needsSpace next

/-- Detokenization retains keyword boundaries that are absent from
the parser's character lists. Implied blanks cost no program memory. -/
def listingCode (reserved : List String) : Nat → Bool → List Char → Code
  | 0, _, _ | _, _, [] => []
  | n+1, target, first :: rest =>
    let (tokens, tail, _) := chunk target first rest
    let after := listingCode reserved n (nextMode target first tokens tail reserved) tail
    if first.isAlpha && reserved.contains (expand tokens) && after.head?.any (separate (expand tokens)) then
      tokens ++ .char ' ' :: after
    else tokens ++ after

def listing (text : List Char) (reserved : List String) : Option String :=
  if reserved.isEmpty then none else
    let source := trim text
    some (expand (listingCode reserved source.length false source))

def scan (text : List Char) : Code := (scanLine text).1

def input (build : Code → Input) (text : List Char) (reserved : List String := []) : Input :=
  let (tokens, warnings) := scanLine text reserved
  Nat.repeat Input.overflow warnings (build tokens)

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
def parseInput (bytes : List UInt8) (reserved : List String := []) : Input :=
  let text := ((bytes.takeWhile (· != 0)).map (Char.ofNat ·.toNat)).dropWhile (· == ' ')
  if text.isEmpty then .blank else
  match lineNumber (text.map Token.char) with
  | none => Tokenizer.input .direct text reserved
  | some (number, rest) =>
    if (spaces rest).head?.any (·.digit?.isSome) then .invalid else
    let body := text.drop (text.length - rest.length)
    let source := if body.head? == some ' ' then body.tail else body
    Tokenizer.input (fun tokens => .edit ⟨number, tokens, Tokenizer.listing source reserved⟩) source reserved

end GWBasic.Spec
