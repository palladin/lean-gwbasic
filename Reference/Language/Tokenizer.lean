import Std.Data.TreeSet
import Reference.Language.Syntax

/-! Symbolic GW-BASIC tokens for numbered text programs. Retain the decimal
spelling until the literal reader can select an integer, single or double. -/

namespace GWBasic.Reference

inductive Sigil where
  | integer | single | double | string
  deriving Repr, DecidableEq

def Sigil.char : Sigil → Char
  | .integer => '%'
  | .single => '!'
  | .double => '#'
  | .string => '$'

inductive Token where
  | keyword (word : String)
  | name (stem : String) (sigil : Option Sigil)
  | decimal (spelling : String)
  | hex (value : Int)
  | octal (value : Int)
  | target (line : LineNumber)
  | quoted (text : String)
  | symbol (c : Char)
  | comment (text : String)
  | data (text : String)
  deriving Repr, DecidableEq

/-- Columns are one-based in the original text, including the line number. -/
structure Lexeme where
  column : Nat
  token : Token
  deriving Repr, DecidableEq

structure SourceLine where
  row : Nat
  number : LineNumber
  tokens : List Lexeme
  deriving Repr, DecidableEq

namespace Tokenizer

private def blank (c : Char) := c == ' ' || c == '\t'
private def nameChar (c : Char) := c.isAlphanum || c == '.'

private def sigil? : Char → Option Sigil
  | '%' => some .integer
  | '!' => some .single
  | '#' => some .double
  | '$' => some .string
  | _ => none

/-- GW-BASIC reserved words. Contextual words such as AS are ordinary names.
REM, DATA, FN, USR, SPC( and TAB( have special scanning rules below. -/
private def reserved : Std.TreeSet String :=
  Std.TreeSet.ofList ((String.intercalate " " [
    "ABS AND ASC ATN AUTO BEEP BLOAD BSAVE CALL CALLS CDBL CHAIN CHDIR CHR$ CINT",
    "CIRCLE CLEAR CLOSE CLS COLOR COM COMMON CONT COS CSNG CSRLIN CVD CVI CVS",
    "DATE$ DEF DEFDBL DEFINT DEFSNG DEFSTR DELETE DIM DRAW EDIT ELSE END ENVIRON",
    "EOF EQV ERASE ERDEV ERL ERR ERROR EXP EXTERR FIELD FILES FIX FOR FRE GET",
    "GOSUB GOTO HEX$ IF IMP INKEY$ INP INPUT INSTR INT IOCTL KEY KILL LCOPY",
    "LEFT$ LEN LET LINE LIST LLIST LOAD LOC LOCATE LOCK LOF LOG LPRINT LPOS LSET",
    "MERGE MID$ MKD$ MKDIR MKI$ MKS$ MOD MOTOR NAME NEW NEXT NOT OCT$ OFF ON",
    "OPEN OPTION OR OUT PAINT PALETTE PCOPY PEEK PEN PLAY PMAP POINT POKE POS",
    "PRESET PRINT PSET PUT RANDOMIZE READ RENUM RESET RESTORE RESUME RETURN",
    "RIGHT$ RMDIR RND RSET RUN SAVE SCREEN SGN SHELL SIN SOUND SPACE$ SQR STEP",
    "STICK STOP STR$ STRIG STRING$ SWAP SYSTEM TAN THEN TIME$ TIMER TO TROFF",
    "TRON UNLOCK USING VAL VARPTR VIEW WAIT WEND WHILE WIDTH WINDOW WRITE XOR"
  ]).splitOn " ")

private def expectsTarget (word : String) : Bool :=
  ["GOTO", "GOSUB", "THEN", "ELSE", "RESTORE", "RETURN", "RESUME", "RUN",
   "ERL", "AUTO", "EDIT", "LIST", "LLIST", "RENUM", "DELETE"].contains word

/-- The line reader stops before any digit that would follow a prefix above
6552. This applies both to line headers and to references such as GOTO. -/
private def lineDigits (first : Char) (rest : List Char) : LineNumber × List Char := Id.run do
  let mut n := first.toNat - '0'.toNat
  let mut tail := rest
  for _ in [:4] do
    if n > 6552 then break
    let d :: ds := tail.dropWhile blank | break
    if !d.isDigit then break
    n := n * 10 + (d.toNat - '0'.toNat)
    tail := ds
  return (n, tail)

/-- A quote can be closed by the end of the line. -/
private def quoted (rest : List Char) : String × List Char :=
  let (s, tail) := rest.span (· != '"')
  (String.ofList s, tail.drop 1)

/-- DATA is raw until a colon outside a quoted field. -/
private def dataField (rest : List Char) : String × List Char := Id.run do
  let mut inString := false
  let mut text := ""
  for c in rest do
    if c == ':' && !inString then break
    if c == '"' then inString := !inString
    text := text.push c
  return (text, rest.drop text.length)

private def wideGo? (rest : List Char) : Option (Token × List Char) := do
  let (spaces, more) := rest.span (· == ' ')
  guard (!spaces.isEmpty)
  let word := (String.ofList (more.take 3)).toUpper
  if spaces.length == 1 && word == "SUB" then return (.keyword "GOSUB", more.drop 3)
  guard (word.startsWith "TO")
  let tail := more.drop 2
  guard (spaces.length > 1 || !tail.head?.any nameChar)
  return (.keyword "GOTO", tail)

private def wordToken (first : Char) (rest : List Char) : Token × List Char := Id.run do
  let (more, tail) := rest.span nameChar
  let word := (String.ofList (first :: more)).toUpper
  if word.startsWith "FN" then return (.keyword "FN", rest.drop 1)
  if word.startsWith "USR" then return (.keyword "USR", rest.drop 2)
  if word == "GO" then
    if let some result := wideGo? tail then return result
  if word == "REM" then return (.comment (String.ofList tail), [])
  if word == "DATA" then
    let (text, after) := dataField tail
    return (.data text, after)
  if (word == "TAB" || word == "SPC") && tail.head? == some '(' then
    return (.keyword (word.push '('), tail.drop 1)
  if reserved.contains word then return (.keyword word, tail)
  let sigil := tail.head?.bind sigil?
  if sigil == some .string && reserved.contains (word.push '$') then
    return (.keyword (word.push '$'), tail.drop 1)
  return (.name (word.take 40).copy sigil, if sigil.isSome then tail.drop 1 else tail)

private def based (rest : List Char) : Except String (Token × List Char) := do
  let marker := rest.head?.map Char.toUpper
  let hex := marker == some 'H'
  let base := if hex then 16 else 8
  let digits := if hex || marker == some 'O' then rest.drop 1 else rest
  let mut n := 0
  let mut count := 0
  for c in digits do
    if !hex && blank c then
      count := count + 1
      continue
    let d := if c.isDigit then c.toNat - '0'.toNat
             else if 'A' ≤ c.toUpper ∧ c.toUpper ≤ 'F' then c.toUpper.toNat - 'A'.toNat + 10
             else 16
    if d ≥ base then break
    n := n * base + d
    if n > 65535 then throw "Overflow"
    count := count + 1
  let value := (BitVec.ofNat 16 n).toInt
  return (if hex then .hex value else .octal value, digits.drop count)

/-- Decimal blanks are insignificant. Only an exponent can absorb a sign.
Leave the E of ELSE and EQV for the keyword reader. -/
private def decimal (first : Char) (rest : List Char) : Token × List Char := Id.run do
  let mut spelling := String.singleton first
  let mut point := first == '.'
  let mut exponent := false
  let mut allowSign := false
  let mut tail := rest
  for _ in rest do
    let c :: cs := tail.dropWhile blank | break
    let c := c.toUpper
    if c == '.' && !point && !exponent then
      point := true
    else if !exponent && (c == 'E' || c == 'D') then
      if c == 'E' && cs.head?.any (fun d => d.toUpper == 'L' || d.toUpper == 'Q') then break
      exponent := true
      allowSign := true
      spelling := spelling.push c
      tail := cs
      continue
    else if !exponent && (c == '!' || c == '#') then
      spelling := spelling.push c
      tail := cs
      break
    else if c == '%' then
      tail := cs
      break
    else if !c.isDigit && !(allowSign && (c == '+' || c == '-')) then break
    allowSign := false
    spelling := spelling.push c
    tail := cs
  return (.decimal spelling, tail)

private def read (target : Bool) (c : Char) (cs : List Char) :
    Except String (Token × List Char) := do
  if c == '?' then return (.keyword "PRINT", cs)
  if c == '\'' then return (.comment (String.ofList cs), [])
  if c == '"' then
    let (s, tail) := quoted cs
    return (.quoted s, tail)
  if c == '&' then return ← based cs
  if c.isAlpha then return wordToken c cs
  if c.isDigit && target then
    let (n, tail) := lineDigits c cs
    return (.target n, tail)
  if c.isDigit || c == '.' then return decimal c cs
  return (.symbol c, cs)

private def scan (column : Nat) (target : Bool) (input : List Char) :
    Except String (List Lexeme) := do
  let c :: cs := input | return []
  if blank c then return ← scan (column + 1) target cs
  let (token, tail) ← (read target c cs).mapError fun msg => s!"Column {column}: {msg}"
  let nextTarget := match token with
    | .keyword word => expectsTarget word
    -- Ranges, lists and operators (as in ERL=10) keep line references enabled.
    | .target _ => true
    | .symbol s => target && ",;#([])+-*/\\^=<>".contains s
    | _ => false
  -- The first character has already been consumed, even for one-symbol tokens.
  let more := cs.length - tail.length
  let rest ← scan (column + 1 + more) nextTarget (cs.drop more)
  let result := ⟨column, token⟩ :: rest
  -- An apostrophe introduces an implicit colon and a REM.
  if c == '\'' then return ⟨column, .symbol ':'⟩ :: result
  return result
termination_by input.length
decreasing_by all_goals simp <;> omega

private def readLine (row : Nat) (raw : String) : Except String (Option SourceLine) := do
  if raw.utf8ByteSize > 255 then throw "Line buffer overflow"
  let chars := raw.toList.takeWhile (· != '\x00')
  let c :: cs := chars.dropWhile blank | return none
  if !c.isDigit then throw "Direct statement in file"
  let (number, rest) := lineDigits c cs
  let tokens ← scan (chars.length - rest.length + 1) false rest
  return some { row, number, tokens }

end Tokenizer

/-- Read numbered source in edit order. Apply replacements and deletions
before interpreting any statement, preserving original diagnostic locations. -/
def tokenizeListing (source : String) : Except String (List SourceLine) := do
  let text := (source.takeWhile (· != '\x1a')).copy
  let rows := ((text.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n"
  let mut table : Std.TreeMap LineNumber SourceLine := ∅
  for (raw, row) in rows.zipIdx 1 do
    let some line ← (Tokenizer.readLine row raw).mapError (fun e => s!"Source line {row}: {e}")
      | continue
    if line.tokens.isEmpty then
      if !table.contains line.number then
        throw s!"Source line {row}: Undefined line number {line.number}"
      table := table.erase line.number
    else
      table := table.insert line.number line
  return table.values

end GWBasic.Reference
