import GWBasic.Session.Engine.Builder

/-! Byte scanner for direct commands and stored program lines.
The editor hands over bytes 0..255. Page 1 holds the tokenised line.
A keyword occupies one byte. String and comment text stays verbatim.
-/

namespace GWBasic.Session.Engine.Build

/-- The scanner, statement dispatcher and LIST all use this table.
Only REM and DATA change the scanning rules for the text that follows. -/
structure Keyword where
  word : String
  token : UInt16
  entry : String
  scanNext : String

private def printCmd : UInt16 := 0x91
private def gotoCmd : UInt16 := 0x89

-- Single-byte radix markers leave room for every digit on a full line.
def octalMarker : UInt16 := 0x0b
def hexMarker : UInt16 := 0x0c

def keywords : List Keyword := [
  ⟨"PRINT", printCmd, "print", "scan"⟩,
  ⟨"GOTO", gotoCmd, "goto", "scan"⟩,
  ⟨"RUN", 0x8a, "run", "scan"⟩,
  ⟨"LIST", 0x93, "list", "scan"⟩,
  ⟨"NEW", 0x94, "new", "scan"⟩,
  ⟨"EDIT", 0xa6, "editCmd", "scan"⟩,
  ⟨"CLS", 0xc0, "cls", "scan"⟩,
  ⟨"END", 0x81, "end", "scan"⟩,
  ⟨"REM", 0x8f, "endLine", "literalTail"⟩,
  ⟨"STOP", 0x90, "stop", "scan"⟩,
  ⟨"DATA", 0x84, "data", "dataFields"⟩,
  ⟨"LET", 0x88, "let", "scan"⟩,
  -- A private single-byte encoding for the extended SYSTEM token.
  ⟨"SYSTEM", 0xfe, "system", "scan"⟩]

#guard (keywords.map (·.token)).Nodup
#guard (keywords.map (·.word)).Nodup

/- Values of FLAG during dispatch, diagnostics and line editing. -/
namespace Mode
def direct : UInt16 := 0
def stored : UInt16 := 1
def correction : UInt16 := 2
def editing : UInt16 := 3
end Mode

def notDigit (r : Var) (l : String) : Code := do
  testN .lt r 48 l
  testN .ge r 58 l

def isDigit (r : Var) (l : String) : Code := do
  let next ← fresh
  testN .lt r 48 next
  testN .lt r 58 l
  mark next

def upper : Code := do
  let done ← fresh
  testN .lt .ch 97 done
  testN .ge .ch 123 done
  subN .ch .ch 32
  mark done

/-- Load the next non-space character, leaving the cursor on it. -/
def peek (r : Var := .cursor) : Code := do
  let top ← fresh
  let done ← fresh
  mark top
  load .ch r
  testN .ne .ch 32 done
  inc r
  jump top
  mark done

def advance : Code := do inc .cursor; peek

/-- Consume a line reference. As in the DOS reader, another digit is
accepted only while the existing prefix is at most 6552. -/
def readLineNumber : Code := do
  let loop ← fresh
  let done ← fresh
  notDigit .ch "syntax"
  mov .value 0
  mark loop
  mulN .value .value 10
  add .value .value .ch
  subN .value .value 48
  inc .cursor
  copy .aux .cursor
  peek
  testN .ge .value 6553 done
  isDigit .ch loop
  mark done

private def wordMatch (word : String) (failed : String) : Code := do
  testN .ne .size word.length.toUInt16 failed
  copy .tmp .start
  for b in word.toUTF8.data do
    load .ch .tmp
    testN .ne .ch b.toUInt16 failed
    inc .tmp

private def token (code : UInt16) : Code := do
  mov .ch code
  store .ch .start
  addN .dst .start 1

private def recognise : Code := do
  for kw in keywords do
    let next ← fresh
    wordMatch kw.word next
    token kw.token
    jump kw.scanNext
    mark next
  wordMatch "GO" "scan"
  load .ch .src
  testN .ne .ch 32 "scan"
  copy .tmp .src
  peek .tmp
  upper
  testN .ne .ch 84 "scan"
  inc .tmp
  load .ch .tmp
  upper
  testN .ne .ch 79 "scan"
  inc .tmp
  -- The DOS tokenizer accepts GO  TO30 with two spaces, but leaves
  -- GO TO30 as two identifiers. See wideGo? in the file tokenizer.
  sub .size .tmp .src
  testN .ge .size 4 "wideGoto"
  load .ch .tmp
  upper
  isDigit .ch "scan"
  testN .eq .ch 46 "scan"
  whenN .ge .ch 65 do testN .lt .ch 91 "scan"
  mark "wideGoto"
  copy .src .tmp
  token gotoCmd
  jump "scan"

private def copyChar : Code := do
  store .ch .dst
  inc .src
  inc .dst

/-- In a DATA field even an apostrophe or question mark is literal.
Only a colon outside quotes starts the next statement. -/
private def scanData : Code := do
  mark "dataFields"
  load .ch .src
  testN .eq .ch 0 "scanned"
  testN .eq .ch 58 "scan"
  copyChar
  testN .ne .ch 34 "dataFields"
  mark "quotedData"
  load .ch .src
  testN .eq .ch 0 "scanned"
  copyChar
  testN .ne .ch 34 "quotedData"
  jump "dataFields"

private def scanWord : Code := do
  mark "word"
  copy .start .dst
  mark "wordChar"
  copyChar
  load .ch .src
  upper
  isDigit .ch "wordChar"
  testN .eq .ch 46 "wordChar"
  whenN .ge .ch 65 do testN .lt .ch 91 "wordChar"
  sub .size .dst .start
  recognise

/-- Keep a single zero for zero, otherwise start with the first nonzero
digit. A bare ampersand introduces an octal constant. -/
private def scanBased : Code := do
  mark "basedPrefix"
  inc .src
  load .ch .src
  upper
  mov .radix octalMarker
  whenN .eq .ch 79 do inc .src
  whenN .eq .ch 72 do
    mov .radix hexMarker
    inc .src
  store .radix .dst
  inc .dst
  mark "skipZeros"
  load .ch .src
  testN .ne .ch 48 "scan"
  addN .tmp .src 1
  load .ch .tmp
  upper
  isDigit .ch "skipZero"
  testN .ne .radix hexMarker "scan"
  testN .lt .ch 65 "scan"
  testN .ge .ch 71 "scan"
  mark "skipZero"
  inc .src
  jump "skipZeros"

/-- Decimal digits ignore embedded blanks. Omit leading integer zeroes
and trailing fractional zeroes. A whole value written with a decimal
point retains its single-precision marker when listed. -/
private def scanDecimal : Code := do
  mark "decimal"
  copy .start .dst
  testN .eq .ch 46 "leadingDot"
  mark "decimalDigit"
  testN .ne .ch 48 "keepDigit"
  test .eq .start .dst "skipDigit"
  mark "keepDigit"
  store .ch .dst
  inc .dst
  mark "skipDigit"
  inc .src
  copy .tmp .src
  peek .src
  isDigit .ch "decimalDigit"
  testN .eq .ch 46 "decimalPoint"
  copy .src .tmp
  test .ne .start .dst "scan"
  mov .ch 48
  store .ch .dst
  inc .dst
  jump "scan"

  -- A period on its own is a current-line reference, as in LIST .
  mark "leadingDot"
  addN .tmp .src 1
  load .tmp .tmp
  isDigit .tmp "decimalPoint"
  copyChar
  jump "scan"
  mark "decimalPoint"
  copyChar
  copy .aux .dst
  copy .finish .dst
  mark "fractionDigits"
  copy .tmp .src
  peek .src
  notDigit .ch "trimFraction"
  copyChar
  whenN .ne .ch 48 do copy .finish .dst
  jump "fractionDigits"
  mark "trimFraction"
  copy .src .tmp
  copy .dst .finish
  test .ne .dst .aux "scan"
  dec .dst
  test .ne .start .dst "singleMarker"
  mov .ch 48
  store .ch .dst
  inc .dst
  mark "singleMarker"
  mov .ch 33
  store .ch .dst
  inc .dst
  jump "scan"

def scanner : Code := do
  -- Entry. LIMIT and CURRENT survive returns to the editor.
  whenN .eq .limit 0 do mov .limit programBase
  mov .flag Mode.direct
  mov .column 0
  mov .first 65535
  mov .cursor 0
  peek
  testN .eq .ch 0 "accept"
  notDigit .ch "directInput"
  readLineNumber
  isDigit .ch "syntax"
  copy .first .value
  -- Discard at most one space following the line number.
  copy .cursor .aux
  load .ch .cursor
  whenN .eq .ch 32 do inc .cursor
  mark "directInput"
  copy .src .cursor
  mov .dst tokenBase
  mark "scan"
  load .ch .src
  testN .eq .ch 0 "scanned"
  testN .eq .ch 39 "literalTail"
  testN .eq .ch 34 "quoted"
  testN .eq .ch 38 "basedPrefix"
  testN .eq .ch 46 "decimal"
  whenN .eq .ch 63 do mov .ch printCmd
  upper
  whenN .ge .ch 65 do testN .lt .ch 91 "word"
  isDigit .ch "decimal"
  copyChar
  jump "scan"
  mark "quoted"
  copyChar
  mark "inQuote"
  load .ch .src
  testN .eq .ch 0 "scanned"
  copyChar
  testN .ne .ch 34 "inQuote"
  jump "scan"
  mark "literalTail"
  load .ch .src
  testN .eq .ch 0 "scanned"
  copyChar
  jump "literalTail"
  scanData
  scanWord
  scanBased
  scanDecimal
  -- The keyboard echoes trailing spaces, but the line reader drops them.
  mark "scanned"
  testN .eq .dst tokenBase "trimmed"
  dec .dst
  load .ch .dst
  testN .eq .ch 32 "scanned"
  inc .dst
  mark "trimmed"
  mov .ch 0
  store .ch .dst
  mov .cursor tokenBase
  peek
  testN .ne .first 65535 "edit"
  jump "statement"

end GWBasic.Session.Engine.Build
