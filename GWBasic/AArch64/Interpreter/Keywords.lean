module

import Kraken.AArch64.Parser
public import Kraken.AArch64.Semantics
public import Kraken.AArch64.Print

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

/-- The scanner, statement dispatcher and LIST all use this table.
scanPlain and scanTarget select the treatment of subsequent digits.
REM and DATA switch to literal text. -/
structure Keyword where
  word : String
  token : UInt16
  entry : String
  scanNext : String

def keywords : List Keyword := [
  ⟨"PRINT", 0x91, "print", "scanPlain"⟩,
  ⟨"GOTO", 0x89, "goto", "scanTarget"⟩,
  ⟨"RUN", 0x8a, "run", "scanTarget"⟩,
  ⟨"LIST", 0x93, "list", "scanTarget"⟩,
  ⟨"NEW", 0x94, "new", "scanPlain"⟩,
  ⟨"EDIT", 0xa6, "editCmd", "scanTarget"⟩,
  ⟨"CLS", 0xc0, "cls", "scanPlain"⟩,
  ⟨"END", 0x81, "end", "scanPlain"⟩,
  ⟨"REM", 0x8f, "endLine", "literalTail"⟩,
  ⟨"STOP", 0x90, "stop", "scanPlain"⟩,
  ⟨"DATA", 0x84, "data", "dataFields"⟩,
  ⟨"LET", 0x88, "let", "scanPlain"⟩,
  -- Private one-byte codes for the extended numeric functions.
  ⟨"CINT", 0xd8, "syntax", "scanPlain"⟩,
  ⟨"CSNG", 0xd9, "syntax", "scanPlain"⟩,
  ⟨"CDBL", 0xda, "syntax", "scanPlain"⟩,
  -- A private single-byte encoding for the extended SYSTEM token.
  ⟨"SYSTEM", 0xfe, "system", "scanPlain"⟩,
  ⟨"FOR", 0x82, "forLoop", "scanPlain"⟩,
  ⟨"NEXT", 0x83, "nextLoop", "scanPlain"⟩,
  ⟨"INPUT", 0x85, "inputCmd", "scanPlain"⟩,
  ⟨"IF", 0x8b, "ifCmd", "scanPlain"⟩,
  ⟨"GOSUB", 0x8d, "goSub", "scanDestination"⟩,
  ⟨"RETURN", 0x8e, "returnSub", "scanDestination"⟩,
  ⟨"ELSE", 0xa1, "endLine", "scanElse"⟩,
  ⟨"TO", 0xcc, "syntax", "scanPlain"⟩,
  ⟨"THEN", 0xcd, "syntax", "scanDestination"⟩,
  ⟨"STEP", 0xcf, "syntax", "scanPlain"⟩,
  ⟨"MOD", 0xf3, "syntax", "scanPlain"⟩]

#guard (keywords.map (·.token)).Nodup
#guard (keywords.map (·.word)).Nodup

/-- Emit literal bytes through the very same call as a computed digit. -/
def text (s : String) : Kraken.AArch64.Program :=
  s.toUTF8.data.toList.flatMap fun (b : UInt8) => ⸨prog|
    movz x0, #❰Int64.ofNat b.toNat❱
    bl device_put⸩

/-- X14 begins the upper-case word, X6 holds its length and X3 the
destination cursor. Replacing the spelling reclaims the extra bytes. -/
def recogniseFrom (keywords : List Keyword) : Kraken.AArch64.Program :=
  keywords.flatMap fun (kw : Keyword) =>
    let next := "scan_after_" ++ kw.word
    ⸨prog|
      cmp x6, #❰Int64.ofNat kw.word.length❱
      b.ne ❰next❱
      mov x20, x14⸩ ++
    kw.word.toUTF8.data.toList.flatMap (fun (b : UInt8) => ⸨prog|
      add x27, x25, w20, uxth
      ldrb w1, [x27]
      cmp x1, #❰Int64.ofNat b.toNat❱
      b.ne ❰next❱
      add x20, x20, #1⸩) ++
    ⸨prog|
      movz x1, #❰Int64.ofNat kw.token.toNat❱
      add x27, x25, w14, uxth
      strb w1, [x27]
      add x3, x14, #1
      b ❰kw.scanNext❱
    ❰next❱:⸩

def dispatchKeywordsFrom (keywords : List Keyword) : Kraken.AArch64.Program :=
  keywords.flatMap fun (kw : Keyword) => ⸨prog|
    cmp x1, #❰Int64.ofNat kw.token.toNat❱
    b.eq ❰kw.entry❱⸩

def listKeywordsFrom (keywords : List Keyword) : Kraken.AArch64.Program :=
  keywords.flatMap fun (kw : Keyword) =>
    let next := "list_after_" ++ kw.word
    let finish := if ["SEG","CHR","STRING","MID","STR","INKEY","SPC"].contains kw.word
      then "listName" else "afterToken"
    ⸨prog|
      cmp x1, #❰Int64.ofNat kw.token.toNat❱
      b.ne ❰next❱⸩ ++
    text kw.word ++
    ⸨prog|
      b ❰finish❱
    ❰next❱:⸩

def recognise := recogniseFrom keywords
def dispatchKeywords := dispatchKeywordsFrom keywords
def listKeywords := listKeywordsFrom keywords

end GWBasic.AArch64.Interpreter
