module

import Kraken.AArch64.Parser
public import Kraken.AArch64.Semantics
public import Kraken.AArch64.Print

@[expose] public section

namespace GWBasic.Session.AArch64.Command

open Kraken.AArch64 Kraken.AArch64.Parser

/-- The scanner, statement dispatcher and LIST all use this table.
Only REM and DATA change the scanning rules for the text that follows. -/
structure Keyword where
  word : String
  token : UInt16
  entry : String
  scanNext : String

def keywords : List Keyword := [
  ⟨"PRINT", 0x91, "print", "scan"⟩,
  ⟨"GOTO", 0x89, "goto", "scan"⟩,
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

/-- Emit literal bytes through the very same call as a computed digit. -/
def text (s : String) : Kraken.AArch64.Program :=
  s.toUTF8.data.toList.flatMap fun (b : UInt8) => ⸨prog|
    movz x0, #❰Int64.ofNat b.toNat❱
    bl device_put⸩

/-- X14 begins the upper-case word, X6 holds its length and X3 the
destination cursor. Replacing the spelling reclaims the extra bytes. -/
def recognise : Kraken.AArch64.Program :=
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

def dispatchKeywords : Kraken.AArch64.Program :=
  keywords.flatMap fun (kw : Keyword) => ⸨prog|
    cmp x1, #❰Int64.ofNat kw.token.toNat❱
    b.eq ❰kw.entry❱⸩

def listKeywords : Kraken.AArch64.Program :=
  keywords.flatMap fun (kw : Keyword) =>
    let next := "list_after_" ++ kw.word
    ⸨prog|
      cmp x1, #❰Int64.ofNat kw.token.toNat❱
      b.ne ❰next❱⸩ ++
    text kw.word ++
    ⸨prog|
      b afterToken
    ❰next❱:⸩

end GWBasic.Session.AArch64.Command
