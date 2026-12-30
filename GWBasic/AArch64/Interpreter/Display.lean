module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords
public import GWBasic.Core.Glyphs

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Each split chooses half of the remaining CP437 table. All destinations
are static, and only the selected leaf calls the byte output device. -/
def glyphRange : Nat → Nat → Kraken.AArch64.Program
  | 0, byte =>
    text (String.singleton (Core.displayChar (Char.ofNat byte))) ++ ⸨prog|
      b displayNext⸩
  | depth + 1, lo =>
    let mid := lo + 2 ^ depth
    let upper := "glyph_" ++ toString mid
    ⸨prog|
      cmp x0, #❰Int64.ofNat mid❱
      b.cs ❰upper❱⸩ ++
    glyphRange depth lo ++ ⸨prog|
    ❰upper❱:⸩ ++ glyphRange depth mid

/-- Charge one display column per BASIC byte, even when the host needs
several UTF-8 bytes to render the corresponding IBM PC character. -/
def display : Kraken.AArch64.Program := ⸨prog|
reserveItem:
  mov x28, x30
  cbz x6, itemReady
  bl textWidth
  cmp x13, x22
  b.eq resetMargin
  cbz x13, addWidth
  add x20, x13, x6
  cmp x20, x22
  b.ls addWidth⸩ ++ text "\r\n" ++ ⸨prog|
resetMargin:
  mov x13, #0
addWidth:
  add x13, x13, x6
  sub x13, x13, #1
  udiv x20, x13, x22
  msub x13, x20, x22, x13
  add x13, x13, #1
  ret x28
textEol:
  bl textWidth
  cmp x13, x22
  b.ne endPrint
  bl newline
  b endPrint
printSpaces:
  bl nextChar
  cmp x1, #40
  b.ne syntax
  bl nextChar
  bl atom
  -- A missing closing parenthesis takes precedence over a conversion error.
  cmp x1, #41
  b.ne syntax
  bl asByte
  bl nextChar
  mov x6, x17
  bl beginItem
  cbz x6, nextItem
spaceByte:
  mov x0, #32
  bl device_put
  sub x6, x6, #1
  cbnz x6, spaceByte
  b nextItem
printText:
  bl stringPointer
  ldrb w6, [x17]
  bl beginItem
  cbz x6, itemEnd
  add x17, x17, #1
  bl displayBytes
  b itemEnd
displayBytes:
  mov x28, x30
  cbz x6, displayEnd
displayByte:
  ldrb w0, [x17]
  cmp x0, #128
  b.cs displayGlyph
  bl device_put
displayNext:
  add x17, x17, #1
  sub x6, x6, #1
  cbnz x6, displayByte
displayEnd:
  ret x28
displayGlyph:
  -- Runs of full blocks (CHR$(219)) bypass the seven comparisons.
  cmp x0, #219
  b.eq glyph_219⸩ ++ glyphRange 7 128

end GWBasic.AArch64.Interpreter
