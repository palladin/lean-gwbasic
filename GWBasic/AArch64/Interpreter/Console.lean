module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- The editor resumes at the saved statement cursor with a full line.
No numeric or comma-delimited INPUT parsing takes place. -/
def lineInput : Kraken.AArch64.Program := ⸨prog|
lineCommand:
  bl nextChar
  cmp x1, #133
  b.ne syntax
  bl nextChar
  mov x2, #0
  cmp x1, #34
  b.ne lineTarget
  mov x2, x4
promptByte:
  add x4, x4, #1
  ldrb w0, [x25, x4]
  cbz x0, syntax
  cmp x0, #34
  b.ne promptByte
lineSuffix:
  bl nextChar
  cmp x1, #59
  b.ne syntax
  bl nextChar
lineTarget:
  mov x6, #64000
  bl named
  cmp x15, #1
  b.ne typeMismatch
  str x19, [x26, #488]
  mov x8, #888
  bl saveCursor
  cbz x2, lineWait
linePrompt:
  add x2, x2, #1
  ldrb w0, [x25, x2]
  cmp x0, #34
  b.eq lineWait
  bl device_put
  b linePrompt
lineWait:
  mov x0, #2
  strb w0, [x25, #876]
  b accept
lineAnswer:
  strb wzr, [x25, #876]
  ldr x19, [x26, #488]
  add x19, x25, x19
  mov x20, #0
lineByte:
  ldrb w0, [x25, x20]
  cbz x0, lineReady
  add x20, x20, #1
  strb w0, [x19, x20]
  cmp x20, #255
  b.cc lineByte
lineReady:
  strb w20, [x19]
  mov x13, #0
  mov x8, #888
  bl restoreFrame
  b afterStatement⸩

/-- DEF SEG and the BIOS data area are emulated. Each occupied slot holds
a 20-bit guest address and one byte. Guest addresses never become pointers. -/
def guestMemory : Kraken.AArch64.Program := ⸨prog|
defCommand:
  bl nextChar
  cmp x1, #158
  b.ne syntax
  bl nextChar
  cmp x1, #61
  b.eq readSegment
  str xzr, [x26, #440]
  b afterStatement
readSegment:
  bl nextChar
  bl atom
  bl signedWord
  add x17, x17, #1
  str x17, [x26, #440]
  b afterStatement
signedWord:
  sub sp, sp, #16
  str x30, [sp]
  bl asInteger
  ldr x30, [sp]
  add sp, sp, #16
  cbz x23, positiveWord
  sub x17, xzr, x17
positiveWord:
  and x17, x17, #65535
  ret
pokeCommand:
  bl nextChar
  bl atom
  bl signedWord
  cmp x1, #44
  b.ne syntax
  mov x2, x17
  bl nextChar
  bl atom
  bl asByte
  bl findByte
  cbnz x5, writeByte
  cmp x3, #512
  b.cs memoryError
  add x3, x3, #1
  str x3, [x26, #496]
  str w2, [x16]
writeByte:
  strb w17, [x16, #4]
  b afterStatement
peekByte:
  bl signedWord
  mov x2, x17
  bl findByte
  cbz x5, defaultByte
  ldrb w17, [x16, #4]
  b functionInteger
defaultByte:
  mov x17, #0
  cmp x2, #1040
  b.ne functionInteger
  mov x17, #32
  b functionInteger
findByte:
  ldr x0, [x26, #440]
  cbnz x0, haveSegment
  mov x0, #4097
haveSegment:
  sub x0, x0, #1
  add x2, x2, x0, lsl #4
  and x2, x2, #1048575
  ldr x3, [x26, #496]
  add x16, x26, #18, lsl #12
  mov x5, x3
guestSearch:
  cbz x5, guestSlot
  ldr w0, [x16]
  cmp x0, x2
  b.eq guestSlot
  add x16, x16, #8
  sub x5, x5, #1
  b guestSearch
guestSlot:
  ret⸩

/-- SCREEN 0, WIDTH, COLOR and LOCATE share the optional byte argument
syntax. A missing argument occupies a halfword with the sentinel 256. -/
def screenControl : Kraken.AArch64.Program := ⸨prog|
keyCommand:
  bl nextChar
  cmp x1, #151
  b.eq hideBar
  cmp x1, #152
  b.ne syntax
  bl nextChar
  str xzr, [x26, #432]
  b clearPage
hideBar:
  bl nextChar
  mov x0, #1
  str x0, [x26, #432]⸩ ++ text "\x1b[r" ++ ⸨prog|
clearPage:
  mov x13, #0
  ldr x0, [x26, #432]
  cbnz x0, clearWithoutBar
  bl device_clear
  b afterStatement
clearWithoutBar:⸩ ++ text "\x1b[2J\x1b[H" ++ ⸨prog|
  b afterStatement
screenCommand:
  str x1, [x26, #456]
  mov x0, #256
  strh w0, [x26, #464]
  strh w0, [x26, #466]
  strh w0, [x26, #468]
  mov x2, #464
screenField:
  bl nextChar
  cmp x2, #470
  b.cs syntax
  cbz x1, screenEmpty
  cmp x1, #58
  b.eq screenEmpty
  cmp x1, #39
  b.eq screenEmpty
  cmp x1, #44
  b.eq screenNext
  bl atom
  bl asByte
  strh w17, [x26, x2]
  cmp x1, #44
  b.ne screenApply
screenNext:
  add x2, x2, #2
  b screenField
screenEmpty:
  cmp x2, #464
  b.ne missing
  ldr x0, [x26, #456]
  cmp x0, #156
  b.eq afterStatement
  cmp x0, #154
  b.eq illegal
  b missing
screenApply:
  cbz x1, screenReady
  cmp x1, #58
  b.eq screenReady
  cmp x1, #39
  b.eq screenReady
  cmp x2, #464
  b.ne syntax
  ldr x0, [x26, #456]
  cmp x0, #155
  b.eq illegal
  b syntax
screenReady:
  ldr x2, [x26, #456]
  ldrh w3, [x26, #464]
  ldrh w5, [x26, #466]
  ldrh w7, [x26, #468]
  cmp x2, #154
  b.eq colorCommand
  cmp x2, #156
  b.eq locateCommand
  cmp x2, #155
  b.eq widthCommand
  cbnz x3, illegal
  b afterStatement
widthCommand:
  cmp x3, #40
  b.eq widthValid
  cmp x3, #80
  b.ne illegal
widthValid:
  str x3, [x26, #424]
  mov x13, #0
  b afterStatement
colorCommand:
  cmp x3, #256
  b.eq background
  cmp x3, #32
  b.cs illegal
  cmp x3, #16
  b.cs blinking⸩ ++ text "\x1b[25;" ++ ⸨prog|
  b foreground
blinking:⸩ ++ text "\x1b[5;" ++ ⸨prog|
foreground:
  mov x16, #30
  tst x3, #8
  b.eq paint
  mov x16, #90
paint:
  bl palette
background:
  cmp x5, #256
  b.eq afterStatement
  cmp x5, #8
  b.cs illegal⸩ ++ text "\x1b[" ++ ⸨prog|
  mov x3, x5
  mov x16, #40
  bl palette
  b afterStatement
palette:
  mov x8, x30
  and x0, x3, #1
  add x16, x16, x0, lsl #2
  and x0, x3, #2
  add x16, x16, x0
  and x0, x3, #4
  add x16, x16, x0, lsr #2
  bl unsigned⸩ ++ text "m" ++ ⸨prog|
  ret x8⸩

def positionCursor : Kraken.AArch64.Program := ⸨prog|
locateCommand:
  cmp x7, #256
  b.eq checkColumn
  cmp x7, #1
  b.hi illegal
checkColumn:
  cmp x5, #256
  b.eq checkRow
  cbz x5, illegal
  bl textWidth
  cmp x5, x22
  b.hi illegal
checkRow:
  cmp x3, #256
  b.eq onlyColumn
  cbz x3, illegal
  cmp x3, #25
  b.hi illegal⸩ ++ text "\x1b[" ++ ⸨prog|
  mov x16, x3
  bl unsigned
  cmp x5, #256
  b.eq rowOnly⸩ ++ text ";" ++ ⸨prog|
  mov x16, x5
  bl unsigned⸩ ++ text "H" ++ ⸨prog|
  b cursorShape
rowOnly:⸩ ++ text "d" ++ ⸨prog|
  b cursorShape
onlyColumn:
  cmp x5, #256
  b.eq cursorShape⸩ ++ text "\x1b[" ++ ⸨prog|
  mov x16, x5
  bl unsigned⸩ ++ text "G" ++ ⸨prog|
cursorShape:
  cmp x5, #256
  b.eq visibility
  sub x13, x5, #1
visibility:
  cmp x7, #256
  b.eq afterStatement
  cbz x7, invisible⸩ ++ text "\x1b[?25h" ++ ⸨prog|
  b afterStatement
invisible:⸩ ++ text "\x1b[?25l" ++ ⸨prog|
  b afterStatement
textWidth:
  ldr x22, [x26, #424]
  cbnz x22, widthSet
  mov x22, #80
widthSet:
  ret⸩

end GWBasic.AArch64.Interpreter
