module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Insert, replace or delete X7. Move the suffix in the overlap-safe direction. -/
def editProgram : Kraken.AArch64.Program := ⸨prog|
edit:
  movz x0, #61437
  sub x6, x3, x0
  cmp x1, #0
  b.ne locateEdit
  movz x6, #0
locateEdit:
  bl findLine
  mov x2, x10
  cmp x7, x5
  b.ne insert
  add x2, x2, #2
pastOldLine:
  add x27, x25, w2, uxth
  ldrb w20, [x27]
  add x2, x2, #1
  cmp x20, #28
  b.ne pastSingle
  add x2, x2, #2
  b pastOldLine
pastSingle:
  cmp x20, #29
  b.ne pastDouble
  add x2, x2, #4
  b pastOldLine
pastDouble:
  cmp x20, #31
  b.ne pastOther
  add x2, x2, #8
  b pastOldLine
pastOther:
  cmp x20, #0
  b.ne pastOldLine
  b resize
insert:
  cmp x6, #0
  b.eq undefinedLine
resize:
  add x15, x10, x6
  sub x8, x11, x2
  add x8, x8, x15
  movz x0, #61325
  cmp x8, x0
  b.cs memoryError
  cmp x2, x15
  b.eq writeRecord
  b.cc shiftRight
  b moreLeft
shiftLeft:
  add x27, x25, w2, uxth
  ldrb w20, [x27]
  add x27, x25, w15, uxth
  strb w20, [x27]
  add x2, x2, #1
  add x15, x15, #1
moreLeft:
  cmp x2, x11
  b.cc shiftLeft
  b writeRecord
shiftRight:
  mov x19, x8
  b moreRight
moveBack:
  sub x11, x11, #1
  sub x19, x19, #1
  add x27, x25, w11, uxth
  ldrb w20, [x27]
  add x27, x25, w19, uxth
  strb w20, [x27]
moreRight:
  cmp x2, x11
  b.cc moveBack
writeRecord:
  mov x11, x8
  mov x9, x7
  cmp x6, #0
  b.eq edited
  add x27, x25, w10, uxth
  strb w7, [x27]
  add x10, x10, #1
  movz x0, #256
  udiv x20, x7, x0
  add x27, x25, w10, uxth
  strb w20, [x27]
  add x10, x10, #1
  movz x2, #61440
  add x3, x3, #1
  b moreRecord
copyRecord:
  add x27, x25, w2, uxth
  ldrb w20, [x27]
  add x27, x25, w10, uxth
  strb w20, [x27]
  add x2, x2, #1
  add x10, x10, #1
moreRecord:
  cmp x2, x3
  b.cc copyRecord
edited:
  bl clearVariables
  b accept⸩

/-- Find the requested EDIT line and capture its LIST spelling. -/
def editCommand : Kraken.AArch64.Program := ⸨prog|
editCmd:
  add x4, x4, #1
editSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne editArgument
  add x4, x4, #1
  b editSpace
editArgument:
  cmp x1, #0
  b.eq undefinedLine
  cmp x1, #39
  b.eq undefinedLine
  cmp x1, #58
  b.eq undefinedLine
  cmp x1, #46
  b.eq editCurrent
  cmp x1, #48
  b.cc illegal
  cmp x1, #58
  b.cs illegal
  bl readLineNumber
  b editSuffix
editCurrent:
  mov x17, x9
  add x4, x4, #1
editCurrentSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne editSuffix
  add x4, x4, #1
  b editCurrentSpace
editSuffix:
  cmp x1, #0
  b.eq editTarget
  cmp x1, #39
  b.eq editTarget
  cmp x1, #58
  b.eq editTarget
  b syntax
editTarget:
  mov x7, x17
editLine:
  mov x9, x7
  bl startLine
  bl findLine
  cmp x7, x5
  b.ne undefinedLine
  mov x8, x7
  movz x24, #3
  bl device_edit
  b listNext⸩

/-- Read the first endpoint of a LIST range. -/
def listCommand : Kraken.AArch64.Program := ⸨prog|
list:
  add x4, x4, #1
listSpaceBeforeRange:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne listArgument
  add x4, x4, #1
  b listSpaceBeforeRange
listArgument:
  movz x7, #0
  movz x8, #65529
  cmp x1, #0
  b.eq listBegin
  cmp x1, #39
  b.eq listBegin
  cmp x1, #58
  b.eq listBegin
  cmp x1, #45
  b.eq listRange
  cmp x1, #46
  b.eq listCurrent
  cmp x1, #48
  b.cc syntax
  cmp x1, #58
  b.cs syntax
  bl readLineNumber
  b listFirst
listCurrent:
  mov x17, x9
  add x4, x4, #1
listCurrentSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne listFirst
  add x4, x4, #1
  b listCurrentSpace
listFirst:
  mov x7, x17
  cmp x1, #45
  b.eq listRange
  mov x8, x7
  b listBegin⸩

/-- Read the last endpoint. X7 and X8 delimit the inclusive range. -/
def listRange : Kraken.AArch64.Program := ⸨prog|
listRange:
  add x4, x4, #1
rangeSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne rangeArgument
  add x4, x4, #1
  b rangeSpace
rangeArgument:
  cmp x1, #0
  b.eq listBegin
  cmp x1, #39
  b.eq listBegin
  cmp x1, #58
  b.eq listBegin
  cmp x1, #46
  b.eq rangeCurrent
  cmp x1, #48
  b.cc syntax
  cmp x1, #58
  b.cs syntax
  bl readLineNumber
  b rangeLast
rangeCurrent:
  mov x17, x9
  add x4, x4, #1
rangeCurrentSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne rangeLast
  add x4, x4, #1
  b rangeCurrentSpace
rangeLast:
  mov x8, x17⸩

/-- Seek the first line and expand each token for LIST and EDIT. -/
def listProgram : Kraken.AArch64.Program := ⸨prog|
listBegin:
  cmp x1, #0
  b.eq listStart
  cmp x1, #39
  b.eq listStart
  cmp x1, #58
  b.eq listStart
  b syntax
listStart:
  bl findLine
listNext:
  cmp x10, x11
  b.cs ok
  cmp x8, x5
  b.cc ok
  cmp x24, #3
  b.eq writeLine
  bl device_listing
writeLine:
  mov x9, x5
  mov x16, x5
  bl unsigned
  movz x0, #32
  bl device_put
  add x4, x10, #2
listBody:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  add x4, x4, #1
  cmp x1, #0
  b.eq listEol
  cmp x1, #28
  b.eq listInteger
  cmp x1, #29
  b.eq listSingle
  cmp x1, #31
  b.eq listDouble
  cmp x1, #12
  b.ne tryOctal
  movz x0, #38
  bl device_put
  movz x0, #72
  bl device_put
  b listBody
tryOctal:
  cmp x1, #11
  b.ne listToken
  movz x0, #38
  bl device_put
  movz x0, #79
  bl device_put
  b listBody
listToken:⸩ ++ listKeywords

/-- Separate adjacent tokens on output. EDIT stops with the input buffer prefilled. -/
def listTail : Kraken.AArch64.Program := ⸨prog|
  cmp x1, #58
  b.ne listChar
  add x27, x25, w4, uxth
  ldrb w0, [x27]
  cmp x0, #161
  b.eq listBody
listChar:
  mov x0, x1
  bl device_put
  b listBody
listInteger:
  movz x15, #2
  mov x19, x4
  bl readPacked
  mov x4, x19
  mov x16, x17
  bl unsigned
  b listBody
listSingle:
  movz x15, #4
  b listFloating
listDouble:
  movz x15, #8
listFloating:
  mov x19, x4
  bl readPacked
  mov x4, x19
  mov x2, x8
  movz x7, #1
  bl format
  mov x8, x2
  bl putMagnitude
  b listBody
afterToken:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #28
  b.eq listSpace
  cmp x1, #29
  b.eq listSpace
  cmp x1, #31
  b.eq listSpace
  cmp x1, #48
  b.cc checkListLetter
  cmp x1, #58
  b.cc listSpace
checkListLetter:
  cmp x1, #128
  b.cs listSpace
  cmp x1, #65
  b.cc checkListRadix
  cmp x1, #91
  b.cc listSpace
checkListRadix:
  cmp x1, #12
  b.eq listSpace
  cmp x1, #11
  b.eq listSpace
  cmp x1, #46
  b.ne listBody
listSpace:
  movz x0, #32
  bl device_put
  b listBody
listEol:
  cmp x24, #3
  b.eq accept
  bl newline
  mov x10, x4
  cmp x10, x11
  b.cs ok
  add x27, x25, w10, uxth
  ldrb w5, [x27]
  add x20, x10, #1
  add x27, x25, w20, uxth
  ldrb w20, [x27]
  add x5, x5, x20, lsl #8
  b listNext⸩

/-- Reset program storage and variables. -/
def newCommand : Kraken.AArch64.Program := ⸨prog|
new:
  add x4, x4, #1
newSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne newArgument
  add x4, x4, #1
  b newSpace
newArgument:
  cmp x1, #0
  b.eq eraseProgram
  cmp x1, #39
  b.eq eraseProgram
  cmp x1, #58
  b.eq eraseProgram
  b syntax
eraseProgram:
  movz x11, #1024
  movz x9, #0
  bl clearVariables
  b ok⸩

end GWBasic.AArch64.Interpreter
