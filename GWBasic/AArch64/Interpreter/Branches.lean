module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Store the implicit colon before ELSE. Decide whether THEN or ELSE
introduces a line number before scanning the rest of the arm. -/
def destinations : Kraken.AArch64.Program := ⸨prog|
scanElse:
  movz x0, #58
  add x27, x25, w14, uxth
  strb w0, [x27]
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x3, x3, #1
scanDestination:
  mov x20, x2
destinationSpace:
  add x27, x25, w20, uxth
  ldrb w1, [x27]
  add x20, x20, #1
  cmp x1, #32
  b.eq destinationSpace
  cmp x1, #48
  b.cc scanPlain
  cmp x1, #58
  b.cc scanTarget
  b scanPlain⸩

/-- Quotes and comments contain only ASCII. Skip the entire payload
of a packed literal, whose bytes can include any token or zero. -/
def skipToken : Kraken.AArch64.Program := ⸨prog|
skipToken:
  add x4, x4, #1
  cmp x1, #28
  b.ne skipTokenSingle
  add x4, x4, #2
  b readToken
skipTokenSingle:
  cmp x1, #29
  b.ne skipTokenDouble
  add x4, x4, #4
  b readToken
skipTokenDouble:
  cmp x1, #31
  b.ne readToken
  add x4, x4, #8
readToken:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  ret⸩

def branchesFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
ifCmd:
  bl nextChar
  bl atom⸩ ++ (if extended then ⸨prog|
  cmp x15, #1
  b.eq typeMismatch⸩ else []) ++ ⸨prog|
  cmp x1, #137
  b.eq condition
  cmp x1, #205
  b.ne syntax
  bl nextChar
condition:
  cmp x17, #0
  b.ne selectedArm
  movz x6, #0
findElse:
  cmp x1, #0
  b.eq endLine
  cmp x1, #139
  b.ne testElse
  add x6, x6, #1
testElse:
  cmp x1, #161
  b.ne skipArm
  cmp x6, #0
  b.eq elseArm
  sub x6, x6, #1
skipArm:
  bl skipToken
  b findElse
elseArm:
  bl nextChar
selectedArm:
  cmp x1, #0
  b.eq endLine
  cmp x1, #58
  b.eq skipSeparator
  cmp x1, #48
  b.cc nextStatement
  cmp x1, #58
  b.cs nextStatement
  bl readLineNumber
  b seekLine⸩

def branches := branchesFor false

/-! Control stack in 256..495. Each 24-byte frame begins with the
scalar slot (zero for GOSUB), width, continuation, record and line.
Bytes 8..23 hold the bound, NEXT address, sign and step for a loop.
X8 is a frame base. Offset 877 holds the number of bytes in use. -/
def clearRun : Kraken.AArch64.Program := ⸨prog| clearRun:⸩

def resetStack : Kraken.AArch64.Program := ⸨prog|
  movz x0, #877
  add x27, x25, w0, uxth
  movz x0, #0
  strb w0, [x27]⸩

def frames : Kraken.AArch64.Program := ⸨prog|
availableFrame:
  movz x0, #877
  add x27, x25, w0, uxth
  ldrb w8, [x27]
  cmp x8, #240
  b.cs memoryError
  add x8, x8, #256
  ret
topFrame:
  movz x0, #877
  add x27, x25, w0, uxth
  ldrb w8, [x27]
  add x8, x8, #232
  ret
dropFrame:
  movz x0, #877
  add x27, x25, w0, uxth
  sub x0, x8, #256
  strb w0, [x27]
  ret
pushFrame:
  movz x0, #877
  add x27, x25, w0, uxth
  sub x0, x8, #232
  strb w0, [x27]
saveCursor:
  movz x22, #256
  add x20, x8, #2
  add x27, x25, w20, uxth
  strb w4, [x27]
  udiv x21, x4, x22
  add x20, x8, #3
  add x27, x25, w20, uxth
  strb w21, [x27]
  cmp x24, #0
  b.ne pushStored
  movz x10, #0
  movz x12, #0
pushStored:
  add x20, x8, #4
  add x27, x25, w20, uxth
  strb w10, [x27]
  udiv x21, x10, x22
  add x20, x8, #5
  add x27, x25, w20, uxth
  strb w21, [x27]
  add x20, x8, #6
  add x27, x25, w20, uxth
  strb w12, [x27]
  udiv x21, x12, x22
  add x20, x8, #7
  add x27, x25, w20, uxth
  strb w21, [x27]
  ret
restoreFrame:
  add x20, x8, #2
  add x27, x25, w20, uxth
  ldrb w4, [x27]
  add x20, x8, #3
  add x27, x25, w20, uxth
  ldrb w21, [x27]
  add x4, x4, x21, lsl #8
  add x20, x8, #4
  add x27, x25, w20, uxth
  ldrb w10, [x27]
  add x20, x8, #5
  add x27, x25, w20, uxth
  ldrb w21, [x27]
  add x10, x10, x21, lsl #8
  add x20, x8, #6
  add x27, x25, w20, uxth
  ldrb w12, [x27]
  add x20, x8, #7
  add x27, x25, w20, uxth
  ldrb w21, [x27]
  add x12, x12, x21, lsl #8
  movz x24, #0
  cmp x10, #0
  b.eq readToken
  movz x24, #1
  b readToken⸩

/-- Skip the unused suffix of a GOSUB up to a statement boundary.
Quoted colons and apostrophes belong to the string. An unclosed
quote consumes the rest of the line. -/
def subroutines : Kraken.AArch64.Program := ⸨prog|
goSub:
  bl nextChar
  cmp x1, #48
  b.cc syntax
  cmp x1, #58
  b.cs syntax
  bl readLineNumber
subSuffix:
  cmp x1, #0
  b.eq saveSub
  cmp x1, #58
  b.eq saveSub
  cmp x1, #39
  b.eq saveSub
  cmp x1, #34
  b.eq subQuote
  cmp x1, #143
  b.eq subRemark
  cmp x1, #132
  b.eq subData
subSkip:
  bl skipToken
  b subSuffix
subQuote:
  bl skipToken
subString:
  cmp x1, #0
  b.eq saveSub
  cmp x1, #34
  b.eq subSkip
  b subQuote
subRemark:
  bl skipToken
subComment:
  cmp x1, #0
  b.eq saveSub
  b subRemark
subData:
  bl skipToken
subFields:
  cmp x1, #0
  b.eq saveSub
  cmp x1, #58
  b.eq saveSub
  cmp x1, #34
  b.eq subFieldQuote
  b subData
subFieldQuote:
  bl skipToken
subFieldString:
  cmp x1, #0
  b.eq saveSub
  cmp x1, #34
  b.eq subData
  b subFieldQuote
saveSub:
  bl availableFrame
  add x27, x25, w8, uxth
  movz x0, #0
  strb w0, [x27]
  bl pushFrame
  b seekLine
returnSub:
  bl nextChar
findSub:
  bl topFrame
  cmp x8, #256
  b.cc noSub
  bl dropFrame
  add x27, x25, w8, uxth
  ldrb w0, [x27]
  cmp x0, #0
  b.ne findSub
  cmp x1, #0
  b.eq resumeFrame
  cmp x1, #39
  b.eq resumeFrame
  cmp x1, #58
  b.eq resumeFrame
  b gotoArgument
resumeFrame:
  bl restoreFrame
  b afterStatement⸩

end GWBasic.AArch64.Interpreter
