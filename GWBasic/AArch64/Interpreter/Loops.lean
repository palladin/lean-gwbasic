module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Number

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def numericOperand (extended : Bool) : Kraken.AArch64.Program :=
  if extended then ⸨prog|
    cmp x15, #1
    b.eq typeMismatch⸩ else []

def requireTo : Kraken.AArch64.Program := ⸨prog|
  cmp x1, #204
  b.ne syntax⸩

def requireEnd (ready : String) : Kraken.AArch64.Program := ⸨prog|
  cmp x1, #0
  b.eq ❰ready❱
  cmp x1, #39
  b.eq ❰ready❱
  cmp x1, #58
  b.ne syntax⸩

/-- X2 holds the destination across the header. Keep the start value
outside the scalar bank until the entire header and NEXT are checked. -/
def forHeaderFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
counterWidth:
  movz x8, #2
  cmp x2, #564
  b.cc converted
  movz x8, #4
  cmp x2, #668
  b.cc converted
  movz x8, #8
  ret
forLoop:
  bl nextChar
  bl scalar
  mov x2, x19
  cmp x1, #61
  b.ne syntax
  bl nextChar
  bl atom⸩ ++ (if extended then numericOperand true else requireTo) ++ ⸨prog|
  bl counterWidth
  cmp x8, #8
  b.eq typeMismatch⸩ ++ convertValue "saveStart" ++ ⸨prog|
saveStart:⸩ ++ (if extended then requireTo else []) ++ ⸨prog|
  movz x19, #880
  bl writePacked
  bl nextChar
  bl atom⸩ ++ numericOperand extended ++ ⸨prog|
  bl counterWidth⸩ ++ convertValue "saveLimit" ++ ⸨prog|
saveLimit:
  bl availableFrame
  add x19, x8, #8
  bl writePacked
  cmp x1, #207
  b.eq forStep
  movz x15, #2
  movz x14, #0
  movz x23, #0
  movz x17, #1
  b forStride
forStep:
  bl nextChar
  bl atom⸩ ++ numericOperand extended ++ ⸨prog|
forStride:⸩ ++ (if extended then [] else requireEnd "strideValue") ++ ⸨prog|
strideValue:
  bl counterWidth⸩ ++ convertValue (if extended then "checkStride" else "saveStride") ++
  (if extended then ⸨prog| checkStride:⸩ ++ requireEnd "saveStride" else []) ++ ⸨prog|
saveStride:
  bl availableFrame
  movz x0, #2
  udiv x3, x2, x0
  sub x3, x3, #255
  add x27, x25, w8, uxth
  strb w3, [x27]
  add x0, x8, #1
  add x27, x25, w0, uxth
  strb w15, [x27]
  add x0, x8, #15
  add x27, x25, w0, uxth
  strb w23, [x27]
  add x19, x8, #16
  bl writePacked
  bl pushFrame
  movz x6, #0
  movz x5, #0
  b findNext⸩

def forHeader := forHeaderFor false

/-- Look ahead through packed records before entering the loop. X6
counts nested FORs, X5 marks the variable list of a nested NEXT. -/
def matchNextFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
scanLoop:
  bl skipToken
findNext:
  cmp x1, #0
  b.eq scanLoopLine
  cmp x1, #130
  b.eq nestedFor
  cmp x1, #131
  b.eq foundNext
  cmp x5, #0
  b.eq scanLoop
  cmp x1, #58
  b.eq resetList
  cmp x1, #34
  b.eq resetList
  cmp x1, #39
  b.eq resetList
  cmp x1, #143
  b.eq resetList
  cmp x1, #132
  b.eq resetList
  cmp x1, #44
  b.eq foundNext
  b scanLoop
nestedFor:
  add x6, x6, #1
resetList:
  movz x5, #0
  b scanLoop
scanLoopLine:
  cmp x24, #0
  b.eq unmatchedFor
  add x10, x4, #1
  cmp x10, x11
  b.cs unmatchedFor
  add x27, x25, w10, uxth
  ldrb w12, [x27]
  add x4, x10, #1
  add x27, x25, w4, uxth
  ldrb w0, [x27]
  add x12, x12, x0, lsl #8
  movz x5, #0
  bl nextChar
  b findNext
unmatchedFor:
  bl restoreFrame
  b noNext
foundNext:
  cmp x6, #0
  b.eq matchingNext
  sub x6, x6, #1
  movz x5, #1
  b scanLoop
matchingNext:
  bl nextChar
  add x0, x8, #12
  add x27, x25, w0, uxth
  strb w4, [x27]
  movz x0, #256
  udiv x3, x4, x0
  add x0, x8, #13
  add x27, x25, w0, uxth
  strb w3, [x27]⸩ ++ (if extended then ⸨prog|
  cmp x1, #0
  b.eq initCounter
  cmp x1, #39
  b.eq initCounter
  cmp x1, #58
  b.eq initCounter⸩ else ⸨prog|
  cmp x1, #65
  b.cc initCounter
  cmp x1, #91
  b.cs initCounter⸩) ++ ⸨prog|
  bl scalar
  cmp x19, x2
  b.ne noFor
initCounter:
  add x0, x8, #1
  add x27, x25, w0, uxth
  ldrb w15, [x27]
  movz x19, #880
  bl readPacked
  mov x19, x2
  bl writePacked
  movz x6, #63997
  b loopTest⸩

def matchNext := matchNextFor false

/-- Match a NEXT by source address. The special X6 continuations below
the expression stack let NEXT reuse ordinary checked addition and
comparison, including the integer overflow path. -/
def nextLoop : Kraken.AArch64.Program := ⸨prog|
nextLoop:
  bl nextChar
seekLoop:
  bl topFrame
  cmp x8, #256
  b.cc noFor
  add x27, x25, w8, uxth
  ldrb w2, [x27]
  cmp x2, #0
  b.eq noFor
  add x0, x8, #12
  add x27, x25, w0, uxth
  ldrb w3, [x27]
  add x0, x8, #13
  add x27, x25, w0, uxth
  ldrb w0, [x27]
  add x3, x3, x0, lsl #8
  cmp x3, x4
  b.eq nextCounter
  bl dropFrame
  b seekLoop
nextCounter:
  movz x0, #510
  add x2, x0, x2, lsl #1
  cmp x1, #65
  b.cc increment
  cmp x1, #91
  b.cs increment
  bl scalar
  cmp x19, x2
  b.ne noFor
increment:
  add x0, x8, #1
  add x27, x25, w0, uxth
  ldrb w15, [x27]
  add x19, x8, #16
  bl readPacked
  mov x3, x23
  mov x5, x15
  mov x7, x14
  mov x16, x17
  mov x19, x2
  bl readPacked
  movz x8, #43
  movz x6, #63999
  b sumTypes
incremented:
  movz x0, #63999
  cmp x6, x0
  b.ne loopResult
  bl counterWidth
  bl convert
  bl checkValue
  mov x19, x2
  bl writePacked
  bl topFrame
  movz x6, #63998
loopTest:
  mov x19, x2
  bl readPacked
  mov x3, x23
  mov x7, x14
  mov x16, x17
  add x19, x8, #8
  bl readPacked
  cmp x15, #2
  b.ne loopDirection
  movz x7, #0
  movz x14, #0
loopDirection:
  add x0, x8, #15
  add x27, x25, w0, uxth
  ldrb w0, [x27]
  movz x5, #62
  cmp x0, #0
  b.eq compareValues
  movz x5, #60
  b compareValues
loopResult:
  cmp x17, #0
  b.eq resumeFrame
  movz x0, #63997
  cmp x6, x0
  b.eq increment
  bl dropFrame
  cmp x1, #44
  b.eq nextLoop
  b afterStatement⸩

end GWBasic.AArch64.Interpreter
