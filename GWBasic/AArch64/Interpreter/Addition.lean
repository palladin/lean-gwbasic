module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! The operator stack grows from X6. An infix frame is a packed left
operand followed by its width, the operator and a zero tag. Each frame
consumes at least two source tokens and occupies at most eleven bytes.
Unary minus binds first. Only an incoming product can delay a pending
sum. Equal precedence always reduces from the left. -/

def addStack : Kraken.AArch64.Program := ⸨prog|
atomReady:
  movz x0, #64000
  cmp x6, x0
  b.eq productTest
  sub x0, x6, #1
  add x27, x25, w0, uxth
  ldrb w8, [x27]
  cmp x8, #45
  b.eq popOperator
  cmp x8, #0
  b.eq pendingOp
productTest:
  cmp x1, #42
  b.eq sumPush
sumTest:
  cmp x1, #43
  b.eq sumPush
  cmp x1, #45
  b.eq sumPush
  b popOperator
sumPush:
  mov x19, x6
  bl writePacked
  add x6, x6, x15
  add x27, x25, w6, uxth
  strb w15, [x27]
  add x6, x6, #1
  add x27, x25, w6, uxth
  strb w1, [x27]
  add x6, x6, #1
  movz x23, #0
  add x27, x25, w6, uxth
  strb w23, [x27]
  add x6, x6, #1
  movz x17, #0
  movz x15, #2
  movz x14, #0
  b unaryNext
pendingOp:
  cmp x1, #42
  b.ne sumReduce
  sub x0, x6, #2
  add x27, x25, w0, uxth
  ldrb w8, [x27]
  cmp x8, #42
  b.ne sumPush
sumReduce:
  mov x3, x23
  mov x5, x15
  mov x7, x14
  mov x16, x17
  sub x6, x6, #2
  add x27, x25, w6, uxth
  ldrb w8, [x27]
  sub x6, x6, #1
  add x27, x25, w6, uxth
  ldrb w15, [x27]
  sub x6, x6, x15
  mov x19, x6
  bl readPacked⸩

/-- Two integers take the short signed path when the result
fits a signed word. The original operands survive a retry in MBF. -/
def addInteger : Kraken.AArch64.Program := ⸨prog|
sumTypes:
  cmp x15, #2
  b.ne sumFloat
  cmp x5, #2
  b.ne sumFloat
  movz x0, #32768
sumInt:
  mov x20, x17
  cmp x23, #0
  b.eq sumIntRight
  movz x20, #0
  sub x20, x20, x17
sumIntRight:
  mov x21, x16
  cmp x3, #0
  b.eq sumIntOp
  movz x21, #0
  sub x21, x21, x16
sumIntOp:
  cmp x8, #42
  b.eq productInt
sumIntAdd:
  cmp x8, #45
  b.eq sumIntSub
  add x20, x20, x21
  b sumIntFit
sumIntSub:
  sub x20, x20, x21
sumIntFit:
  add x21, x20, x0
  add x22, x0, x0
  cmp x21, x22
  b.cs sumFloat
  cmp x20, x0
  b.cs sumIntNegative
  mov x17, x20
  movz x23, #0
  b atomReady
sumIntNegative:
  movz x17, #0
  sub x17, x17, x20
  movz x23, #1
  b atomReady
productInt:
  mul x20, x20, x21
  b sumIntFit⸩

/-- Use the wider precision. X3 holds the operator above the
sign bit until X5 is free to hold it across the second conversion.
After ordering, X17 holds the larger magnitude and X16 the smaller. -/
def addFloat : Kraken.AArch64.Program := ⸨prog|
sumFloat:
  add x3, x3, x8, lsl #1
  movz x8, #8
  cmp x15, #8
  b.eq sumPromote
  cmp x5, #8
  b.eq sumPromote
  movz x8, #4
sumPromote:
  bl convert
  mov x0, x23
  mov x23, x3
  mov x3, x0
  mov x0, x14
  mov x14, x7
  mov x7, x0
  mov x0, x17
  mov x17, x16
  mov x16, x0
  mov x15, x5
  movz x5, #2
  udiv x5, x23, x5
  sub x23, x23, x5, lsl #1
  bl convert
  cmp x5, #42
  b.eq productFloat
sumSign:
  cmp x5, #45
  b.ne sumOrder
  movz x0, #1
  sub x23, x0, x23
sumOrder:
  cmp x7, x14
  b.cc sumAlign
  b.ne sumSwap
  cmp x16, x17
  b.cc sumAlign
sumSwap:
  mov x0, x23
  mov x23, x3
  mov x3, x0
  mov x0, x14
  mov x14, x7
  mov x7, x0
  mov x0, x17
  mov x17, x16
  mov x16, x0
sumAlign:
  sub x7, x14, x7
  cmp x7, #64
  b.cs sumDistant
  movz x19, #1
sumPower:
  cmp x7, #0
  b.eq sumDivide
  add x19, x19, x19
  sub x7, x7, #1
  b sumPower
sumDivide:
  udiv x20, x16, x19
  msub x21, x20, x19, x16
  b sumAligned
sumDistant:
  movz x20, #0
  mov x21, x16
sumAligned:
  cmp x23, x3
  b.ne sumDifference⸩

/-- X21 is the discarded remainder. A double carry is the 65th bit. -/
def addMantissas : Kraken.AArch64.Program := ⸨prog|
sumSame:
  add x20, x17, x20
  cmp x15, #4
  b.eq sumSingle
  cmp x20, x17
  b.cs sumSticky
  movz x0, #2
  udiv x20, x20, x0
  movz x0, #1
  add x20, x20, x0, lsl #63
  b sumCarry
sumSingle:
  movz x0, #1
  movz x22, #0
  add x22, x22, x0, lsl #32
  cmp x20, x22
  b.cc sumSticky
  movz x0, #2
  udiv x20, x20, x0
sumCarry:
  add x14, x14, #1
sumSticky:
  mov x17, x20
  cmp x21, #0
  b.eq sumRound
  movz x0, #2
  udiv x22, x17, x0
  msub x22, x22, x0, x17
  cmp x22, #0
  b.ne sumRound
  add x17, x17, #1
  b sumRound
sumDifference:
  cmp x20, #128
  b.cc sumNormalize
  b.ne sumSubtract
  cmp x21, #0
  b.eq sumNormalize
sumSubtract:
  sub x17, x17, x20
  movz x0, #512
  udiv x20, x17, x0
  msub x20, x20, x0, x17
  cmp x20, #128
  b.cc sumNormalize
  cmp x20, #192
  b.cs sumNormalize
  movz x0, #32
  udiv x20, x17, x0
  msub x20, x20, x0, x17
  cmp x20, #0
  b.eq sumNormalize
  sub x17, x17, #128
sumNormalize:
  movz x0, #1
  movz x22, #0
  cmp x15, #4
  b.eq sumHalfSingle
  add x22, x22, x0, lsl #63
  b sumShift
sumHalfSingle:
  add x22, x22, x0, lsl #31
sumShift:
  cmp x17, #0
  b.eq sumZero
  cmp x14, #0
  b.eq sumZero
  cmp x17, x22
  b.cs sumRound
  add x17, x17, x17
  sub x14, x14, #1
  b sumShift
sumZero:
  movz x17, #0
  movz x14, #0
  movz x23, #0
  b atomReady⸩

def addFinish : Kraken.AArch64.Program := ⸨prog|
sumRound:
  cmp x17, #0
  b.eq sumZero
  bl roundStorage
  cmp x14, #256
  b.cc atomReady⸩ ++ text "Overflow\r\n" ++ ⸨prog|
sumSaturate:
  movz x13, #0
  movz x14, #255
  movz x17, #0
  cmp x15, #8
  b.eq sumMax
  movz x0, #1
  add x17, x17, x0, lsl #32
sumMax:
  sub x17, x17, #256
  b atomReady⸩

end GWBasic.AArch64.Interpreter
