module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! The infix stack stores the packed left operand, its width, the
operator byte and a priority. The smaller priority binds more tightly.
Parentheses and conversion tags delimit independent expressions. -/

def operatorsFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
atomEnd:
atomReady:
  movz x0, #64000
  cmp x6, x0
  b.cc specialResult
  b.eq noPending
  sub x0, x6, #1
  add x27, x25, w0, uxth
  ldrb w8, [x27]
  -- Tags 43 and 45 are signs. Both bind below power.
  cmp x8, #❰if extended then (43 : Int64) else 45❱⸩ ++ (if extended then ⸨prog|
  b.cc pendingPriority
  cmp x1, #94
  b.ne popOperator
  b noPending
pendingPriority:
  cmp x8, #31
  b.cc noPending
  cmp x8, #39
  b.cc incoming
noPending:
  movz x8, #39
incoming:
  movz x5, #31
  cmp x1, #94
  b.eq priority
  movz x5, #37
  cmp x1, #238
  b.eq priority
  movz x5, #38
  cmp x1, #239
  b.eq priority⸩ else ⸨prog|
  b.eq popOperator
  cmp x8, #32
  b.cc noPending
  cmp x8, #37
  b.cc incoming
noPending:
  movz x8, #37
incoming:⸩) ++ ⸨prog|
  movz x5, #32
  cmp x1, #42
  b.eq priority
  cmp x1, #47
  b.eq priority
  movz x5, #33
  cmp x1, #92
  b.eq priority
  movz x5, #34
  cmp x1, #243
  b.eq priority
  movz x5, #35
  cmp x1, #43
  b.eq priority
  cmp x1, #45
  b.eq priority
  movz x5, #36
  sub x0, x1, #60
  cmp x0, #3
  b.cc priority
  cmp x8, #❰if extended then (39 : Int64) else 37❱
  b.cc sumReduce
  b popOperator
priority:
  cmp x5, x8
  b.cs sumReduce
  mov x19, x6
  bl writePacked
  add x27, x25, w19, uxth
  strb w15, [x27]
  mov x8, x1
  bl nextChar
  cmp x5, #36
  b.ne pushInfix
  sub x0, x1, #60
  cmp x0, #3
  b.cs pushInfix
  cmp x1, x8
  b.eq pushInfix
  add x8, x8, x1
  bl nextChar
pushInfix:
  add x6, x19, #1
  add x27, x25, w6, uxth
  strb w8, [x27]
  add x6, x6, #1
  add x27, x25, w6, uxth
  strb w5, [x27]
  add x6, x6, #1
  movz x17, #0
  movz x23, #0
  movz x15, #2
  movz x14, #0
  b unary
specialResult:
  movz x0, #63997
  cmp x6, x0
  b.cc inputMagnitude
  b incremented⸩

def operators := operatorsFor false

/-- At reduction X17 is the left magnitude and X16 the right. Integer
division uses the same checked conversion as CINT on both operands. -/
def reduceOperatorFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
numericReduce:
  cmp x8, #47
  b.cc sumTypes
  cmp x8, #92
  b.eq intDivide
  cmp x8, #243
  b.ne sumFloat
intDivide:
  add x3, x3, x8, lsl #1
  movz x8, #2
  bl convert
  bl checkValue
  mov x0, x17
  mov x17, x16
  mov x16, x0
  mov x14, x7
  mov x15, x5
  movz x5, #2
  udiv x5, x3, x5
  mov x0, x23
  sub x23, x3, x5, lsl #1
  mov x3, x0
  bl convert
  bl checkValue⸩ ++ (if extended then ⸨prog|
  cmp x5, #238
  b.eq logicalOperands
  cmp x5, #239
  b.eq logicalOperands⸩ else []) ++ ⸨prog|
divideOperands:
  cmp x17, #0
  b.eq intByZero
  udiv x20, x16, x17
  cmp x5, #243
  b.eq modulo
  mov x17, x20
  cmp x3, x23
  movz x23, #0
  b.eq quotientReady
  movz x23, #1
  b quotientReady
modulo:
  msub x17, x20, x17, x16
  mov x23, x3
quotientReady:
  bl checkValue
  b atomReady
intByZero:
  movz x15, #4
divideByZero:
  mov x23, x3⸩ ++ text "Division by zero\r\n" ++ ⸨prog|
  b sumSaturate⸩

def reduceOperator := reduceOperatorFor false

/-- After promotion X16 is the dividend, X17 the divisor. Shifting
the divisor right preserves every bit of a double-sized remainder.
The quotient needs at most one left shift. At exponent zero the
rounding carry can still recover the smallest nonzero value. -/
def divideFloat : Kraken.AArch64.Program := ⸨prog|
  cmp x5, #47
  b.cc sumFloatOp
  b.ne compareValues
  cmp x17, #0
  b.eq divideByZero
  cmp x16, #0
  b.eq sumZero
  add x7, x7, #129
  cmp x14, x7
  b.cs sumZero
  sub x14, x7, x14
  cmp x3, x23
  movz x23, #0
  b.eq divideStart
  movz x23, #1
divideStart:
  movz x20, #0
  movz x0, #2
divideBit:
  add x20, x20, x20
  cmp x17, x16
  b.cs nextBit
  sub x16, x16, x17
  add x20, x20, #1
nextBit:
  udiv x17, x17, x0
  cmp x17, #0
  b.ne divideBit
  mov x17, x20
  movz x0, #1
  movz x22, #0
  cmp x15, #4
  b.eq divideSingle
  add x22, x22, x0, lsl #63
  b normalizeQuotient
divideSingle:
  add x22, x22, x0, lsl #31
normalizeQuotient:
  cmp x17, x22
  b.cs sumRound
  add x17, x17, x17
  sub x14, x14, #1
  cmp x14, #0
  b.ne sumRound
  bl roundStorage
  cmp x14, #0
  b.eq sumZero
  b atomReady⸩

/-- Return a signed BASIC Boolean. A pair of different comparison
signs is represented by their sum, independent of spelling order. -/
def compareValues : Kraken.AArch64.Program := ⸨prog|
compareValues:
  cmp x3, x23
  b.cc greaterValue
  b.ne lesserValue
  cmp x7, x14
  b.cc smallerMagnitude
  b.ne largerMagnitude
  cmp x16, x17
  b.cc smallerMagnitude
  b.ne largerMagnitude
  cmp x5, #61
  b.eq trueValue
  cmp x5, #121
  b.eq trueValue
  cmp x5, #123
  b.eq trueValue
  b falseValue
smallerMagnitude:
  cmp x3, #0
  b.ne greaterValue
lesserValue:
  cmp x5, #60
  b.eq trueValue
  cmp x5, #121
  b.eq trueValue
  cmp x5, #122
  b.eq trueValue
  b falseValue
largerMagnitude:
  cmp x3, #0
  b.ne lesserValue
greaterValue:
  cmp x5, #62
  b.eq trueValue
  cmp x5, #123
  b.eq trueValue
  cmp x5, #122
  b.eq trueValue
falseValue:
  movz x15, #2
  b sumZero
trueValue:
  movz x15, #2
  movz x23, #1
  movz x17, #1
  movz x14, #0
  b atomReady⸩

end GWBasic.AArch64.Interpreter
