module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! Decimal scanning. X2 is the raw cursor, X3 the staging cursor,
X4 the first byte after the last digit, X7 the program line number.
X12 selects a line reference. Keep references as digits for readLineNumber.
The coefficient uses two 64-bit limbs so a 38-digit integer fits exactly. -/

def decimal : Kraken.AArch64.Program := ⸨prog|
decimal:
  cmp x1, #46
  b.ne decimalStart
  cmp x12, #0
  b.ne copyChar
  add x20, x2, #1
  add x27, x25, w20, uxth
  ldrb w20, [x27]
  cmp x20, #48
  b.cc copyChar
  cmp x20, #58
  b.cs copyChar
decimalStart:
  mov x23, x3
  movz x5, #0
  movz x6, #0
  movz x8, #0
  movz x17, #0
  movz x21, #0
  cmp x1, #46
  b.eq literalPoint
literalDigit:
  cmp x8, #0
  b.ne fractionalDigit
  cmp x1, #48
  b.ne keepWhole
  cmp x23, x3
  b.eq significantDigit
keepWhole:
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x3, x3, #1
  b significantDigit
fractionalDigit:
  add x8, x8, #1
  cmp x1, #48
  b.ne resetTrailing
  cmp x5, #0
  b.eq accumulateDigit
  add x6, x6, #1
  b countDigit
resetTrailing:
  movz x6, #0
significantDigit:
  cmp x5, #0
  b.ne countDigit
  cmp x1, #48
  b.eq accumulateDigit
countDigit:
  add x5, x5, #1
accumulateDigit:
  sub x1, x1, #48
  movz x0, #10
  movz x19, #1
  movz x22, #0
  add x22, x22, x19, lsl #32
  udiv x19, x17, x22
  msub x20, x19, x22, x17
  madd x20, x20, x0, x1
  udiv x20, x20, x22
  madd x19, x19, x0, x20
  udiv x19, x19, x22
  madd x17, x17, x0, x1
  madd x20, x21, x0, x19
  udiv x19, x20, x0
  cmp x19, x21
  b.eq saveHighLimb
  movz x19, #1
  movz x20, #0
  add x20, x20, x19, lsl #63
saveHighLimb:
  mov x21, x20
  add x2, x2, #1
  mov x4, x2
literalSpaces:
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne literalNext
  add x2, x2, #1
  b literalSpaces
literalNext:
  cmp x1, #48
  b.cc literalTailCheck
  cmp x1, #58
  b.cc literalDigit
literalTailCheck:
  cmp x8, #0
  b.ne literalSuffix
  cmp x12, #0
  b.ne lineReference
  cmp x1, #46
  b.ne literalSuffix
literalPoint:
  movz x8, #1
  add x2, x2, #1
  mov x4, x2
  b literalSpaces
literalSuffix:
  movz x16, #1024
  movz x15, #4
  cmp x1, #33
  b.eq forcePrecision
  cmp x1, #35
  b.eq forceDouble
  cmp x1, #69
  b.eq exponentE
  cmp x1, #101
  b.eq exponentE
  cmp x1, #68
  b.eq exponentD
  cmp x1, #100
  b.eq exponentD
  cmp x1, #37
  b.ne literalDefault
  add x4, x2, #1
literalDefault:
  cmp x8, #0
  b.ne autoPrecision
  cmp x21, #0
  b.ne autoPrecision
  movz x19, #32768
  cmp x17, x19
  b.cs autoPrecision
  mov x2, x4
  mov x3, x23
  movz x23, #0
  movz x15, #2
  movz x1, #28
  b emitLiteral
lineReference:
  mov x2, x4
  cmp x3, x23
  b.ne scan
  movz x1, #48
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x3, x3, #1
  b scan
forceDouble:
  movz x15, #8
forcePrecision:
  add x4, x2, #1
  b buildFloat⸩

/-- Parse E or D and its optional signed power. A power larger than
512 already forces overflow or underflow for any input line. -/
def exponentPart : Kraken.AArch64.Program := ⸨prog|
exponentE:
  add x19, x2, #1
  add x27, x25, w19, uxth
  ldrb w19, [x27]
  cmp x19, #76
  b.eq literalDefault
  cmp x19, #108
  b.eq literalDefault
  cmp x19, #81
  b.eq literalDefault
  cmp x19, #113
  b.eq literalDefault
  b exponentStart
exponentD:
  movz x15, #8
exponentStart:
  movz x14, #0
  movz x16, #0
  add x2, x2, #1
  mov x4, x2
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #43
  b.eq exponentSign
  cmp x1, #45
  b.ne exponentChar
  movz x14, #1
exponentSign:
  add x2, x2, #1
  mov x4, x2
exponentChar:
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.eq exponentBlank
  cmp x1, #48
  b.cc exponentEnd
  cmp x1, #58
  b.cs exponentEnd
  sub x1, x1, #48
  movz x0, #10
  madd x16, x16, x0, x1
  cmp x16, #512
  b.cc exponentDigit
  movz x16, #512
exponentDigit:
  add x4, x2, #1
exponentBlank:
  add x2, x2, #1
  b exponentChar
exponentEnd:
  cmp x1, #37
  b.ne powerSign
  add x4, x2, #1
powerSign:
  cmp x14, #0
  b.eq positivePower
  movz x0, #1024
  sub x16, x0, x16
  b autoPrecision
positivePower:
  add x16, x16, #1024
autoPrecision:
  sub x5, x5, x6
  cmp x5, #8
  b.cc buildFloat
  movz x15, #8⸩

/-- Store the literal once. RUN reads its packed bytes, and LIST
formats those same bytes. An overflowing literal warns and saturates. -/
def floatTokenFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
buildFloat:
  mov x2, x4
  mov x3, x23
  movz x23, #0
  cmp x8, #0
  b.eq scaleLiteral
  sub x8, x8, #1
  sub x16, x16, x8
scaleLiteral:
  bl normalise
  cmp x14, #0
  b.ne applyPower
  cmp x16, #1025
  b.cc storeLiteral
  movz x0, #1
  cmp x15, #4
  b.eq zeroSingle
  add x17, x17, x0, lsl #63
  b applyPower
zeroSingle:
  add x17, x17, x0, lsl #31
applyPower:
  cmp x14, #256
  b.cs literalOverflow
  cmp x16, #1024
  b.eq literalRounding
  b.cc negativePower
  bl multiplyTen
  sub x16, x16, #1
  b applyPower
negativePower:
  bl divideTen
  cmp x14, #1
  b.cc literalUnderflow
  cmp x14, #256
  b.cs literalUnderflow
  add x16, x16, #1
  b applyPower
literalRounding:
  bl roundStorage
  cmp x14, #256
  b.cc storeLiteral
literalOverflow:⸩ ++ text "Overflow\r\n" ++ ⸨prog|
  -- VAL can reach the scanner in the middle of a PRINT row.
  movz x13, #0
  movz x14, #255
  movz x17, #0
  cmp x15, #8
  b.eq saturate
  movz x17, #1, lsl #32
saturate:
  sub x17, x17, #256
  b storeLiteral
literalUnderflow:
  movz x14, #0
  movz x17, #0
storeLiteral:
  movz x1, #29
  cmp x15, #4
  b.eq emitLiteral
  movz x1, #31
emitLiteral:⸩ ++ (if extended then ⸨prog|
  movz x0, #65533
  cmp x7, x0
  b.eq valDone⸩ else []) ++ ⸨prog|
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x19, x3, #1
  bl writePacked
  mov x3, x19
  b scan⸩

def floatToken := floatTokenFor false

end GWBasic.AArch64.Interpreter
