module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-! The numeric routines operate on a sign X23, an exponent X14 and a
magnitude X17. X15 is the storage width in bytes. Integers carry the
absolute value. MBF significands include the leading bit and an extra
low byte for rounding. X0 and X19 through X22 are volatile. -/

/-- Load or store a packed scalar at X19 and advance past it. -/
def scalarIOFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
readPacked:⸩ ++ (if extended then ⸨prog|
  cmp x15, #1
  b.ne readNumeric
  ldrb w17, [x25, x19]
  add x19, x19, #1
  ret
readNumeric:⸩ else []) ++ ⸨prog|
  movz x23, #0
  add x19, x19, x15
  sub x20, x19, #1
  add x27, x25, w20, uxth
  ldrb w14, [x27]
  cmp x15, #2
  b.eq readInt16
  movz x17, #0
  cmp x14, #0
  b.eq packedDone
  sub x20, x20, #1
  add x27, x25, w20, uxth
  ldrb w17, [x27]
  cmp x17, #128
  b.cc positiveMBF
  movz x23, #1
  b readMantissa
positiveMBF:
  add x17, x17, #128
readMantissa:
  sub x21, x19, x15
nextMantissaByte:
  sub x20, x20, #1
  add x27, x25, w20, uxth
  ldrb w22, [x27]
  add x17, x22, x17, lsl #8
  cmp x20, x21
  b.ne nextMantissaByte
  movz x0, #0
  add x17, x0, x17, lsl #8
  ret
readInt16:
  sub x20, x20, #1
  add x27, x25, w20, uxth
  ldrb w17, [x27]
  add x17, x17, x14, lsl #8
  movz x0, #32768
  cmp x17, x0
  b.cc packedDone
  movz x23, #1
  movz x0, #65535
  sub x17, x0, x17
  add x17, x17, #1
packedDone:
  ret
writePacked:⸩ ++ (if extended then ⸨prog|
  cmp x15, #1
  b.ne writeNumeric
  strb w17, [x25, x19]
  add x19, x19, #1
  ret
writeNumeric:⸩ else []) ++ ⸨prog|
  movz x0, #256
  cmp x15, #2
  b.eq writeInt16
  udiv x17, x17, x0
  sub x21, x15, #2
writeMantissa:
  add x27, x25, w19, uxth
  strb w17, [x27]
  add x19, x19, #1
  udiv x17, x17, x0
  sub x21, x21, #1
  cmp x21, #0
  b.ne writeMantissa
  cmp x23, #0
  b.ne writePair
  cmp x14, #0
  b.eq writePair
  sub x17, x17, #128
  b writePair
writeInt16:
  cmp x23, #0
  b.eq int16Bytes
  movz x20, #0
  sub x17, x20, x17
int16Bytes:
  udiv x14, x17, x0
writePair:
  add x27, x25, w19, uxth
  strb w17, [x27]
  add x19, x19, #1
  add x27, x25, w19, uxth
  strb w14, [x27]
  add x19, x19, #1
  ret⸩

def scalarIO := scalarIOFor false

/-- Normalize the unsigned coefficient X21:X17 to 24 or 56 bits. The
scanner detects overflow of the high limb before entering this routine. -/
def normalise : Kraken.AArch64.Program := ⸨prog|
normalise:
  movz x0, #1
  movz x22, #0
  add x22, x22, x0, lsl #63
  cmp x21, #0
  b.eq lowLimb
  movz x14, #256
shiftPair:
  cmp x21, x22
  b.cs pairReady
  add x21, x21, x21
  cmp x17, x22
  b.cc noCarry
  add x21, x21, #1
noCarry:
  add x17, x17, x17
  sub x14, x14, #1
  b shiftPair
pairReady:
  mov x17, x21
  b fitPrecision
lowLimb:
  movz x14, #0
  cmp x17, #0
  b.eq normalDone
  movz x14, #192
  movz x20, #0
  add x20, x20, x0, lsl #32
  cmp x17, x20
  b.cs shiftMagnitude
  movz x20, #0
  add x17, x20, x17, lsl #32
  sub x14, x14, #32
shiftMagnitude:
  cmp x17, x22
  b.cs fitPrecision
  add x17, x17, x17
  sub x14, x14, #1
  b shiftMagnitude
fitPrecision:
  cmp x15, #4
  b.ne discardLow
  movz x20, #0
  add x20, x20, x0, lsl #32
  udiv x17, x17, x20
discardLow:
  movz x0, #256
  udiv x17, x17, x0
  mul x17, x17, x0
normalDone:
  ret⸩

/-- Decimal rescaling without floating point hardware. Division uses
four times the quotient of (m - 1) / 5 and a bounded remainder. -/
def scaleDecimal : Kraken.AArch64.Program := ⸨prog|
divideTen:
  sub x20, x17, #1
  movz x0, #5
  udiv x17, x20, x0
  msub x20, x17, x0, x20
  cmp x20, #4
  b.ne divRemainder
  movz x20, #3
divRemainder:
  add x17, x20, x17, lsl #2
  sub x14, x14, #3
  movz x0, #1
  movz x20, #0
  cmp x15, #4
  b.eq divSingle
  add x20, x20, x0, lsl #63
  b divNormalize
divSingle:
  add x20, x20, x0, lsl #31
divNormalize:
  cmp x17, x20
  b.cs divDone
  add x17, x17, x17
  sub x14, x14, #1
divDone:
  ret
multiplyTen:
  movz x0, #4
  udiv x20, x17, x0
  msub x21, x20, x0, x17
  add x14, x14, #3
  mov x19, x17
  add x17, x17, x20
  movz x20, #1
  movz x22, #0
  cmp x15, #4
  b.eq mulSingle
  cmp x17, x19
  b.cs sticky
  add x22, x22, x20, lsl #63
  b mulCarry
mulSingle:
  add x19, x22, x20, lsl #32
  cmp x17, x19
  b.cc sticky
mulCarry:
  movz x0, #2
  udiv x17, x17, x0
  add x17, x17, x22
  add x14, x14, #1
sticky:
  cmp x21, #0
  b.eq mulDone
  movz x0, #2
  udiv x20, x17, x0
  movz x17, #1
  add x17, x17, x20, lsl #1
mulDone:
  ret⸩

/-- Discard the carry byte. Storage uses ties to even. Digit generation
uses half up. Rounding can renormalize across a power of two. -/
def rounding : Kraken.AArch64.Program := ⸨prog|
roundStorage:
  movz x22, #0
  b roundMantissa
roundDisplay:
  movz x22, #1
roundMantissa:
  movz x0, #256
  udiv x20, x17, x0
  msub x19, x20, x0, x17
  cmp x19, #128
  b.cc roundReady
  b.ne roundIncrement
  cmp x22, #0
  b.ne roundIncrement
  movz x21, #2
  udiv x19, x20, x21
  cmp x20, x19, lsl #1
  b.eq roundReady
roundIncrement:
  add x20, x20, #1
  movz x19, #0
  movz x21, #1
  cmp x15, #4
  b.eq roundSingle
  add x19, x19, x21, lsl #56
  b roundLimit
roundSingle:
  add x19, x19, x21, lsl #24
roundLimit:
  cmp x20, x19
  b.ne roundReady
  movz x21, #2
  udiv x20, x20, x21
  add x14, x14, #1
roundReady:
  mul x17, x20, x0
  ret
nearest:
  movz x20, #191
  cmp x15, #8
  b.eq nearestShift
  movz x20, #159
nearestShift:
  movz x0, #2
shiftToUnits:
  cmp x14, x20
  b.cs nearestRound
  udiv x17, x17, x0
  sub x20, x20, #1
  b shiftToUnits
nearestRound:
  add x17, x17, #1
  udiv x17, x17, x0
  ret⸩

end GWBasic.AArch64.Interpreter
