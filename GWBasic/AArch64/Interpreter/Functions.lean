module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Number

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-! Numerical operations on unpacked MBF operands. No host floating-point
library is needed in the interpreter or in the native executable. -/
def integerFunctions : Kraken.AArch64.Program := ⸨prog|
floorValue:
  cmp x15, #1
  b.eq typeMismatch
  cmp x15, #2
  b.eq functionDone
  mov x20, #160
  cmp x15, #4
  b.eq floorShift
  mov x20, #192
floorShift:
  cmp x14, x20
  b.cs functionDone
  cmp x14, #129
  b.cc floorSmall
  sub x20, x20, x14
  lsrv x19, x17, x20
  cbz x23, floorPack
  lslv x0, x19, x20
  cmp x0, x17
  b.eq functionDone
  add x19, x19, #1
floorPack:
  mov x17, x19
  mov x21, #0
  bl normalise
  b functionDone
floorSmall:
  mov x17, x23
  mov x21, #0
  bl normalise
  b functionDone

logical:
  cmp x15, #1
  b.eq typeMismatch
  cmp x5, #1
  b.ne intDivide
  movz x8, #2
  bl convert
  bl checkValue
  b typeMismatch
logicalOperands:
  cbz x3, logicalLeft
  sub x16, xzr, x16
logicalLeft:
  cbz x23, logicalRight
  sub x17, xzr, x17
logicalRight:
  cmp x5, #238
  b.ne orValues
  and x17, x17, x16
  b logicalSign
orValues:
  orr x17, x17, x16
logicalSign:
  mov x23, #0
  mov x14, #0
  movz x0, #32768
  cmp x17, x0
  b.cc atomReady
  sub x17, xzr, x17
  mov x23, #1
  b atomReady⸩

/-- Integer exponents use left-to-right squaring, rounding each product
to MBF single precision. X16 holds the exponent bits and a stop bit.
X3 keeps the exponent sign in bit 0 and base sign in bit 1. Each square
is nonnegative. Only multiplication by the original base can overflow
with a negative result. -/
def integerPower : Kraken.AArch64.Program := ⸨prog|
integerPower:
  orr x3, x3, x23, lsl #1
  mov x7, x17
  mov x5, x14
  lsl x16, x16, #48
  movz x0, #32768, lsl #32
  orr x16, x16, x0
  mov x14, #129
  movz x17, #32768, lsl #16
integerBit:
  lsl x0, x16, #1
  cbz x0, integerReady
  mov x23, #0
  mul x17, x17, x17
  add x14, x14, x14
  bl roundedProduct
  cmp x16, #0
  b.ge skipProduct
  lsr x23, x3, #1
  mul x17, x17, x7
  add x14, x14, x5
  bl roundedProduct
skipProduct:
  lsl x16, x16, #1
  b integerBit
roundedProduct:
  lsr x17, x17, #32
  cbz x17, emptyProduct
  cmp x14, #129
  b.cc emptyProduct
  sub x14, x14, #128
  tst x17, #2147483648
  b.ne roundedGuard
  lsl x17, x17, #1
  sub x14, x14, #1
  cbz x14, emptyProduct
roundedGuard:
  lsr x17, x17, #4
  and x0, x17, #15
  cmp x0, #9
  b.ne roundedFinish
  sub x17, x17, #1
roundedFinish:
  lsl x17, x17, #4
  mov x8, x30
  bl roundStorage
  cmp x14, #256
  b.cs powerOverflow
  ret x8
emptyProduct:
  mov x17, #0
  mov x14, #0
  mov x23, #0
  ret
integerReady:
  and x3, x3, #1
  cbz x3, atomReady
  cbz x17, zeroPowerNegative
  movz x16, #32768, lsl #16
  mov x7, #258
  sub x14, x7, x14
  b divideStart⸩

/-- Single inputs, 63 fractional bits between multiplications. X17:X14
is the factor and X16:X8 the accumulator. The high bit of each unsigned
significand is one. The exponents in the loop are signed and unbiased. -/
def exponentiation : Kraken.AArch64.Program := ⸨prog|
exponentiate:
  mov x8, #4
  cmp x5, #2
  b.ne realPower
  bl convert
  cmp x14, #256
  b.cs powerOverflow
  b integerPower
realPower:⸩ ++ convertValue "powerSave" ++ ⸨prog|
powerSave:
  sub sp, sp, #32
  stp x17, x14, [sp]
  stp x23, x3, [sp, #16]
  mov x17, x16
  mov x14, x7
  mov x15, x5
  mov x23, x3
  mov x8, #4⸩ ++ convertValue "powerSplit" ++ ⸨prog|
powerSplit:
  cbz x17, powerOne
  mov x7, #0
  mov x3, #0
  cmp x14, #161
  b.cs largePower
  mov x20, #160
  sub x20, x20, x14
  cmp x20, #64
  b.cs powerSignCheck
  lsrv x7, x17, x20
  lsl x3, x17, #32
  lsrv x3, x3, x20
  mov w3, w3
  b powerSignCheck
largePower:
  movz x7, #1, lsl #32
powerSignCheck:
  ldr x23, [sp, #16]
  cbz x23, powerBase
  cbnz x3, powerIllegal
  cmp x14, #129
  b.cs powerBase
powerIllegal:
  add sp, sp, #32
  b illegal
powerBase:
  ldp x17, x14, [sp]
  cbnz x17, nonzeroBase
  ldr x20, [sp, #24]
  add sp, sp, #32
  mov x15, #4
  mov x23, #0
  cbnz x20, zeroPowerNegative
  b sumZero
powerOne:
  add sp, sp, #32
  mov x23, #0
  mov x17, #1
  mov x14, #129
  lsl x17, x17, #31
  b atomReady
zeroPowerNegative:
  mov x3, #0
  b divideByZero
nonzeroBase:
  and x23, x23, x7
  mov x16, #1
  lsl x16, x16, #63
  mov x8, #0
  lsl x17, x17, #32
  sub x14, x14, #129
  stp x17, x14, [sp]
powerInteger:
  cbz x7, powerFraction
  tst x7, #1
  b.eq squareFactor
  bl powerAccumulate
squareFactor:
  lsr x7, x7, #1
  mul x19, x17, x17
  umulh x17, x17, x17
  add x14, x14, x14
  cmp x17, #0
  b.lt squareCarry
  lsr x19, x19, #63
  add x17, x19, x17, lsl #1
  b powerInteger
squareCarry:
  add x14, x14, #1
  b powerInteger
powerAccumulate:
  mul x19, x16, x17
  umulh x16, x16, x17
  add x8, x8, x14
  cmp x16, #0
  b.lt powerCarry
  lsr x19, x19, #63
  add x16, x19, x16, lsl #1
  ret
powerCarry:
  add x8, x8, #1
  ret⸩

/-- Fractional bits select successive square roots. The unsigned
128-bit comparison rejects candidates whose square exceeds the radicand. -/
def fractionalPower : Kraken.AArch64.Program := ⸨prog|
powerFraction:
  ldp x17, x14, [sp]
  cbz x3, powerReady
  lsl x3, x3, #32
powerRoot:
  mov x5, #0
  tst x14, #1
  b.ne rootOdd
  lsl x5, x17, #63
  lsr x17, x17, #1
rootOdd:
  asr x14, x14, #1
  mov x19, #1
  lsl x19, x19, #63
  mov x7, #0
rootBit:
  add x20, x7, x19
  umulh x21, x20, x20
  cmp x21, x17
  b.cc acceptRoot
  b.ne rejectRoot
  mul x21, x20, x20
  cmp x5, x21
  b.cc rejectRoot
acceptRoot:
  mov x7, x20
rejectRoot:
  lsr x19, x19, #1
  cbnz x19, rootBit
  mov x17, x7
  cmp x3, #0
  b.ge skipRoot
  bl powerAccumulate
skipRoot:
  add x3, x3, x3
  cbnz x3, powerRoot
powerReady:
  ldr x3, [sp, #24]
  add sp, sp, #32
  mov x15, #4
  cbz x3, powerScale
  sub x8, xzr, x8
  mov x17, #1
  lsl x17, x17, #63
  cmp x16, x17
  b.eq powerScale
  sub x8, x8, #1
  mov x20, #64
  mov x21, #0
reciprocalBit:
  lsl x21, x21, #1
  sub x0, x16, x17
  cmp x17, x0
  b.cc reciprocalZero
  sub x17, x17, x0
  add x21, x21, #1
  b reciprocalNext
reciprocalZero:
  lsl x17, x17, #1
reciprocalNext:
  sub x20, x20, #1
  cbnz x20, reciprocalBit
  mov x16, x21
powerScale:
  add x14, x8, #129
  cmp x14, #1
  b.lt sumZero
  cmp x14, #256
  b.cc powerFits
  mov x23, #0
  b powerOverflow
powerFits:
  cmp x8, #23
  b.ge scaleFull
  lsr x17, x16, #41
  lsl x17, x17, #9
  b atomReady
scaleFull:
  lsr x17, x16, #40
  lsl x17, x17, #8
  b atomReady
powerOverflow:⸩ ++ text "Overflow\r\n" ++ ⸨prog|
  b sumSaturate⸩

end GWBasic.AArch64.Interpreter
