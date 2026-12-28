module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

/-- X16 and X17 are normalized significands with eight guard bits.
Take the high half of the 32×32 or 64×64 product before adjusting the
binary point. X22 is the leading bit and X20 the exponent cutoff. -/
def multiplyFloat : Kraken.AArch64.Program := ⸨prog|
productFloat:
  add x14, x7, x14
  movz x0, #1
  movz x22, #0
  cmp x15, #4
  b.eq productSingle
productDouble:
  umulh x17, x16, x17
  add x22, x22, x0, lsl #63
  movz x20, #161
  b productNormalize
productSingle:
  mul x17, x16, x17
  add x19, x22, x0, lsl #32
  udiv x17, x17, x19
  add x22, x22, x0, lsl #31
  movz x20, #129
productNormalize:
  cmp x17, #0
  b.eq sumZero
  cmp x14, x20
  b.cc sumZero
  cmp x17, x22
  b.cs productWide
  cmp x14, #130
  b.cc sumZero
  add x17, x17, x17
  sub x14, x14, #129
  b productSign
productWide:
  sub x14, x14, #128
productSign:
  cmp x23, x3
  movz x23, #0
  b.eq productGuard
  movz x23, #1
productGuard:
  movz x0, #16
  udiv x17, x17, x0
  udiv x20, x17, x0
  msub x20, x20, x0, x17
  cmp x20, #9
  b.ne productRound
  sub x17, x17, #1
productRound:
  mul x17, x17, x0
  b sumRound⸩

end GWBasic.AArch64.Interpreter
