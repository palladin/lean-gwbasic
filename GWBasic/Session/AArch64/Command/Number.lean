module

import Kraken.AArch64.Parser
public import GWBasic.Session.AArch64.Command.Keywords

@[expose] public section

namespace GWBasic.Session.AArch64.Command

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Read signs and parentheses. Return magnitude in X17 and sign in X23. -/
def atom : Kraken.AArch64.Program := ⸨prog|
atom:
  movz x17, #0
  movz x23, #0
  movz x6, #0
  movz x14, #0
  movz x15, #0
unary:
  cmp x1, #0
  b.eq missing
  cmp x1, #39
  b.eq missing
  cmp x1, #58
  b.eq missing
  cmp x1, #40
  b.ne unaryPlus
  add x6, x6, #1
  add x4, x4, #1
openSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne unary
  add x4, x4, #1
  b openSpace
unaryPlus:
  cmp x1, #43
  b.ne unaryMinus
  add x4, x4, #1
plusSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne unary
  add x4, x4, #1
  b plusSpace
unaryMinus:
  cmp x1, #45
  b.ne primary
  movz x20, #1
  sub x23, x20, x23
  add x4, x4, #1
minusSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne unary
  add x4, x4, #1
  b minusSpace
primary:
  cmp x1, #11
  b.eq based
  cmp x1, #12
  b.eq based
  cmp x1, #46
  b.eq fraction
  cmp x1, #34
  b.eq typeMismatch
  cmp x1, #48
  b.cc variable
  cmp x1, #58
  b.cc integerDigit
variable:
  cmp x1, #65
  b.cc syntax
  cmp x1, #91
  b.cs syntax
  sub x19, x1, #65
  add x19, x19, x19, lsl #3
  add x19, x19, #512
  add x27, x25, w19, uxth
  ldrb w20, [x27]
  cmp x20, #0
  b.eq loadMagnitude
  movz x20, #1
  sub x23, x20, x23
loadMagnitude:
  add x19, x19, #8
  movz x22, #8⸩

/-- Read a scalar or accumulate a decimal, checking for overflow. -/
def magnitude : Kraken.AArch64.Program := ⸨prog|
readMagnitude:
  add x27, x25, w19, uxth
  ldrb w20, [x27]
  add x17, x20, x17, lsl #8
  sub x19, x19, #1
  sub x22, x22, #1
  cmp x22, #0
  b.ne readMagnitude
  add x4, x4, #1
scalarSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne atomEnd
  add x4, x4, #1
  b scalarSpace
integerDigit:
  mov x19, x17
  movz x0, #10
  mul x17, x17, x0
  udiv x20, x17, x0
  cmp x20, x19
  b.ne overflow
  sub x22, x1, #48
  add x17, x17, x22
  cmp x17, x22
  b.cc overflow
  add x4, x4, #1
integerSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne integerNext
  add x4, x4, #1
  b integerSpace
integerNext:
  cmp x1, #48
  b.cc percentSuffix
  cmp x1, #58
  b.cc integerDigit
percentSuffix:
  cmp x1, #37
  b.ne singleSuffix
  add x4, x4, #1
percentSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne singleSuffix
  add x4, x4, #1
  b percentSpace
singleSuffix:
  cmp x1, #33
  b.ne decimalSuffix
  add x4, x4, #1
singleSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne decimalSuffix
  add x4, x4, #1
  b singleSpace
decimalSuffix:
  cmp x1, #46
  b.ne atomEnd
fraction:
  add x4, x4, #1
  mov x14, x4
fractionDigit:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #48
  b.cc fractionEnd
  cmp x1, #58
  b.cs fractionEnd
  add x4, x4, #1
  b fractionDigit
fractionEnd:
  mov x15, x4
fractionTailSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne atomEnd
  add x4, x4, #1
  b fractionTailSpace⸩

/-- Interpret hex and octal literals as signed 16-bit integers. -/
def based : Kraken.AArch64.Program := ⸨prog|
based:
  movz x8, #8
  cmp x1, #12
  b.ne skipBase
  movz x8, #16
skipBase:
  add x4, x4, #1
prefixSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne basedDigit
  add x4, x4, #1
  b prefixSpace
basedDigit:
firstBasedDigit:
  cmp x1, #48
  b.cc hexLetter
  cmp x1, #58
  b.cc digitValue
hexLetter:
  cmp x1, #65
  b.cc basedEnd
  cmp x1, #71
  b.cs basedEnd
  sub x22, x1, #55
  b accumulate
digitValue:
  sub x22, x1, #48
accumulate:
  cmp x22, x8
  b.cs basedEnd
  madd x17, x17, x8, x22
  movz x0, #65535
  cmp x17, x0
  b.cs checkOverflow
basedMore:
  add x4, x4, #1
basedSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne basedDigit
  add x4, x4, #1
  b basedSpace
checkOverflow:
  movz x0, #65535
  cmp x17, x0
  b.ne overflow
  b basedMore
basedEnd:
  movz x0, #32768
  cmp x17, x0
  b.cc finishBased
  movz x20, #65535
  sub x17, x20, x17
  add x17, x17, #1
  movz x20, #1
  sub x23, x20, x23
finishBased:
  b atomEnd⸩

/-- Close parentheses and normalise the sign of zero. -/
def atomEnd : Kraken.AArch64.Program := ⸨prog|
atomEnd:
  cmp x1, #43
  b.eq trailingOperator
  cmp x1, #45
  b.eq trailingOperator
  cmp x1, #42
  b.eq trailingOperator
  cmp x1, #47
  b.eq trailingOperator
  cmp x6, #0
  b.eq normaliseSign
  cmp x1, #41
  b.ne syntax
  sub x6, x6, #1
  add x4, x4, #1
closeSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne atomEnd
  add x4, x4, #1
  b closeSpace
normaliseSign:
  cmp x17, #0
  b.ne returnNumber
  cmp x14, x15
  b.ne returnNumber
  movz x23, #0
returnNumber:
  ret
trailingOperator:
  add x4, x4, #1
operatorSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne operatorTail
  add x4, x4, #1
  b operatorSpace
operatorTail:
  cmp x1, #0
  b.eq missing
  cmp x1, #39
  b.eq missing
  cmp x1, #58
  b.eq missing
  b syntax⸩

/-- Store the sign followed by eight little-endian magnitude bytes. X2 saves the destination. -/
def assignment : Kraken.AArch64.Program := ⸨prog|
let:
  add x4, x4, #1
letSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne assign
  add x4, x4, #1
  b letSpace
assign:
variableName:
  cmp x1, #65
  b.cc syntax
  cmp x1, #91
  b.cs syntax
  sub x2, x1, #65
  add x2, x2, x2, lsl #3
  add x2, x2, #512
  add x4, x4, #1
equalsSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne equalsSign
  add x4, x4, #1
  b equalsSpace
equalsSign:
  cmp x1, #61
  b.ne syntax
  add x4, x4, #1
valueSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne readValue
  add x4, x4, #1
  b valueSpace
readValue:
  bl atom
  cmp x1, #0
  b.eq storeValue
  cmp x1, #39
  b.eq storeValue
  cmp x1, #58
  b.eq storeValue
  b syntax
storeValue:
  cmp x14, x15
  b.ne typeMismatch
  add x27, x25, w2, uxth
  strb w23, [x27]
  movz x22, #8
writeMagnitude:
  add x2, x2, #1
  add x27, x25, w2, uxth
  strb w17, [x27]
  movz x0, #256
  udiv x17, x17, x0
  sub x22, x22, #1
  cmp x22, #0
  b.ne writeMagnitude
  b afterStatement⸩

/-- Clear the 26 scalar slots starting at offset 512. -/
def clearVariables : Kraken.AArch64.Program := ⸨prog|
clearVariables:
  movz x20, #512
  movz x19, #0
zeroScalar:
  add x27, x25, w20, uxth
  strb w19, [x27]
  add x20, x20, #1
  cmp x20, #746
  b.cc zeroScalar
  ret⸩

end GWBasic.Session.AArch64.Command
