module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- STR$ may run while the expression stack contains pending operands.
A 255-character line uses at most 1402 bytes at offsets 64000..65401.
Keep both the output and the reverse digit buffer above that region. -/
def formatStart : Int64 := 65408
def formatDigitEnd : Int64 := 65504

/-! Render a packed value into the workspace at formatStart. X7 selects
PRINT (0) or LIST (1). Return the byte count in X6, the end in X19,
and whether the text consists solely of decimal digits in X3. -/

/-- Scale into [10^6, 10^7) or [10^15, 10^16). The comparison constants
are the MBF predecessors of the endpoints with an empty carry byte.
X16 tracks the decimal exponent biased by 128. -/
def formatScaleWith (finish : Kraken.AArch64.Program) : Kraken.AArch64.Program := ⸨prog|
format:
  mov x28, x30
  movz x3, #1
  cmp x14, #0
  b.eq formatZero
  cmp x15, #4
  b.eq upperSingle
  movz x16, #143
  movz x6, #182
  movz x8, #0x8e1b
  movz x0, #0xc9bf
  add x8, x0, x8, lsl #16
  movz x0, #0x03ff
  add x8, x0, x8, lsl #16
  movz x0, #0xff00
  add x8, x0, x8, lsl #16
  b upperTest
upperSingle:
  movz x16, #134
  movz x6, #152
  movz x8, #0x9896
  movz x0, #0x7f00
  add x8, x0, x8, lsl #16
upperTest:
  cmp x14, x6
  b.cc upperDone
  b.ne scaleDown
  cmp x8, x17
  b.cs upperDone
scaleDown:
  bl divideTen
  add x16, x16, #1
  b upperTest
upperDone:
  bl roundDisplay
  cmp x15, #4
  b.eq lowerSingle
  movz x6, #178
  movz x8, #0xe35f
  movz x0, #0xa931
  add x8, x0, x8, lsl #16
  movz x0, #0x9fff
  add x8, x0, x8, lsl #16
  movz x0, #0xff00
  add x8, x0, x8, lsl #16
  b lowerTest
lowerSingle:
  movz x6, #148
  movz x8, #0xf423
  movz x0, #0xff00
  add x8, x0, x8, lsl #16
lowerTest:
  cmp x14, x6
  b.cc scaleUp
  b.ne lowerDone
  cmp x17, x8
  b.cs lowerDone
scaleUp:
  bl multiplyTen
  sub x16, x16, #1
  b lowerTest
lowerDone:
  bl roundDisplay
  bl nearest⸩ ++ finish ++ ⸨prog|
  movz x6, #7
  cmp x15, #4
  b.eq toDigits
  movz x6, #16⸩

def formatScale := formatScaleWith []

/-- Write the significant digits backwards down to the address in X8.
Rounding a double can produce exactly 10^16. Add the final quotient
back to the leading digit before trimming the zeroes in that case. -/
def formatDigits : Kraken.AArch64.Program := ⸨prog|
toDigits:
  movz x21, #❰formatDigitEnd❱
  mov x20, x21
  sub x8, x21, x6
  movz x0, #10
formatDigit:
  udiv x19, x17, x0
  msub x22, x19, x0, x17
  mov x17, x19
  add x22, x22, #48
  sub x20, x20, #1
  add x27, x25, w20, uxth
  strb w22, [x27]
  cmp x20, x8
  b.ne formatDigit
  add x22, x22, x17
  strb w22, [x27]
stripTrailing:
  sub x21, x21, #1
  cmp x21, x20
  b.eq testExponent
  add x27, x25, w21, uxth
  ldrb w0, [x27]
  cmp x0, #48
  b.eq stripTrailing
testExponent:
  add x21, x21, #1
  movz x19, #❰formatStart❱
  add x0, x6, #128
  cmp x16, x0
  b.cs scientific
  sub x8, x21, x20
  add x8, x8, #127
  add x0, x16, x6
  cmp x0, x8
  b.cc scientific
  add x16, x16, #1
  cmp x16, #129
  b.cc fixedFraction
fixedWhole:
  movz x0, #48
  cmp x20, x21
  b.eq fixedPad
  add x27, x25, w20, uxth
  ldrb w0, [x27]
  add x20, x20, #1
fixedPad:
  add x27, x25, w19, uxth
  strb w0, [x27]
  add x19, x19, #1
  sub x16, x16, #1
  cmp x16, #128
  b.ne fixedWhole
  cmp x20, x21
  b.eq formatSuffix
fixedFraction:
  movz x3, #0
  movz x0, #46
  add x27, x25, w19, uxth
  strb w0, [x27]
  add x19, x19, #1
  movz x0, #48
leadingZeros:
  cmp x16, #128
  b.eq fixedTail
  add x27, x25, w19, uxth
  strb w0, [x27]
  add x19, x19, #1
  add x16, x16, #1
  b leadingZeros
fixedTail:
  bl copyDigits
  b formatSuffix
formatZero:
  movz x19, #❰formatStart❱
  movz x0, #48
  add x27, x25, w19, uxth
  strb w0, [x27]
  add x19, x19, #1
formatSuffix:
  cmp x7, #0
  b.eq formatDone
  movz x0, #35
  cmp x15, #8
  b.eq appendSuffix
  cmp x3, #0
  b.eq formatDone
  movz x0, #33
appendSuffix:
  add x27, x25, w19, uxth
  strb w0, [x27]
  add x19, x19, #1
formatDone:
  movz x0, #❰formatStart❱
  sub x6, x19, x0
  ret x28⸩

/-- A single uses E, a double uses D. Both include the exponent sign
and two digits. The scientific notation already conveys the precision. -/
def formatScientific : Kraken.AArch64.Program := ⸨prog|
scientific:
  movz x3, #0
  add x27, x25, w20, uxth
  ldrb w0, [x27]
  add x20, x20, #1
  add x27, x25, w19, uxth
  strb w0, [x27]
  add x19, x19, #1
  cmp x20, x21
  b.eq expMarker
  movz x0, #46
  add x27, x25, w19, uxth
  strb w0, [x27]
  add x19, x19, #1
  bl copyDigits
expMarker:
  movz x0, #69
  cmp x15, #4
  b.eq writeMarker
  movz x0, #68
writeMarker:
  add x27, x25, w19, uxth
  strb w0, [x27]
  add x19, x19, #1
  cmp x16, #128
  b.cc expMinus
  sub x16, x16, #128
  movz x0, #43
  b expSign
expMinus:
  movz x0, #128
  sub x16, x0, x16
  movz x0, #45
expSign:
  add x27, x25, w19, uxth
  strb w0, [x27]
  add x19, x19, #1
  movz x0, #10
  udiv x22, x16, x0
  msub x16, x22, x0, x16
  add x22, x22, #48
  add x27, x25, w19, uxth
  strb w22, [x27]
  add x19, x19, #1
  add x0, x16, #48
  b appendSuffix
copyDigits:
  add x27, x25, w20, uxth
  ldrb w0, [x27]
  add x27, x25, w19, uxth
  strb w0, [x27]
  add x20, x20, #1
  add x19, x19, #1
  cmp x20, x21
  b.ne copyDigits
  ret
putMagnitude:
  mov x28, x30
  movz x20, #❰formatStart❱
putDigit:
  add x27, x25, w20, uxth
  ldrb w0, [x27]
  bl device_put
  add x20, x20, #1
  cmp x20, x19
  b.ne putDigit
  ret x28⸩

end GWBasic.AArch64.Interpreter
