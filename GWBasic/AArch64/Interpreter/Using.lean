module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-- Parse one fixed numeric field. Keep the two literal margins, field
width, and fractional digit count across nested expression evaluation. -/
def usingCommand : Kraken.AArch64.Program := ⸨prog|
usingCommand:
  bl nextChar
  bl atom
  bl stringPointer
  ldrb w3, [x17]
  cbz x3, illegal
  cmp x1, #59
  b.ne syntax
  sub sp, sp, #64
  add x17, x17, #1
  str x17, [sp]
  mov x5, x17
  add x3, x3, x17
maskPrefix:
  cmp x5, x3
  b.eq illegal
  ldrb w0, [x5]
  cmp x0, #35
  b.eq fieldStartMask
  add x5, x5, #1
  b maskPrefix
fieldStartMask:
  sub x0, x5, x17
  str x0, [sp, #8]
  mov x8, x5
  mov x7, #0
fieldHashes:
  add x5, x5, #1
  cmp x5, x3
  b.eq maskEnd
  ldrb w0, [x5]
  cmp x0, #35
  b.eq fieldHashes
  cmp x0, #46
  b.ne maskEnd
fractionalHashes:
  add x5, x5, #1
  cmp x5, x3
  b.eq maskEnd
  ldrb w0, [x5]
  cmp x0, #35
  b.ne maskEnd
  add x7, x7, #1
  b fractionalHashes
maskEnd:
  sub x3, x3, x5
  stp x5, x3, [sp, #16]
  sub x8, x5, x8
  cmp x8, #24
  b.hi illegal
  stp x8, x7, [sp, #32]
  bl nextChar
usingItem:
  bl atom
  cmp x15, #1
  b.eq typeMismatch
  cmp x15, #2
  b.ne usingFloat
  mov x8, #4
  bl convert
usingFloat:
  cbz x17, usingZero
  mov x7, #2
  b format
usingRounded:
  sub x16, x16, #134
  cmp x15, #4
  b.eq shiftField
  sub x16, x16, #9
shiftField:
  ldr x7, [sp, #40]
  add x16, x16, x7
  mov x5, #10
  cmp x16, #0
  b.ge renderField
dropPlace:
  udiv x20, x17, x5
  msub x0, x20, x5, x17
  mov x17, x20
  add x16, x16, #1
  cbnz x16, dropPlace
  cmp x0, #5
  b.cc renderField
  add x17, x17, #1
  b renderField
usingZero:
  mov x16, #0
  mov x5, #10
  ldr x7, [sp, #40]⸩

/-- Write digits backwards, inserting the decimal point and padding.
An overflow prints the complete value with GW-BASIC's leading percent. -/
def renderField : Kraken.AArch64.Program := ⸨prog|
renderField:
  mov x8, #64640
  add x8, x25, x8
  mov x19, x8
  mov x3, #0
  cbnz x17, fixedFieldDigit
  mov x23, #0
fixedFieldDigit:
  cbz x16, fieldDivide
  mov x0, #0
  sub x16, x16, #1
  b fieldPut
fieldDivide:
  udiv x20, x17, x5
  msub x0, x20, x5, x17
  mov x17, x20
fieldPut:
  sub x19, x19, #1
  add x0, x0, #48
  strb w0, [x19]
  add x3, x3, #1
  cmp x3, x7
  b.cc fixedFieldDigit
  b.ne fieldMore
  mov x0, #46
  sub x19, x19, #1
  strb w0, [x19]
  b fixedFieldDigit
fieldMore:
  cbnz x17, fixedFieldDigit
  cbnz x16, fixedFieldDigit
  cbz x23, fieldLength
  mov x0, #45
  sub x19, x19, #1
  strb w0, [x19]
fieldLength:
  sub x6, x8, x19
  ldr x5, [sp, #32]
  cmp x6, x5
  b.eq fieldOutput
  b.cc fieldPad
  mov x0, #37
  sub x19, x19, #1
  strb w0, [x19]
  add x6, x6, #1
  b fieldOutput
fieldPad:
  mov x0, #32
  sub x19, x19, #1
  strb w0, [x19]
  add x6, x6, #1
  cmp x6, x5
  b.cc fieldPad
fieldOutput:
  stp x19, x6, [sp, #48]
  ldr x0, [sp, #8]
  add x6, x6, x0
  ldr x0, [sp, #24]
  add x6, x6, x0
  bl beginItem
  ldp x17, x6, [sp]
  bl displayBytes
  ldp x17, x6, [sp, #48]
  bl displayBytes
  ldp x17, x6, [sp, #16]
  bl displayBytes
  cmp x1, #59
  b.eq usingNext
  cmp x1, #44
  b.eq usingNext
  add sp, sp, #64
  b printEol
usingNext:
  bl nextChar
  cbz x1, usingEnd
  cmp x1, #58
  b.eq usingEnd
  cmp x1, #39
  b.ne usingItem
usingEnd:
  add sp, sp, #64
  b afterStatement⸩

end GWBasic.AArch64.Interpreter
