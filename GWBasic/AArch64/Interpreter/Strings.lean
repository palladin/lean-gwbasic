module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Format

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-! A temporary byte string lives in a 256-byte slot after the device
buffers. X15 = 1 tags a slot number in X17. Slots are local to a single
statement. X16 points to the new slot. X27 stays available for masked
low-memory addresses. Persistent strings are copied into the BASIC variable area. -/

def stringValues : Kraken.AArch64.Program := ⸨prog|
temporary:
  ldr x17, [x26, #408]
  cmp x17, #256
  b.cs memoryError
  add x0, x17, #1
  str x0, [x26, #408]
  add x16, x26, #2, lsl #12
  add x16, x16, x17, lsl #8
  mov x15, #1
  strb wzr, [x16]
  ret
stringPointer:
  cmp x15, #1
  b.ne typeMismatch
  add x0, x26, #2, lsl #12
  add x17, x0, x17, lsl #8
  ret
readPrimary:
  -- SPC is a PRINT item. Reject it here before evaluating any argument.
  cmp x1, #34
  b.eq literalString
  sub x0, x1, #65
  cmp x0, #26
  b.cc readVariable
  cmp x1, #209
  b.eq keyFunction
  cmp x1, #210
  b.eq syntax
  cmp x1, #200
  b.cc numericPrimary
  cmp x1, #214
  b.cs syntax
  -- TO, THEN and STEP lie inside the numeric range of function tokens.
  cmp x1, #204
  b.eq syntax
  cmp x1, #205
  b.eq syntax
  cmp x1, #207
  b.eq syntax
  b callFunction
readVariable:
  bl named
  cmp x15, #1
  b.eq readString
  bl readPacked
  b atomReady
readString:
  bl temporary
  add x19, x25, x19
  ldrb w20, [x19]
copyVariable:
  ldrb w0, [x19, x20]
  strb w0, [x16, x20]
  cbz x20, atomReady
  sub x20, x20, #1
  b copyVariable
literalString:
  bl temporary
  mov x19, #0
literalCharacter:
  add x4, x4, #1
  ldrb w1, [x25, x4]
  cbz x1, literalEnd
  cmp x1, #34
  b.eq literalClose
  add x19, x19, #1
  cmp x19, #256
  b.cs longString
  strb w1, [x16, x19]
  b literalCharacter
literalClose:
  add x4, x4, #1
literalEnd:
  strb w19, [x16]
  bl skipSpace
  b atomReady

keyFunction:
  bl nextChar
  cmp x1, #36
  b.ne syntax
  bl nextChar
  bl device_inkey
  cmp x0, #257
  b.eq inputClosed
  mov x19, x0
  bl temporary
  cmp x19, #256
  b.eq atomReady
  mov x0, #1
  strb w0, [x16]
  strb w19, [x16, #1]
  b atomReady
inputClosed:
  ldr x0, [x26, #400]
  mov sp, x0
  bl device_close⸩

/-- AND and OR convert the left operand before checking the type of the right one. -/
def stringOperators : Kraken.AArch64.Program := ⸨prog|
reduceTyped:
  cmp x8, #238
  b.eq logical
  cmp x8, #239
  b.eq logical
  cmp x15, #1
  b.eq stringLeft
  cmp x5, #1
  b.eq typeMismatch
  cmp x8, #94
  b.eq exponentiate
  b numericReduce
stringLeft:
  cmp x5, #1
  b.ne typeMismatch
  add x0, x26, #2, lsl #12
  add x19, x0, x17, lsl #8
  add x20, x0, x16, lsl #8
  ldrb w21, [x19]
  ldrb w22, [x20]
  cmp x8, #43
  b.eq concatenate
  cmp x8, #60
  b.cc typeMismatch
  cmp x8, #63
  b.cc stringRelation
  cmp x8, #121
  b.cc typeMismatch
  cmp x8, #124
  b.cs typeMismatch
stringRelation:
  mov x5, x8
  mov x8, #0
compareBytes:
  cmp x8, x21
  b.eq compareLength
  cmp x8, x22
  b.eq greaterValue
  add x8, x8, #1
  ldrb w0, [x19, x8]
  ldrb w16, [x20, x8]
  cmp x0, x16
  b.cc lesserValue
  b.ne greaterValue
  b compareBytes
compareLength:
  cmp x21, x22
  b.cc lesserValue
  cmp x5, #61
  b.eq trueValue
  cmp x5, #121
  b.eq trueValue
  cmp x5, #123
  b.eq trueValue
  b falseValue
concatenate:
  add x0, x21, x22
  cmp x0, #256
  b.cs longString
  strb w0, [x19]
  add x19, x19, x21
copyOperand:
  cbz x22, atomReady
  ldrb w0, [x20, x22]
  strb w0, [x19, x22]
  sub x22, x22, #1
  b copyOperand⸩

/-- Each nested argument has its own zero delimiter on the expression
stack. Preserve the outer destination, cursor and links over nested calls. -/
def functions : Kraken.AArch64.Program := ⸨prog|
callFunction:
  sub sp, sp, #80
  stp x2, x6, [sp]
  stp x28, x30, [sp, #16]
  str x1, [sp, #32]
  mov x3, x1
  bl nextChar
  cmp x3, #200
  b.eq stringSuffix
  cmp x3, #201
  b.eq stringSuffix
  cmp x3, #206
  b.eq stringSuffix
  cmp x3, #208
  b.ne functionOpen
stringSuffix:
  cmp x1, #36
  b.ne syntax
  bl nextChar
functionOpen:
  cmp x1, #40
  b.ne syntax
  bl nextChar
  bl argument
  ldr x3, [sp, #32]
  cmp x3, #201
  b.eq repeatString
  cmp x3, #206
  b.eq substring
  cmp x1, #41
  b.ne syntax
  cmp x3, #200
  b.eq character
  cmp x3, #202
  b.eq asciiCode
  cmp x3, #203
  b.eq parseValue
  cmp x3, #208
  b.eq numberString
  cmp x3, #211
  b.eq floorValue
  cmp x3, #212
  b.eq peekByte
  cmp x3, #213
  b.ne syntax
  bl stringPointer
  ldrb w17, [x17]
  b functionInteger
asciiCode:
  bl stringPointer
  ldrb w0, [x17]
  cbz x0, illegal
  ldrb w17, [x17, #1]
functionInteger:
  mov x15, #2
  mov x14, #0
  mov x23, #0
functionDone:
  cmp x1, #41
  b.ne syntax
  bl nextChar
  ldp x2, x6, [sp]
  ldp x28, x30, [sp, #16]
  add sp, sp, #80
  b atomReady
character:
  bl asByte
  mov x19, x17
  bl temporary
  mov x0, #1
  strb w0, [x16]
  strb w19, [x16, #1]
  b functionDone
repeatString:
  bl asByte
  str x17, [sp, #40]
  cmp x1, #44
  b.ne syntax
  bl nextChar
  bl argument
  cmp x15, #1
  b.eq repeatFirst
  bl asByte
  mov x19, x17
  b fillText
repeatFirst:
  bl stringPointer
  ldrb w0, [x17]
  cbz x0, illegal
  ldrb w19, [x17, #1]
fillText:
  bl temporary
  ldr x20, [sp, #40]
  strb w20, [x16]
repeatByte:
  cbz x20, functionDone
  strb w19, [x16, x20]
  sub x20, x20, #1
  b repeatByte
substring:
  cmp x1, #44
  b.ne syntax
  bl stringPointer
  str x17, [sp, #40]
  bl nextChar
  bl byteArgument
  cbz x17, illegal
  str x17, [sp, #48]
  mov x17, #255
  cmp x1, #44
  b.ne substringLength
  bl nextChar
  bl byteArgument
substringLength:
  ldp x19, x20, [sp, #40]
  mov x21, x17
  bl temporary
  ldrb w22, [x19]
  mov x3, #0
substringByte:
  cmp x3, x21
  b.eq substringEnd
  cmp x22, x20
  b.cc substringEnd
  ldrb w0, [x19, x20]
  add x20, x20, #1
  add x3, x3, #1
  strb w0, [x16, x3]
  b substringByte
substringEnd:
  strb w3, [x16]
  b functionDone⸩

/-- VAL reuses the scanner's two-limb decimal routine. Its source is
the otherwise idle editor buffer. STR$ shares PRINT's MBF digit writer. -/
def stringNumbers : Kraken.AArch64.Program := ⸨prog|
numberString:
  cmp x15, #1
  b.eq typeMismatch
  mov x8, #4
  cmp x15, #2
  b.ne stringDigits
  bl convert
stringDigits:
  mov x7, #0
  bl format
  mov x20, x6
  movz x19, #❰formatStart❱
  bl temporary
  add x0, x20, #1
  strb w0, [x16]
  mov x0, #32
  cbz x23, positiveText
  mov x0, #45
positiveText:
  strb w0, [x16, #1]
  add x16, x16, #2
  mov x8, #0
copyDigitsText:
  ldrb w0, [x25, x19]
  strb w0, [x16, x8]
  add x19, x19, #1
  add x8, x8, #1
  cmp x8, x20
  b.cc copyDigitsText
  b functionDone

parseValue:
  bl stringPointer
  stp x1, x4, [sp, #40]
  str x12, [sp, #56]
  ldrb w8, [x17]
  mov x2, #0
  mov x3, #0
copyValue:
  cmp x3, x8
  b.eq valueStart
  add x3, x3, #1
  ldrb w0, [x17, x3]
  cmp x0, #32
  b.eq copyValue
  sub x19, x0, #9
  cmp x19, #2
  b.cc copyValue
  strb w0, [x25, x2]
  add x2, x2, #1
  b copyValue
valueStart:
  strb wzr, [x25, x2]
  mov x2, #0
  ldrb w1, [x25]
  str xzr, [sp, #64]
  cmp x1, #45
  b.ne positiveValue
  str x1, [sp, #64]
  b consumeSign
positiveValue:
  cmp x1, #43
  b.ne valueDigit
consumeSign:
  mov x2, #1
  ldrb w1, [x25, #1]
valueDigit:
  mov x7, #65533
  mov x3, #63600
  -- A radix overflow must still report the current BASIC line.
  cmp x1, #38
  b.eq valueRadix
  mov x12, #0
  cmp x1, #46
  b.eq decimalStart
  sub x0, x1, #48
  cmp x0, #10
  b.cc decimalStart
valueZero:
  mov x15, #2
  mov x17, #0
  mov x23, #0
  mov x14, #0
  b valDone
valueRadix:
  -- X2 is nonzero if the decimal sign was already consumed.
  cbnz x2, valueZero
  mov x15, #2
  mov x17, #0
  mov x14, #0
  mov x23, #0
  mov x8, #8
  add x2, x2, #1
  ldrb w0, [x25, x2]
  orr x0, x0, #32
  cmp x0, #111
  b.eq valueSkip
  cmp x0, #104
  b.ne valueBased
  mov x8, #16
valueSkip:
  add x2, x2, #1
valueBased:
  ldrb w0, [x25, x2]
  sub x19, x0, #48
  cmp x19, #10
  b.cc valueAccumulate
  orr x0, x0, #32
  sub x19, x0, #97
  cmp x19, #6
  b.cs basedValueDone
  add x19, x19, #10
valueAccumulate:
  cmp x19, x8
  b.cs basedValueDone
  madd x17, x17, x8, x19
  lsr x0, x17, #16
  cbnz x0, overflow
  b valueSkip
basedValueDone:
  tst x17, #32768
  b.eq valDone
  mov x0, #65536
  sub x17, x0, x17
  mov x23, #1
valDone:
  ldp x1, x4, [sp, #40]
  ldr x12, [sp, #56]
  ldr x0, [sp, #64]
  cbz x0, functionDone
  cbz x17, functionDone
  eor x23, x23, #1
  b functionDone⸩

end GWBasic.AArch64.Interpreter
