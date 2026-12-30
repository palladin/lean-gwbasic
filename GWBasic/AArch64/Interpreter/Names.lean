module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

/-! The variable table grows down from the end of the program area.
A record contains a link, element type, rank, two extents and up to 40
name bytes. The data follows at offset 56. Zero is the empty table.
Single-letter numbers continue to use their original fixed slots. -/

def subscripts : Kraken.AArch64.Program := ⸨prog|
argument:
  mov x28, x30
  strb wzr, [x25, x6]
  add x6, x6, #1
  mov x23, #0
  mov x17, #0
  mov x15, #2
  mov x14, #0
  b unary
asInteger:
  cmp x15, #1
  b.eq typeMismatch
  mov x8, #2
  sub sp, sp, #16
  str x30, [sp]
  bl convert
  ldr x30, [sp]
  add sp, sp, #16
  b checkValue
positiveIndex:
  sub sp, sp, #16
  str x30, [sp]
  bl argument
  bl asInteger
  cbnz x23, illegal
  ldr x30, [sp]
  add sp, sp, #16
  ret
byteArgument:
  sub sp, sp, #16
  str x30, [sp]
  bl argument
  bl asByte
  ldr x30, [sp]
  add sp, sp, #16
  ret
asByte:
  sub sp, sp, #16
  str x30, [sp]
  bl asInteger
  cbnz x23, illegal
  cmp x17, #256
  b.cs illegal
  ldr x30, [sp]
  add sp, sp, #16
  ret⸩

def names : Kraken.AArch64.Program := ⸨prog|
named:
  mov x3, #0
lookup:
  sub sp, sp, #96
  stp x28, x30, [sp]
  stp x2, x6, [sp, #16]
  stp x4, x3, [sp, #32]
  stp xzr, xzr, [sp, #64]
  sub x0, x1, #65
  cmp x0, #26
  b.cs syntax
  add x19, x25, #912
  ldrb w15, [x19, x0]
  cbnz x15, nextLetter
  mov x15, #4
nextLetter:
  bl skipToken
  sub x0, x1, #65
  cmp x0, #26
  b.cc nextLetter
  sub x0, x1, #48
  cmp x0, #10
  b.cc nextLetter
  cmp x1, #46
  b.eq nextLetter
  ldr x20, [sp, #32]
  sub x20, x4, x20
  cmp x20, #40
  b.ls nameSuffix
  mov x20, #40
nameSuffix:
  str x20, [sp, #48]
  cmp x1, #36
  b.ne nameInteger
  mov x15, #1
  b eatSuffix
nameInteger:
  cmp x1, #37
  b.ne nameDouble
  mov x15, #2
  b eatSuffix
nameDouble:
  cmp x1, #35
  b.ne nameSingle
  mov x15, #8
  b eatSuffix
nameSingle:
  cmp x1, #33
  b.ne skipNameSpace
  mov x15, #4
eatSuffix:
  add x4, x4, #1
skipNameSpace:
  bl skipSpace
  str x15, [sp, #56]
  mov x7, #0
  cmp x1, #40
  b.eq indexedName
  cbnz x3, syntax
  cmp x20, #1
  b.ne selectName
  cmp x15, #1
  b.eq selectName
  ldr x20, [sp, #32]
  ldrb w20, [x25, x20]
  sub x20, x20, #65
  mov x19, #512
  cmp x15, #2
  b.eq fixedSlot
  mov x19, #564
  cmp x15, #4
  b.eq fixedSlot
  mov x19, #668
fixedSlot:
  madd x19, x20, x15, x19
  b nameResolved
indexedName:
  bl nextChar
  bl positiveIndex
  str x17, [sp, #64]
  mov x7, #1
  cmp x1, #44
  b.ne nameClosing
  bl nextChar
  bl positiveIndex
  str x17, [sp, #72]
  mov x7, #2
nameClosing:
  cmp x1, #41
  b.ne syntax
  bl nextChar
selectName:
  ldp x5, x3, [sp, #32]
  add x5, x25, x5
  ldp x8, x15, [sp, #48]
  ldr x19, [x26, #416]
matchSymbol:
  cbz x19, makeSymbol
  add x27, x25, x19
  ldrb w0, [x27, #2]
  cmp x0, x15
  b.ne followingName
  ldrb w0, [x27, #3]
  cbz x0, matchScalar
  cbz x7, followingName
  b matchName
matchScalar:
  cbnz x7, followingName
matchName:
  ldrb w0, [x27, #4]
  cmp x0, x8
  b.ne followingName
  add x14, x27, #10
  mov x16, #0
compareLetter:
  ldrb w20, [x5, x16]
  ldrb w21, [x14, x16]
  cmp w20, w21
  b.ne followingName
  add x16, x16, #1
  cmp x16, x8
  b.cc compareLetter
  cbnz x3, duplicateName
  ldrb w0, [x27, #3]
  cmp x0, x7
  b.ne badSubscript
  add x19, x19, #56
  cbz x7, nameResolved
  ldrh w20, [x27, #6]
  ldrh w21, [x27, #8]
  ldp x16, x17, [sp, #64]
  cmp x16, x20
  b.cs badSubscript
  cmp x17, x21
  b.cs badSubscript
  madd x16, x17, x20, x16
  cmp x15, #1
  b.eq indexString
  madd x19, x16, x15, x19
  b nameResolved
indexString:
  add x19, x19, x16, lsl #8
  b nameResolved
followingName:
  ldrh w19, [x27]
  b matchSymbol⸩

def allocate : Kraken.AArch64.Program := ⸨prog|
makeSymbol:
  cbz x7, sizeSymbol
  cbz x3, badSubscript
sizeSymbol:
  ldp x20, x21, [sp, #64]
  add x20, x20, #1
  add x21, x21, #1
  mul x16, x20, x21
  mov x22, x15
  cmp x15, #1
  b.ne cellSize
  mov x22, #256
cellSize:
  mov x19, #56
  madd x16, x16, x22, x19
  ldr x22, [x26, #416]
  mov x19, x22
  cbnz x19, haveTop
  mov x19, #61324
haveTop:
  sub x0, x19, x11
  cmp x0, x16
  b.cc memoryError
  sub x19, x19, x16
  str x19, [x26, #416]
  add x27, x25, x19
  strh w22, [x27]
  strb w15, [x27, #2]
  strb w7, [x27, #3]
  strb w8, [x27, #4]
  strh w20, [x27, #6]
  strh w21, [x27, #8]
  add x14, x27, #10
  mov x3, #0
saveLetter:
  ldrb w0, [x5, x3]
  strb w0, [x14, x3]
  add x3, x3, #1
  cmp x3, x8
  b.cc saveLetter
  add x19, x19, #56
zeroCell:
  sub x16, x16, #1
  strb wzr, [x27, x16]
  cmp x16, #56
  b.ne zeroCell
nameResolved:
  ldp x28, x30, [sp]
  ldp x2, x6, [sp, #16]
  add sp, sp, #96
  ret

dimension:
  bl nextChar
  mov x3, #1
  mov x6, #64000
  bl lookup
  cmp x1, #44
  b.eq dimension
  b afterStatement
defineDouble:
  bl nextChar
  sub x3, x1, #65
  cmp x3, #26
  b.cs syntax
  bl nextChar
  mov x5, x3
  cmp x1, #45
  b.ne defRange
  bl nextChar
  sub x5, x1, #65
  cmp x5, #26
  b.cs syntax
  cmp x5, x3
  b.cc syntax
  bl nextChar
defRange:
  add x19, x25, #912
  mov x0, #8
defLetter:
  strb w0, [x19, x3]
  add x3, x3, #1
  cmp x5, x3
  b.cs defLetter
  cmp x1, #44
  b.eq defineDouble
  b afterStatement⸩

def storeName : Kraken.AArch64.Program := ⸨prog|
storeNamed:
  mov x6, #64000
  bl named
  cmp x1, #61
  b.ne syntax
  sub sp, sp, #16
  stp x19, x15, [sp]
  bl nextChar
  bl atom
  ldp x2, x8, [sp]
  add sp, sp, #16
  cbz x1, writeName
  cmp x1, #39
  b.eq writeName
  cmp x1, #58
  b.ne syntax
writeName:
  cmp x8, #1
  b.eq storeString
  cmp x15, #1
  b.eq typeMismatch
  b assignConvert
storeString:
  cmp x15, #1
  b.ne typeMismatch
  bl stringPointer
  add x19, x25, x2
  ldrb w20, [x17]
copyText:
  ldrb w0, [x17, x20]
  strb w0, [x19, x20]
  cbz x20, afterStatement
  sub x20, x20, #1
  b copyText⸩

end GWBasic.AArch64.Interpreter
