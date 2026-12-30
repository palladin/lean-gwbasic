module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- A% starts at 512, A! at 564, A# at 668. The bare name selects
the same slot as !. X19 returns the address and X15 the width. -/
def scalar : Kraken.AArch64.Program := ⸨prog|
scalar:
  cmp x1, #65
  b.cc syntax
  cmp x1, #91
  b.cs syntax
  sub x19, x1, #65
  add x4, x4, #1
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #37
  b.eq integerSlot
  cmp x1, #35
  b.eq doubleSlot
  movz x15, #4
  movz x20, #564
  add x19, x20, x19, lsl #2
  cmp x1, #33
  b.eq nextChar
  b skipSpace
integerSlot:
  movz x15, #2
  movz x20, #512
  add x19, x20, x19, lsl #1
  b nextChar
doubleSlot:
  movz x15, #8
  movz x20, #668
  add x19, x20, x19, lsl #3
nextChar:
  add x4, x4, #1
skipSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.eq nextChar
  ret⸩

/-- X8 selects the destination width. Tail calls preserve the caller's
link. Conversion and range checking precede every store. -/
def conversion : Kraken.AArch64.Program := ⸨prog|
convert:
  cmp x8, x15
  b.eq converted
  cmp x8, #2
  b.eq toInteger
  cmp x15, #2
  b.eq promoteInteger
  mov x15, x8
  movz x20, #0
  cmp x8, #4
  b.eq narrowSingle
  add x17, x20, x17, lsl #32
  ret
narrowSingle:
  movz x0, #1
  add x20, x20, x0, lsl #32
  udiv x17, x17, x20
  b roundStorage
promoteInteger:
  mov x15, x8
  movz x21, #0
  b normalise
toInteger:
  cmp x14, #128
  b.cc integerZero
  cmp x14, #145
  b.cs overflow
  movz x20, #191
  cmp x15, #8
  b.eq integerShift
  movz x20, #159
integerShift:
  movz x15, #2
  b nearestShift
integerZero:
  movz x15, #2
  movz x17, #0
  movz x23, #0
converted:
  ret
checkValue:
  cmp x15, #2
  b.ne checkZero
  movz x0, #32768
  add x0, x0, x23
  cmp x17, x0
  b.cs overflow
  movz x14, #0
checkZero:
  cmp x17, #0
  b.ne converted
  movz x23, #0
  ret⸩

/-- A carry while narrowing to single warns and saturates. Splice this
at the two conversion sites so the device calls leave X28 intact. -/
def convertValue (done : String) : Kraken.AArch64.Program := ⸨prog|
  bl convert
  bl checkValue
  cmp x14, #256
  b.cc ❰done❱⸩ ++ text "Overflow\r\n" ++ ⸨prog|
  movz x13, #0
  movz x14, #255
  movz x0, #1
  movz x17, #0
  add x17, x17, x0, lsl #32
  sub x17, x17, #256⸩

/-- Read one expression. The operator stack starting at 64000 holds
a byte per pending sign, opening parenthesis or conversion. Unwinding
from the inside preserves the order of negation and rounding. -/
def atomWith (functions : Kraken.AArch64.Program) (extended : Bool := false) : Kraken.AArch64.Program := ⸨prog|
atom:
  mov x28, x30
  movz x6, #64000
  movz x23, #0
  movz x17, #0
  movz x15, #2
  movz x14, #0
unary:
  cmp x1, #0
  b.eq missing
  cmp x1, #39
  b.eq missing
  cmp x1, #58
  b.eq missing
  -- Even a positive sign groups a following power in the text dialect.
  cmp x1, #43
  b.eq ❰if extended then "pushOperator" else "unaryNext"❱
  cmp x1, #45
  b.eq pushOperator
  cmp x1, #40
  b.eq pushOperator
  movz x8, #2
  cmp x1, #216
  b.eq conversionCall
  movz x8, #4
  cmp x1, #217
  b.eq conversionCall
  movz x8, #8
  cmp x1, #218
  b.ne primary
conversionCall:
  bl nextChar
  cmp x1, #40
  b.ne syntax
  mov x1, x8
pushOperator:
  add x27, x25, w6, uxth
  strb w1, [x27]
  add x6, x6, #1
unaryNext:
  bl nextChar
  b unary
primary:⸩ ++ functions ++ ⸨prog|
numericPrimary:
  cmp x1, #11
  b.eq based
  cmp x1, #12
  b.eq based
  cmp x1, #28
  b.eq loadNumber
  cmp x1, #29
  b.eq singleToken
  cmp x1, #31
  b.eq doubleToken
  cmp x1, #34
  b.eq typeMismatch
  cmp x1, #46
  b.eq barePoint
  cmp x1, #48
  b.cc variable
  cmp x1, #58
  b.cc integerDigit
variable:
  bl scalar
  bl readPacked
  b atomEnd
barePoint:
  movz x15, #4
  bl nextChar
  b atomEnd
singleToken:
  movz x15, #4
  b loadNumber
doubleToken:
  movz x15, #8
loadNumber:
  add x19, x4, #1
  bl readPacked
  mov x4, x19
  bl skipSpace
  b atomEnd
integerDigit:
  movz x0, #10
  madd x17, x17, x0, x1
  sub x17, x17, #48
  movz x0, #32768
  cmp x17, x0
  b.cs overflow
  bl nextChar
  cmp x1, #48
  b.cc atomEnd
  cmp x1, #58
  b.cc integerDigit
  b atomEnd⸩

def atom := atomWith []

/-- In a text expression, whitespace ends the number. Skip it before
returning to the operator parser. The scalar reader accepts spaced digits. -/
def basedBlank (extended : Bool) (loop : String) : Kraken.AArch64.Program :=
  if extended then ⸨prog|
    bl skipSpace
    b basedEnd⸩
  else ⸨prog|
    add x4, x4, #1
    b ❰loop❱⸩

/-- Interpret hex and octal literals as signed 16-bit integers. -/
def basedFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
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
  b.ne basedDigit⸩ ++ basedBlank extended "prefixSpace" ++ ⸨prog|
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
  b.ne basedDigit⸩ ++ basedBlank extended "basedSpace" ++ ⸨prog|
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

def popWith (argument : Kraken.AArch64.Program) : Kraken.AArch64.Program := ⸨prog|
popOperator:
  movz x0, #64000
  cmp x6, x0
  b.eq returnNumber
  sub x6, x6, #1
  add x27, x25, w6, uxth
  ldrb w8, [x27]⸩ ++ argument ++ ⸨prog|
  cmp x8, #45
  b.eq negate
  cmp x1, #41
  b.ne syntax
  bl nextChar
  cmp x8, #40
  b.eq atomEnd⸩ ++ convertValue "atomEnd" ++ ⸨prog|
  b atomEnd
negate:
  cmp x17, #0
  b.eq atomEnd
  movz x0, #1
  sub x23, x0, x23
  cmp x15, #2
  b.ne atomEnd
  movz x0, #32768
  cmp x17, x0
  b.ne atomEnd
  movz x8, #4
  bl convert
  b atomEnd
returnNumber:
  ret x28⸩

def popOperator := popWith []

/-- X2 holds the destination across evaluation. A failing conversion
reaches the diagnostic without modifying any scalar byte. -/
def assignmentWith (destination : Kraken.AArch64.Program) : Kraken.AArch64.Program := ⸨prog|
let:
  bl nextChar
assign:⸩ ++ destination ++ ⸨prog|
  bl scalar
  mov x2, x19
  cmp x1, #61
  b.ne syntax
  bl nextChar
  bl atom
  cmp x1, #0
  b.eq storeValue
  cmp x1, #39
  b.eq storeValue
  cmp x1, #58
  b.ne syntax
storeValue:
  movz x8, #2
  cmp x2, #564
  b.cc assignConvert
  movz x8, #4
  cmp x2, #668
  b.cc assignConvert
  movz x8, #8
assignConvert:⸩ ++ convertValue "storePacked" ++ ⸨prog|
storePacked:
  mov x19, x2
  bl writePacked
  b afterStatement⸩

def assignment := assignmentWith []

/-- Clear all three scalar banks on RUN, NEW and successful edits. -/
def clearWith (reset : Kraken.AArch64.Program) : Kraken.AArch64.Program := ⸨prog|
clearVariables:⸩ ++ reset ++ ⸨prog|
  movz x20, #512
  movz x19, #0
zeroScalar:
  add x27, x25, w20, uxth
  strb w19, [x27]
  add x20, x20, #1
  cmp x20, #876
  b.cc zeroScalar
  ret⸩


def clearVariables := clearWith []

end GWBasic.AArch64.Interpreter
