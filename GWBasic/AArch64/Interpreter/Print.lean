module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Measure the unsigned magnitude in X16. Write its digits through device_put. -/
def printDigits : Kraken.AArch64.Program := ⸨prog|
startLine:
  cmp x13, #0
  b.ne newline
  ret
newline:
  mov x28, x30
  movz x0, #13
  bl device_put
  movz x0, #10
  bl device_put
  movz x13, #0
  ret x28
measure:
  movz x6, #1
  movz x21, #1
  movz x0, #10
  udiv x20, x16, x0
power:
  cmp x20, x21
  b.cc measured
  mul x21, x21, x0
  add x6, x6, #1
  b power
measured:
  ret
unsigned:
  mov x28, x30
  bl measure
  b writeDigit
digits:
  mov x28, x30
writeDigit:
  udiv x22, x16, x21
  msub x16, x22, x21, x16
  add x0, x22, #48
  bl device_put
  movz x0, #10
  udiv x21, x21, x0
  cmp x21, #0
  b.ne writeDigit
  ret x28⸩

/-- Reserve X6 columns, wrapping at the right margin of the 80-column display. -/
def beginItemFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
beginItem:⸩ ++ (if extended then ⸨prog| b reserveItem ⸩ else []) ++ ⸨prog|
  mov x28, x30
  cmp x6, #0
  b.eq itemReady
  cmp x13, #80
  b.ne checkMargin
  movz x13, #0
checkMargin:
  cmp x13, #0
  b.eq reserveColumns
  add x20, x13, x6
  cmp x20, #81
  b.cc reserveColumns
  movz x0, #13
  bl device_put
  movz x0, #10
  bl device_put
  movz x13, #0
reserveColumns:
  add x13, x13, x6
wrap:
  cmp x13, #81
  b.cc itemReady
  sub x13, x13, #80
  b wrap
itemReady:
  ret x28⸩

def beginItem := beginItemFor false

/-- Dispatch PRINT items and signal single integer rows to the file device. -/
def printCommandFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
print:
  add x4, x4, #1
printSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne itemEnd
  add x4, x4, #1
  b printSpace
itemEnd:
printFirst:
  cmp x1, #0
  b.eq printEol
  cmp x1, #39
  b.eq printEol
  cmp x1, #58
  b.eq printEol
item:
  cmp x1, #59
  b.eq separator
  cmp x1, #44
  b.eq comma
  cmp x1, #34⸩ ++ (if extended then ⸨prog|
  cmp x1, #215
  b.eq usingCommand
  cmp x1, #210
  b.eq printSpaces
  bl atom
  cmp x15, #1
  b.eq printText⸩ else ⸨prog|
  b.eq printString
  bl atom⸩) ++ ⸨prog|
  cmp x15, #2
  b.eq measureInteger
  movz x7, #0
  bl format
  b checkIntegerRow
measureInteger:
  mov x16, x17
  bl measure
  movz x3, #1
checkIntegerRow:
  cmp x13, #0
  b.ne padding
  cmp x3, #0
  b.eq padding
  cmp x1, #0
  b.eq integerRow
  cmp x1, #39
  b.eq integerRow
  cmp x1, #58
  b.ne padding
integerRow:
  bl device_integer⸩

def printCommand := printCommandFor false

/-- Reserve the full number, including the sign and suffix cells. -/
def printNumber : Kraken.AArch64.Program := ⸨prog|
padding:
  add x6, x6, #2
  bl beginItem
  movz x0, #32
  cmp x23, #0
  b.eq writeSign
  movz x0, #45
writeSign:
  bl device_put
  cmp x15, #2
  b.eq integerPart
  bl putMagnitude
  b numberSpace
integerPart:
  bl digits
numberSpace:
  movz x0, #32
  bl device_put
  b itemEnd⸩

/-- Find the closing quote, reserve space and write the original bytes. -/
def printString : Kraken.AArch64.Program := ⸨prog|
printString:
  add x4, x4, #1
  mov x14, x4
stringByte:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #0
  b.eq stringEnd
  cmp x1, #34
  b.eq stringEnd
  add x4, x4, #1
  b stringByte
stringEnd:
  mov x15, x4
  sub x6, x15, x14
  bl beginItem
  b moreString
writeString:
  add x27, x25, w14, uxth
  ldrb w0, [x27]
  bl device_put
  add x14, x14, #1
moreString:
  cmp x14, x15
  b.cc writeString
  cmp x1, #34
  b.ne itemEnd
  add x4, x4, #1
stringSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne itemEnd
  add x4, x4, #1
  b stringSpace⸩

/-- Spaces advance to a 14-column zone. A final separator suppresses the newline. -/
def separatorsFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
comma:
  cmp x13, #56
  b.cs zoneNewline
  movz x0, #14
  udiv x19, x13, x0
  add x19, x19, #1
  movz x0, #14
  mul x19, x19, x0
  b zoneCheck
zoneSpace:
  movz x0, #32
  bl device_put
  add x13, x13, #1
zoneCheck:
  cmp x13, x19
  b.cc zoneSpace
  b separator
zoneNewline:
  bl newline
  b separator
separator:
  add x4, x4, #1
nextItemSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne nextItem
  add x4, x4, #1
  b nextItemSpace
nextItem:
  cmp x1, #0
  b.eq afterStatement
  cmp x1, #39
  b.eq afterStatement
  cmp x1, #58
  b.eq afterStatement
  b item
printEol:⸩ ++ (if extended then ⸨prog| b textEol ⸩ else []) ++ ⸨prog|
  cmp x13, #80
  b.ne endPrint
  movz x0, #13
  bl device_put
  movz x0, #10
  bl device_put
  movz x13, #0
endPrint:
  bl newline
  b afterStatement⸩

def separators := separatorsFor false

end GWBasic.AArch64.Interpreter
