module

import Kraken.AArch64.Parser
public import GWBasic.Session.AArch64.Command.Keywords

@[expose] public section

namespace GWBasic.Session.AArch64.Command

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Read a validated first digit and any remaining line-number digits.
X17 returns the value. X19 ends at the last digit, X4 at the first
non-space. The 6553 cutoff leaves any extra digits for the caller. -/
def readLineNumber : Kraken.AArch64.Program := ⸨prog|
readLineNumber:
  movz x17, #0
  movz x0, #10
  movz x20, #6553
lineDigit:
  madd x17, x17, x0, x1
  sub x17, x17, #48
  add x4, x4, #1
  mov x19, x4
lineSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne lineLimit
  add x4, x4, #1
  b lineSpace
lineLimit:
  cmp x17, x20
  b.cs lineNumberEnd
  sub x5, x1, #48
  cmp x5, #10
  b.cc lineDigit
lineNumberEnd:
  ret⸩

/-- Start a new input line. X7 holds its number or 65535 for a direct command. -/
def lineReader : Kraken.AArch64.Program := ⸨prog|
submit:
  cmp x11, #0
  b.ne resetInput
  movz x11, #1024
resetInput:
  movz x24, #0
  movz x13, #0
  movz x7, #65535
  movz x4, #0
skipInputSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne firstChar
  add x4, x4, #1
  b skipInputSpace
firstChar:
  cmp x1, #0
  b.eq accept
  cmp x1, #48
  b.cc directInput
  cmp x1, #58
  b.cs directInput
  bl readLineNumber
  cmp x1, #48
  b.cc lineNumberReady
  cmp x1, #58
  b.cc syntax
lineNumberReady:
  mov x7, x17
  mov x4, x19
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne directInput
  add x4, x4, #1⸩

/-- Scan from X2 into the staging page at X3. Quoted and comment text stays verbatim. -/
def scanner : Kraken.AArch64.Program := ⸨prog|
directInput:
  mov x2, x4
  movz x3, #256
scan:
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #0
  b.eq scanned
  cmp x1, #39
  b.eq literalTail
  cmp x1, #34
  b.eq quoted
  cmp x1, #38
  b.eq basedPrefix
  cmp x1, #46
  b.eq decimal
  cmp x1, #63
  b.ne foldCase
  movz x1, #145
foldCase:
  cmp x1, #97
  b.cc tryWord
  cmp x1, #123
  b.cs tryWord
  sub x1, x1, #32
tryWord:
  cmp x1, #65
  b.cc tryDecimal
  cmp x1, #91
  b.cc word
tryDecimal:
  cmp x1, #48
  b.cc copyChar
  cmp x1, #58
  b.cc decimal
copyChar:
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x2, x2, #1
  add x3, x3, #1
  b scan
quoted:
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x2, x2, #1
  add x3, x3, #1
inQuote:
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #0
  b.eq scanned
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x2, x2, #1
  add x3, x3, #1
  cmp x1, #34
  b.ne inQuote
  b scan
literalTail:
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #0
  b.eq scanned
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x2, x2, #1
  add x3, x3, #1
  b literalTail⸩

/-- A colon inside quoted DATA is literal. Normal words are folded to uppercase. -/
def fields : Kraken.AArch64.Program := ⸨prog|
dataFields:
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #0
  b.eq scanned
  cmp x1, #58
  b.eq scan
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x2, x2, #1
  add x3, x3, #1
  cmp x1, #34
  b.ne dataFields
quotedData:
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #0
  b.eq scanned
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x2, x2, #1
  add x3, x3, #1
  cmp x1, #34
  b.ne quotedData
  b dataFields
word:
  mov x14, x3
wordChar:
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x2, x2, #1
  add x3, x3, #1
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #97
  b.cc wordDigit
  cmp x1, #123
  b.cs wordDigit
  sub x1, x1, #32
wordDigit:
  cmp x1, #48
  b.cc wordSuffix
  cmp x1, #58
  b.cc wordChar
wordSuffix:
  cmp x1, #46
  b.eq wordChar
  cmp x1, #65
  b.cc matchKeyword
  cmp x1, #91
  b.cc wordChar
matchKeyword:
  sub x6, x3, x14⸩ ++ recognise

/-- GO TO accepts additional blanks before TO. Keep GO TO30 as a name. -/
def goTo : Kraken.AArch64.Program := ⸨prog|
  cmp x6, #2
  b.ne scan
  mov x20, x14
  add x27, x25, w20, uxth
  ldrb w1, [x27]
  cmp x1, #71
  b.ne scan
  add x20, x20, #1
  add x27, x25, w20, uxth
  ldrb w1, [x27]
  cmp x1, #79
  b.ne scan
  add x20, x20, #1
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne scan
  mov x20, x2
goSpaces:
  add x27, x25, w20, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne foldT
  add x20, x20, #1
  b goSpaces
foldT:
  cmp x1, #97
  b.cc expectT
  cmp x1, #123
  b.cs expectT
  sub x1, x1, #32
expectT:
  cmp x1, #84
  b.ne scan
  add x20, x20, #1
  add x27, x25, w20, uxth
  ldrb w1, [x27]
  cmp x1, #97
  b.cc expectO
  cmp x1, #123
  b.cs expectO
  sub x1, x1, #32
expectO:
  cmp x1, #79
  b.ne scan
  add x20, x20, #1
  sub x6, x20, x2
  cmp x6, #4
  b.cs wideGoto
  add x27, x25, w20, uxth
  ldrb w1, [x27]
  cmp x1, #97
  b.cc checkGotoDigit
  cmp x1, #123
  b.cs checkGotoDigit
  sub x1, x1, #32
checkGotoDigit:
  cmp x1, #48
  b.cc checkGotoSuffix
  cmp x1, #58
  b.cc scan
checkGotoSuffix:
  cmp x1, #46
  b.eq scan
  cmp x1, #65
  b.cc wideGoto
  cmp x1, #91
  b.cc scan
wideGoto:
  mov x2, x20
  movz x1, #137
  add x27, x25, w14, uxth
  strb w1, [x27]
  add x3, x14, #1
  b scan⸩

/-- Preserve the hexadecimal or octal marker and trim leading zeroes. -/
def radix : Kraken.AArch64.Program := ⸨prog|
basedPrefix:
  add x2, x2, #1
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #97
  b.cc octalPrefix
  cmp x1, #123
  b.cs octalPrefix
  sub x1, x1, #32
octalPrefix:
  movz x8, #11
  cmp x1, #79
  b.ne hexPrefix
  add x2, x2, #1
hexPrefix:
  cmp x1, #72
  b.ne saveRadix
  movz x8, #12
  add x2, x2, #1
saveRadix:
  add x27, x25, w3, uxth
  strb w8, [x27]
  add x3, x3, #1
skipZeros:
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #48
  b.ne scan
  add x20, x2, #1
  add x27, x25, w20, uxth
  ldrb w1, [x27]
  cmp x1, #97
  b.cc checkNextDigit
  cmp x1, #123
  b.cs checkNextDigit
  sub x1, x1, #32
checkNextDigit:
  cmp x1, #48
  b.cc checkHexDigit
  cmp x1, #58
  b.cc skipZero
checkHexDigit:
  cmp x8, #12
  b.ne scan
  cmp x1, #65
  b.cc scan
  cmp x1, #71
  b.cs scan
skipZero:
  add x2, x2, #1
  b skipZeros⸩

/-- Decimal numbers ignore embedded blanks. Trim trailing fractional zeroes. -/
def decimal : Kraken.AArch64.Program := ⸨prog|
decimal:
  mov x14, x3
  cmp x1, #46
  b.eq leadingDot
decimalDigit:
  cmp x1, #48
  b.ne keepDigit
  cmp x14, x3
  b.eq skipDigit
keepDigit:
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x3, x3, #1
skipDigit:
  add x2, x2, #1
  mov x20, x2
decimalSpace:
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne decimalNext
  add x2, x2, #1
  b decimalSpace
decimalNext:
  cmp x1, #48
  b.cc decimalTail
  cmp x1, #58
  b.cc decimalDigit
decimalTail:
  cmp x1, #46
  b.eq decimalPoint
  mov x2, x20
  cmp x14, x3
  b.ne scan
  movz x1, #48
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x3, x3, #1
  b scan
leadingDot:
  add x20, x2, #1
  add x27, x25, w20, uxth
  ldrb w20, [x27]
  cmp x20, #48
  b.cc copyDot
  cmp x20, #58
  b.cc decimalPoint
copyDot:
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x2, x2, #1
  add x3, x3, #1
  b scan
decimalPoint:
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x2, x2, #1
  add x3, x3, #1
  mov x19, x3
  mov x15, x3
fractionDigits:
  mov x20, x2
fractionSpace:
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne fractionNext
  add x2, x2, #1
  b fractionSpace
fractionNext:
  cmp x1, #48
  b.cc trimFraction
  cmp x1, #58
  b.cs trimFraction
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x2, x2, #1
  add x3, x3, #1
  cmp x1, #48
  b.eq fractionAdvance
  mov x15, x3
fractionAdvance:
  b fractionDigits
trimFraction:
  mov x2, x20
  mov x3, x15
  cmp x3, x19
  b.ne scan
  sub x3, x3, #1
  cmp x14, x3
  b.ne singleMarker
  movz x1, #48
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x3, x3, #1
singleMarker:
  movz x1, #33
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x3, x3, #1
  b scan⸩

/-- Drop trailing spaces and terminate the token stream. Route edits to the store. -/
def finishScan : Kraken.AArch64.Program := ⸨prog|
scanned:
  cmp x3, #256
  b.eq trimmed
  sub x3, x3, #1
  add x27, x25, w3, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.eq scanned
  add x3, x3, #1
trimmed:
  movz x1, #0
  add x27, x25, w3, uxth
  strb w1, [x27]
  movz x4, #256
skipTokenSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne selectMode
  add x4, x4, #1
  b skipTokenSpace
selectMode:
  movz x0, #65535
  cmp x7, x0
  b.ne edit
  b statement⸩

end GWBasic.Session.AArch64.Command
