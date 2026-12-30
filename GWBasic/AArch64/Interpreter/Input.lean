module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Number

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-! INPUT suspends at the existing keyboard device. Offset 876
distinguishes an answer from a new BASIC command. The continuation
at 888 survives the native editor as well as the Kraken editor. -/
def submitLineFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
Lsubmit:
  b submitLine
Linterrupt:
  b break
submitLine:⸩ ++ (if extended then ⸨prog|
  mov x0, sp
  str x0, [x26, #400]
  ldrb w0, [x25, #876]
  cmp w0, #2
  b.eq lineAnswer⸩ else []) ++ ⸨prog|
  movz x0, #876
  add x27, x25, w0, uxth
  ldrb w0, [x27]
  cmp x0, #0
  b.ne answerLine⸩

def submitLine := submitLineFor false

def inputPrompt : Kraken.AArch64.Program := ⸨prog|
inputCmd:
  movz x8, #888
  bl saveCursor
  bl nextChar
  movz x3, #0
  movz x5, #0
  movz x6, #59
  cmp x1, #34
  b.ne inputTargets
  add x3, x4, #1
  mov x5, x3
promptEnd:
  add x27, x25, w5, uxth
  ldrb w0, [x27]
  cmp x0, #0
  b.eq syntax
  cmp x0, #34
  b.eq promptSuffix
  add x5, x5, #1
  b promptEnd
promptSuffix:
  mov x4, x5
  bl nextChar
  mov x6, x1
  cmp x1, #59
  b.eq promptNext
  cmp x1, #44
  b.ne syntax
promptNext:
  bl nextChar
inputTargets:
  movz x0, #896
  add x27, x25, w0, uxth
  strb w4, [x27]
  movz x0, #256
  udiv x20, x4, x0
  movz x0, #897
  add x27, x25, w0, uxth
  strb w20, [x27]
checkTarget:
  bl scalar
  cmp x1, #0
  b.eq emitPrompt
  cmp x1, #58
  b.eq emitPrompt
  cmp x1, #39
  b.eq emitPrompt
  cmp x1, #44
  b.ne syntax
  bl nextChar
  b checkTarget
emitPrompt:
  cmp x3, x5
  b.eq questionMark
  add x27, x25, w3, uxth
  ldrb w0, [x27]
  bl device_put
  add x3, x3, #1
  b emitPrompt
questionMark:
  cmp x6, #44
  b.eq waitForInput
  movz x0, #63
  bl device_put
  movz x0, #32
  bl device_put
waitForInput:
  movz x0, #876
  add x27, x25, w0, uxth
  movz x0, #1
  strb w0, [x27]
  b accept⸩

/-- Answers and direct commands occupy distinct buffers. At 63240
there is room for 255 nine-byte tokens and one zero terminator. -/
def answerLine : Kraken.AArch64.Program := ⸨prog|
answerLine:
  movz x0, #876
  add x27, x25, w0, uxth
  movz x0, #0
  strb w0, [x27]
  movz x13, #0
  movz x2, #0
  movz x3, #0
fieldStart:
  movz x6, #0
answerChar:
  add x27, x25, w2, uxth
  ldrb w1, [x27]
  add x2, x2, #1
  cmp x1, #0
  b.eq answerEnd
  cmp x1, #44
  b.eq fieldComma
  cmp x6, #2
  b.eq answerChar
  cmp x1, #32
  b.eq answerChar
  cmp x1, #37
  b.eq redoInput
  cmp x1, #35
  b.eq fieldSuffix
  cmp x1, #33
  b.eq fieldSuffix
  cmp x1, #46
  b.ne keepAnswer
  cmp x6, #1
  b.eq answerChar
  movz x6, #1
  b keepAnswer
fieldSuffix:
  movz x6, #2
keepAnswer:
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x3, x3, #1
  b answerChar
fieldComma:
  add x27, x25, w3, uxth
  strb w1, [x27]
  add x3, x3, #1
  b fieldStart
answerEnd:
  add x27, x25, w3, uxth
  strb w1, [x27]
  movz x2, #0
  movz x3, #63240
  movz x7, #65534
  b scanPlain⸩

/-- An oversized hexadecimal or octal INPUT field retries the row.
The same literal in a BASIC expression raises a fatal overflow. -/
def answerRadix : Kraken.AArch64.Program := ⸨prog|
inputRadix:
  movz x8, #8
  cmp x1, #12
  b.ne fieldDigit
  movz x8, #16
fieldDigit:
  bl nextChar
  cmp x1, #0
  b.eq basedEnd
  cmp x1, #44
  b.eq basedEnd
  sub x20, x1, #48
  cmp x20, #10
  b.cc fieldAccumulate
  sub x20, x1, #65
  cmp x20, #6
  b.cs redoInput
  add x20, x20, #10
fieldAccumulate:
  cmp x20, x8
  b.cs redoInput
  madd x17, x17, x8, x20
  movz x0, #65535
  cmp x0, x17
  b.cc redoInput
  b fieldDigit⸩

/-- X3 walks the list of variables and X4 the numeric fields. Validate
the entire row before starting a second pass that writes the slots. -/
def answerFields : Kraken.AArch64.Program := ⸨prog|
answerReady:
  add x27, x25, w3, uxth
  movz x0, #0
  strb w0, [x27]
  movz x8, #888
  bl restoreFrame
  movz x6, #63995
inputPass:
  movz x0, #896
  add x27, x25, w0, uxth
  ldrb w3, [x27]
  movz x0, #897
  add x27, x25, w0, uxth
  ldrb w0, [x27]
  add x3, x3, x0, lsl #8
  movz x4, #63240
inputField:
  mov x0, x4
  mov x4, x3
  mov x3, x0
  bl skipSpace
  bl scalar
  mov x2, x19
  mov x0, x4
  mov x4, x3
  mov x3, x0
  bl skipSpace
  movz x5, #0
  cmp x1, #43
  b.eq fieldSign
  cmp x1, #45
  b.ne fieldAtom
  movz x5, #1
fieldSign:
  bl nextChar
  cmp x1, #11
  b.eq redoInput
  cmp x1, #12
  b.eq redoInput
fieldAtom:
  movz x15, #2
  movz x14, #0
  movz x17, #0
  movz x23, #0
  cmp x1, #0
  b.eq inputMagnitude
  cmp x1, #44
  b.eq inputMagnitude
  cmp x1, #11
  b.eq inputRadix
  cmp x1, #12
  b.eq inputRadix
  cmp x1, #28
  b.eq loadNumber
  cmp x1, #29
  b.eq singleToken
  cmp x1, #31
  b.eq doubleToken
  cmp x1, #46
  b.eq barePoint
  b redoInput
inputMagnitude:
  cmp x5, #0
  b.eq inputValue
  movz x5, #0
  b negate
inputValue:
  movz x0, #63995
  cmp x6, x0
  b.eq fieldEnd
  bl counterWidth⸩ ++ convertValue "writeField" ++ ⸨prog|
writeField:
  mov x19, x2
  bl writePacked
fieldEnd:
  add x27, x25, w3, uxth
  ldrb w0, [x27]
  cmp x0, #44
  b.ne lastField
  cmp x1, #44
  b.ne redoInput
  add x3, x3, #1
  add x4, x4, #1
  b inputField
lastField:
  cmp x1, #0
  b.ne redoInput
  movz x0, #63996
  cmp x6, x0
  b.eq inputDone
  mov x6, x0
  b inputPass
inputDone:
  mov x4, x3
  bl readToken
  b afterStatement
redoInput:⸩ ++ text "?Redo from start\r\n" ++ ⸨prog|
  movz x8, #888
  bl restoreFrame
  b inputCmd⸩

end GWBasic.AArch64.Interpreter
