module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Keywords

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- Skip empty separators and dispatch the current token in X1. -/
def dispatchFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
statement:⸩ ++ (if extended then ⸨prog|
  str xzr, [x26, #408]⸩ else []) ++ ⸨prog|
  cmp x1, #0
  b.eq endLine
  cmp x1, #39
  b.eq endLine
  cmp x1, #58
  b.ne dispatchToken
  add x4, x4, #1
statementSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne statement
  add x4, x4, #1
  b statementSpace
dispatchToken:⸩ ++ dispatchKeywords

def dispatch := dispatchFor false

/-- Advance to the next statement or stored line. Each statement polls once. -/
def nextStatement : Kraken.AArch64.Program := ⸨prog|
  cmp x1, #65
  b.cc syntax
  cmp x1, #91
  b.cc assign
  b syntax
afterStatement:
  cmp x1, #0
  b.eq endLine
  cmp x1, #39
  b.eq nextStatement
  cmp x1, #58
  b.ne syntax
skipSeparator:
  add x4, x4, #1
separatorSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne afterSeparator
  add x4, x4, #1
  b separatorSpace
afterSeparator:
  cmp x1, #58
  b.eq skipSeparator
  cmp x1, #0
  b.eq endLine
nextStatement:
  bl device_tick
  b statement
endLine:
  cmp x24, #0
  b.eq ok
skipTail:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  add x4, x4, #1
  cmp x1, #28
  b.ne skipSingle
  add x4, x4, #2
  b skipTail
skipSingle:
  cmp x1, #29
  b.ne skipDouble
  add x4, x4, #4
  b skipTail
skipDouble:
  cmp x1, #31
  b.ne skipOther
  add x4, x4, #8
  b skipTail
skipOther:
  cmp x1, #0
  b.ne skipTail
  mov x10, x4
beginLine:
  cmp x10, x11
  b.cs ok
  add x27, x25, w10, uxth
  ldrb w5, [x27]
  add x20, x10, #1
  add x27, x25, w20, uxth
  ldrb w20, [x27]
  add x5, x5, x20, lsl #8
enterRecord:
  mov x12, x5
  movz x24, #1
restartLine:
  add x4, x10, #2
storedSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne nextStatement
  add x4, x4, #1
  b storedSpace⸩

/-- RUN clears variables after checking its argument. GOTO preserves them. -/
def runCommandFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
run:
  add x4, x4, #1
runSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne runArgument
  add x4, x4, #1
  b runSpace
runArgument:
  cmp x1, #0
  b.eq runAll
  cmp x1, #39
  b.eq runAll
  cmp x1, #58
  b.eq runAll⸩ ++ (if extended then [] else ⸨prog|
  cmp x1, #34
  b.eq fileError⸩) ++ ⸨prog|
  cmp x1, #46
  b.eq syntax
  cmp x1, #48
  b.cc runType
  cmp x1, #58
  b.cc runFrom
runType:
  bl atom⸩ ++ (if extended then ⸨prog|
  bl stringPointer
  ldrb w0, [x17]
  cbz x0, badFileNumber
  b fileError⸩ else ⸨prog| b typeMismatch ⸩) ++ ⸨prog|
runFrom:
  bl readLineNumber
  bl clearRun
  b seekLine
runAll:
  bl clearRun
  movz x10, #1024
  b beginLine
goto:
  add x4, x4, #1
gotoSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne gotoArgument
  add x4, x4, #1
  b gotoSpace
gotoArgument:
  cmp x1, #48
  b.cc syntax
  cmp x1, #58
  b.cs syntax
  bl readLineNumber⸩

def runCommand := runCommandFor false

/-- Re-enter a self-loop at its current record. Otherwise search for the
first record numbered at least X7. LIST, EDIT and insertion use this
same search. It returns the record address in X10 and its number in X5. -/
def seekLine : Kraken.AArch64.Program := ⸨prog|
seekLine:
  cmp x24, #1
  b.ne seekTarget
  cmp x17, x12
  b.eq restartLine
seekTarget:
  mov x7, x17
  bl findLine
  cmp x7, x5
  b.ne undefinedLine
  b enterRecord
findLine:
  movz x10, #1024
seekRecord:
  cmp x10, x11
  b.cs noRecord
  add x27, x25, w10, uxth
  ldrb w5, [x27]
  add x20, x10, #1
  add x27, x25, w20, uxth
  ldrb w20, [x27]
  add x5, x5, x20, lsl #8
  cmp x5, x7
  b.cs foundRecord
  add x10, x10, #2
seekNext:
  add x27, x25, w10, uxth
  ldrb w20, [x27]
  add x10, x10, #1
  cmp x20, #28
  b.ne seekSingle
  add x10, x10, #2
  b seekNext
seekSingle:
  cmp x20, #29
  b.ne seekDouble
  add x10, x10, #4
  b seekNext
seekDouble:
  cmp x20, #31
  b.ne seekOther
  add x10, x10, #8
  b seekNext
seekOther:
  cmp x20, #0
  b.ne seekNext
  b seekRecord
noRecord:
  movz x5, #65535
foundRecord:
  ret⸩

/-- Text mode CLS and DATA fields. -/
def screenAndDataFor (extended : Bool) : Kraken.AArch64.Program := ⸨prog|
cls:
  add x4, x4, #1
clsSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne clsArgument
  add x4, x4, #1
  b clsSpace
clsArgument:
  cmp x1, #0
  b.eq clearText
  cmp x1, #39
  b.eq clearText
  cmp x1, #58
  b.eq clearText⸩ ++ (if extended then ⸨prog|
  cmp x1, #44
  b.ne clsValue
  bl nextChar
  b clearText
clsValue:
  bl atom
  cmp x15, #1
  b.eq typeMismatch⸩ else ⸨prog|
  bl atom
  cmp x1, #0
  b.eq clsMode
  cmp x1, #39
  b.eq clsMode
  cmp x1, #58
  b.eq clsMode
  b syntax⸩) ++ ⸨prog|
clsMode:
  movz x8, #2
  bl convert
  bl checkValue
  cmp x23, #0
  b.ne illegal
  cmp x17, #3
  b.cs illegal⸩ ++ (if extended then ⸨prog|
  cbz x1, clsApply
  cmp x1, #39
  b.eq clsApply
  cmp x1, #58
  b.eq clsApply
  cmp x1, #44
  b.ne illegal
  bl nextChar
clsApply:⸩ else []) ++ ⸨prog|
  cmp x17, #1
  b.eq afterStatement
clearText:⸩ ++ (if extended then ⸨prog| b clearPage ⸩ else []) ++ ⸨prog|
  bl device_clear
  movz x13, #0
  b afterStatement
data:
  add x4, x4, #1
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #0
  b.eq endLine
  cmp x1, #58
  b.eq afterStatement
  cmp x1, #34
  b.ne data
dataString:
  add x4, x4, #1
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #0
  b.eq endLine
  cmp x1, #34
  b.ne dataString
  b data⸩

def screenAndData := screenAndDataFor false

/-- END returns to the prompt, STOP reports a break and SYSTEM closes the session. -/
def exits : Kraken.AArch64.Program := ⸨prog|
end:
  add x4, x4, #1
endSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne endArgument
  add x4, x4, #1
  b endSpace
endArgument:
  cmp x1, #0
  b.eq ok
  cmp x1, #39
  b.eq ok
  cmp x1, #58
  b.eq ok
  b syntax
stop:
  add x4, x4, #1
stopSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne stopArgument
  add x4, x4, #1
  b stopSpace
stopArgument:
  cmp x1, #0
  b.eq break
  cmp x1, #39
  b.eq break
  cmp x1, #58
  b.eq break
  b syntax
system:
  add x4, x4, #1
systemSpace:
  add x27, x25, w4, uxth
  ldrb w1, [x27]
  cmp x1, #32
  b.ne systemArgument
  add x4, x4, #1
  b systemSpace
systemArgument:
  cmp x1, #0
  b.eq exitSystem
  cmp x1, #39
  b.eq exitSystem
  cmp x1, #58
  b.eq exitSystem
  b syntax
exitSystem:
  bl device_close⸩

end GWBasic.AArch64.Interpreter
