module

import Kraken.AArch64.Parser
public import GWBasic.AArch64.Interpreter.Scanner
public import GWBasic.AArch64.Interpreter.Control
public import GWBasic.AArch64.Interpreter.Store
public import GWBasic.AArch64.Interpreter.Print
public import GWBasic.AArch64.Interpreter.Number
public import GWBasic.AArch64.Interpreter.Addition
public import GWBasic.AArch64.Interpreter.Multiplication
public import GWBasic.AArch64.Interpreter.MBF
public import GWBasic.AArch64.Interpreter.Literal
public import GWBasic.AArch64.Interpreter.Format
public import GWBasic.AArch64.Interpreter.Operators
public import GWBasic.AArch64.Interpreter.Branches
public import GWBasic.AArch64.Interpreter.Loops
public import GWBasic.AArch64.Interpreter.Input

@[expose] public section

namespace GWBasic.AArch64.Interpreter

open Kraken.AArch64 Kraken.AArch64.Parser

/-!
The interpreter is ordinary AArch64. X25 points to the 64 KiB workspace.
Each byte address in X27 uses UXTH to wrap the offset at 16 bits.
X0 is an immediate scratch register and the output byte, X1 the token and X4 the source cursor.
X9 and X11 hold the current line and end of program across submissions.
X10 is the record pointer, X12 the active line and X13 the print column.
X24 distinguishes direct, stored, correction and EDIT modes.
X26 is reserved for native device state. X28 saves X30 in routines that make nested calls.
-/

structure Devices where
  put : Directive
  clear : Directive
  tick : Directive
  listing : Directive
  edit : Directive
  prompt : Directive
  diagnostic : Directive
  integer : Directive
  accept : Directive
  close : Directive
  inkey : Directive

def report (label message : String) : Kraken.AArch64.Program :=
  ⸨prog|
  ❰label❱:
    bl startLine
    bl device_diagnostic⸩ ++ text message ++ ⸨prog| b location ⸩

def diagnosticsFor (extended : Bool) : Kraken.AArch64.Program :=
  ⸨prog|
  syntax:
    bl startLine
    bl device_diagnostic⸩ ++ text "Syntax error" ++ ⸨prog|
    cmp x24, #1
    b.ne location
    movz x24, #2
    b location⸩ ++
  report "missing" "Missing operand" ++
  report "undefinedLine" "Undefined line number" ++
  report "illegal" "Illegal function call" ++
  report "typeMismatch" "Type mismatch" ++
  report "memoryError" "Out of memory" ++
  report "overflow" "Overflow" ++
  report "break" "Break" ++
  report "fileError" "File not found" ++
  ⸨prog|
  location:
    cmp x24, #0
    b.eq endMessage⸩ ++ text " in " ++ ⸨prog|
    mov x16, x12
    bl unsigned
  endMessage:
    bl newline
  ok:⸩ ++ (if extended then ⸨prog|
    ldr x0, [x26, #400]
    mov sp, x0⸩ else []) ++ ⸨prog|
    bl startLine
    bl device_prompt⸩ ++ text "Ok\r\n" ++ ⸨prog|
    cmp x24, #2
    b.ne accept
    movz x24, #0
    mov x7, x12
    b editLine
  accept:
    bl device_accept
    b submit⸩

def diagnostics := diagnosticsFor false

def deviceHandlers (devices : Devices) : Kraken.AArch64.Program :=
  ⸨prog|
  device_put:
    ❰devices.put❱
  device_clear:
    ❰devices.clear❱
  device_tick:
    ❰devices.tick❱
  device_listing:
    ❰devices.listing❱
  device_edit:
    ❰devices.edit❱
  device_prompt:
    ❰devices.prompt❱
  device_diagnostic:
    ❰devices.diagnostic❱
  device_integer:
    ❰devices.integer❱
  device_accept:
    ❰devices.accept❱
  device_close:
    ❰devices.close❱⸩

/-- Statement and expression hooks in the shared interpreter. Empty hooks
give the instruction profile covered by the universal simulation proof. -/
structure Language where
  extended : Bool := false
  words : List Keyword := []
  routines : Kraken.AArch64.Program := []

def Language.hook (lang : Language) (code : Kraken.AArch64.Program) :=
  if lang.extended then code else []

/-- Two entry vectors, one shared interpreter and the device labels.
Both builds execute the same BL instructions at every call site. -/
def mkInterpreter (devices : Devices) (lang : Language := {}) : Kraken.AArch64.Program :=
  let ext := lang.extended
  submitLineFor ext ++ resetStack ++ lineReader ++ scanner ++
  fields ++ recogniseFrom lang.words ++ goTo ++ radix ++
  decimal ++ exponentPart ++ floatTokenFor ext ++ finishScan ++
  readLineNumber ++ destinations ++
  dispatchFor ext ++ dispatchKeywordsFrom lang.words ++ nextStatement ++
  runCommandFor ext ++ seekLine ++ screenAndDataFor ext ++ exits ++
  editProgram ++ editCommand ++ listCommand ++ listRange ++ listProgram ++ listKeywordsFrom lang.words ++
  listTail ++ lang.hook ⸨prog|
  listName:
    add x27, x25, w4, uxth
    ldrb w1, [x27]
    cmp x1, #11
    b.eq listBody
    cmp x1, #12
    b.eq listBody
    b afterToken⸩ ++ newCommand ++
  printDigits ++ beginItemFor ext ++ printCommandFor ext ++ printNumber ++
  (if ext then [] else printString) ++ separatorsFor ext ++
  scalarIOFor ext ++ normalise ++ scaleDecimal ++ rounding ++
  formatScaleWith (lang.hook ⸨prog|
    cmp x7, #2
    b.eq usingRounded⸩) ++ formatDigits ++ formatScientific ++
  scalar ++ conversion ++ atomWith (lang.hook ⸨prog| b readPrimary ⸩) ext ++ basedFor ext ++
  operatorsFor ext ++ popWith (lang.hook ⸨prog|
    cbz x8, returnNumber
    cmp x8, #43
    b.eq atomEnd
    cmp x15, #1
    b.ne numericPop
    cmp x8, #45
    b.eq atomEnd
    cmp x1, #41
    b.ne syntax
    cmp x8, #40
    b.ne typeMismatch
  numericPop:⸩) ++
  sumReduce ++ lang.hook ⸨prog| b reduceTyped ⸩ ++ reduceOperatorFor ext ++ addInteger ++ addFloat ++ divideFloat ++
  sumFloatOp ++ addMantissas ++ addFinish ++ multiplyFloat ++ compareValues ++
  assignmentWith (lang.hook ⸨prog| b storeNamed ⸩) ++ clearRun ++ resetStack ++
  clearWith (lang.hook ⸨prog|
    str xzr, [x26, #416]
    str xzr, [x26, #440]
    add x27, x25, #912
    stp xzr, xzr, [x27]
    stp xzr, xzr, [x27, #16]⸩) ++
  skipToken ++ branchesFor ext ++ frames ++ subroutines ++
  forHeaderFor ext ++ matchNextFor ext ++ nextLoop ++
  inputPrompt ++ answerLine ++ answerRadix ++ answerFields ++
  report "noSub" "RETURN without GOSUB" ++
  report "noNext" "FOR without NEXT" ++
  report "noFor" "NEXT without FOR" ++
  diagnosticsFor ext ++ lang.routines ++ deviceHandlers devices ++
  lang.hook ⸨prog| device_inkey: ❰devices.inkey❱ ⸩

def markers : Devices := {
  put := ⸨dir| ret ⸩
  clear := ⸨dir| ret ⸩
  tick := ⸨dir| ret ⸩
  listing := ⸨dir| ret ⸩
  edit := ⸨dir| ret ⸩
  prompt := ⸨dir| ret ⸩
  diagnostic := ⸨dir| ret ⸩
  integer := ⸨dir| ret ⸩
  accept := ⸨dir| ret ⸩
  close := ⸨dir| ret ⸩
  inkey := ⸨dir| ret ⸩
}

def nativeDevices : Devices := {
  put := ⸨dir| b host_put ⸩
  clear := ⸨dir| b host_clear ⸩
  tick := ⸨dir| b host_tick ⸩
  listing := ⸨dir| b host_listing ⸩
  edit := ⸨dir| b host_edit ⸩
  prompt := ⸨dir| b host_prompt ⸩
  diagnostic := ⸨dir| b host_diagnostic ⸩
  integer := ⸨dir| b host_integer ⸩
  accept := ⸨dir| b Laccept ⸩
  close := ⸨dir| b Lclose ⸩
  inkey := ⸨dir| b host_inkey ⸩
}

def code := mkInterpreter markers
def nativeCode := mkInterpreter nativeDevices

end GWBasic.AArch64.Interpreter
