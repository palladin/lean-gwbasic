module

import Kraken.AArch64.Parser
public import Kraken.AArch64.Semantics

/-! A single AArch64 interpreter for every encoded listing.
X19 points at the current record and X22 counts the records from there to the end.
X20 and X21 preserve the base and total count for each GOTO search. -/

@[expose] public section

namespace GWBasic.AArch64

open Kraken.AArch64 Kraken.AArch64.Parser

def code : Kraken.AArch64.Program := ⸨prog|
entry:
  cbz x22, halted
dispatch:
  ldr x9, [x19, #8]
  ldr x0, [x19, #16]
  cmp x9, #1
  b.eq do_print
  cmp x9, #2
  b.eq do_goto
  cmp x9, #3
  b.eq halted
  b bad_opcode
do_print:
  bl emit
  add x19, x19, #24
  sub x22, x22, #1
  b entry
do_goto:
  mov x19, x20
  mov x22, x21
search:
  cbz x22, missing
  ldr x10, [x19]
  cmp x10, x0
  b.eq dispatch
  add x19, x19, #24
  sub x22, x22, #1
  b search
emit:
  ret
halted:
  nop
missing:
  nop
bad_opcode:
  nop⸩

@[instance_reducible] def codeLayout : Kraken.WellFormedLayout code where
  start := 0x400
  instrSize _ := 4
  instrSize_pos _ := by decide
  alignSize _ := 0
  no_overflow := by decide
  unique_labels := by decide

def executable : Executable := codeLayout.toLayout.apply code

def dispatchPC := executable.labels.label! "dispatch"
def emitPC := executable.labels.label! "emit"
def haltPC := executable.labels.label! "halted"
def missingPC := executable.labels.label! "missing"
def badOpcodePC := executable.labels.label! "bad_opcode"

end GWBasic.AArch64
