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
  b extended
do_print:
  bl emit
next_record:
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
  nop
extended:
  cmp x9, #4
  b.eq print_var
  and x11, x9, #7
  cmp x11, #5
  b.eq store_var
  cmp x11, #6
  b.ne bad_opcode
  ldr x0, [x0]
store_var:
  and x11, x9, #0xfffffffffffffff8
  str x0, [x11]
  b next_record
print_var:
  ldr x0, [x0]
  b do_print⸩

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

/-- Classify Kraken's raw instruction addresses by their role in BASIC execution. -/
inductive PC where
  | dispatch
  | emit
  | halt
  | missing
  | badOpcode
  | internal
  deriving Repr, DecidableEq

def PC.decode (addr : Int64) : PC :=
  let labels : List (Int64 × PC) :=
    [(dispatchPC, .dispatch), (emitPC, .emit), (haltPC, .halt),
     (missingPC, .missing), (badOpcodePC, .badOpcode)]
  (labels.lookup addr).getD .internal

theorem dispatch_addr : dispatchPC = 0x404 := by
  unfold dispatchPC Kraken.Labels.label! Kraken.Executable.labels
  rw [Kraken.Executable.withAddresses_eq_mapIdx]
  rfl

theorem emit_addr : emitPC = 0x45c := by
  unfold emitPC Kraken.Labels.label! Kraken.Executable.labels
  rw [Kraken.Executable.withAddresses_eq_mapIdx]
  rfl

theorem halt_addr : haltPC = 0x460 := by
  unfold haltPC Kraken.Labels.label! Kraken.Executable.labels
  rw [Kraken.Executable.withAddresses_eq_mapIdx]
  rfl

theorem missing_addr : missingPC = 0x464 := by
  unfold missingPC Kraken.Labels.label! Kraken.Executable.labels
  rw [Kraken.Executable.withAddresses_eq_mapIdx]
  rfl

theorem badOpcode_addr : badOpcodePC = 0x468 := by
  unfold badOpcodePC Kraken.Labels.label! Kraken.Executable.labels
  rw [Kraken.Executable.withAddresses_eq_mapIdx]
  rfl

theorem entry_addr : executable.startAddr = 0x400 := rfl

/-- Each named address has its intended meaning. The initial CBZ is silent. -/
theorem PC.decode_labels :
    PC.decode dispatchPC = .dispatch ∧
    PC.decode emitPC = .emit ∧
    PC.decode haltPC = .halt ∧
    PC.decode missingPC = .missing ∧
    PC.decode badOpcodePC = .badOpcode ∧
    PC.decode executable.startAddr = .internal := by
  simp (config := {decide := true}) [PC.decode, List.lookup_cons, entry_addr, dispatch_addr,
    emit_addr, halt_addr, missing_addr, badOpcode_addr]

end GWBasic.AArch64
