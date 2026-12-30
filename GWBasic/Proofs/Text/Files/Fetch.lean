import Lean.Elab.Term
import GWBasic.Proofs.Text.Files.CPU

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

/-- Accumulate the addresses once in program order. This avoids
recomputing the size of every preceding prefix at each instruction. -/
def linear (pc : Int64) :
    List (Kraken.Sized Kraken.AArch64.Directive) →
      List (Kraken.Addressable Kraken.AArch64.Directive)
  | [] => []
  | d :: ds => {d with addr := pc} :: linear (pc + .ofNat d.size) ds

theorem layout (e : Kraken.AArch64.Executable) :
    e.withAddresses = linear e.startAddr e.program := by
  obtain ⟨pc, ops⟩ := e
  induction ops generalizing pc with
  | nil => rw [Kraken.Executable.withAddresses]; rfl
  | cons d ds ih =>
    rw [Kraken.Executable.withAddresses]
    exact congrArg (List.cons {d with addr := pc}) (ih (pc + .ofNat d.size))

/-- The kernel checks the entire table against the original executable.
Individual steps can then look up a concrete PC without redoing layout. -/
elab "fileAddresses%" : term => do
  let entries := Keyboard.Files.executable.withAddresses.map fun e => (e.addr, e.size, e.directive)
  return Lean.toExpr entries

def addresses : List (Int64 × Nat × Kraken.AArch64.Directive) := fileAddresses%

theorem resolved : Keyboard.Files.executable.withAddresses =
    addresses.map (fun p => { addr := p.1, size := p.2.1, directive := p.2.2 }) := by
  rw [layout]
  rfl

def immediate (v : Int64) :=
  UInt64.ofBitVec (((BitVec.ofInt 32 v.toInt &&& 65535#32) <<< (0 : Nat)).zeroExtend 64)

macro "parser_step" : tactic => `(tactic|
  (apply step (by decide)
   unfold fetch Kraken.AArch64.Executable.step Kraken.Executable.directivesAtAddress
     Kraken.Executable.labels
   rw [resolved]))

theorem markSave : run line (gas+1) 4172 i j k verb b f =
    run line gas 4176 i j k 2 b f := by
  parser_step
  have eq : data line i j k 2 b f =
      { data line i j k verb b f with regs.X3 := immediate 2 } := by rfl
  rw [eq]
  rfl
theorem expectD : run line (gas+1) 4220 i j k verb b f =
    run line gas 4224 i j 100 verb b f := by
  parser_step
  have eq : data line i j 100 verb b f =
      { data line i j k verb b f with regs.X5 := immediate 100 } := by rfl
  rw [eq]
  rfl

end GWBasic.Proofs.Text.Files.Parser
