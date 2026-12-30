import GWBasic.Proofs.Text.Terminal.Half
import GWBasic.Proofs.Text.Control.Step
import GWBasic.Proofs.Text.Expression.Calls.Access

/-! Shared word access for the command tag, the current width and the saved input target. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}

open High (storeBytes)
open Expression.Symbols (Heap.encode Heap.decode)
variable {off : Nat}
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Kraken.AArch64 (Instr)

def str (r : XReg) (off : Nat) : Instr := ⟨.W64,.STR (Machine.reg r) (atOffset off)⟩
def ldr (r : XReg) (off : Nat) : Instr := ⟨.W64,.LDR (Machine.reg r) (.addr (atOffset off))⟩

theorem rawStore (base : d.regs.X26 = 65536) (small : off ≤ 496)
    (value : CPU.val d reg = .ofNat 64 i) (slot : Zero.Mapped d (.ofNat 64 (65536+off))) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ (str reg off) =
      .ok ⟨High.write d (.ofNat 64 (65536+off)) (.ofNat 64 i),pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc,pc+4⟩ (fun _ =>
    d.store (BitVec.ofInt 64 (((CPU.val d .X26).take 64).signed + (Int64.ofNat off).toInt))
      (w := .W64) ((CPU.val d reg).take 64) (fun u => .done ⟨u,pc+4⟩))) = _
  rw [Kraken.Effects.run,effective base small,value]
  simp only [BitVec.take,BitVec.extractLsb'_eq_self]
  exact High.store (value:=.ofNat 64 i) slot (fun u => .done ⟨u,pc+4⟩)

theorem rawLoad (base : d.regs.X26 = 65536) (small : off ≤ 496) (reg : XReg)
    (slot : HasWord d (.ofNat 64 (65536+off)) i) :
    Machine.cpu ImageIndex.code.labels ⟨d,pc⟩ (ldr reg off) =
      .ok ⟨CPU.assign d reg (.ofNat 64 i),pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc,pc+4⟩ (fun _ =>
    d.load (BitVec.ofInt 64 (((CPU.val d .X26).take 64).signed + (Int64.ofNat off).toInt)) .W64
      (fun x u => .done ⟨CPU.assign u reg x,pc+4⟩))) = _
  rw [Kraken.Effects.run,effective base small]
  exact Expression.Calls.load slot (fun x u => .done ⟨CPU.assign u reg x,pc+4⟩)

theorem loadWord (h : Active w env shadow loc lines pc s m) (reg : XReg) (off : Nat)
    (slot : HasWord m.data (.ofNat 64 (65536+off)) i) (gas : Nat)
    (op : opcode pc = ldr reg off := by rfl)
    (small : off ≤ 496 := by decide) (ok : AArch64.ordinary reg := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel)
    (scratch : reg ∉ [XReg.X9,.X11,.X24,.X12,.X10,.X13] := by decide) :
    ∃ b, Active w env shadow loc lines (pc+4) (s.put reg (.ofNat 64 i)) b ∧ CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) :=
  h.assigned (by rw [op];exact rawLoad h.here.base small reg slot) gas ok bound valid
    (by rw [op];exact nofun) scratch

theorem saveWord (h : Active w env shadow loc lines pc s m) (reg : XReg) (off : Nat)
    (value : s.get reg = .ofNat 64 i) (gas : Nat) (op : opcode pc = str reg off := by rfl)
    (lo : 456 ≤ off := by decide) (hi : off ≤ 488 := by decide)
    (bound : index pc < codeSize := by decide +kernel)
    (valid : addressOK codeSize (pc+4) := by decide +kernel) :
    let u : MachineState := ⟨High.write m.data (.ofNat 64 (65536+off)) (.ofNat 64 i),pc+4⟩
    Active w env shadow loc lines (pc+4) s u ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have data := h.here.rep.state.data.pc s.pc
  have buf : Buffer (.ofNat 64 (65536+off)) ((BitVec.ofNat 64 i).toBytes 8) :=
    ⟨by rw [BitVec.toNat_ofNat];omega,by
      rw [BitVec.toNat_ofNat,show ((BitVec.ofNat 64 i).toBytes 8).length = 8 by rfl];omega⟩
  have slot := mapped (n:=8) h.saved.persistent buf.low (by
    have := buf.high;rw [show ((BitVec.ofNat 64 i).toBytes 8).length = 8 by rfl] at this;exact this)
  have run := rawStore (pc:=pc) (off:=off) h.here.base (by omega) ((congrFun data.values reg).trans value) slot
  rw [←op] at run
  exact write h buf run gas bound valid (by rw [op];exact nofun)

end GWBasic.Proofs.Text.Terminal
