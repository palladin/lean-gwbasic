import GWBasic.Proofs.Text.Expression.Bytes
import GWBasic.Proofs.Text.Control.Branch

/-! Indexed LDRB and STRB in the physical machine. These instructions
use two 64-bit registers, including offsets into the temporary area. -/

namespace GWBasic.Proofs.Text.Expression.Temps

open Core AArch64 Interactive
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)
open High (Mapped HasByte writeByte)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {i p q : Word} {n a gas : Nat} {b : UInt8} {pc dst : Int64}

open Interactive.Entry (Frame get_put compared compared_ge)
open ImageIndex (pollPC)


open ImageIndex (code opcode)
open GWBasic.Proofs.Text.Control

def indexed (base offset : XReg) : Kraken.AArch64.AddrExpr :=
  ⟨base,.reg ⟨⟨.W64,offset⟩,⟨.UXTX,.E0⟩⟩⟩

private theorem offset (x y : Word) :
    BitVec.ofInt 64 ((x.take 64).signed + y.unsigned) = x + y := by
  simp [BitVec.take,BitVec.signed,BitVec.unsigned,BitVec.ofInt_add]

private theorem extend (v : UInt8) :
    ((BitVec.ofBytes 8 [v]).zeroExtend 32).zeroExtend 64 = CPU.widen v :=
  (by decide +kernel : ∀ a : UInt8, ((BitVec.ofBytes 8 [a]).zeroExtend 32).zeroExtend 64 =
      CPU.widen a) v

theorem loadIndexed (h : CPU.DataRep s d) (r base off : XReg)
    (addr : s.get base + s.get off = p) (read : HasByte d p b) :
    Machine.cpu code.labels ⟨d,pc⟩ ⟨.W32,.LDRB r (indexed base off)⟩ =
      .ok ⟨CPU.assign d r (CPU.widen b),pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc, pc+4⟩ (fun _ =>
    d.load (BitVec.ofInt 64 (((CPU.val d base).take 64).signed + (CPU.val d off).unsigned)) .W8
      (fun x u => .done ⟨CPU.assign u r ((x.zeroExtend 32).zeroExtend 64),pc+4⟩))) = _
  rw [Kraken.Effects.run,h.values,offset,addr]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [read]
  dsimp only
  split <;> rw [extend] <;> rfl

theorem storeIndexed (h : CPU.DataRep s d) (r base off : XReg)
    (addr : s.get base + s.get off = p) (value : CPU.byte (s.get r) = b) (slot : Mapped d p) :
    Machine.cpu code.labels ⟨d,pc⟩ ⟨.W32,.STRB r (indexed base off)⟩ =
      .ok ⟨writeByte d p b,pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc,pc+4⟩ (fun _ =>
    d.store (BitVec.ofInt 64 (((CPU.val d base).take 64).signed + (CPU.val d off).unsigned))
      (w := .W8) (((CPU.val d r).take 32).take 8) (fun u => .done ⟨u,pc+4⟩))) = _
  rw [Kraken.Effects.run,h.values,offset,addr]
  exact High.putByte slot ((High.byte (s.get r)).trans (by rw [value])) (fun u => .done ⟨u,pc+4⟩)

theorem storeZero (h : CPU.DataRep s d) (base off : XReg)
    (addr : s.get base + s.get off = p) (slot : Mapped d p) :
    Machine.cpu code.labels ⟨d,pc⟩ ⟨.W32,.STRB (.low .XZR .W32) (indexed base off)⟩ =
      .ok ⟨writeByte d p 0,pc+4⟩ := by
  change Kraken.Effects.run 0 (.require_exec_access ⟨pc,pc+4⟩ (fun _ =>
    d.store (BitVec.ofInt 64 (((CPU.val d base).take 64).signed + (CPU.val d off).unsigned))
      (w := .W8) 0 (fun u => .done ⟨u,pc+4⟩))) = _
  rw [Kraken.Effects.run,h.values,offset,addr]
  exact High.putByte slot rfl (fun u => .done ⟨u,pc+4⟩)

theorem At.branch (h : At n pc s m) (nonzero : Bool) (r : XReg) (name : String) (dst : Int64)
    (gas : Nat) (ins : opcode pc = ZeroBranch.instruction nonzero r name := by rfl)
    (lab : (name,dst) ∈ ImageIndex.labels := by decide +kernel)
    (bound : index pc < ImageIndex.codeSize := by decide +kernel)
    (hit : addressOK ImageIndex.codeSize dst := by decide +kernel)
    (miss : addressOK ImageIndex.codeSize (pc+4) := by decide +kernel) :
    ∃ b, At n (if ZeroBranch.take nonzero (s.get r) then dst else pc+4) s b ∧
      CPU.PreservesUpper m.data b.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  have data : CPU.DataRep s m.data := h.rep.state.data.pc s.pc
  have run := ZeroBranch.action data (ImageIndex.target _ _ lab) nonzero r pc
  rw [←ins] at run
  have ok : addressOK ImageIndex.codeSize (if ZeroBranch.take nonzero (s.get r) then dst else pc+4) := by
    split <;> assumption
  exact ⟨_,⟨Zero.represents h.rep data rfl ok,h.area⟩,.refl _,
    Zero.internal gas h.rep run bound (by rw [ins];cases nonzero <;> exact nofun)⟩

end GWBasic.Proofs.Text.Expression.Temps
