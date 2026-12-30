import GWBasic.Proofs.Text.Expression.Area
import GWBasic.Proofs.Text.Operand

/-! The string allocator reads and updates its counter in X26+408
and clears the new slot's length byte through the full pointer in X16. -/

namespace GWBasic.Proofs.Text.Expression.Temps

open Core AArch64 Interactive
open Interactive.Entry (located)
open Kraken.AArch64 (MachineData MachineState XReg)
open High (Mapped HasByte writeByte)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e f : MachineData}
  {i p q : Word} {n a gas : Nat} {b : UInt8} {pc dst : Int64}

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

verify_text L.temporary_4 .. L.temporary_12
verify_text L.temporary_24 .. L.temporary_28
verify_text L.temporary_36 .. L.temporary_36

theorem load (h : Area d n) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.temporary⟩ (opcode textpc%L.temporary) =
      .ok ⟨CPU.assign d .X17 (.ofNat 64 n),textpc%L.temporary_4⟩ := by
  change Kraken.Effects.run 0 (d.load (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 408)) .W64
    (fun x u => .done ⟨CPU.assign u .X17 x,textpc%L.temporary_4⟩)) = _
  rw [h.base]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  have count := h.count
  unfold Count at count
  erw [count]
  dsimp only
  have decode (v : Word) : BitVec.ofBytes 64 (v.toBytes 8) = v :=
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl v
  split <;> rw [decode] <;> rfl

theorem store (h : Area d n) (value : CPU.val d .X0 = .ofNat 64 (n+1)) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.temporary_16⟩ (opcode textpc%L.temporary_16) =
      .ok ⟨High.write d 65944 (.ofNat 64 (n+1)),textpc%L.temporary_20⟩ := by
  change Kraken.Effects.run 0
    (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 408)) (w := .W64)
      ((CPU.val d .X0).take 64) (fun v => .done ⟨v,textpc%L.temporary_20⟩)) = _
  rw [h.base,value]
  simp only [BitVec.take, BitVec.extractLsb'_eq_self]
  exact High.store (value := .ofNat 64 (n+1)) ⟨_,h.count⟩ (fun v => .done ⟨v,textpc%L.temporary_20⟩)

theorem base (h : d.regs.X26 = 65536) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.temporary_20⟩ (opcode textpc%L.temporary_20) =
      .ok ⟨CPU.assign d .X16 73728,textpc%L.temporary_24⟩ := by
  change @Except.ok String MachineState
    ⟨CPU.assign d .X16 (d.regs.X26.toBitVec.take 64 + 8192),textpc%L.temporary_24⟩ = _
  rw [h]
  rfl

theorem clear (h : Mapped d p) (addr : CPU.val d .X16 = p) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.temporary_32⟩ (opcode textpc%L.temporary_32) =
      .ok ⟨writeByte d p 0,textpc%L.temporary_36⟩ := by
  change Kraken.Effects.run 0
    (d.store (.ofInt 64 (((CPU.val d .X16).take 64).signed + (0 : Int64).toInt)) (w := .W8)
      (0 : BitVec 8) (fun v => .done ⟨v,textpc%L.temporary_36⟩)) = _
  simp only [addr,BitVec.take,BitVec.extractLsb'_eq_self,BitVec.signed,
    show (0 : Int64).toInt = 0 from rfl, Int.add_zero, BitVec.ofInt_toInt]
  exact High.putByte h (v := 0) rfl (fun v => .done ⟨v,textpc%L.temporary_36⟩)

end GWBasic.Proofs.Text.Expression.Temps
