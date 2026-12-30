import GWBasic.Proofs.Text.Guest.Cells
import GWBasic.Proofs.Text.Operand

/-! Physical loads of the saved segment, table size and guest addresses. -/

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {gas n i j a k : Nat} {b : UInt8} {xs ys : Rows} {env : Runtime}

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem segment (base : d.regs.X26 = 65536) (h : HasWord d 65976 a) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.findByte⟩ (opcode textpc%L.findByte) =
      .ok ⟨CPU.assign d .X0 (.ofNat 64 a),textpc%L.findByte_4⟩ := by
  change Kraken.Effects.run 0 (d.load (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 440))
    .W64 (fun x u => .done ⟨CPU.assign u .X0 x,textpc%L.findByte_4⟩)) = _
  rw [base]
  exact Expression.Calls.load h (fun x u => .done ⟨CPU.assign u .X0 x,textpc%L.findByte_4⟩)

theorem loadCount (base : d.regs.X26 = 65536) (h : HasWord d 66032 a) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.haveSegment_12⟩ (opcode textpc%L.haveSegment_12) =
      .ok ⟨CPU.assign d .X3 (.ofNat 64 a),textpc%L.haveSegment_16⟩ := by
  change Kraken.Effects.run 0 (d.load (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 496))
    .W64 (fun x u => .done ⟨CPU.assign u .X3 x,textpc%L.haveSegment_16⟩)) = _
  rw [base]
  exact Expression.Calls.load h (fun x u => .done ⟨CPU.assign u .X3 x,textpc%L.haveSegment_16⟩)

theorem start (base : d.regs.X26 = 65536) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.haveSegment_16⟩ (opcode textpc%L.haveSegment_16) =
      .ok ⟨CPU.assign d .X16 (ptr 0),textpc%L.haveSegment_20⟩ := by
  change @Except.ok String MachineState
    ⟨CPU.assign d .X16 (d.regs.X26.toBitVec.take 64 + 73728),textpc%L.haveSegment_20⟩ = _
  rw [base];rfl

theorem key (base : CPU.val d .X16 = ptr i) (h : Cell d i a b) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.guestSearch_4⟩ (opcode textpc%L.guestSearch_4) =
      .ok ⟨CPU.assign d .X0 (.ofNat 64 a),textpc%L.guestSearch_8⟩ := by
  change Kraken.Effects.run 0 (d.load (.ofInt 64 (((CPU.val d .X16).take 64).signed + (0 : Int64).toInt)) .W32
    (fun x u => .done ⟨CPU.assign u .X0 (x.zeroExtend 64),textpc%L.guestSearch_8⟩)) = _
  simp only [base,BitVec.take, BitVec.extractLsb'_eq_self,BitVec.signed,
    show (0 : Int64).toInt = 0 from rfl, Int.add_zero, BitVec.ofInt_toInt]
  unfold Kraken.AArch64.MachineData.load Kraken.AArch64.MachineData.loadBytes
    Kraken.Effects.loadBytes Kraken.require_access
  erw [h.2.1]
  dsimp only
  have decode : (BitVec.ofBytes 32 ((BitVec.ofNat 32 a).toBytes 4)).zeroExtend 64 = BitVec.ofNat 64 a := by
    have eq (v : BitVec 32) : BitVec.ofBytes 32 (v.toBytes 4) = v := BitVec.ofInt_ofBytes_toBytes 32 4 rfl v
    rw [eq,←BitVec.toNat_inj,BitVec.toNat_setWidth,
      BitVec.toNat_ofNat,BitVec.toNat_ofNat]
    have := h.1;omega
  split <;> rw [decode] <;> rfl

end GWBasic.Proofs.Text.Guest
