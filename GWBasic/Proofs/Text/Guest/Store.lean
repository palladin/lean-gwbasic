import GWBasic.Proofs.Text.Guest.Write
import GWBasic.Proofs.Text.Expression.Bytes

/-! The three stores in POKE write the count, the 20-bit key and the guest byte. -/

namespace GWBasic.Proofs.Text.Guest

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Expression (Path extendStep)
open Expression.Temps (At)
open ImageIndex (opcode)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {gas n i j a k : Nat} {b : UInt8} {xs ys : Rows} {env : Runtime}
open High (Mapped writeByte storeBytes)
variable {f : MachineData} {p q : Word} {bs : List UInt8}


set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem storeCount (base : d.regs.X26 = 65536) (slot : Zero.Mapped d 66032)
    (value : CPU.val d .X3 = .ofNat 64 (i+1)) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.pokeCommand_56⟩ (opcode textpc%L.pokeCommand_56) =
      .ok ⟨inc d i,textpc%L.pokeCommand_60⟩ := by
  change Kraken.Effects.run 0 (d.store (.ofInt 64 ((d.regs.X26.toBitVec.take 64).signed + 496))
    (w:=.W64) ((CPU.val d .X3).take 64) (fun u => .done ⟨u,textpc%L.pokeCommand_60⟩)) = _
  rw [base,value]
  simp only [BitVec.take,BitVec.extractLsb'_eq_self]
  exact High.store (value:=.ofNat 64 (i+1)) slot (fun u => .done ⟨u,textpc%L.pokeCommand_60⟩)

theorem storeKey (base : CPU.val d .X16 = ptr i) (value : CPU.val d .X2 = .ofNat 64 a)
    (mapped : ∀ j : Nat, j < 4 → Mapped d (ptr i + .ofNat 64 j)) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.pokeCommand_60⟩ (opcode textpc%L.pokeCommand_60) =
      .ok ⟨newKey d i a,textpc%L.writeByte⟩ := by
  change Kraken.Effects.run 0 (d.store (.ofInt 64 (((CPU.val d .X16).take 64).signed + (0 : Int64).toInt))
    (w:=.W32) ((CPU.val d .X2).take 32) (fun u => .done ⟨u,textpc%L.writeByte⟩)) = _
  have low : (BitVec.ofNat 64 a).take 32 = BitVec.ofNat 32 a := by
    rw [BitVec.take,←BitVec.setWidth_eq_extractLsb' (by decide : 32 ≤ 64)]
    simp
  rw [base,value,low]
  simp only [BitVec.take,BitVec.extractLsb'_eq_self,BitVec.signed,
    show (0 : Int64).toInt = 0 from rfl, Int.add_zero, BitVec.ofInt_toInt]
  obtain ⟨_,ok⟩ := High.mappedBytes mapped
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  rw [show Kraken.AArch64.MemWidth.W32.bytes = 4 from rfl]
  erw [ok]
  dsimp only
  split <;> rfl

theorem storeValue (rep : CPU.DataRep s d) (addr : s.get .X16 = ptr i)
    (val : CPU.byte (s.get .X17) = b) (slot : Mapped d (ptr i+4)) :
    Machine.cpu ImageIndex.code.labels ⟨d,textpc%L.writeByte⟩ (opcode textpc%L.writeByte) =
      .ok ⟨setByte d i b,textpc%L.writeByte_4⟩ :=
  Expression.Temps.storeByte (pc:=textpc%L.writeByte) (off:=4) (base:=.X16)
    rep (by rw [addr];rfl) val slot

end GWBasic.Proofs.Text.Guest
