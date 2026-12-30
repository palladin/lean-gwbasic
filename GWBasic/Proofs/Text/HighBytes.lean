import GWBasic.Proofs.Text.High

/-! A byte access through a full address in the upper workspace.
The program area and all machine registers survive the store. -/

namespace GWBasic.Proofs.Text.High

open AArch64 Interactive
open Kraken.AArch64 (MachineData MachineState XReg)

abbrev HasByte (d : MachineData) (p : Word) (b : UInt8) :=
  Mem.loadBytes d.dmem p 1 = some [b]

def Mapped (d : MachineData) (p : Word) := ∃ b, HasByte d p b

def writeByte (d : MachineData) (p : Word) (b : UInt8) : MachineData :=
  {d with dmem := Mem.storeBytes d.dmem p [b]}

variable {d : MachineData} {p q : Word} {b : UInt8} {s : CPU.State}

theorem putByte (h : Mapped d p) {v : BitVec 8} (byte : v.toBytes 1 = [b])
    (k : MachineData → Kraken.AArch64.Effects) :
    Kraken.Effects.run 0 (d.store p (w := .W8) v k) =
    Kraken.Effects.run 0 (k (writeByte d p b)) := by
  obtain ⟨_,ok⟩ := h
  unfold HasByte at ok
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  rw [show Kraken.AArch64.MemWidth.W8.bytes = 1 from rfl,byte]
  erw [ok]
  dsimp only
  split <;> rfl

theorem byte (v : Word) : ((v.take 32).take 8).toBytes 1 = [CPU.byte v] := by
  have cut : ((v.take 32).take 8) = (CPU.byte v).toBitVec := by
    simp [CPU.byte, BitVec.take, BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64)]
  rw [cut]
  exact (by decide +kernel : ∀ b : UInt8, b.toBitVec.toBytes 1 = [b]) _

theorem getByte (d : MachineData) (p : Word) (b : UInt8) : HasByte (writeByte d p b) p b := by
  have h := loadBytes_written d.dmem [b] p 0 1 (by simp) (by simp)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at h
  exact h

theorem apart (d : MachineData) (b : UInt8) (n : Nat)
    (bound : q.toNat + n ≤ 2^64) (sep : p.toNat < q.toNat ∨ q.toNat + n ≤ p.toNat) :
    Mem.loadBytes (writeByte d p b).dmem q n = Mem.loadBytes d.dmem q n :=
  loadBytes_disjoint d.dmem p q [b] n (by simp;omega) bound sep

theorem Mapped.put (h : Mapped d q) (p : Word) (b : UInt8) :
    Mapped (writeByte d p b) q := by
  by_cases eq : p = q
  · subst q;exact ⟨b,getByte ..⟩
  have ne := mt BitVec.eq_of_toNat_eq eq
  obtain ⟨v,hv⟩ := h
  exact ⟨v,(apart _ _ _ (by omega) (by omega)).trans hv⟩

theorem dataByte (h : CPU.DataRep s d) (b : UInt8) (lo : 65536 ≤ p.toNat) :
    CPU.DataRep s (writeByte d p b) := by
  refine ⟨h.vars,fun q small => ?_,h.equal,h.ge, h.signedLT⟩
  rw [apart _ _ _ (by omega) (.inr (by omega))]
  exact h.mem q small

end GWBasic.Proofs.Text.High
