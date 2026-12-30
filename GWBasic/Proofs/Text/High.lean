import GWBasic.Proofs.Text.WordSteps

/-! Registers in the session workspace above the 16-bit program
memory. A store here changes no byte of the logical BASIC store. -/

namespace GWBasic.Proofs.Text.High

open AArch64 Interactive
open Kraken.AArch64 (MachineData MachineState)
open Std.ExtHashMap

def write (d : MachineData) (p value : Word) : MachineData :=
  {d with dmem := Mem.storeBytes d.dmem p (value.toBytes 8)}

variable {s : CPU.State} {d : MachineData} {p q value : Word}

theorem store (h : Zero.Mapped d p)
    (k : MachineData → Kraken.AArch64.Effects) :
    Kraken.Effects.run 0 (d.store p (w := .W64) value k) =
    Kraken.Effects.run 0 (k (write d p value)) := by
  obtain ⟨_,ok⟩ := h
  unfold Kraken.AArch64.MachineData.store Kraken.AArch64.MachineData.storeBytes
    Kraken.Effects.storeBytes Kraken.require_access
  erw [ok]
  dsimp only
  split <;> rfl

theorem single (h : ∃ b, Mem.loadBytes d.dmem q 1 = some [b]) (p value : Word) :
    ∃ b, Mem.loadBytes (write d p value).dmem q 1 = some [b] := by
  obtain ⟨b,old⟩ := h
  have found := (Zero.one _ _ _).mp old
  simp only [Zero.one,write,Mem.storeBytes,union_eq,getElem?_union,found]
  cases ((value.toBytes 8).At p)[q]? <;> simp

theorem read (d : MachineData) (p value : Word) :
    Mem.loadBytes (write d p value).dmem p 8 = some (value.toBytes 8) := by
  have len : (value.toBytes 8).length = 8 := rfl
  have h := loadBytes_written d.dmem (value.toBytes 8) p 0 8 (by omega) (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero,List.drop_zero,
    List.take_of_length_le (show (value.toBytes 8).length ≤ 8 by omega)] at h
  exact h

theorem other (d : MachineData) (value : Word) (n : Nat)
    (fits : p.toNat + 8 ≤ 2^64) (bound : q.toNat + n ≤ 2^64)
    (sep : p.toNat + 8 ≤ q.toNat ∨ q.toNat + n ≤ p.toNat) :
    Mem.loadBytes (write d p value).dmem q n = Mem.loadBytes d.dmem q n :=
  loadBytes_disjoint d.dmem p q (value.toBytes 8) n fits bound sep

theorem data (h : CPU.DataRep s d) (value : Word)
    (lo : 65536 ≤ p.toNat) (hi : p.toNat + 8 ≤ 2^64) : CPU.DataRep s (write d p value) := by
  refine ⟨h.vars,fun q small => ?_,h.equal,h.ge, h.signedLT⟩
  rw [other _ _ _ hi (by omega) (.inr (by omega))]
  exact h.mem q small

end GWBasic.Proofs.Text.High
