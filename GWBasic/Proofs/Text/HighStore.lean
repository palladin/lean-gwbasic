import GWBasic.Proofs.Text.HighBytes

/-! Common facts about changing a bounded block of the high workspace. -/

namespace GWBasic.Proofs.Text.High

open AArch64 Interactive
open Kraken.AArch64 (MachineData MachineState)
open Std.ExtHashMap

variable {s : CPU.State} {d e : MachineData} {p q : Word} {bs : List UInt8} {n : Nat}

def storeBytes (d : MachineData) (p : Word) (bs : List UInt8) : MachineData :=
  {d with dmem := Mem.storeBytes d.dmem p bs}

theorem mappedBytes (h : ∀ i : Nat, i < n → Mapped d (p + .ofNat 64 i)) :
    ∃ bs, Mem.loadBytes d.dmem p n = some bs := by
  let bs := (List.range n).map (fun i => d.dmem[p + .ofNat 64 i]?.getD 0)
  have read : (List.range n).map (fun i => d.dmem.get? (p + .ofNat 64 i)) = bs.map some := by
    unfold bs
    rw [List.map_map]
    apply List.map_congr_left
    intro i hi
    obtain ⟨b, found⟩ := h i (List.mem_range.mp hi)
    simp only [Function.comp, get?_eq_getElem?, (Zero.one _ _ _).mp found]
    rfl
  refine ⟨bs, ?_⟩
  rw [Mem.loadBytes, read, List.mapM_map]
  simpa using List.mapM_pure (m := Option) (l := bs) (f := id)

theorem Mapped.store (h : Mapped d q) (p : Word) (bs : List UInt8) :
    Mapped (storeBytes d p bs) q := by
  obtain ⟨b,old⟩ := h
  have found := (Zero.one _ _ _).mp old
  simp only [Mapped,HasByte,Zero.one,storeBytes,Mem.storeBytes,union_eq,getElem?_union,found]
  cases (bs.At p)[q]? <;> simp

theorem readBytes (d : MachineData) (p : Word) (bs : List UInt8) (hi : bs.length ≤ 2^64) :
    Mem.loadBytes (storeBytes d p bs).dmem p bs.length = some bs := by
  have h := loadBytes_written d.dmem bs p 0 bs.length (by omega) hi
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero,List.drop_zero,List.take_length] at h
  exact h

theorem otherBytes (d : MachineData) (bs : List UInt8) (n : Nat)
    (fits : p.toNat + bs.length ≤ 2^64) (bound : q.toNat + n ≤ 2^64)
    (sep : p.toNat + bs.length ≤ q.toNat ∨ q.toNat + n ≤ p.toNat) :
    Mem.loadBytes (storeBytes d p bs).dmem q n = Mem.loadBytes d.dmem q n :=
  loadBytes_disjoint d.dmem p q bs n fits bound sep

theorem dataBytes (h : CPU.DataRep s d) (bs : List UInt8)
    (lo : 65536 ≤ p.toNat) (hi : p.toNat + bs.length ≤ 2^64) : CPU.DataRep s (storeBytes d p bs) := by
  refine ⟨h.vars,fun q small => ?_,h.equal,h.ge,h.signedLT⟩
  rw [otherBytes _ _ _ hi (by omega) (.inr (by omega))]
  exact h.mem q small

end GWBasic.Proofs.Text.High
