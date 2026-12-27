module

public import Kraken.Mem
import all Kraken.Mem
public import GWBasic.AArch64.Layout

public section

namespace GWBasic.AArch64

open Std.ExtHashMap

/-- Reads from a nonoverlapping range are unchanged by a store. Both
ranges must fit in the 64-bit address space without wrapping. -/
theorem loadBytes_disjoint (m : DataMem) (a b : Word) (xs : List UInt8) (n : Nat)
    (wa : a.toNat + xs.length ≤ 2^64) (wb : b.toNat + n ≤ 2^64)
    (apart : a.toNat + xs.length ≤ b.toNat ∨ b.toNat + n ≤ a.toNat) :
    Mem.loadBytes (Mem.storeBytes m a xs) b n = Mem.loadBytes m b n := by
  unfold Mem.loadBytes Mem.storeBytes
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  have outside : b + BitVec.ofNat 64 i ∉ xs.At a := by
    rw [mem_At_iff]
    rintro ⟨j, hj, eq⟩
    have := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod,
      Nat.mod_eq_of_lt (show b.toNat + i < 2^64 by omega),
      Nat.mod_eq_of_lt (show a.toNat + j < 2^64 by omega)] at this
    omega
  simp only [get?_eq_getElem?, union_eq, getElem?_union, getElem?_eq_none outside]
  rfl

/-- Read any in-bounds slice of the most recently written bytes. -/
theorem loadBytes_written (m : DataMem) (bs : List UInt8) (base : Word) (off len : Nat)
    (bound : off + len ≤ bs.length) (fits : bs.length ≤ 2^64) :
    Mem.loadBytes (Mem.storeBytes m base bs) (base + BitVec.ofNat 64 off) len =
      some ((bs.drop off).take len) := by
  unfold Mem.loadBytes Mem.storeBytes
  have reads :
      (List.range len).map (fun i => (m.union (bs.At base)).get?
        (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i)) =
      ((bs.drop off).take len).map some := by
    apply List.ext_getElem
    · simp
      omega
    · intro i hi hj
      have h : i < len := by simpa using hi
      simp only [List.getElem_map, List.getElem_range, List.getElem_take, List.getElem_drop]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, get?_eq_getElem?, union_eq, getElem?_union,
          ← get?_eq_getElem?, get?_At_idx _ _ _ (by omega) fits,
          List.getElem?_eq_getElem (by omega)]
      rfl
  rw [reads, List.mapM_map]
  simpa using List.mapM_pure (m := Option) (l := (bs.drop off).take len) (f := id)

end GWBasic.AArch64
