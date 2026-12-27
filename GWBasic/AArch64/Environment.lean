import GWBasic.AArch64.Machine
import GWBasic.Language.State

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

/-- A signed, representable machine word for every value in the BASIC environment. -/
def RepresentsEnv (env : Environment) (m : DataMem) : Prop :=
  ∀ v, ∃ word : Word,
    (Mem.loadBytes m (slot v) 8).map (BitVec.ofBytes 64) = some word ∧ word.toInt = env v

theorem RepresentsEnv.initial (m : DataMem) :
    RepresentsEnv Environment.empty (Mem.storeBytes m envBase zeroSlots) := by
  intro v
  refine ⟨0, ?_, rfl⟩
  have bound : v.val * 8 + 8 ≤ zeroSlots.length := by
    rw [zeroSlots, List.length_replicate]
    omega
  rw [slot, loadBytes_written _ _ _ _ _ bound (by rw [zeroSlots, List.length_replicate]; decide)]
  rw [zeroSlots, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  rfl

theorem word_length (w : Word) : (w.toBytes 8).length = 8 := Int.toBytes_length _ _

theorem RepresentsEnv.write {env : Environment} {m : DataMem} (h : RepresentsEnv env m)
    (v : Variable) (w : Word) :
    RepresentsEnv (env.set v w.toInt) (Mem.storeBytes m (slot v) (w.toBytes 8)) := by
  intro u
  by_cases eq : u = v
  · subst u
    refine ⟨w, ?_, by simp [Environment.set]⟩
    have len := word_length w
    have read := loadBytes_written m (w.toBytes 8) (slot v) 0 8 (by omega) (by omega)
    simp only [BitVec.add_zero, List.drop_zero,
      List.take_of_length_le (Nat.le_of_eq len)] at read
    rw [read, Option.map_some]
    exact congrArg some (BitVec.ofInt_ofBytes_toBytes 64 8 rfl w)
  · have ne : u.val ≠ v.val := fun e => eq (Fin.ext e)
    rw [loadBytes_disjoint]
    · simpa [Environment.set, eq] using h u
    all_goals simp only [slot_nat, word_length]; omega

/-- Writes below the listing preserve every complete record in the image. -/
theorem listing_read_after_store (m : DataMem) (a : Word) (xs : List UInt8)
    (below : a.toNat + xs.length ≤ listingBase.toNat) (i : Nat)
    (fits : listingBase.toNat + (i + 1) * Record.byteSize < 2^64) :
    let p := listingBase.toBitVec + BitVec.ofNat 64 (i * Record.byteSize)
    Mem.loadBytes (Mem.storeBytes m a xs) p Record.byteSize =
      Mem.loadBytes m p Record.byteSize := by
  dsimp only
  apply loadBytes_disjoint
  · omega
  all_goals
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod]
    rw [show listingBase.toBitVec.toNat = listingBase.toNat from rfl, Nat.mod_eq_of_lt]
    all_goals unfold Record.byteSize at *; omega

end GWBasic.AArch64
