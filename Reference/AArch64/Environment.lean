import GWBasic.Proofs.AArch64.Memory
import Reference.AArch64.Machine
import Reference.Language.State

namespace GWBasic.Reference.AArch64

open GWBasic.AArch64 (loadBytes_written loadBytes_disjoint)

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

end GWBasic.Reference.AArch64
