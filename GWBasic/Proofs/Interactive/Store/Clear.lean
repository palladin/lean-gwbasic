import GWBasic.Proofs.Interactive.Store.Move

/-! A successful edit, NEW and RUN all erase exactly the typed scalar
slots at offsets 512 through 875. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

verify_pc L.clearVariables .. L.clearVariables_4

abbrev scalarStart : Int64 := pc%L.clearVariables

private theorem initScalars (gas : Nat) (s : CPU.State) :
    exec (gas+2) scalarStart s = exec gas pc%L.zeroScalar ((s.put .X20 512).put .X19 0) := by
  unfold scalarStart
  execute_pc L.clearVariables .. L.clearVariables_4

namespace Extended

verify_text L.clearVariables_20 .. L.clearVariables_24

abbrev scalarStart : Int64 := textpc%L.clearVariables_20

private theorem initScalars (gas : Nat) (s : CPU.State) :
    exec (gas+2) scalarStart s = exec gas textpc%L.zeroScalar ((s.put .X20 512).put .X19 0) := by
  unfold scalarStart
  store_pc L.clearVariables_20 .. L.clearVariables_24

end Extended

both_images

verify_pc L.zeroScalar .. L.zeroScalar_20

abbrev clearRegs : List XReg := [.X19, .X20, .X27]
abbrev zeros : List UInt8 := List.replicate 364 0

variable {s t : CPU.State} {i : Nat}

private theorem zeroScalar (gas count : Nat) (stop : i+count+1 = 876)
    (pos : s.get .X20 = .ofNat 64 i) (zero : s.get .X19 = 0) :
    ∃ t, exec (gas+5*(count+1)) pc%L.zeroScalar s = exec gas pc%L.zeroScalar_20 t ∧
      Writes s t i (List.replicate (count+1) 0) clearRegs := by
  induction count generalizing i s with
  | _ =>
    rw [Nat.mul_succ, ← Nat.add_assoc, more (step%L.zeroScalar _), more (step%L.zeroScalar_4 _), get_put, ite_eq_left rfl,
      get_put, ite_eq_right (by decide), pos, small_mask (by omega), zero,
      more (step%L.zeroScalar_8 _), get_write, get_put, ite_eq_right (by decide), pos,
      more (step%L.zeroScalar_12 _), more (step%L.zeroScalar_16 _), List.replicate_succ]
    let a := (s.put .X27 (.ofNat 64 i)).write (.ofNat 64 i) (CPU.byte 0)
    let u := compared (a.put .X20 (.ofNat 64 (i+1))) .X20 876
    have wr : Writes s u i [0] clearRegs := by
      have fr : Frame a u clearRegs := Frame.cmp (Frame.refl.put (by decide))
      exact Writes.after ((Writes.byte (s := s.put .X27 (.ofNat 64 i)) 0).before
        (Frame.refl.put (by decide))) fr
    have idx : u.get .X20 = .ofNat 64 (i+1) := by simp [u, get_compared, get_put]
    have test : (!u.ge) = true ↔ i+1 < 876 := by
      change (!decide (BitVec.ofNat 64 876 ≤ u.get .X20)) = true ↔ _
      rw [idx, Bool.not_eq_true', decide_eq_false_iff_not,
        ofNat_ge (by decide) (by omega), Nat.not_le]
    rw [show BitVec.ofNat 64 i + 1 = .ofNat 64 (i+1) by rw [BitVec.ofNat_add]; rfl]
    first
    | rw [ite_eq_right (mt test.mp (by omega))]
      exact ⟨_, rfl, wr⟩
    | rename_i k ih
      rw [ite_eq_left (test.mpr (by omega))]
      obtain ⟨t, run, next⟩ := ih (i := i+1) (by omega) idx (by simp [u, a, get_put, get_compared, get_write, zero])
      exact ⟨_, run, wr.join next⟩

theorem clearVariables (gas : Nat) (s : CPU.State) :
    ∃ t, exec (gas+1823) scalarStart s = exec gas (CPU.returnPC s .X30) t ∧
      Writes s t 512 zeros clearRegs := by
  let a := (s.put .X20 512).put .X19 0
  have fr : Frame s a clearRegs := by unfold a; keep_registers
  obtain ⟨t, run, wr⟩ := zeroScalar (s := a) (i := 512) (gas+1) 363 rfl
    (by simp [a, get_put]) (by simp [a, get_put])
  refine ⟨t, ?_, wr.before fr⟩
  rw [initScalars]
  refine run.trans ?_
  rw [more (step%L.zeroScalar_20 _), (wr.before fr).ret]

end_images

theorem fresh {ls : List Spec.Line} {n : Nat}
    (fits : (records ls).length ≤ 60300) (current : s.get .X9 = .ofNat 64 n)
    (limit : s.get .X11 = .ofNat 64 (1024 + (records ls).length))
    (listing : bytesAt s 1024 (records ls)) (idle : bytesAt s 876 [0]) (vars : bytesAt s 512 zeros) :
    Stored {lines := ls, current := n} s := by
  refine ⟨by rwa [← program_size], current, Or.inr (by rwa [← program_size]), listing, idle,
    fun i k => by cases k <;> rfl, ?_⟩
  intro i k j hj
  have val (a : Nat) (lo : 512 ≤ a) (hi : a < 876) : s.read (.ofNat 64 a) = 0 := by
    have z := vars (a-512) (by rw [zeros, List.length_replicate]; omega)
    rw [List.getElem_replicate, Nat.add_sub_of_le lo] at z
    exact z
  cases k <;> simp [scalar, storageValue, Spec.Values.read, Spec.Value.zero, valueBytes, littleEndian, slot,
    show (Int16.toUInt16 0).toNat = 0 by rfl] at hj ⊢ <;> apply val <;> omega

end GWBasic.Proofs.Interactive.Entry.Store
