import GWBasic.Proofs.Interactive.Entry

/-! Framing for the two scratch regions used by the scanner. All
addresses here are offsets relative to the BASIC workspace base. -/

namespace GWBasic.Proofs.Interactive

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {s t : CPU.State} {xs ys : List UInt8} {i a : Nat} {b : UInt8} {w : Spec.Workspace}

theorem bytesAt.nil : bytesAt s i [] := fun _ h => False.elim (Nat.not_lt_zero _ h)

theorem bytesAt.append :
    bytesAt s i (xs ++ ys) ↔ bytesAt s i xs ∧ bytesAt s (i + xs.length) ys := by
  constructor
  · intro h
    constructor
    · intro j hj
      rw [h j (by simp; omega), List.getElem_append_left hj]
    · intro j hj
      rw [Nat.add_assoc, h (xs.length + j) (by simp; omega),
        List.getElem_append_right (Nat.le_add_right xs.length j)]
      simp
  · rintro ⟨left, right⟩ j hj
    by_cases h : j < xs.length
    · rw [List.getElem_append_left h, left j h]
    · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
      simp only [List.length_append] at hj
      have := right (j - xs.length) (by omega)
      rwa [show i + xs.length + (j - xs.length) = i + j by omega] at this

theorem bytesAt.cons :
    bytesAt s i (b :: xs) ↔ s.read (.ofNat 64 i) = b ∧ bytesAt s (i + 1) xs := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun j hj => ?_⟩
    rw [show i + 1 + j = i + (j + 1) by omega]
    exact h (j + 1) (by simpa)
  · rintro ⟨head, tail⟩ j hj
    cases j with
    | zero => exact head
    | succ j =>
      rw [show i + (j + 1) = i + 1 + j by omega]
      exact tail j (Nat.lt_of_succ_lt_succ hj)

theorem bytesAt.write (h : bytesAt s i xs) (fits : i + xs.length ≤ 65536)
    (bound : a < 65536) (outside : a < i ∨ i + xs.length ≤ a) :
    bytesAt (s.write (.ofNat 64 a) b) i xs := by
  intro j hj
  rw [write_other _ bound (by omega) (by omega)]
  exact h j hj

theorem bytesAt.push (h : bytesAt s i xs) (room : i + xs.length < 65536) (b : UInt8) :
    bytesAt (s.write (.ofNat 64 (i + xs.length)) b) i (xs ++ [b]) := by
  rw [append, cons]
  refine ⟨h.write (by omega) room (.inr (Nat.le_refl _)), ?_, nil⟩
  simp [CPU.State.read, CPU.State.write]

theorem Stored.scratch (h : Stored w s) (fits : a < 65536)
    (safe : a < 512 ∨ 61324 ≤ a) (b : UInt8) :
    Stored w (s.write (.ofNat 64 a) b) := by
  refine ⟨h.capacity, h.current, h.limit, ?_, ?_, h.typed, ?_⟩
  · have := h.capacity
    apply h.listing.write _ fits <;> rw [program_size] <;> omega
  · apply h.idle.write _ fits <;> simp only [List.length_singleton] <;> omega
  · intro l k
    have bound (v : Spec.Value) : (valueBytes v).length ≤ 8 := by
      cases v <;> simp [valueBytes, littleEndian]
    have := bound (scalar w l k)
    apply (h.values l k).write _ fits <;> cases k <;> simp only [slot] at * <;> omega

namespace Entry

theorem get_write (s : CPU.State) (r : XReg) (a : Word) (b : UInt8) :
    (s.write a b).get r = s.get r := rfl

theorem read_put (s : CPU.State) (r : XReg) (a v : Word) :
    (s.put r v).read a = s.read a := rfl

theorem read_compared (s : CPU.State) (r : XReg) (a v : Word) :
    (compared s r v).read a = s.read a := rfl

theorem byte_widen (b : UInt8) : CPU.byte (CPU.widen b) = b := by simp [CPU.widen, CPU.byte]

theorem Prepared.shrink {n : Nat} (h : Prepared w (xs ++ [b]) s n) (bound : xs.length < 256) :
    Prepared w xs (s.write (.ofNat 64 xs.length) 0) n := by
  have before := (bytesAt.append.mp (bytesAt.append.mp h.buffer).1).1
  have mem := before.push (by omega) 0
  rw [Nat.zero_add] at mem
  exact ⟨⟨h.stored.scratch (by omega) (.inl (by omega)) _,
    h.limit, h.direct, h.column, h.number,
    h.empty.write (by decide) (by omega) (.inl (by omega))⟩, mem⟩

end Entry
end GWBasic.Proofs.Interactive
