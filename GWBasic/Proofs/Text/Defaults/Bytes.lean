import GWBasic.Proofs.Text.Defaults.Store
import GWBasic.Proofs.Interactive.Storage

/-! Address bounds for the default type map. The scalar banks end
at byte 875, and program records start at byte 1024. -/

namespace GWBasic.Proofs.Text.Defaults

open AArch64 Interactive

variable {i j : Nat} {s : CPU.State} {bs : List UInt8} {w : Spec.Workspace}

theorem changed (s : CPU.State) (i : Nat) :
    (write s i).read (pos i) = 8 := by
  simp [write, CPU.State.read, CPU.State.write]

theorem other (s : CPU.State) (hi : i < 26) (hj : j < 65536) (apart : 912+i ≠ j) :
    (write s i).read (.ofNat 64 j) = s.read (.ofNat 64 j) :=
  write_other s (by omega) hj apart _

theorem outside (h : bytesAt s j bs) (hi : i < 26)
    (hj : j + bs.length ≤ 65536) (apart : j + bs.length ≤ 912 ∨ 938 ≤ j) :
    bytesAt (write s i) j bs := by
  intro k hk
  rw [other _ hi (by omega) (by omega)]
  exact h k hk

theorem preserveStore (h : Stored w s) (hi : i < 26) : Stored w (write s i) := by
  refine ⟨h.capacity,h.current,h.limit,outside h.listing hi ?_ (.inr (by decide)),
    outside h.idle hi (by decide) (.inl (by decide)),h.typed,?_⟩
  · rw [program_size]
    have := h.capacity
    omega
  · intro j k
    have le : (valueBytes (scalar w j k)).length ≤ 8 := by
      cases scalar w j k <;> simp [valueBytes,littleEndian]
    have bound : slot j k + (valueBytes (scalar w j k)).length ≤ 912 := by
      cases k <;> simp only [slot] <;> omega
    exact outside (h.values j k) hi (by omega) (.inl bound)

end GWBasic.Proofs.Text.Defaults
