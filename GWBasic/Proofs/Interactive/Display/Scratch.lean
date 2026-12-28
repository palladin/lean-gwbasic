import GWBasic.Proofs.Interactive.Control.Cursor
import GWBasic.Proofs.Interactive.Display.Check

/-! Numeric output writes only in scratch space above the expression
stack. Expression evaluation can in turn use that stack without
changing the statement buffer or the program and scalar store. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

structure Scratch (base : Nat) (s t : CPU.State) (saved : List XReg) : Prop where
  low : ∀ {i bs}, bytesAt s i bs → i + bs.length ≤ base → bytesAt t i bs
  reg : ∀ r ∈ saved, t.get r = s.get r

namespace Scratch

variable {base : Nat} {s t u : CPU.State} {rs keep : List XReg}

theorem frame (h : Frame s t rs) (fixed : ∀ r ∈ keep, r ∉ rs := by decide) :
    Scratch base s t keep :=
  ⟨fun buf _ => buf.same h.mem, fun r hr => h.reg r (fixed r hr)⟩

theorem writes {a bs} (h : Writes s t a bs rs) (lo : base ≤ a) (hi : a + bs.length ≤ 65536)
    (fixed : ∀ r ∈ keep, r ∉ rs := by decide) : Scratch base s t keep :=
  ⟨fun buf fits => h.preserve hi buf (by omega) (.inl (by omega)), fun r hr => h.reg r (fixed r hr)⟩

theorem refl : Scratch base s s keep := ⟨fun h _ => h, fun _ _ => rfl⟩

theorem trans (h : Scratch base s t keep) (after : Scratch base t u keep) :
    Scratch base s u keep :=
  ⟨fun buf fits => after.low (h.low buf fits) fits, fun r hr => (after.reg r hr).trans (h.reg r hr)⟩

theorem weaken {lower : Nat} (h : Scratch base s t keep) (lo : lower ≤ base) (sub : rs ⊆ keep) :
    Scratch lower s t rs :=
  ⟨fun buf fits => h.low buf (Nat.le_trans fits lo), fun r hr => h.reg r (sub hr)⟩

theorem buffer {stop xs} (h : Scratch base s t keep) (bound : 64000 ≤ base)
    (buf : Flow.Buffer stop xs s) : Flow.Buffer stop xs t := by
  refine ⟨buf.ok, buf.bound, buf.lo, buf.hi, h.low buf.bytes ?_⟩
  rw [List.length_append, List.length_singleton, ← Nat.add_assoc, buf.endAt]
  exact Nat.le_trans buf.hi bound

theorem stored {w} (h : Scratch base s t keep) (bound : 64000 ≤ base)
    (mem : Stored w s) (current : XReg.X9 ∈ keep := by decide) (limit : XReg.X11 ∈ keep := by decide) :
    Stored w t := by
  refine ⟨mem.capacity, (h.reg _ current).trans mem.current, ?_, h.low mem.listing ?_, mem.typed, ?_⟩
  · rw [h.reg _ limit]; exact mem.limit
  · have := mem.capacity; rw [program_size]; omega
  · intro i k
    apply h.low (mem.values i k)
    have len (v : Spec.Value) : (valueBytes v).length ≤ 8 := by
      cases v <;> simp [valueBytes, littleEndian]
    have := len (scalar w i k)
    have slotBound : slot i k < 876 := by cases k <;> simp [slot] <;> omega
    omega

end Scratch

end GWBasic.Proofs.Interactive.Entry
