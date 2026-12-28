import GWBasic.Proofs.Interactive.Writes

/-! Framing for bounded memory copies. In the backwards case, storing
the last byte before all the others has exactly the same memory effect
as a forward fill, because all destination addresses are distinct. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

namespace Writes
variable {s t u : CPU.State} {bs xs : List UInt8} {b : UInt8} {i a : Nat} {rs : List XReg}

theorem nil (fr : Frame s t rs) : Writes s t a [] rs := ⟨fr.mem, fr.reg⟩

theorem preserve (h : Writes s t a bs rs) (fits : a + bs.length ≤ 65536)
    (buf : bytesAt s i xs) (bound : i + xs.length ≤ 65536)
    (apart : i + xs.length ≤ a ∨ a + bs.length ≤ i) : bytesAt t i xs := by
  induction bs generalizing s a with
  | nil => exact buf.same h.mem
  | cons b bs ih =>
    rw [List.length_cons] at fits apart
    have next : Writes (s.write (.ofNat 64 a) b) t (a+1) bs rs := ⟨h.mem, h.reg⟩
    exact ih next (by omega) (buf.write bound (by omega) (by omega)) (by omega)

theorem bytes (h : Writes s t a bs rs) (fits : a + bs.length ≤ 65536) : bytesAt t a bs := by
  induction bs generalizing s a with
  | nil => exact bytesAt.nil
  | cons b bs ih =>
    rw [List.length_cons] at fits
    have next : Writes (s.write (.ofNat 64 a) b) t (a+1) bs rs := ⟨h.mem, h.reg⟩
    have first : bytesAt (s.write (.ofNat 64 a) b) a [b] := by
      exact bytesAt.cons.mpr ⟨by simp [CPU.State.read, CPU.State.write], bytesAt.nil⟩
    have result := next.preserve (by omega) first (by simp; omega) (by simp)
    exact bytesAt.cons.mpr ⟨(bytesAt.cons.mp result).1, ih next (by omega)⟩

private theorem commute (mem : CPU.Memory) (b c : UInt8) (lt : i < a) (hi : a < 65536) :
    (mem.insert (mask (.ofNat 64 a)) b).insert (mask (.ofNat 64 i)) c =
    (mem.insert (mask (.ofNat 64 i)) c).insert (mask (.ofNat 64 a)) b := by
  have ne : BitVec.ofNat 64 a ≠ .ofNat 64 i := by
    rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  apply Std.ExtHashMap.ext_getElem?
  intro k
  rw [small_mask hi, small_mask (by omega)]
  simp only [Std.ExtHashMap.getElem?_insert, beq_iff_eq]
  split <;> split <;> first | rfl | solve | subst k; contradiction

private theorem fill_insert (mem : CPU.Memory) (b : UInt8) (fit : i + bs.length < 65536) :
    fill (mem.insert (mask (.ofNat 64 (i+bs.length))) b) i bs =
    (fill mem i bs).insert (mask (.ofNat 64 (i+bs.length))) b := by
  induction bs generalizing i mem with
  | nil => rfl
  | cons c cs ih =>
    rw [List.length_cons] at fit ⊢
    rw [fill, commute _ _ _ (by omega) fit, fill,
      show i + (cs.length + 1) = i + 1 + cs.length by omega, ih _ (by omega)]

theorem snoc (last : Writes s t (a + bs.length) [b] rs) (init : Writes t u a bs rs)
    (fit : a + bs.length < 65536) : Writes s u a (bs ++ [b]) rs := by
  refine ⟨?_, fun r hr => (init.reg r hr).trans (last.reg r hr)⟩
  rw [init.mem, last.mem, fill_append]
  exact fill_insert s.mem b fit

end Writes
end GWBasic.Proofs.Interactive.Entry
