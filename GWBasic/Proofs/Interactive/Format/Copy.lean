import GWBasic.Proofs.Interactive.Format.Write

/-! Copy the nonempty suffix of the significant digits. Both fixed
and scientific notation call this routine. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

open Display (Printable digit)
variable {n k i : Nat} {cs : List Char}

variable {a : Nat} {b : UInt8} {bs : List UInt8} {rs : List XReg}

verify_pc L.copyDigits .. L.copyDigits_32

abbrev copyRegs : List XReg := [.X0,.X19,.X20,.X27]

private theorem copyByte {c : Char} (src : Input i (c :: cs) s)
    (pos : s.get .X19 = .ofNat 64 a) (lt : a < 65472) (gas : Nat) :
    ∃ t, segment (gas+6) pc%L.copyDigits s = segment gas pc%L.copyDigits_24 t ∧
      Wrote s t a [c.toNat.toUInt8] copyRegs ∧ Input (i+1) cs t := by
  have fit := src.hi
  rw [List.length_cons] at fit
  scan_segment L.copyDigits .. L.copyDigits_20
  simp [get_put, read_put, src.start, pos, src.byte, small_mask (by omega : i < 65536),
    small_mask (by omega : a < 65536), byte_widen, get_write]
  let r := ((s.put .X27 (.ofNat 64 i)).put .X0 (CPU.widen c.toNat.toUInt8)).put .X27 (.ofNat 64 a)
  let t := ((r.write (.ofNat 64 a) c.toNat.toUInt8).put .X20
    (.ofNat 64 i + 1)).put .X19 (.ofNat 64 a + 1)
  have w : Wrote s t a [c.toNat.toUInt8] copyRegs := by
    refine ⟨Writes.after (Writes.before (Writes.byte (s := r) _) ?_) ?_, ?_⟩
    · unfold r; keep_registers
    · unfold t; keep_registers
    · simp [t, get_put, BitVec.ofNat_add]
  exact ⟨t, rfl, w, src.tail w (by simp; omega) (by simp [t, get_put, BitVec.ofNat_add])⟩

theorem copyDigits (src : Input i cs s) (ne : cs ≠ [])
    (pos : s.get .X19 = .ofNat 64 a) (bound : a+cs.length ≤ 65472) (gas : Nat) :
    ∃ t, segment (gas+1+8*cs.length) pc%L.copyDigits s = segment gas (CPU.returnPC s .X30) t ∧
      Wrote s t a (glyphs cs) copyRegs := by
  induction cs generalizing s i a with
  | nil => contradiction
  | cons c cs ih =>
    rw [List.length_cons] at bound ⊢
    obtain ⟨u, run, w, rest⟩ := copyByte src pos (by omega) (gas+1+8*cs.length+2)
    rw [Nat.mul_succ, ← Nat.add_assoc, run]
    scan_segment L.copyDigits_24 .. L.copyDigits_28
    have cmp : Frame u (compared u .X20 (u.get .X21 <<< 0)) [] := Frame.refl.cmp
    have part := w.after (cmp.weaken (by decide)) (cmp.reg _ (by decide))
    rw [BitVec.shiftLeft_zero] at part ⊢
    by_cases empty : cs = []
    · subst cs
      rw [ite_eq_right (by simp [compared_eq, rest.limit])]
      rw [List.length_nil, Nat.mul_zero, Nat.add_zero, internal (step%L.copyDigits_32 _), part.toWrites.ret]
      exact ⟨_, rfl, part⟩
    · rw [ite_eq_left (by simp [compared_eq, rest.limit, empty])]
      rw [BitVec.shiftLeft_zero] at cmp
      obtain ⟨t, done, wr⟩ := ih (rest.frame cmp) empty part.endAt (by simp; omega)
      rw [part.toWrites.ret] at done
      exact ⟨_, done, part.join wr⟩

abbrev callRegs : List XReg := .X30 :: copyRegs

theorem copyCall (src : Input i cs s) (ne : cs ≠ [])
    (pos : s.get .X19 = .ofNat 64 a) (bound : a+cs.length ≤ 65472) (pc : Int64) (gas : Nat) :
    ∃ t, segment (gas+1+8*cs.length) pc%L.copyDigits (s.put .X30 pc.toUInt64.toBitVec) = segment gas pc t ∧
      Wrote s t a (glyphs cs) callRegs := by
  let r := s.put .X30 pc.toUInt64.toBitVec
  have link : Frame s r [.X30] := Frame.refl.put (by decide)
  obtain ⟨t, run, wr⟩ := copyDigits (src.frame link) ne ((link.reg _ (by decide)).trans pos) bound gas
  rw [show CPU.returnPC r .X30 = pc by unfold CPU.returnPC r; rw [get_put, ite_eq_left rfl]] at run
  exact ⟨t, run, (wr.weaken (by decide)).before (link.weaken (by decide))⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
