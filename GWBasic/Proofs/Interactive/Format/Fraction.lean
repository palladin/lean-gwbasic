import GWBasic.Proofs.Interactive.Format.Zeros

/-! A fractional part has one decimal point, a possibly empty run
of zeroes, and at least one significant digit. -/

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

variable {power : Int} {listing whole : Bool}

verify_pc L.fixedFraction .. L.fixedFraction_4
verify_pc L.fixedFraction_20
verify_pc L.fixedTail .. L.fixedTail_4

abbrev fractionRegs : List XReg := [.X0,.X3,.X16,.X19,.X20,.X27,.X30]

private theorem point (pos : s.get .X19 = .ofNat 64 a) (lt : a < 65472) (gas : Nat) :
    ∃ t, segment (gas+6) pc%L.fixedFraction s = segment gas pc%L.leadingZeros t ∧
      Wrote s t a [46] [.X0,.X3,.X19,.X27] ∧ t.get .X3 = 0 ∧ t.get .X0 = 48 := by
  let r := (s.put .X3 0).put .X0 46
  have fr : Frame s r [.X0,.X3] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨u, put, wr⟩ := emit9160 (b := 46) ((fr.reg _ (by decide)).trans pos)
    (by omega) (by unfold r; rw [get_put, ite_eq_left rfl]; rfl) (gas+1)
  have last : Frame u (u.put .X0 48) [.X0] := Frame.refl.put (by decide)
  refine ⟨_, ?_, ((wr.weaken (by decide)).before (fr.weaken (by decide))).after
    (last.weaken (by decide)) (last.reg _ (by decide)), ?_, ?_⟩
  · scan_segment L.fixedFraction .. L.fixedFraction_4
    exact put.trans (internal (step%L.fixedFraction_20 _))
  · rw [last.reg _ (by decide), wr.reg _ (by decide)]; simp [r, get_put]
  · simp [get_put]

theorem fraction (src : Input i cs s) (ne : cs ≠ [])
    (count : s.get .X16 = bias (-(n : Int))) (le : n ≤ 128)
    (pos : s.get .X19 = .ofNat 64 a) (fit : a+1+n+cs.length ≤ 65472) (gas : Nat) :
    ∃ t, segment (gas+11+7*n+8*cs.length) pc%L.fixedFraction s = segment gas pc%L.formatSuffix t ∧
      Wrote s t a (46 :: glyphs (zeros n ++ cs)) fractionRegs ∧ t.get .X3 = 0 := by
  obtain ⟨b, init, first, flag, zero⟩ := point pos (by omega) (gas+1+1+8*cs.length+1+2+7*n)
  have digits := src.written first (by simp; omega)
  obtain ⟨c, pad, written⟩ := leadingZeros ((first.reg _ (by decide)).trans count) le
    first.endAt zero (by simp; omega) (gas+1+1+8*cs.length+1)
  have len : (glyphs (zeros n)).length = n := by rw [glyphs_length, zeros_length]
  have next := digits.written written (by rw [len]; simp; omega)
  obtain ⟨t, copy, out⟩ := copyCall next ne written.endAt (by rw [len]; simp; omega) pc%L.fixedTail_4 (gas+1)
  refine ⟨t, ?_, ?_, ?_⟩
  · rw [show gas+11+7*n+8*cs.length = gas+1+1+8*cs.length+1+2+7*n+6 by omega, init, pad,
      internal (step%L.fixedTail _)]
    exact copy.trans (internal (step%L.fixedTail_4 _))
  · rw [glyphs_append]
    exact (first.weaken (by decide)).join ((written.weaken (by decide)).join (out.weaken (by decide)))
  · rw [out.reg _ (by decide), written.reg _ (by decide), flag]

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
