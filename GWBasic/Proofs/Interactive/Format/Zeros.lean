import GWBasic.Proofs.Interactive.Format.Suffix

/-! The biased decimal point moves one position per emitted zero. -/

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

verify_pc L.leadingZeros .. L.leadingZeros_4
verify_pc L.leadingZeros_20 .. L.leadingZeros_24

theorem bias_add (power : Int) : bias power + 1 = bias (power+1) := by
  rw [bias, bias, ← Int.add_assoc, BitVec.ofInt_add (128+power) 1]; rfl

theorem bias_sub (power : Int) : bias power - 1 = bias (power-1) := by
  rw [bias, bias, ← Int.add_sub_assoc, Int.sub_eq_add_neg, BitVec.ofInt_add (128+power) (-1),
    BitVec.sub_eq_add_neg]
  rfl

theorem bias_nat (lo : -128 ≤ power) (hi : power ≤ 128) :
    (bias power).toNat = (128+power).toNat := by
  rw [bias, ← Int.toNat_of_nonneg (by omega : 0 ≤ 128+power), BitVec.ofInt_natCast,
    BitVec.toNat_ofNat]
  omega

theorem bias_zero (lo : -128 ≤ power) (hi : power ≤ 128) :
    bias power = 128 ↔ power = 0 := by
  rw [← BitVec.toNat_inj, bias_nat lo hi]
  change _ = 128 ↔ _
  omega

theorem glyphs_zeros (n : Nat) : glyphs (zeros n) = List.replicate n 48 := by
  simp [glyphs, zeros]

abbrev padRegs : List XReg := [.X16,.X19,.X27]

theorem leadingZeros (count : s.get .X16 = bias (-(n : Int))) (le : n ≤ 128)
    (pos : s.get .X19 = .ofNat 64 a) (zero : s.get .X0 = 48)
    (fit : a+n ≤ 65472) (gas : Nat) :
    ∃ t, segment (gas+2+7*n) pc%L.leadingZeros s = segment gas pc%L.fixedTail t ∧
      Wrote s t a (glyphs (zeros n)) padRegs := by
  rw [glyphs_zeros]
  induction n generalizing s a with
  | zero =>
    simp only [Nat.mul_zero, Nat.add_zero]
    scan_segment L.leadingZeros .. L.leadingZeros_4
    rw [ite_eq_left (by rw [compared_eq, count]; rfl)]
    exact ⟨_, rfl, Wrote.nil Frame.refl.cmp pos⟩
  | succ n ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]
    scan_segment L.leadingZeros .. L.leadingZeros_4
    rw [ite_eq_right (by rw [compared_eq, count, beq_iff_eq,
      bias_zero (by omega) (by omega)]; omega)]
    have cmp : Frame s (compared s .X16 128) [] := Frame.refl.cmp
    obtain ⟨u, put, wr⟩ := emit9184 (b := 48) ((cmp.reg _ (by decide)).trans pos)
      (by omega) (by rw [cmp.reg _ (by decide), zero]; rfl) (gas+2+7*n+2)
    rw [put]
    scan_segment L.leadingZeros_20 .. L.leadingZeros_24
    let t := u.put .X16 (u.get .X16+1)
    have fr : Frame u t [.X16] := Frame.refl.put (by decide)
    have first : Wrote s t a [48] padRegs :=
      ((wr.weaken (by decide)).before (cmp.weaken (by decide))).after (fr.weaken (by decide))
        (fr.reg _ (by decide))
    have next : t.get .X16 = bias (-(n : Int)) := by
      unfold t
      rw [get_put, ite_eq_left rfl, wr.reg _ (by decide), cmp.reg _ (by decide), count, bias_add]
      congr 1
      omega
    obtain ⟨v, run, w⟩ := ih next (by omega) first.endAt
      ((first.reg _ (by decide)).trans zero) (by simp; omega)
    rw [List.replicate_succ]
    exact ⟨v, run, first.join w⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
