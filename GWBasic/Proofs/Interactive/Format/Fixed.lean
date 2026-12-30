import GWBasic.Proofs.Interactive.Format.Whole

/-! Fixed notation either enters at the fractional point directly,
or writes the whole part and then tests for remaining digits. -/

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

verify_pc L.fixedPad_24 .. L.fixedPad_28

def fixedPC (point : Int) : Int64 := if point ≤ 0 then pc%L.fixedFraction else pc%L.fixedWhole

private theorem fixedPositive (src : Input i cs s) (len : cs.length ≤ 16)
    (pos : s.get .X19 = 65408) (count : s.get .X16 = bias power)
    (flag : s.get .X3 = 1) (lo : 0 < power) (hi : power ≤ 16) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+340) pc%L.fixedWhole s = segment g pc%L.formatSuffix t ∧
      Wrote s t 65408 (encoded (fixed cs power)) fractionRegs ∧
      t.get .X3 = bit (decide ((cs.length : Int) ≤ power)) := by
  let k := power.toNat
  have eq : power = (k : Int) := by unfold k; omega
  have bound : k ≤ 16 := by omega
  have base : s.get .X19 = .ofNat 64 65408 := pos
  have expr : s.get .X16 = bias k := by rwa [eq] at count
  obtain ⟨m, off⟩ : ∃ m, gas+340 = m+12*k := ⟨gas+340-12*k, by omega⟩
  obtain ⟨g, u, j, fuel, run, w, input, exp⟩ := wholeLoop src base expr
    (by omega) bound (by omega) m
  obtain ⟨l, rfl⟩ := splitGas g 2
  rw [fixed, ite_eq_right (by omega), off, run]
  scan_segment L.fixedPad_24 .. L.fixedPad_28
  rw [BitVec.shiftLeft_zero]
  have cmp : Frame u (compared u .X20 (u.get .X21)) [] := Frame.refl.cmp
  have part := w.after (cmp.weaken (by decide)) (cmp.reg _ (by decide))
  by_cases full : k ≥ cs.length
  · have empty := List.drop_eq_nil_of_le full
    rw [ite_eq_left (by simp [compared_eq, input.limit, empty]), ite_eq_left full,
      (src.digits.append (zeros_digits _)).encoded, decide_eq_true (by omega)]
    have wholeEq : wholePart cs k = cs ++ zeros (power.toNat - cs.length) := by
      rw [wholePart, List.take_of_length_le full]
    rw [wholeEq] at part
    exact ⟨l, _, by omega, rfl, part.weaken (by decide), (part.reg _ (by decide)).trans flag⟩
  · have rest : cs.drop k ≠ [] := by
      rw [← List.length_pos_iff, List.length_drop]; omega
    rw [ite_eq_right (by simp [compared_eq, input.limit, rest]), ite_eq_right full, String.ofList_append,
      encoded_append, (src.digits.sub (List.take_sublist _ _).subset).encoded, point_bytes input.digits,
      decide_eq_false (by omega)]
    have wholeEq : wholePart cs k = cs.take k := by
      simp [wholePart, zeros, Nat.sub_eq_zero_of_le (by omega : k ≤ cs.length)]
    rw [wholeEq] at part
    have length : (glyphs (cs.take k)).length = k := by rw [glyphs_length, List.length_take]; omega
    obtain ⟨v, left⟩ : ∃ v, l = v+11+7*0+8*(cs.drop k).length :=
      ⟨l-(11+8*(cs.drop k).length), by rw [List.length_drop]; omega⟩
    obtain ⟨t, done, wr, row⟩ := fraction (input.frame cmp) rest (n := 0)
      ((cmp.reg _ (by decide)).trans exp) (by decide) part.endAt
      (by rw [length, List.length_drop]; omega) v
    rw [← left] at done
    rw [List.length_drop] at left
    exact ⟨v, t, by omega, done, (part.weaken (by decide)).join wr, row⟩

theorem fixedLayout (src : Input i cs s) (ne : cs ≠ []) (len : cs.length ≤ 16)
    (pos : s.get .X19 = 65408) (count : s.get .X16 = bias power)
    (flag : s.get .X3 = 1) (lo : (cs.length : Int) - power ≤ 16)
    (hi : power ≤ 16) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+340) (fixedPC power) s = segment g pc%L.formatSuffix t ∧
      Wrote s t 65408 (encoded (fixed cs power)) fractionRegs ∧
      t.get .X3 = bit (decide ((cs.length : Int) ≤ power)) := by
  rw [fixedPC]
  split
  · rename_i np
    have count' : s.get .X16 = bias (-(power.natAbs : Int)) := by rw [count]; congr 1; omega
    obtain ⟨g, off⟩ : ∃ g, gas+340 = g+11+7*power.natAbs+8*cs.length :=
      ⟨gas+340-(11+7*power.natAbs+8*cs.length), by omega⟩
    obtain ⟨t, run, w, row⟩ := fraction src ne count' (by omega) (a := 65408) pos (by omega) g
    have pos := List.length_pos_iff.mpr ne
    rw [off, fixed, ite_eq_left np, decide_eq_false (by omega)]
    change ∃ g t, _ ∧ _ ∧ Wrote _ _ _ (encoded (String.ofList ('.' :: (zeros power.natAbs ++ cs)))) _ ∧ _
    rw [point_bytes ((zeros_digits _).append src.digits)]
    exact ⟨g, t, by omega, run, w, row⟩
  · exact fixedPositive src len pos count flag (by omega) hi gas

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
