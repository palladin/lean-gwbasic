import GWBasic.Proofs.Interactive.Format.Fixed

/-! Scientific notation puts one digit before the point. A single
significant digit goes straight to the exponent marker. -/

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

verify_pc L.scientific .. L.scientific_12
verify_pc L.scientific_28 .. L.scientific_36
verify_pc L.scientific_52

abbrev bodyRegs : List XReg := [.X0,.X3,.X19,.X20,.X27,.X30]

private theorem initial {c : Char} (src : Input i (c :: cs) s)
    (pos : s.get .X19 = 65408) (gas : Nat) :
    ∃ t, segment (gas+7) pc%L.scientific s = segment gas pc%L.scientific_28 t ∧
      Wrote s t 65408 [c.toNat.toUInt8] bodyRegs ∧ Input (i+1) cs t ∧ t.get .X3 = 0 := by
  let r := (((s.put .X3 0).put .X27 (.ofNat 64 i)).put .X0
    (CPU.widen c.toNat.toUInt8)).put .X20 (.ofNat 64 (i+1))
  have fr : Frame s r [.X0,.X3,.X20,.X27] := by unfold r; keep_registers
  have fit := src.hi
  rw [List.length_cons] at fit
  have load : segment (gas+7) pc%L.scientific s = segment (gas+3) pc%L.scientific_16 r := by
    scan_segment L.scientific .. L.scientific_12
    simp [r, get_put, read_put, src.start, src.byte, small_mask (by omega : i < 65536), BitVec.ofNat_add]
  obtain ⟨t, put, wr⟩ := emit9304 (a := 65408) (b := c.toNat.toUInt8)
    ((fr.reg _ (by decide)).trans pos) (by decide) (by simp [r, get_put, byte_widen]) gas
  have w : Wrote s t 65408 [c.toNat.toUInt8] bodyRegs :=
    (wr.weaken (by decide)).before (fr.weaken (by decide))
  exact ⟨t, load.trans put, w, src.tail w (by simp)
    (by rw [wr.reg _ (by decide)]; simp [r, get_put]), by rw [wr.reg _ (by decide)]; simp [r, get_put]⟩

theorem scientificBody (src : Input i cs s) (ne : cs ≠ []) (len : cs.length ≤ 16)
    (pos : s.get .X19 = 65408) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+135) pc%L.scientific s = segment g pc%L.expMarker t ∧
      Wrote s t 65408 (encoded (fixed cs 1)) bodyRegs ∧ t.get .X3 = 0 := by
  cases cs with
  | nil => contradiction
  | cons c cs =>
    rw [List.length_cons] at len
    obtain ⟨a, pre, wr, input, flag⟩ := initial src pos (gas+128)
    rw [pre, fixed, ite_eq_right (by decide)]
    scan_segment L.scientific_28 .. L.scientific_32
    rw [BitVec.shiftLeft_zero]
    have cmp : Frame a (compared a .X20 (a.get .X21)) [] := Frame.refl.cmp
    have part := wr.after (cmp.weaken (by decide)) (cmp.reg _ (by decide))
    by_cases empty : cs = []
    · subst cs
      rw [ite_eq_left (by simp [compared_eq, input.limit]), ite_eq_left (by simp)]
      have eq : [c] ++ zeros ((1:Int).toNat - [c].length) = [c] := rfl
      rw [eq, src.digits.encoded]
      exact ⟨gas+126, _, by omega, rfl, part, flag⟩
    · have lo := List.length_pos_iff.mpr empty
      rw [ite_eq_right (by simp [compared_eq, input.limit, empty]), ite_eq_right
        (by simp; omega)]
      let r := (compared a .X20 (a.get .X21)).put .X0 46
      have fr : Frame a r [.X0] := (cmp.weaken (by decide)).put (by decide)
      obtain ⟨b, point, dot⟩ := emit9328 (b := 46) ((fr.reg _ (by decide)).trans wr.endAt)
        (by simp) (by unfold r; rw [get_put, ite_eq_left rfl]; rfl) (gas+122)
      have next := (input.frame fr).written dot (by simp)
      obtain ⟨m, off⟩ : ∃ m, gas+122 = m+1+8*cs.length+1 := ⟨gas+120-8*cs.length, by omega⟩
      obtain ⟨t, run, w⟩ := copyCall next empty dot.endAt (by simp; omega) pc%L.expMarker m
      have one := src.digits.sub (show [c] ⊆ c :: cs by simp)
      change ∃ g t, _ ∧ _ ∧ Wrote _ _ _ (encoded (String.ofList ([c] ++ '.' :: cs))) _ ∧ _
      rw [String.ofList_append, encoded_append, one.encoded, point_bytes input.digits]
      refine ⟨m, t, by omega, ?_, wr.join (((dot.weaken (by decide)).join (w.weaken (by decide))).before
        (fr.weaken (by decide))), ?_⟩
      · rw [internal (step%L.scientific_36 _)]
        have last : segment (gas+122) pc%L.scientific_52 b = segment m pc%L.expMarker t := by
          rw [off, internal (step%L.scientific_52 _)]; exact run
        exact point.trans last
      · rw [w.reg _ (by decide), dot.reg _ (by decide), fr.reg _ (by decide), flag]

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
