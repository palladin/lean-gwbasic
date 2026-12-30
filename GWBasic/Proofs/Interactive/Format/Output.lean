import GWBasic.Proofs.Interactive.Format.Select

/-! Every completed layout has between one and twenty-one printable
bytes. For PRINT, X3 records whether all its characters are digits. -/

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

structure Output (listing : Bool) (str : String) (s : CPU.State) : Prop where
  bytes : bytesAt s 65408 (encoded str)
  endAt : s.get .X19 = .ofNat 64 (65408+(encoded str).length)
  print : Printable (encoded str)
  nonempty : 0 < (encoded str).length
  bound : (encoded str).length ≤ 21
  flag : listing = false → s.get .X3 = bit (str.toList.all Char.isDigit)

theorem Output.frame {str : String} (out : Output listing str s) (fr : Frame s t rs)
    (keep : ∀ r ∈ [XReg.X19,.X3], r ∉ rs := by decide) : Output listing str t :=
  ⟨out.bytes.same fr.mem, (fr.reg _ (keep _ (by decide))).trans out.endAt,
    out.print, out.nonempty, out.bound, fun eq => (fr.reg _ (keep _ (by decide))).trans (out.flag eq)⟩

theorem finishFixed {str : String} (text : Text str whole 17)
    (wr : Wrote s t 65408 (encoded str) layoutRegs)
    (flag : t.get .X3 = bit whole) (code : s.get .X15 = widthCode p)
    (mode : s.get .X7 = bit listing) (gas : Nat) :
    ∃ g u, gas ≤ g ∧ segment (gas+11) pc%L.formatSuffix t = segment g pc%L.formatDone u ∧
      Wrote s u 65408 (encoded (str ++ suffix p listing whole)) layoutRegs ∧
      Output listing (str ++ suffix p listing whole) u := by
  have b := text.bound
  obtain ⟨g, u, fuel, run, w⟩ := appendSuffix ((wr.reg _ (by decide)).trans code)
    ((wr.reg _ (by decide)).trans mode) flag wr.endAt (by omega) gas
  obtain ⟨pr, small⟩ := suffix_size p listing whole
  have result : Wrote s u 65408 (encoded (str ++ suffix p listing whole)) layoutRegs := by
    rw [encoded_append]; exact wr.join (w.weaken (by decide))
  have len : (encoded (str ++ suffix p listing whole)).length ≤ 21 := by
    rw [encoded_append, List.length_append]; omega
  refine ⟨g, u, fuel, run, result, result.bytes (by omega), result.endAt, ?_, ?_, len, ?_⟩
  · rw [encoded_append]; exact text.print.append pr
  · rw [encoded_append, List.length_append]; have := text.nonempty; omega
  · intro eq
    rw [w.reg _ (by decide), flag, eq]
    simp [suffix, text.flag]

theorem writeLayout (src : Input i cs s) (ne : cs ≠ []) (len : cs.length ≤ p.digits)
    (code : s.get .X15 = widthCode p) (pos : s.get .X19 = 65408)
    (val : s.get .X16 = bias (pointAt p power cs)) (lt : power.natAbs < 100)
    (flag : s.get .X3 = 1) (mode : s.get .X7 = bit listing) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+351) (layoutPC p power cs) s = segment g pc%L.formatDone t ∧
      Wrote s t 65408 (encoded (layout p power listing cs)) layoutRegs ∧
      Output listing (layout p power listing cs) t := by
  have count := digitCount p
  unfold layout layoutPC
  unfold pointAt at val
  cases kind : useExp p power cs
  · rw [kind, ite_eq_right (by decide)] at val
    simp only [Bool.false_eq_true, ite_false]
    obtain ⟨hi, lo⟩ := ordinary kind
    obtain ⟨g, u, fuel, fixedRun, w, row⟩ := fixedLayout src ne (by omega) pos val flag
      (by omega) (by omega) (gas+11)
    obtain ⟨m, rfl⟩ := splitGas g 11
    have text := fixed_text (power := power+1) src.digits ne (by omega) (by omega) (by omega)
    obtain ⟨l, t, enough, run, wr, out⟩ := finishFixed text (w.weaken (by decide)) row code mode m
    exact ⟨l, t, by omega, fixedRun.trans run, wr, out⟩
  · rw [kind, ite_eq_left rfl] at val
    simp only [ite_true]
    obtain ⟨g, t, fuel, run, wr, row⟩ := scientificLayout src ne (by omega) code pos val lt (gas+189)
    have text := scientific_text p src.digits ne (by omega) lt
    have b := text.bound
    exact ⟨g, t, by omega, run, wr, wr.bytes (by omega), wr.endAt,
      text.print, text.nonempty, b, fun _ => by rw [text.flag]; exact row⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
