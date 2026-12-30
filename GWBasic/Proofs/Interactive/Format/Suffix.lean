import GWBasic.Proofs.Interactive.Format.Notation

/-! LIST distinguishes integer-looking singles with ! and doubles
with #. The PRINT path returns without adding a suffix. -/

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

verify_pc L.formatSuffix .. L.formatSuffix_28
verify_pc L.formatDone .. L.formatDone_8

abbrev suffixRegs : List XReg := [.X0,.X19,.X27]

theorem appendByte (pos : s.get .X19 = .ofNat 64 a) (lt : a < 65536)
    (val : CPU.byte (s.get .X0) = b) (gas : Nat) :
    ∃ t, segment (gas+3) pc%L.appendSuffix s = segment gas pc%L.formatDone t ∧ Wrote s t a [b] byteRegs :=
  emit9264 pos lt val gas

theorem appendSuffix (code : s.get .X15 = widthCode p) (mode : s.get .X7 = bit listing)
    (flag : s.get .X3 = bit whole) (pos : s.get .X19 = .ofNat 64 a) (lt : a < 65536) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+11) pc%L.formatSuffix s = segment g pc%L.formatDone t ∧
      Wrote s t a (encoded (suffix p listing whole)) suffixRegs := by
  scan_segment L.formatSuffix .. L.formatSuffix_4
  cases listing with
  | false =>
    rw [ite_eq_left (by simp [compared_eq, mode, bit])]
    exact ⟨_, _, by omega, rfl, Wrote.nil Frame.refl.cmp pos⟩
  | true =>
    rw [ite_eq_right (by simp [compared_eq, mode, bit])]
    scan_segment L.formatSuffix_8 .. L.formatSuffix_16
    let r := compared ((compared s .X7 0).put .X0 35) .X15 8
    have fr : Frame s r [.X0] := (Frame.refl.cmp.put (by decide)).cmp
    cases p with
    | double =>
      rw [ite_eq_left (by simp [compared_eq, get_put, get_compared, code, widthCode])]
      obtain ⟨t, run, w⟩ := appendByte (b := 35) ((fr.reg _ (by decide)).trans pos) lt
        (by simp [r, get_compared, get_put, CPU.byte]) (gas+3)
      exact ⟨gas+3, t, by omega, run, (w.weaken (by decide)).before (fr.weaken (by decide))⟩
    | single =>
      rw [ite_eq_right (by simp [compared_eq, get_put, get_compared, code, widthCode])]
      change ∃ g t, _ ∧ segment (gas+6) pc%L.formatSuffix_20 r = _ ∧ _
      scan_segment L.formatSuffix_20 .. L.formatSuffix_24
      cases whole with
      | false =>
        rw [ite_eq_left (by simp [compared_eq, fr.reg .X3 (by decide), flag, bit])]
        exact ⟨_, _, by omega, rfl, Wrote.nil (fr.weaken (by decide)).cmp
          ((fr.reg _ (by decide)).trans pos)⟩
      | true =>
        rw [ite_eq_right (by simp [compared_eq, fr.reg .X3 (by decide), flag, bit]), internal (step%L.formatSuffix_28 _)]
        have ff : Frame s ((compared r .X3 0).put .X0 33) [.X0] := fr.cmp.put (by decide)
        obtain ⟨t, run, w⟩ := appendByte (b := 33) ((ff.reg _ (by decide)).trans pos) lt
          (by rw [get_put, ite_eq_left rfl]; rfl) gas
        exact ⟨gas, t, by omega, run, (w.weaken (by decide)).before (ff.weaken (by decide))⟩

theorem done (pos : s.get .X19 = .ofNat 64 (65408+n)) (gas : Nat) :
    ∃ t, segment (gas+3) pc%L.formatDone s = segment gas (CPU.returnPC s .X28) t ∧
      Frame s t [.X0,.X6] ∧ t.get .X6 = .ofNat 64 n := by
  scan_segment L.formatDone .. L.formatDone_8
  simp only [CPU.returnPC, get_put, ite_true, show XReg.X0 ≠ .X28 by decide,
    show XReg.X6 ≠ .X28 by decide, ite_false]
  refine ⟨_, rfl, ?_, ?_⟩
  · keep_registers
  simp [get_put, pos, Nat.add_comm 65408, BitVec.ofNat_add, BitVec.add_sub_cancel]

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
