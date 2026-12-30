import GWBasic.Proofs.Interactive.Format.Scientific

/-! E or D, the sign, and two decimal digits. -/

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

verify_pc L.expMarker .. L.expMarker_12
verify_pc L.writeMarker_12 .. L.expMinus_8
verify_pc L.expSign_12 .. L.expSign_24
verify_pc L.expSign_40 .. L.expSign_44

abbrev expRegs : List XReg := [.X0,.X16,.X19,.X22,.X27]

private theorem putMarker (code : s.get .X15 = widthCode p) (pos : s.get .X19 = .ofNat 64 a)
    (lt : a < 65536) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+7) pc%L.expMarker s = segment g pc%L.writeMarker_12 t ∧
      Wrote s t a [if p == .single then 69 else 68] suffixRegs := by
  scan_segment L.expMarker .. L.expMarker_8
  let r := compared (s.put .X0 69) .X15 4
  have fr : Frame s r [.X0] := (Frame.refl.put (by decide)).cmp
  cases p with
  | single =>
    rw [ite_eq_left (by simp [compared_eq, get_put, code, widthCode])]
    obtain ⟨t, put, wr⟩ := emit9360 (b := 69) ((fr.reg _ (by decide)).trans pos) lt
      (by unfold r; rw [get_compared, get_put, ite_eq_left rfl]; rfl) (gas+1)
    exact ⟨gas+1, t, by omega, put, (wr.weaken (by decide)).before (fr.weaken (by decide))⟩
  | double =>
    rw [ite_eq_right (by simp [compared_eq, get_put, code, widthCode]), internal (step%L.expMarker_12 _)]
    have last : Frame s (r.put .X0 68) [.X0] := fr.put (by decide)
    obtain ⟨t, put, wr⟩ := emit9360 (b := 68) ((last.reg _ (by decide)).trans pos) lt
      (by rw [get_put, ite_eq_left rfl]; rfl) gas
    exact ⟨gas, t, Nat.le_refl _, put, (wr.weaken (by decide)).before (last.weaken (by decide))⟩

private theorem absPower (val : s.get .X16 = bias power) (lt : power.natAbs < 100) (gas : Nat) :
    ∃ t, segment (gas+5) pc%L.writeMarker_12 s = segment gas pc%L.expSign t ∧
      Frame s t [.X0,.X16] ∧ t.get .X16 = .ofNat 64 power.natAbs ∧
      CPU.byte (t.get .X0) = if power < 0 then 45 else 43 := by
  have num : (s.get .X16).toNat = (128+power).toNat := by rw [val, bias_nat (by omega) (by omega)]
  have neg : 128#64 ≤ s.get .X16 ↔ 0 ≤ power := by
    rw [BitVec.le_def, num]; change 128 ≤ _ ↔ _; omega
  scan_segment L.writeMarker_12 .. L.writeMarker_16
  by_cases small : power < 0
  · rw [ite_eq_left (by simp [compared_ge, neg, small]), ite_eq_left small]
    scan_segment L.expMinus .. L.expMinus_8
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, ← BitVec.toNat_inj, BitVec.toNat_sub, num]
      omega
    · rw [get_put, ite_eq_left rfl]; rfl
  · rw [ite_eq_right (by simp [compared_ge, neg, small]), ite_eq_right small]
    scan_segment L.writeMarker_20 .. L.writeMarker_28
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put, get_compared, ← BitVec.toNat_inj, BitVec.toNat_sub, num]
      omega
    · rw [get_put, ite_eq_left rfl]; rfl

private theorem decimalPair (val : s.get .X16 = .ofNat 64 n) (lt : n < 100)
    (pos : s.get .X19 = .ofNat 64 a) (fit : a+2 ≤ 65536) (gas : Nat) :
    ∃ t, segment (gas+12) pc%L.expSign_12 s = segment gas pc%L.formatDone t ∧
      Wrote s t a [digit (n/10), digit (n%10)] expRegs := by
  have prep : ∃ t, segment (gas+12) pc%L.expSign_12 s = segment (gas+8) pc%L.expSign_28 t ∧
      Frame s t [.X0,.X16,.X22] ∧ t.get .X16 = .ofNat 64 (n%10) ∧
      CPU.byte (t.get .X22) = digit (n/10) := by
    have div : s.get .X16 / 10#64 = .ofNat 64 (n/10) := by
      rw [val]; exact Display.divNat (by omega) (by decide : 10 < 2^64)
    have rem : s.get .X16 - BitVec.ofNat 64 (n/10) * 10#64 = .ofNat 64 (n%10) := by
      rw [val]; exact Display.modNat (by omega) (by decide : 10 < 2^64)
    scan_segment L.expSign_12 .. L.expSign_24
    refine ⟨_, rfl, ?_, ?_, ?_⟩
    · keep_registers
    · simp [get_put, div, rem]
    · simp [get_put, div]
      rw [show (48#64) = .ofNat 64 48 from rfl, ← BitVec.ofNat_add]
      exact Store.lowByte (by omega)
  obtain ⟨u, run, fr, rem, tens⟩ := prep
  obtain ⟨v, put, wr⟩ := emit9432 ((fr.reg _ (by decide)).trans pos) (by omega) tens (gas+5)
  rw [run, put]
  scan_segment L.expSign_40 .. L.expSign_44
  let t := v.put .X0 (v.get .X16+48)
  have last : Frame v t [.X0] := Frame.refl.put (by decide)
  have low : CPU.byte (t.get .X0) = digit (n%10) := by
    unfold t
    rw [get_put, ite_eq_left rfl, wr.reg _ (by decide), rem,
      show (48 : Word) = .ofNat 64 48 from rfl, ← BitVec.ofNat_add]
    exact Store.lowByte (by omega)
  obtain ⟨z, done, w⟩ := appendByte ((last.reg _ (by decide)).trans wr.endAt)
    (by simp; omega) low gas
  exact ⟨z, done, ((wr.weaken (by decide)).before (fr.weaken (by decide))).join
    ((w.weaken (by decide)).before (last.weaken (by decide)))⟩

theorem exponent (code : s.get .X15 = widthCode p) (pos : s.get .X19 = .ofNat 64 a)
    (val : s.get .X16 = bias power) (lt : power.natAbs < 100) (fit : a+4 ≤ 65536) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+27) pc%L.expMarker s = segment g pc%L.formatDone t ∧
      Wrote s t a (encoded (exponentText p power)) expRegs := by
  obtain ⟨g, u, fuel, marker, wr⟩ := putMarker code pos (by omega) (gas+20)
  obtain ⟨m, rfl⟩ := splitGas g 20
  obtain ⟨v, sign, fr, mag, b⟩ := absPower ((wr.reg _ (by decide)).trans val) lt (m+15)
  obtain ⟨x, put, out⟩ := emit9404 ((fr.reg _ (by decide)).trans wr.endAt) (by simp; omega) b (m+12)
  obtain ⟨t, pair, w⟩ := decimalPair ((out.reg _ (by decide)).trans mag) lt out.endAt (by simp; omega) m
  rw [exponent_bytes p power lt]
  exact ⟨m, t, by omega, marker.trans (sign.trans (put.trans pair)),
    (wr.weaken (by decide)).join (((out.weaken (by decide)).before
      (fr.weaken (by decide))).join w)⟩

abbrev layoutRegs : List XReg := [.X0,.X3,.X16,.X19,.X20,.X22,.X27,.X30]

theorem scientificLayout (src : Input i cs s) (ne : cs ≠ []) (len : cs.length ≤ 16)
    (code : s.get .X15 = widthCode p) (pos : s.get .X19 = 65408)
    (val : s.get .X16 = bias power) (lt : power.natAbs < 100) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+162) pc%L.scientific s = segment g pc%L.formatDone t ∧
      Wrote s t 65408 (encoded (scientific p cs power)) layoutRegs ∧ t.get .X3 = 0 := by
  obtain ⟨g, u, fuel, body, wr, row⟩ := scientificBody src ne len pos (gas+27)
  obtain ⟨m, rfl⟩ := splitGas g 27
  have norm := (fixed_text (power := 1) src.digits ne len (by decide) (by omega)).bound
  obtain ⟨l, t, enough, run, w⟩ := exponent ((wr.reg _ (by decide)).trans code) wr.endAt
    ((wr.reg _ (by decide)).trans val) lt (by omega) m
  rw [scientific_eq, encoded_append]
  exact ⟨l, t, by omega, body.trans run, (wr.weaken (by decide)).join (w.weaken (by decide)),
    (w.reg _ (by decide)).trans row⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
