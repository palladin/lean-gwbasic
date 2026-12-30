import GWBasic.Proofs.Interactive.Decimal.Conversion

/-! All suffixes converge on the Int16 or MBF builder. The charge
for an exponent includes its marker, even if it has no digits. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

decimal_images

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {reserve : Nat} {tail : List UInt8}
open Spec.Tokenizer (suffix)

private theorem plain (build : Builders)
    (h : Gap w n i xs (out ++ stage p ds) false s) (fields : Registers i out p ds s)
    (code : s.get .X15 = 4) (power : s.get .X16 = 1024)
    (src : suffix (chars xs) = ({}, chars xs))
    (room : out.length + 9 + 9*xs.length ≤ 4095)
    (fuel : reserve + 4 + allowance xs + 2870 + 64*fractional p ds ≤ gas + 6*leading xs) :
    Emitted w n out xs.length reserve (literal p ds xs) (exec gas pc%L.literalDefault s) := by
  have cap := h.saved.bound
  unfold capacity at cap
  have := leading_le xs
  exact Written.emit (default_number build h.saved fields code power room (by omega))
    src (Nat.le_refl _)

private theorem with_marker (build : Builders)
    (h : Gap w n i xs (out ++ stage p ds) false s) (fields : Registers i out p ds s)
    (code : s.get .X15 = 4) (power : s.get .X16 = 1024)
    (parts : afterSpaces xs = b :: tail)
    (room : out.length + 9 + 9*xs.length ≤ 4095)
    (fuel : reserve + 4 + allowance xs + 2884 + 64*fractional p ds ≤ gas + 6*leading xs) :
    Emitted w n out xs.length reserve (literal p ds xs) (exec gas (marker b).pc s) := by
  have src := marker_source parts
  have len := spaces_length xs
  rw [parts, List.length_cons] at len
  have bound : tail.length ≤ xs.length := by omega
  have fit : out.length + 9 + 9*tail.length ≤ 4095 := by omega
  have input := h.look
  rw [parts] at input
  have regs := fields.keep (t := s) (Nat.le_add_right i (leading xs)) (fun _ _ => rfl)
  have spare : reserve + 4 + allowance tail + 5920 + 37*fractional p ds ≤ gas := by
    unfold allowance at fuel ⊢
    omega
  cases kind : marker b with
  | plain =>
    rw [kind] at src
    exact plain build h fields code power src room (by omega)
  | percent =>
    rw [kind] at src
    obtain ⟨k, rfl⟩ := splitGas gas 1
    rw [Marker.pc, more (step%L.literalSuffix_64 _)]
    let t := s.put .X4 (s.get .X2 + 1)
    have fr : Frame s t [.X4] := Frame.refl.put (by decide)
    have next := (regs.frame fr).keep (t := t) (Nat.le_succ _) (fun _ _ => rfl)
    exact Written.emit (default_number build (mark_next input) next
      ((fr.reg _ (by decide)).trans code) ((fr.reg _ (by decide)).trans power) fit
      (by omega)) src bound
  | force wide =>
    rw [kind] at src
    cases wide with
    | false =>
      exact Written.emit (force_number (wide := false) build.float input regs
        code power fit (by omega)) src bound
    | true =>
      obtain ⟨k, rfl⟩ := splitGas gas 1
      rw [Marker.pc, more (step%L.forceDouble _)]
      have fr : Frame s (s.put .X15 8) [.X15] := Frame.refl.put (by decide)
      exact Written.emit (force_number (wide := true) build.float (input.put .X15 8)
        (regs.frame fr) (by rw [get_put, ite_eq_left rfl]; rfl)
        ((fr.reg _ (by decide)).trans power) fit (by omega)) src bound
  | exp wide =>
    rw [kind] at src
    cases wide with
    | true =>
      obtain ⟨k, rfl⟩ := splitGas gas 1
      rw [Marker.pc, more (step%L.exponentD _)]
      have fr : Frame s (s.put .X15 8) [.X15] := Frame.refl.put (by decide)
      exact exponent_number (wide := true) build.float (input.put .X15 8)
        (regs.frame fr) (by rw [get_put, ite_eq_left rfl]; rfl) src bound fit (by omega)
    | false =>
      obtain ⟨k, rfl⟩ := splitGas gas 12
      obtain ⟨g, t, enough, fr, run⟩ := check_e input k
      rw [Marker.pc, run]
      cases valid : blocked tail <;> simp only [Marker.result, valid, Bool.not_false, Bool.true_and,
        Bool.false_eq_true, ite_false, ite_true] at src ⊢
      · exact exponent_number (wide := false) build.float (tape_frame input fr)
          (regs.frame fr) ((fr.reg _ (by decide)).trans code) src bound fit (by omega)
      · exact plain build (h.frame fr) (fields.frame fr)
          ((fr.reg _ (by decide)).trans code) ((fr.reg _ (by decide)).trans power) src room (by omega)

theorem suffix_correct (build : Builders) : SuffixHandler := by
  intro w n i xs out p ds s gas reserve h fields room fuel
  obtain ⟨k, rfl⟩ := splitGas gas 16 (by
    have := leading_le xs
    unfold allowance at fuel
    omega)
  obtain ⟨g, t, enough, fr, code, power, run⟩ := dispatch_suffix h.val k
  rw [run]
  cases parts : afterSpaces xs with
  | nil =>
    have src : suffix (chars xs) = ({}, chars xs) := by
      unfold suffix; rw [chars_spaces, parts]; rfl
    exact plain build (h.frame fr) (fields.frame fr) code power src room (by omega)
  | cons b tail =>
    exact with_marker build (h.frame fr) (fields.frame fr) code power parts room (by omega)

end_images

both_images
namespace Decimal

theorem correct_of_builders (build : Builders) : Handler pc%L.decimal :=
  correct_of_suffix (suffix_correct build)

end Decimal
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
