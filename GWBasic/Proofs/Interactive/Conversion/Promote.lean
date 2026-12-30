import GWBasic.Proofs.Interactive.Conversion.Check
import GWBasic.Proofs.Interactive.Packed.Normalize

/-! Promotion is also used by negation of the minimum signed integer.
The input magnitude can therefore be 32768 with either sign. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Conversion

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (NumericType Value Evaluation)
open Spec.MBF
open_packed

variable {s t : CPU.State} {v : Value} {kind : NumericType} {p : Precision}
  {x : Magnitude} {gas n : Nat} {neg : Bool} {rs : List XReg}

verify_pc L.promoteInteger .. L.promoteInteger_8

theorem fromSmall (p : Precision) (bound : n ≤ 32768) :
    Storable p (fromNat p n) ∧ (fromNat p n).m % 256 = 0 ∧
      ((fromNat p n).m = 0 → n = 0) := by
  by_cases zero : n = 0
  · subst n; exact ⟨.inl (by simp [fromNat]), by simp [fromNat], fun _ => rfl⟩
  have norm := Normalize.normal p zero (by omega)
  have size := Normalize.size zero (show n < 2^16 by omega)
  refine ⟨.inr ⟨norm, ?_, ?_⟩, ?_, fun h => False.elim (norm.nonzero h)⟩
  all_goals simp [fromNat, zero] <;> omega

theorem fromLow (code : s.get .X15 = widthCode p) (high : s.get .X21 = 0)
    (val : (s.get .X17).toNat = n) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+342) pc%L.normalise s = exec g (CPU.returnPC s .X30) t ∧
      Frame s t mathRegs ∧ Number p (fromNat p n) t := by
  obtain ⟨a, fa, one, half, run⟩ := Normalize.init s (gas+337)
  rw [ite_eq_left ((fa.reg _ (by decide)).trans high)] at run
  let r := compared (a.put .X14 0) .X17 0
  have fr : Frame a r [.X14] := (Frame.refl.put (by decide)).cmp
  have prior : Frame s r [.X0,.X14,.X22] := (fa.weaken (by decide)).trans (fr.weaken (by decide))
  have mag : (r.get .X17).toNat = n := by rw [prior.reg _ (by decide), val]
  have exp : r.get .X14 = 0 := by simp [r, get_compared, get_put]
  have fmt := (prior.reg .X15 (by decide)).trans code
  rw [run]
  scan_pc L.lowLimb .. L.lowLimb_8
  change ∃ g t, _ ∧ exec (gas+334) (if r.equal then pc%L.normalDone else pc%L.lowLimb_12) r = _ ∧ _
  have test : r.equal = true ↔ n = 0 := by
    change (r.get .X17 == 0) = true ↔ n = 0
    rw [beq_iff_eq, ← BitVec.toNat_inj, mag]; rfl
  by_cases zero : n = 0
  · rw [ite_eq_left (test.mpr zero), more (step%L.normalDone _), prior.ret, zero]
    exact ⟨gas+333, r, by omega, rfl, prior.weaken (by decide), fmt, exp, mag.trans zero⟩
  · rw [ite_eq_right (mt test.mp zero)]
    obtain ⟨g, t, fuel, step, ft, number⟩ := Normalize.low_result fmt
      ((fr.reg _ (by decide)).trans one) ((fr.reg _ (by decide)).trans half) (by rwa [mag]) (gas := gas)
    rw [prior.ret] at step
    rw [mag] at number
    exact ⟨g, t, fuel, step, (prior.weaken (by decide)).trans ft, number⟩

theorem promote (code : s.get .X8 = widthCode p) (val : (s.get .X17).toNat = n)
    (sign : s.get .X23 = signWord neg) (small : n ≤ 32768) (zero : n = 0 → neg = false)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+345) pc%L.promoteInteger s = exec g (CPU.returnPC s .X30) t ∧
      Frame s t regs ∧ Holds t (pack p neg (fromNat p n)) := by
  let a := (s.put .X15 (s.get .X8)).put .X21 0
  have fr : Frame s a [.X15,.X21] := (Frame.refl.put (by decide)).put (by decide)
  obtain ⟨g, t, fuel, run, ft, number⟩ := fromLow (s := a) (p := p) (n := n)
    (by simp [a, get_put, code]) (by simp [a, get_put]) (by rw [fr.reg _ (by decide), val]) gas
  obtain ⟨ok, aligned, nz⟩ := fromSmall p small
  rw [fr.ret] at run
  scan_pc L.promoteInteger .. L.promoteInteger_8
  exact ⟨g, t, fuel, run, (fr.weaken (by decide)).trans (ft.weaken (by decide)),
    packHolds number ok aligned (fun h => zero (nz h))
      ((ft.reg _ (by decide)).trans ((fr.reg _ (by decide)).trans sign))⟩

theorem intBound (z : Int16) : z.toInt.natAbs ≤ 32768 := by
  have := z.le_toInt
  have := z.toInt_lt
  omega

theorem intZero (z : Int16) (eq : z.toInt.natAbs = 0) : (Value.integer z).negative = false := by
  simp [Value.negative, Int16.lt_iff_toInt_lt]
  omega

end Conversion
end_images

end GWBasic.Proofs.Interactive.Entry
