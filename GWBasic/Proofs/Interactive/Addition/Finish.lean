import GWBasic.Proofs.Interactive.Addition.Result

/-! Rounding, underflow to zero and recoverable overflow. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add
open_packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

verify_pc L.sumZero .. L.sumRound_16
verify_pc L.sumSaturate .. L.sumMax_4

set_option maxHeartbeats 1500000 in
private theorem message : Message pc%L.sumRound_20 pc%L.sumSaturate "Overflow\r\n".toUTF8.data.toList := by
  arithmetic_bytes

theorem zero (code : s.get .X15 = widthCode p) (neg : Bool) (lo : n+4 ≤ gas) :
    Done s (exec gas pc%L.sumZero s) n (Spec.MBF.finish p neg ⟨0,0⟩) := by
  obtain ⟨j,rfl⟩ := splitGas gas 4
  scan_pc L.sumZero .. L.sumZero_12
  have eq : Spec.MBF.finish p neg ⟨0,0⟩ = (pack p false ⟨0,0⟩, false) := by cases p <;> cases neg <;> rfl
  rw [eq]
  refine .ok (g := j) (by omega) ?_ ?_ rfl
  · keep_registers
  apply GWBasic.Proofs.Interactive.Entry.Conversion.packHolds _ (.inl rfl) rfl (fun _ => rfl) (by simp [get_put, signWord])
  exact ⟨by simp [get_put,code], by simp [get_put], by simp [get_put]⟩

private theorem maxHolds (code : s.get .X15 = widthCode p) (sign : s.get .X23 = signWord neg)
    (exp : s.get .X14 = 255) (mag : (s.get .X17).toNat = 2^(p.width+8)-256) :
    Holds s (largest p neg) := by
  cases p <;> cases neg <;> exact ⟨sign, code, exp, mag⟩

theorem saturate (code : s.get .X15 = widthCode p) (sign : s.get .X23 = signWord neg)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+9) pc%L.sumSaturate s = exec g pc%L.atomReady t ∧
      Frame s t (.X13 :: regs) ∧ t.get .X13 = 0 ∧ Holds t (largest p neg) := by
  scan_pc L.sumSaturate .. L.sumSaturate_16
  cases p with
  | single =>
    rw [ite_eq_right (by simp [compared_eq, get_put, code, widthCode])]
    scan_pc L.sumSaturate_20 .. L.sumMax_4
    refine ⟨_, _, by omega, rfl, ?_, ?_, maxHolds ?_ ?_ ?_ ?_⟩
    · keep_registers
    all_goals simp [get_put,get_compared,code,sign,Precision.width]
  | double =>
    rw [ite_eq_left (by simp [compared_eq, get_put, code, widthCode])]
    scan_pc L.sumMax .. L.sumMax_4
    refine ⟨_, _, by omega, rfl, ?_, ?_, maxHolds ?_ ?_ ?_ ?_⟩
    · keep_registers
    all_goals simp [get_put,get_compared,code,sign,Precision.width]

theorem aligned (ok : Normal p x.m) : (x.rounded p true).m % 256 = 0 := by
  rw [Rounding.rounded_spec]
  cases p <;> cases Rounding.up true x.m <;> simp [Normal, Precision.width] at ok ⊢ <;>
    split <;> simp <;> omega

private theorem checked (num : Number p (x.rounded p true) s)
    (sign : s.get .X23 = signWord neg) (norm : Normal p x.m) (pos : 0 < x.e)
    (hi : x.e ≤ 383) (lo : n+41 ≤ gas) :
    Done s (exec gas pc%L.sumRound_12 s) n (Spec.MBF.finish p neg x) := by
  obtain ⟨valid, lower, upper⟩ := Rounding.rounded_normal (x := x) norm true
  obtain ⟨k,rfl⟩ := splitGas gas 2
  have exp : (s.get .X14).toNat = (x.rounded p true).e.toNat := by
    rw [num.exponent, ← Int.toNat_of_nonneg (show 0 ≤ (x.rounded p true).e by omega),
      BitVec.ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Int.toNat_natCast]
  let a := compared s .X14 256
  have cmp : Frame s a [] := Frame.refl.cmp
  scan_pc L.sumRound_12 .. L.sumRound_16
  unfold Spec.MBF.finish
  dsimp only
  by_cases over : (x.rounded p true).e > 255
  · rw [ite_eq_left over, ite_eq_right (by simp [compared_ge, BitVec.le_def, exp]; omega)]
    obtain ⟨j,rfl⟩ := splitGas k 39
    obtain ⟨u, fr, out⟩ := message.frame a (j+9)
    obtain ⟨g,t,fuel,run,ft,col,val⟩ := saturate
      ((fr.reg _ (by decide)).trans num.code) ((fr.reg _ (by decide)).trans sign) j
    rw [run] at out
    exact .warning (g := g) (budget := n) (by omega) (((cmp.weaken (by decide)).trans (fr.weaken (by decide))).trans ft)
      col val out
  · rw [ite_eq_right over, ite_eq_left (by simp [compared_ge, BitVec.le_def, exp]; omega)]
    exact .ok (g := k) (budget := n) (by omega) (cmp.weaken (by decide)) (GWBasic.Proofs.Interactive.Entry.Conversion.packHolds (num.frame cmp)
      (.inr ⟨valid, by omega, by omega⟩) (aligned (x := x) norm)
        (fun eq => False.elim (valid.nonzero eq)) sign) rfl

theorem roundedWide (num : Number p x s) (sign : s.get .X23 = signWord neg)
    (valid : x = ⟨0,0⟩ ∨ Normal p x.m ∧ 0 < x.e ∧ x.e ≤ 383) (lo : n+72 ≤ gas) :
    Done s (exec gas pc%L.sumRound s) n (Spec.MBF.finish p neg x) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  let a := compared s .X17 0
  have cmp : Frame s a [] := Frame.refl.cmp
  scan_pc L.sumRound .. L.sumRound_4
  rcases valid with rfl | ⟨ok,pos,hi⟩
  · rw [ite_eq_left (by simp [compared_eq]; rw [← BitVec.toNat_inj,num.mantissa]; rfl)]
    exact (zero (s := a) num.code neg (by omega)).before cmp
  rw [ite_eq_right (by simp [compared_eq]; rw [← BitVec.toNat_inj,num.mantissa]; exact ok.nonzero)]
  obtain ⟨j,rfl⟩ := splitGas k 29
  let b := a.put .X30 pc%L.sumRound_12
  have call : Frame s b [.X30] := (cmp.weaken (by decide)).put (by decide)
  obtain ⟨g,t,fuel,fr,out,run⟩ := Rounding.round (num.frame call) ok true j
  rw [show CPU.returnPC b .X30 = pc%L.sumRound_12 by simp [CPU.returnPC, b, get_put]; rfl] at run
  rw [more (step%L.sumRound_8 _)]
  change Done s (exec (j+28) (Rounding.entry true) b) n _
  rw [segment_exec run]
  have frame : Frame s t (.X30 :: mathRegs) :=
    (call.weaken (by decide)).trans (fr.weaken (by decide))
  exact (checked out ((frame.reg _ (by decide)).trans sign) ok pos hi (by omega)).before frame

theorem rounded (num : Number p x s) (sign : s.get .X23 = signWord neg)
    (valid : Valid p x) (lo : n+72 ≤ gas) :
    Done s (exec gas pc%L.sumRound s) n (Spec.MBF.finish p neg x) :=
  roundedWide num sign (valid.imp_right fun h => ⟨h.1,h.2.1,by have := h.2.2; omega⟩) lo

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
