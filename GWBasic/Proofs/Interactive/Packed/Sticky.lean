import GWBasic.Proofs.Interactive.Packed.RoundChoice

/-! The two low bits lost in multiplication are represented by a
sticky low bit. Its value is computed without a bitwise OR instruction. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Packed

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF (Precision Magnitude)
variable {s t : CPU.State} {prec : Precision} {x : Magnitude}

theorem sticky_one (m : Nat) : m ||| 1 = 1 + m/2 * 2 := by
  have odd : (m ||| 1) % 2 = 1 := by simp
  have half : (m ||| 1) / 2 = m / 2 := by rw [Nat.or_div_two]; simp
  omega

theorem mul_normal (ok : Normal prec x.m) :
    Normal prec (x.timesTen prec).m ∧
      x.e + 3 ≤ (x.timesTen prec).e ∧ (x.timesTen prec).e ≤ x.e + 4 := by
  by_cases large : x.m + x.m/4 ≥ 2^(prec.width + 8) <;>
    by_cases rem : x.m % 4 = 0 <;>
    simp only [Magnitude.timesTen, large, ite_true, ite_false, bne_iff_ne, ne_eq, rem,
      not_true_eq_false, not_false_eq_true, sticky_one] <;>
    cases prec <;> simp [Normal, Precision.width] at ok large ⊢ <;> omega

namespace Multiply

def sum (m : Nat) := m + m/4
def adjust (prec : Precision) (m : Nat) :=
  if sum m ≥ 2^(prec.width + 8) then sum m / 2 else sum m
def delta (prec : Precision) (m : Nat) : Int :=
  if sum m ≥ 2^(prec.width + 8) then 4 else 3

private theorem update (w : Word) :
    ((1 : Word) + ((w/2) <<< (1 : Nat))).toNat = w.toNat ||| 1 := by
  rw [sticky_one, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_udiv, Nat.shiftLeft_eq]
  have := w.isLt
  change (1 + w.toNat/2*2 % 2^64) % 2^64 = _
  omega

theorem sticky (s : CPU.State) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+7) pc%L.sticky s = segment g (CPU.returnPC s .X30) t ∧
      Frame s t [.X0, .X20, .X17] ∧ (t.get .X17).toNat =
        if s.get .X21 = 0 then (s.get .X17).toNat else (s.get .X17).toNat ||| 1 := by
  scan_segment L.sticky .. L.sticky_4
  by_cases zero : s.get .X21 = 0#64
  · rw [ite_eq_left (by simp [compared_eq, zero]), internal (step%L.mulDone _), ite_eq_left (by exact zero)]
    exact ⟨_, _, by omega, rfl, Frame.refl.cmp, rfl⟩
  · rw [ite_eq_right (by simp [compared_eq, zero]), ite_eq_right (by exact zero)]
    scan_segment L.sticky_8 .. L.mulDone
    let u := ((compared s .X21 0).put .X0 2).put .X20 (s.get .X17 / 2)
    let t := (u.put .X17 1).put .X17 (1 + ((s.get .X17 / 2) <<< (1 : Nat)))
    have fr : Frame s t [.X0, .X20, .X17] :=
      (((Frame.refl.cmp.put (by decide)).put (by decide)).put (by decide)).put (by decide)
    refine ⟨gas, t, Nat.le_refl _, ?_, fr, ?_⟩
    · rw [← fr.ret]; simp [get_put, get_compared, t, u]
    · rw [show t = (u.put _ _).put _ _ from rfl, get_put, ite_eq_left rfl, update]

end Multiply
end Packed
end_images

end GWBasic.Proofs.Interactive.Entry
