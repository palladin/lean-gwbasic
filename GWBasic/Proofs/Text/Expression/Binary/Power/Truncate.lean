import GWBasic.Proofs.Text.Expression.Binary.Power.Restore
import GWBasic.Proofs.Interactive.Conversion.Storage

/-! The two truncation shifts always leave a normalized 24-bit single with an empty rounding byte. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec (Value Evaluation)
open Spec.Power
variable {x y : Binary} {a b i j n m : Nat}

open Core AArch64 Interactive
open Control.Path (exec)
open Control.Path renaming more → silent
open Interactive.Entry (Frame compared get_put get_compared compared_eq compared_ge compared_lt tested_eq get_tested splitGas)
open Kraken.AArch64 (XReg)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {u v : Word} {rs : List XReg}

open Spec.MBF (Magnitude largest)
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
variable {neg : Bool}


def scaled (x : Binary) : Magnitude :=
  let extra := if x.e < 23 then 1 else 0
  ⟨(x.m >>> (40+extra)) <<< (8+extra), x.e+129⟩

theorem aligned (h : Normal x) :
    2^31 ≤ (scaled x).m ∧ (scaled x).m < 2^32 ∧ (scaled x).m % 256 = 0 := by
  obtain ⟨lo,hi⟩ := h
  unfold scaled
  split <;> simp only [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq] <;> omega

theorem exactRound (h : Normal x) :
    (scaled x).rounded .single true = scaled x := by
  obtain ⟨_,hi,zero⟩ := aligned h
  have stop : ¬ (scaled x).m / 256 ≥ 2^24 := by omega
  have eq : (scaled x).m / 256 * 256 = (scaled x).m := by omega
  simp [Magnitude.rounded,zero,Spec.MBF.Precision.width,stop,eq]

theorem single (h : Normal x) (neg : Bool) :
    toSingle neg x =
      if x.e + 129 < 1 then .ok (.zero .single)
      else if x.e + 129 < 256 then .ok (Spec.MBF.pack .single neg (scaled x))
      else .overflow (.ok (largest .single false)) := by
  change (do
    let (result, overflow) := Spec.MBF.finish .single neg (scaled x)
    if overflow then return ← Evaluation.overflow (.ok (largest .single false))
    return result : Evaluation Value) = _
  rw [Spec.MBF.finish,exactRound h]
  have e : (scaled x).e = x.e + 129 := rfl
  by_cases lo : x.e + 129 < 1
  · rw [ite_eq_right (by omega : ¬ (scaled x).e > 255),ite_eq_left lo]
    have z : Spec.MBF.pack .single neg (scaled x) = .zero .single := by
      simp [Spec.MBF.pack,show (scaled x).e ≤ 0 by omega]
      rfl
    rw [z];rfl
  rw [ite_eq_right lo]
  by_cases hi : x.e + 129 < 256
  · rw [ite_eq_right (by omega : ¬ (scaled x).e > 255),ite_eq_left hi];rfl
  rw [ite_eq_left (by omega : (scaled x).e > 255),ite_eq_right hi];rfl

end GWBasic.Proofs.Text.Expression.Binary.Power
