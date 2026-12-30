import GWBasic.Proofs.Text.Expression.Binary.Power.Root

/-! The next fractional bit is in the sign position. Once the shifted register is zero, all remaining factors can be skipped. -/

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

namespace Fraction
variable {bits : Nat}


def word (bits i : Nat) : Word := (BitVec.ofNat 64 bits) <<< (64-i)

theorem final (bits : Nat) : word bits 0 = 0 := by
  simp [word]

theorem sign (bits i : Nat) (len : i < 64) :
    (word bits (i+1)).toInt < (0 : Word).toInt ↔ bits.testBit i = true := by
  rw [show (0:Word).toInt = 0 from rfl,←decide_eq_true_eq (p := (word bits (i+1)).toInt < 0),←BitVec.msb_eq_toInt,
    word,BitVec.msb_shiftLeft]
  simp [BitVec.getMsbD,BitVec.getLsbD_ofNat,show 63-(63-i) = i by omega,
    show 63-i < 64 by omega]
  exact fun _ => len

theorem next (bits i : Nat) (len : i < 64) :
    word bits (i+1) + word bits (i+1) = word bits i := by
  have two (x : Word) : x+x = x <<< (1:Nat) := by
    rw [←BitVec.toNat_inj,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    congr 1
    omega
  rw [two,word,word,←BitVec.shiftLeft_add,show 64-(i+1)+1 = 64-i by omega]

theorem skip (zero : word bits i = 0) (len : i ≤ 64) : fraction bits i x y = y := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    have off : ¬bits.testBit i = true := by
      rw [←sign bits i (by omega),zero];exact Int.lt_irrefl _
    have rest : word bits i = 0 := by rw [←next bits i (by omega),zero];rfl
    rw [fraction]
    dsimp only
    rw [ite_eq_right off]
    exact ih rest (by omega)

end Fraction

end GWBasic.Proofs.Text.Expression.Binary.Power
