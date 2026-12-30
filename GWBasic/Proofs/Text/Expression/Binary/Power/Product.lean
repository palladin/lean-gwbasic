import GWBasic.Proofs.Text.Expression.Binary.Power.Instructions
import GWBasic.Proofs.Interactive.Multiplication.Bounds

/-! The high half of the 128-bit product determines whether the binary exponent increases. The low half supplies the extra bit when it does not. -/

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


open Interactive.Entry.Arithmetic.Multiply (highProduct_toNat)

def man (x : Binary) : Word := .ofNat 64 x.m
def exp (x : Binary) : Word := .ofInt 64 x.e

theorem Normal.word (h : Normal x) : (man x).toNat = x.m :=
  Nat.mod_eq_of_lt h.2

theorem carry (hx : Normal x) (hy : Normal y) :
    (CPU.highProduct (man x) (man y)).toInt < (0 : Word).toInt ↔ 2^127 ≤ x.m*y.m := by
  rw [show (0 : Word).toInt = 0 by rfl, BitVec.toInt_eq_toNat_cond,
    highProduct_toNat,hx.word,hy.word]
  have hi := Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2
  split <;> omega

theorem high (hx : Normal x) (hy : Normal y) (c : 2^127 ≤ x.m*y.m) :
    CPU.highProduct (man x) (man y) = man (product x y) ∧
    exp x + exp y + 1 = exp (product x y) := by
  constructor
  · rw [←BitVec.toNat_inj, highProduct_toNat, hx.word, hy.word, (hx.product hy).word]
    simp only [product,ite_eq_left c,Nat.shiftRight_eq_div_pow]
  · simp only [product,exp,ite_eq_left c,BitVec.ofInt_add];rfl

theorem low (hx : Normal x) (hy : Normal y) (c : ¬2^127 ≤ x.m*y.m) :
    ((man x * man y) >>> (63 : Nat)) + (CPU.highProduct (man x) (man y) <<< (1 : Nat)) =
      man (product x y) ∧ exp x + exp y = exp (product x y) := by
  constructor
  · rw [←BitVec.toNat_inj, (hx.product hy).word]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      highProduct_toNat, BitVec.toNat_mul,hx.word,hy.word,product,ite_eq_right c,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  · simp only [product,exp,ite_eq_right c,Int.add_zero,BitVec.ofInt_add]

end GWBasic.Proofs.Text.Expression.Binary.Power
