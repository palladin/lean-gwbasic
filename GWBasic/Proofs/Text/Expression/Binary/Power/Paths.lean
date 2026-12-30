import GWBasic.Proofs.Text.Expression.Binary.Power.Product
import GWBasic.Proofs.Text.Expression.Steps

/-! Register frames for the power routine’s accumulator and factor. -/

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


structure Acc (s : CPU.State) (x : Binary) : Prop where
  m : s.get .X16 = man x
  e : s.get .X8 = exp x

structure Factor (s : CPU.State) (x : Binary) : Prop where
  m : s.get .X17 = man x
  e : s.get .X14 = exp x

theorem Acc.frame (h : Acc s x) (fr : Frame s t rs) (m : XReg.X16 ∉ rs := by decide)
    (e : XReg.X8 ∉ rs := by decide) : Acc t x :=
  ⟨(fr.reg _ m).trans h.m,(fr.reg _ e).trans h.e⟩

theorem Factor.frame (h : Factor s x) (fr : Frame s t rs) (m : XReg.X17 ∉ rs := by decide)
    (e : XReg.X14 ∉ rs := by decide) : Factor t x :=
  ⟨(fr.reg _ m).trans h.m,(fr.reg _ e).trans h.e⟩

end GWBasic.Proofs.Text.Expression.Binary.Power
