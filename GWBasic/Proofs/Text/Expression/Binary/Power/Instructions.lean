import GWBasic.Proofs.Text.Expression.Binary.Power.Exponents
import GWBasic.Proofs.Text.Expression.Path

/-! Check the integer and fractional loops against the linked image. Stack accesses are checked separately. -/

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


verify_text L.powerInteger .. L.powerCarry_4
verify_text L.powerFraction_4 .. L.skipRoot_4
verify_text L.powerReady_8 .. L.scaleFull_8

end GWBasic.Proofs.Text.Expression.Binary.Power
