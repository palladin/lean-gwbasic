import GWBasic.Proofs.Text.Print.Using.Remaining
import GWBasic.Proofs.Text.Print.Number

/-! Resolve each register instruction in the fixed field rendering loop against the linked image. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}


verify_text L.renderField .. L.fieldPut_4
verify_text L.fieldPut_12 .. L.fieldPut_32
verify_text L.fieldPut_40 .. L.fieldMore_16
verify_text L.fieldLength .. L.fieldLength
verify_text L.fieldLength_8 .. L.fieldLength_24
verify_text L.fieldLength_32 .. L.fieldPad_4
verify_text L.fieldPad_12 .. L.fieldPad_20

end GWBasic.Proofs.Text.Print.Using
