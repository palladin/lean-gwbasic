import GWBasic.Proofs.Text.NumericInput.Store

/-! The second pass branches past the validation shortcut. X8 selects the target width while X2 still holds the destination address. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Statement (Fragment Rest)
open Expression (Input args rest PointerAt)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf
open Spec (NumericType Request Variable)
variable {r : Fragment} {i : Fin 26} {kind : NumericType} {tail ds : Code}
  {names : List Variable} {req : Request} {stop : Nat}
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {m u' : Kraken.AArch64.MachineState} {reg : XReg}
open Entry.Flow.Input (pairRegs)
open Entry.Flow.Input (lastSpec moreSpec missing)
open Control (Active Live SourceAt)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
variable {P : Invariant} {pairs : List (Variable × Value)}
open Entry.Packed (width)
open Entry.Scan.Extended.Conversion (inputSite deliveryRegs callRegs)
open Assignment (bank)
variable {input : Value} {budget : Nat}

open Entry.Scan.Extended.Conversion

theorem widthPath (mode : s.get .X6 = 63996) (dest : s.get .X2 = .ofNat 64 (slot i kind)) :
    ∃ t, Path 12 textpc%L.inputValue s textpc%L.inputValue_16 t ∧
      Frame s t [.X0,.X8,.X30] ∧ t.get .X8 = width kind := by
  have check := steps% L.inputValue .. L.inputValue_8 from s
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,mode] at check
  rw [ite_eq_right (by decide)] at check
  let a := compared (s.put .X0 63995) .X6 63995
  have fa : Frame s a [.X0] := (Frame.refl.put (by decide)).cmp
  obtain ⟨t,path,ft,fmt⟩ := Scalar.widthCall (dst:=textpc%L.inputValue_16)
    ((fa.reg _ (by decide)).trans dest) (textstep%L.inputValue_12 _)
  exact ⟨t,check.add path,(fa.weaken (by decide)).trans (ft.weaken (by decide)),fmt⟩

theorem overflowColumn (a : Active w env.reset shadow loc lines pc s m)
    (fr : Frame s t deliveryRegs) (zero : t.get .X13 = 0)
    (rep : Block.Represents (located dst t) u') (high : CPU.PreservesUpper m.data u'.data) :
    Active w env.reset shadow loc lines dst t u' :=
  ⟨a.toLive.move fr rep high,
    a.origin.keep (fr.reg _ (by decide)) (fr.reg _ (by decide)) (fr.reg _ (by decide)),
    zero,a.frames.same fr.mem⟩

end GWBasic.Proofs.Text.NumericInput
