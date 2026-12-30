import GWBasic.Proofs.Text.Terminal.CheckColumn

/-! Validate the optional visibility flag before either coordinate. Invalid arguments produce no cursor output. -/

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}
open Interactive.Entry.Extended.Diagnostic (Message region exec more)
open Interactive.Entry.Display.Extended (unsignedRegs)
open Interactive.Entry.Flow (output_append)
variable {col row vis : Option Nat}


def locateResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (vs : Args) :=
  if (field vs 2).all (· ≤ 1) then
    columnResult w env pending loc lines xs (field vs 0) (field vs 1) (field vs 2)
  else failure w env pending loc

theorem locate (h : Ending w env shadow r loc lines last xs textpc%L.locateCommand s m)
    (buf : Loaded s vs) (enough : 1400215 ≤ gas) :
    Matches (Related P) (locateResult w env pending loc lines xs vs)
      (Console.cycle .terminal gas (.running none m)) := by
  have values : Coordinates s (field vs 0) (field vs 1) (field vs 2) :=
    ⟨buf.small 0,buf.small 1,buf.small 2,buf.first,buf.second,buf.third⟩
  clear buf
  rw [locateResult]
  generalize field vs 2 = shape at values ⊢
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional values.visSmall values.visValue (textstep%L.locateCommand _)
    (fun t => textstep%L.locateCommand_4 t) k
  rw [run]
  have fr : Frame s (compared s .X7 256) [] := Frame.refl.cmp
  cases shape with
  | none => exact checkColumn next (values.keep fr) (by omega)
  | some i =>
    have small : i ≤ 256 := values.visSmall.le
    have value : (compared s .X7 256).get .X7 = .ofNat 64 i := values.visValue
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 2
    obtain ⟨b,last,step⟩ := next.maximum small value (j:=1) (by decide)
      (textstep%L.locateCommand_8 _) rfl (fun x => textstep%L.locateCommand_12 x) g
    rw [step]
    by_cases large : 1 < i
    · rw [ite_eq_left large] at last
      rw [ite_eq_right (by simp;omega)]
      exact last.illegal (by omega)
    · rw [ite_eq_right large] at last
      rw [ite_eq_left (by simp;omega)]
      exact checkColumn last (values.keep fr.cmp) (by omega)

end GWBasic.Proofs.Text.Terminal
