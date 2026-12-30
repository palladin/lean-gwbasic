import GWBasic.Proofs.Text.Terminal.Position
import GWBasic.Proofs.Text.Terminal.Limit

/-! A missing row selects the column-only form. An explicit row must be between 1 and 25. -/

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


def coordinate (limit : Nat) (arg : Option Nat) : Bool :=
  arg.all (fun r => r > 0 && r ≤ limit)

def rowResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (row col vis : Option Nat) :=
  if coordinate 25 row then movement w env pending loc lines xs row col vis
  else failure w env pending loc

theorem checkRow (h : Ending w env shadow r loc lines last xs textpc%L.checkRow s m)
    (buf : Coordinates s row col vis) (ok : validColumn col) (enough : 1400201 ≤ gas) :
    Matches (Related P) (rowResult w env pending loc lines xs row col vis)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional buf.rowSmall buf.rowValue (textstep%L.checkRow _)
    (fun t => textstep%L.checkRow_4 t) k
  rw [rowResult,run]
  have fr : Frame s (compared s .X3 256) [] := Frame.refl.cmp
  cases row with
  | none => exact columnOnly next (buf.keep fr) ok (by omega)
  | some i =>
    have small : i ≤ 256 := buf.rowSmall.le
    have value : (compared s .X3 256).get .X3 = .ofNat 64 i := buf.rowValue
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 1
    obtain ⟨b,nonzero,eq⟩ := next.nonzero small value (textstep%L.checkRow_8 _) g
    rw [eq]
    by_cases zero : i = 0
    · subst i
      exact nonzero.illegal (by omega)
    rw [ite_eq_right zero] at nonzero
    obtain ⟨q,rfl⟩ := splitGas g 2
    obtain ⟨c,last,step⟩ := nonzero.maximum small value (j:=25) (by decide)
      (textstep%L.checkRow_12 _) rfl (fun x => textstep%L.checkRow_16 x) q
    rw [step]
    by_cases large : 25 < i
    · rw [ite_eq_left large] at last
      rw [ite_eq_right (by simp [coordinate];omega)]
      exact last.illegal (by omega)
    · rw [ite_eq_right large] at last
      rw [ite_eq_left (by simp [coordinate];omega)]
      exact withRow last (buf.keep fr.cmp) ok (by omega)

end GWBasic.Proofs.Text.Terminal
