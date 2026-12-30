import GWBasic.Proofs.Text.Terminal.CheckRow
import GWBasic.Proofs.Text.Terminal.ReadWidth

/-! Compare the column against the width read from the running interpreter, including the default value at boot. -/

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


def columnResult (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (row col vis : Option Nat) :=
  if coordinate env.width col then rowResult w env pending loc lines xs row col vis
  else failure w env pending loc

theorem checkColumn (h : Ending w env shadow r loc lines last xs textpc%L.checkColumn s m)
    (buf : Coordinates s row col vis) (enough : 1400211 ≤ gas) :
    Matches (Related P) (columnResult w env pending loc lines xs row col vis)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional buf.colSmall buf.colValue (textstep%L.checkColumn _)
    (fun t => textstep%L.checkColumn_4 t) k
  rw [columnResult,run]
  have fr : Frame s (compared s .X5 256) [] := Frame.refl.cmp
  cases col with
  | none => exact checkRow next (buf.keep fr) (by simp [validColumn]) (by omega)
  | some i =>
    have small : i ≤ 256 := buf.colSmall.le
    have value : (compared s .X5 256).get .X5 = .ofNat 64 i := buf.colValue
    rw [ite_eq_right (by simp)] at next
    obtain ⟨g,rfl⟩ := splitGas k 1
    obtain ⟨b,nonzero,eq⟩ := next.nonzero small value (textstep%L.checkColumn_8 _) g
    rw [eq]
    by_cases zero : i = 0
    · subst i
      exact nonzero.illegal (by omega)
    rw [ite_eq_right zero] at nonzero
    obtain ⟨q,rfl⟩ := splitGas g 5
    obtain ⟨f,t,c,le,active,keep,num,path⟩ := readWidth nonzero.active (dst:=textpc%L.checkColumn_16)
      (textstep%L.checkColumn_12 _) q
    have limit := widthBound active.saved.persistent
    obtain ⟨z,rfl⟩ := splitGas f 2
    obtain ⟨d,last,step⟩ := (nonzero.move keep active).maximum small
      ((keep.reg _ (by decide)).trans value) (j:=env.width) (by omega)
      (textstep%L.checkColumn_16 _) (by simpa using num) (fun x => textstep%L.checkColumn_20 x) z
    rw [path,step]
    by_cases large : env.width < i
    · rw [ite_eq_left large] at last
      rw [ite_eq_right (by simp [coordinate];omega)]
      exact last.illegal (by omega)
    · rw [ite_eq_right large] at last
      rw [ite_eq_left (by simp [coordinate];omega)]
      exact checkRow last ((buf.keep fr).keep keep.cmp) (by
        intro j eq; cases eq;omega) (by omega)

end GWBasic.Proofs.Text.Terminal
