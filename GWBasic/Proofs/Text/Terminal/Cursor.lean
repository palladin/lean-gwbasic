import GWBasic.Proofs.Text.Terminal.Visibility

/-! A supplied column is one-based. The saved print column counts from zero and survives the cursor visibility sequence. -/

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


structure Coordinates (s : CPU.State) (row col vis : Option Nat) : Prop where
  rowSmall : Small row
  colSmall : Small col
  visSmall : Small vis
  rowValue : s.get .X3 = .ofNat 64 (code row)
  colValue : s.get .X5 = .ofNat 64 (code col)
  visValue : s.get .X7 = .ofNat 64 (code vis)

theorem Coordinates.keep (buf : Coordinates s row col vis) (fr : Frame s t rs)
    (first : XReg.X3 ∉ rs := by decide) (second : XReg.X5 ∉ rs := by decide)
    (third : XReg.X7 ∉ rs := by decide) : Coordinates t row col vis :=
  ⟨buf.rowSmall,buf.colSmall,buf.visSmall,(fr.reg _ first).trans buf.rowValue,
    (fr.reg _ second).trans buf.colValue,(fr.reg _ third).trans buf.visValue⟩

def validColumn (col : Option Nat) := ∀ j, col = some j → 1 ≤ j ∧ j ≤ 80

def placed (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) (col vis : Option Nat) :=
  output (encoded (cursorText vis))
    (lift env (Spec.advance .terminal
      {env.state w pending with column := col.elim env.column (· - 1)} ⟨loc,rest xs,lines⟩))

theorem shape (h : Ending w env shadow r loc lines last xs textpc%L.cursorShape s m)
    (buf : Coordinates s row col vis) (ok : validColumn col) (enough : 1400025 ≤ gas) :
    Matches (Related P) (placed w env pending loc lines xs col vis)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 2
  obtain ⟨a,next,run⟩ := h.optional buf.colSmall buf.colValue (textstep%L.cursorShape _)
    (fun t => textstep%L.cursorShape_4 t) k
  rw [run]
  cases col with
  | none => exact visible next buf.visSmall buf.visValue (by omega)
  | some i =>
    obtain ⟨lo,hi⟩ := ok i rfl
    have value : s.get .X5 = .ofNat 64 i := buf.colValue
    rw [ite_eq_right (by simp)] at next
    obtain ⟨j,rfl⟩ := splitGas k 1
    obtain ⟨b,last,step⟩ := next.column (Frame.refl.put (by decide)) (textstep%L.cursorShape_8 _)
      (i-1) (by omega) (by
        rw [get_put,ite_eq_left rfl,get_compared,value]
        exact BitVec.ofNat_sub_ofNat_of_le _ 1 (by decide) lo) j
    rw [step]
    exact visible last buf.visSmall (by rw [get_put,ite_eq_right (by decide),get_compared];exact buf.visValue)
      (by omega)

end GWBasic.Proofs.Text.Terminal
