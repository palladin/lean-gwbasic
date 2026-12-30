import GWBasic.Proofs.Text.Expression.Binary.Power.Warnings
import GWBasic.Proofs.Text.Expression.Binary.Power.Underflow

/-! Return a computed power to the enclosing expression or deliver the exact diagnostic. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}


theorem deliver (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs pc s m) (exit : Exit pc s ans)
    (enough : budget st xs + 65 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated ans) k)
      (Console.cycle .terminal gas (.running none m)) := by
  cases exit with
  | ok val => exact cont h ⟨.num val,fun _ => nofun⟩ (by omega)
  | illegal => exact h.active.fail repair .illegal pending (by unfold budget at enough;omega)
  | zero tag => exact delivery repair pending k h (zero tag (by omega)) cont
  | warn tag sign => exact delivery repair pending k h (warning tag sign (by omega)) cont
  | divide tag sign =>
    exact delivery repair pending k h (Entry.Scan.Extended.Arithmetic.byZero
      (p := .single) (neg := false) tag sign enough) cont

theorem Concludes.run (repair : Correction P) (pending : Spec.Pending) (k : Action.Done Datum)
    (h : Top w env shadow r loc lines last dst st n xs pc s m) (path : Concludes cost pc s ans)
    (enough : budget st xs + cost + 65 ≤ gas)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated ans) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨ep,t,fr,q,exit⟩ := path
  obtain ⟨i,rfl⟩ := splitGas gas cost
  obtain ⟨g,u,le,atEnd,upper,eq⟩ := h.machine.walk q i
  rw [eq]
  exact deliver repair pending k (h.move fr atEnd upper) exit (by omega) cont

end GWBasic.Proofs.Text.Expression.Binary.Power
