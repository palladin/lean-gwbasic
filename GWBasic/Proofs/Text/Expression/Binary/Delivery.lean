import GWBasic.Proofs.Text.Expression.Warning
import GWBasic.Proofs.Text.Expression.Binary.Apply
import GWBasic.Proofs.Interactive.Division.Result
import GWBasic.Proofs.Text.Control.Failure

/-! Ordinary arithmetic returns to the enclosing expression. Warnings are emitted before the return and reset the column. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Kraken.AArch64 (MachineState)
open Statement (Fragment)
open Control (Correction)
open Spec (Code Datum)
open Temps (At)
open Spec.Session (perform)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs : Code} {P : Invariant} {last : Nat} {n : Nat} {pending : Spec.Pending} {k : Success}
  {st : Stack}

namespace Binary

open Control.Path (exec)
open Spec (Evaluation Value)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome)

def evaluated (e : Evaluation Value) : Spec.Action Datum := do
  return .num (← Spec.Action.liftEval e)

theorem warns (z : Value) (k : Action.Done Datum) :
    perform .terminal (env.state w pending) loc env (evaluated (.overflow (.ok z))) k =
      output "Overflow\r\n".toUTF8.data.toList (k env (env.reset.state w pending) (.num z)) := by
  rw [evaluated,Spec.Action.liftEval,Action.bind,Action.bind,Action.write]
  rfl

theorem divides (z : Value) (k : Action.Done Datum) :
    perform .terminal (env.state w pending) loc env (evaluated (.divisionByZero (.ok z))) k =
      output "Division by zero\r\n".toUTF8.data.toList (k env (env.reset.state w pending) (.num z)) := by
  rw [evaluated,Spec.Action.liftEval,Action.bind,Action.bind,Action.write]
  rfl

theorem delivery {result : Evaluation Value} (repair : Correction P) (pending : Spec.Pending)
    (k : Action.Done Datum) (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (out : Outcome s (Interactive.Entry.Scan.Extended.exec gas pc s) (budget st xs) result)
    (cont : Result P w shadow r loc lines last dst st n xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (evaluated result) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have final : region.cut textpc%L.atomReady = true := by decide +kernel
  cases out with
  | @ok g t z le fr val path =>
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.machine.rep
      (path.trans (Block.exit final g t))
    have after : At n textpc%L.atomReady t u := ⟨rep,h.machine.area.upper kept⟩
    rw [same]
    exact cont (h.move fr after kept) ⟨.num val,fun _ => nofun⟩ le
  | @overflow g t le fr path =>
    have err : region.cut textpc%L.overflow = true := by decide +kernel
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.machine.rep
      (path.trans (Block.exit err g t))
    have after : At n textpc%L.overflow t u := ⟨rep,h.machine.area.upper kept⟩
    rw [same]
    exact (h.move fr after kept).active.fail repair .overflow pending (by unfold budget at le;omega)
  | @warning g t z le fr column val path | @zero g t z le fr column val path =>
    unfold Spec.emit Interactive.Entry.Scan.Extended.exec at path
    rw [Block.exit final g t] at path
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region := region) h.machine.rep path
    have after : At n textpc%L.atomReady t u := ⟨rep,h.machine.area.upper kept⟩
    rw [same]
    first | rw [warns] | rw [divides]
    exact Interactive.Entry.output_match _
      (cont (h.update fr after kept 0 (Nat.zero_le _) column) ⟨.num val,fun _ => nofun⟩ le)

end Binary
end GWBasic.Proofs.Text.Expression
