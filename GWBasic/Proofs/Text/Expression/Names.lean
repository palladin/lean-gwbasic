import GWBasic.Proofs.Text.Expression.Symbols.Variable
import GWBasic.Proofs.Text.Expression.Symbols.Heap.Correct
import GWBasic.Proofs.Text.Expression.Builtin.Ascii
import GWBasic.Proofs.Text.Expression.Builtin.Length
import GWBasic.Proofs.Text.Expression.Builtin.Str.Correct
import GWBasic.Proofs.Text.Expression.Builtin.Val.Correct
import GWBasic.Proofs.Text.Expression.Builtin.Peek
import GWBasic.Proofs.Text.Expression.Builtin.Floor.Correct
import GWBasic.Proofs.Text.Expression.Builtin.Mid.Correct
import GWBasic.Proofs.Text.Expression.Builtin.Repeat.Correct
import GWBasic.Proofs.Text.Expression.Builtin.Character

/-! Complete the shared parser and routing for named primaries. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Kraken.AArch64 (MachineState)
open Statement (Fragment)
open Control (Correction)
open Spec (Code)
open Builtin (Fn Operation)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s : CPU.State} {m : MachineState} {gas : Nat} {r : Fragment}
  {xs ys : Code} {P : Invariant} {last : Nat} {n : Nat} {fuel : Nat} {pending : Spec.Pending}
  {k : Success} {st : Stack}

theorem builtin (repair : Correction P) (f : Fn) : Operation P f := by
  cases f with
  | chr => exact Builtin.character repair
  | string => exact Builtin.Repeat.correct repair
  | asc => exact Builtin.ascii repair
  | val => exact Builtin.Val.correct repair
  | mid => exact Builtin.Mid.correct repair
  | str => exact Builtin.Str.correct repair
  | int => exact Builtin.Floor.correct repair
  | peek => exact Builtin.peek repair
  | len => exact Builtin.length repair

theorem named (repair : Correction P) : Named P := by
  intro w shadow env r loc lines last dst st n xs s m gas fuel pending k sub h init kind depth enough cont
  rcases kind with var | fn
  · rw [var] at h
    exact Symbols.variableRead repair (Symbols.Heap.correct repair) pending k sub h init var depth enough cont
  · rw [fn] at h
    obtain ⟨f,ys,rfl⟩ := Fn.decode h.input.toTail.toTokens fn
    exact Builtin.call repair (Builtin.after repair (builtin repair f)) sub pending k h depth enough cont

end GWBasic.Proofs.Text.Expression
