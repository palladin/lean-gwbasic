import GWBasic.Proofs.Text.Assignment.Start
import GWBasic.Proofs.Text.Assignment.Implicit
import GWBasic.Proofs.Text.Statement.Handler

/-! A single assignment routine covers both spellings in direct and stored execution. -/

namespace GWBasic.Proofs.Text.Assignment

open Expression
open Core AArch64 Interactive
open Control (Active SourceAt)
open Kraken.AArch64 (MachineState)
open Statement (normalized handler body Command Cursor)
open Spec (Code Binding)
open Temps (Count)
open Evaluation
open Expression.Symbols
open Entry.Flow.Assignment (name)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {s : CPU.State}
  {m : MachineState} {gas : Nat} {xs : Code} {P : Invariant} {last : Nat} {a : Nat} {c : Char}
  {pending : Spec.Pending} {tail : Code} {row : Binding}

theorem implicitSpec (cmd : Command w env) (start : handler (body cmd.row) = .assignment) :
    cmd.spec = run w env cmd.pending cmd.loc cmd.following (normalized cmd.row) := by
  obtain ⟨_,c,xs,first,unknown,split⟩ := implicitInput cmd start
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [Statement.semantic cmd.ok,split,run,first]
  generalize name : Spec.identifier (.char c :: xs) = result at unknown ⊢
  obtain ⟨word,tail⟩ := result
  change word ∉ Statement.commandNames at unknown
  simp only
  split
  all_goals try exact False.elim (unknown (by decide))
  rfl

theorem correct (cmd : Command w env)
    (start : handler (body cmd.row) = .assignment)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.assign s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  have input := (implicitInput cmd start).1
  rw [implicitSpec cmd start]
  rw [Statement.physical cmd.ok] at cur
  have h : Focus w env shadow cmd.row cmd.loc cmd.following last 0 (normalized cmd.row) textpc%L.assign s m :=
    ⟨cmd.ok,input,src,a,cur,scratch,by simpa using input.length⟩
  exact assign h (by unfold Statement.reserve at enough;have := Evaluation.bound input;omega)

theorem direct (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .assignment) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

theorem storedImplicit (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .assignment) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq correct

theorem directLet (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .letVar) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq explicit

theorem storedLet (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .letVar) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq explicit

end GWBasic.Proofs.Text.Assignment
