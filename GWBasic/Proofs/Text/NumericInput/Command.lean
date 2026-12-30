import GWBasic.Proofs.Text.NumericInput.Enter
import GWBasic.Proofs.Text.NumericInput.Receive
import GWBasic.Proofs.Text.Control.Invalid

/-! The direct and stored forms of INPUT suspend the same request. -/

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active SourceAt Tokens)
open Statement (Fragment Command normalized handler body Cursor)
open Spec (Code)
open Kraken.AArch64 (MachineState)

variable {w shadow : Spec.Workspace} {env : Runtime} {s : CPU.State}
  {m : MachineState} {xs : Code} {last gas : Nat} {P : Invariant}

theorem spec (cmd : Command w env) (start : normalized cmd.row = .keyword .input :: xs)
    (a : Tokens xs) : cmd.spec = response env w cmd.pending cmd.loc cmd.following xs := by
  have source := Statement.semantic cmd.ok
  rw [start] at source
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .input :: Record.unpack xs at source
  rw [Command.spec]
  delta Spec.Session.dispatch
  dsimp only
  rw [source]
  change Spec.Session.lift env (Spec.execute .terminal (env.state w cmd.pending)
    ⟨cmd.loc,cmd.row.source.body,cmd.following⟩) = _
  rw [Spec.execute]
  dsimp only
  rw [Entry.Flow.parse_command source (by decide),response,parsed,Expression.args,Expression.rest,←a.source]
  rfl

theorem command (inc : Includes P) (cmd : Command w env)
    (eq : handler (body cmd.row) = .input)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.inputCmd s m)
    (cur : Cursor last (body cmd.row) s) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens⟩ := Control.starts (k := .input) cmd.ok eq
  rw [spec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  exact enter inc cmd.ok first src a cur (Nat.le_trans (by decide) enough) cmd.pending

theorem direct (inc : Includes P) (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .input) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact command inc cmd.command eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.enough

theorem stored (inc : Includes P) (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .input) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact command inc cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.enough

end GWBasic.Proofs.Text.NumericInput
