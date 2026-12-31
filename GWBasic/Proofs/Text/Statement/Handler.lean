import GWBasic.Proofs.Text.Control.Invalid
import GWBasic.Proofs.Text.Control.SourceAt

/-! A statement sees the same interface whether it came from the prompt
or a numbered line. The entry lemmas recover the source address and
active machine state from each representation. -/

namespace GWBasic.Proofs.Text

open Core AArch64 Interactive
open Control (Active SourceAt)
open Statement (Handler Command Cursor body handler)

variable {w shadow : Spec.Workspace} {env : Runtime} {P : Invariant} {op : Handler}

/-- At the selected PC the cursor points to the first token, the temporary
string count is zero and the full statement budget is available. -/
def Statement.Handler.Correct (op : Handler) (P : Invariant) : Prop :=
  ∀ {w shadow env s m last gas} (cmd : Command w env),
    handler (body cmd.row) = op →
    SourceAt w shadow cmd.row s cmd.loc cmd.following last →
    Active w env shadow cmd.loc cmd.following op.pc s m →
    Cursor last (body cmd.row) s →
    Mem.loadBytes m.data.dmem 65944 8 = some Zero.bytes →
    Statement.reserve ≤ gas →
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m))

theorem Statement.Direct.handle (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = op) (step : op.Correct P) :
    Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact step cmd.command eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.scratch cmd.enough

theorem Control.Running.handle (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = op) (step : op.Correct P) :
    Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact step cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.scratch cmd.enough

end GWBasic.Proofs.Text
