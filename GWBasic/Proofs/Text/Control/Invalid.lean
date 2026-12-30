import GWBasic.Proofs.Text.Control.Origin
import GWBasic.Proofs.Text.Statement.Syntax

/-! Stored invalid command tags and CHAIN. A syntax error goes to
the line editor, while a file error goes to the ordinary prompt. -/

namespace GWBasic.Proofs.Text.Control

open Interactive
open Statement (handler body)

variable {w shadow : Spec.Workspace} {env : Runtime} {P : Invariant}

def Running.command (cmd : Running w env shadow) : Statement.Command w env :=
  ⟨cmd.row,cmd.ok,.statement cmd.positionAt,some cmd.row.origin.number,cmd.post.map Row.source⟩

theorem chain_correct (cmd : Running w env shadow) (h : handler (body cmd.row) = .fileError) :
    Matches (Related P) cmd.spec cmd.run := by
  have act := cmd.active
  rw [h] at act
  change Matches _ cmd.command.spec _
  rw [Statement.chain_spec cmd.command h]
  exact act.fileError (.statement cmd.positionAt) (gas := cmd.gas)
    (Nat.le_trans (by decide : 211 ≤ Statement.reserve) cmd.enough)

theorem syntax_correct (repair : Correction P) (cmd : Running w env shadow)
    (h : handler (body cmd.row) = .syntaxError) : Matches (Related P) cmd.spec cmd.run := by
  have act := cmd.active
  rw [h] at act
  change Matches _ cmd.command.spec _
  rw [Statement.syntax_spec cmd.command h]
  exact act.syntaxError repair (.statement cmd.positionAt) (gas := cmd.gas)
    (Nat.le_trans (by decide : 2000000 ≤ Statement.reserve) cmd.enough)

end GWBasic.Proofs.Text.Control
