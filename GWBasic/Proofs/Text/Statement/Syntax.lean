import GWBasic.Proofs.Text.Statement.Reserved
import GWBasic.Proofs.Interactive.Lexical.Scan

/-! Any command routed to syntax by the tag table produces the
same diagnostic without touching user storage. -/

namespace GWBasic.Proofs.Text.Statement

open Interactive
open Interactive.Entry.Store.Extended (CodeOK tag printable_byte)
open Interactive.Entry.Flow (Shape)
open Spec (Code Token)
open Spec.Parser (skipSeparators splitStatement)

variable {w : Spec.Workspace} {env : Runtime} {packed : Spec.Workspace}

private theorem character (cmd : Command w env) {c : Char} {xs : Code}
    (start : normalized cmd.row = .char c :: xs)
    (test : route c.toNat.toUInt8 = .syntaxError) (quote : c.toNat.toUInt8 ≠ 39) :
    cmd.spec = cmd.error .syntaxError := by
  by_cases large : 126 < c.toNat
  · exact reserved_error cmd start large test
  have parsed := semantic cmd.ok
  rw [start] at parsed
  change skipSeparators cmd.row.source.body = Record.expandByte c ++ Record.unpack xs at parsed
  rw [Record.expandByte,ite_eq_left (Nat.le_of_not_gt large),List.singleton_append] at parsed
  have shape := cmd.row.shape.separators
  rw [parsed] at shape
  have upper := shape.char rfl
  have ok := cmd.normal
  rw [start] at ok
  have no : ∀ b : UInt8, route b = .syntaxError → (Char.ofNat b.toNat).isLower = false →
      (Char.ofNat b.toNat).isAlpha = false := by decide +kernel
  specialize no c.toNat.toUInt8 test
  rw [char_code ok] at no
  have ap : c ≠ '\'' := fun eq => quote (by subst c; rfl)
  have colon : c ≠ ':' := by
    have stop := List.head?_dropWhile_not (fun t => t == Token.char ' ' || t == .char ':') cmd.row.source.body
    unfold skipSeparators at parsed
    rw [parsed] at stop
    exact (show c ≠ ' ' ∧ c ≠ ':' by simpa using stop).2
  have stmt : (splitStatement (skipSeparators cmd.row.source.body)).1 =
      .char c :: (splitStatement.split false (decide (c = '"')) (Record.unpack xs)).1 := by
    rw [parsed,splitStatement]
    · by_cases qt : c = '"'
      · subst c; rfl
      · simp [splitStatement.split,ap,colon,qt, show (Token.char c == .keyword .data) = false by rfl]
    all_goals simp [ap]
  exact invalid_spec cmd stmt (nonletter (no upper))

theorem syntax_spec (cmd : Command w env)
    (h : handler (body cmd.row) = .syntaxError) : cmd.spec = cmd.error .syntaxError := by
  have parsed := semantic cmd.ok
  rw [physical cmd.ok] at h
  cases eq : normalized cmd.row with
  | nil => rw [eq] at h; contradiction
  | cons t xs =>
    rw [eq] at parsed h
    simp only [handler,first_token] at h
    cases t
    case char c =>
      split at h
      · contradiction
      · rename_i ordinary
        exact character cmd eq h (fun same => ordinary (.inr same))
    case' keyword k => cases k <;> try contradiction
    all_goals
      change skipSeparators cmd.row.source.body = _ :: Record.unpack xs at parsed
      rw [Command.spec,Spec.Session.dispatch]
      dsimp only
      rw [parsed]
      change Spec.Session.lift env (Spec.execute .terminal (env.state w cmd.pending)
        ⟨cmd.loc,cmd.row.source.body,cmd.following⟩) = _
      rw [Spec.execute,Spec.parseStatement]
      dsimp only
      rw [parsed]
      rfl

theorem syntax_correct {P : Invariant} (cmd : Direct w env packed) (h : handler (body cmd.row) = .syntaxError) :
    Matches (Related P) cmd.spec cmd.run := by
  change Matches (Related P) cmd.command.spec _
  rw [syntax_spec cmd.command h]
  have ready := cmd.here
  rw [h] at ready
  exact Exit.syntax_error cmd.saved cmd.work ready (Nat.le_trans (by decide : 211 ≤ reserve) cmd.enough)

end GWBasic.Proofs.Text.Statement
