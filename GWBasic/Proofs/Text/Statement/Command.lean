import GWBasic.Proofs.Text.Statement.EndLine

/-! Source-side view of a command at a statement boundary, shared by
direct execution and stored programs. -/

namespace GWBasic.Proofs.Text.Statement

open Interactive
open Interactive.Entry.Store.Extended (CodeOK)

structure Command (w : Spec.Workspace) (env : Runtime) where
  row : Fragment
  ok : CodeOK row.encoded.body
  pending : Spec.Pending
  loc : Option Nat
  following : List Spec.Line

variable {w : Spec.Workspace} {env : Runtime} {packed : Spec.Workspace}

def Command.spec (cmd : Command w env) :=
  Spec.Session.dispatch .terminal env (env.state w cmd.pending)
    ⟨cmd.loc,cmd.row.source.body,cmd.following⟩

def Command.error (cmd : Command w env) (d : Spec.Diagnostic) :=
  Spec.Session.lift env (Spec.report .terminal (env.state w cmd.pending) cmd.loc d)

theorem Command.normal (cmd : Command w env) : CodeOK (normalized cmd.row) :=
  cmd.ok.sub (List.dropWhile_subset _)

theorem Command.known (cmd : Command w env) : Valid (normalized cmd.row) :=
  ((valid cmd.row.origin).sub cmd.row.suffix.subset).sub (List.dropWhile_subset _)

def Direct.command (cmd : Direct w env packed) : Command w env :=
  ⟨cmd.row,cmd.ok,cmd.pending,none,[]⟩

end GWBasic.Proofs.Text.Statement
