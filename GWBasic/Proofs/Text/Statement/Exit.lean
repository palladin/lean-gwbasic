import GWBasic.Proofs.Text.Statement.New
import GWBasic.Proofs.Text.Control.Report
import GWBasic.Proofs.Text.Statement.ExitCheck

/-! Terminating direct commands, including invalid trailing arguments. -/

namespace GWBasic.Proofs.Text.Statement.Exit

open Core AArch64 Interactive
open Interactive.Entry (Context located afterSpaces)

variable {w : Spec.Workspace} {env : Runtime} {P : Invariant} {packed : Spec.Workspace}

theorem syntax_error {s m gas sp} (saved : Saved w env packed s m)
    (work : Work w env packed s) (here : Reader.Result s m textpc%L.syntax s m sp)
    (enough : 211 ≤ gas) :
    Matches (Related P) (rejected w env) (Console.cycle .terminal gas (.running none m)) := by
  have limit := work.limit
  rw [←program_size] at limit
  exact Control.signal_syntax.reportAt (d := .syntaxError) (env.state w (.input [])) (.inr rfl)
    (packed:=packed) (sp:=sp) ⟨saved,work.stored,limit,here⟩ (.direct work.direct)
    env.bound work.column enough work.direct

theorem correct (k : Exit) (cmd : Direct w env packed) (h : handler (body cmd.row) = k.entry) :
    Matches (Related P) cmd.spec cmd.run := by
  obtain ⟨xs,start,ok⟩ := k.starts cmd h
  rw [k.specification cmd start ok, Direct.run]
  have cur := cmd.cursor
  rw [physical cmd.ok,start] at cur
  change Cursor _ (keywordByte k.keyword :: xs.flatMap tokenBytes) cmd.cpu at cur
  have rep := cmd.here
  rw [h] at rep
  obtain ⟨g,t,u,enough,fr,actual,kept,path⟩ := k.inspect cur rep.rep cmd.enough
  have reached := rep.advance actual kept (fun _ _ _ _ => by rw [CPU.State.read,fr.mem]; rfl)
  have saved := cmd.saved.unchanged reached.memory
  have here : Reader.Result t u (k.destination (xs.flatMap tokenBytes)) t u :=
    ⟨actual,reached.base,reached.stack,reached.slot,⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩
  have ctx := cmd.work.move fr
  rw [path]
  unfold destination at here
  split
  · rename_i yes
    rw [ite_eq_left yes] at here
    cases k with
    | finish => exact (Control.promptAt env (Control.Live.direct saved ctx here) ctx.column
        (by rw [ctx.direct];decide) (gas:=g) (by omega)).matches
    | new => exact (erase (env:=env) (Control.Live.direct saved ctx here) ctx.column
        (by rw [ctx.direct]; decide) (gas:=g) (by omega)).matches
    | system =>
      rw [close here.rep (gas := g) (by omega)]
      exact Returned.close.matches
    | stop =>
      exact Control.signal_break.reportAt (d:=.stopped) (env.state w (.input []))
        (.inr rfl) (Control.Live.direct saved ctx here) (.direct ctx.direct)
        env.bound ctx.column (by omega)
  · rename_i no
    rw [ite_eq_right no] at here
    exact syntax_error saved ctx here (by omega)

end GWBasic.Proofs.Text.Statement.Exit
