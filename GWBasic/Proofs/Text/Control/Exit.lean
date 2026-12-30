import GWBasic.Proofs.Text.Control.StoredGoTo

/-! Terminating statements in stored programs. STOP reports a line
number, SYSTEM closes, and NEW drops the program and clears variables. -/

namespace GWBasic.Proofs.Text.Control.Exit

open Core AArch64 Interactive
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry (afterSpaces)
open Interactive.Entry.Flow (splitArgs parse_command)
open Statement (Exit handler body normalized semantic delimiter empty_iff)
open Spec (Code)
open Record (unpack)

variable {w shadow : Spec.Workspace} {env : Runtime} {P : Invariant} {xs : Code}

def diagnostic (cmd : Running w env shadow) (d : Spec.Diagnostic) :=
  Spec.Session.lift env (Spec.report .terminal (env.state w (.statement cmd.positionAt))
    (some cmd.row.origin.number) d)

def result (cmd : Running w env shadow) : Exit → Cycle Spec.Session.Context
  | .finish => env.prompt w
  | .new => env.clear.prompt {}
  | .system => .pure (.done (.ok ()))
  | .stop => diagnostic cmd .stopped

theorem specification (k : Exit) (cmd : Running w env shadow)
    (start : normalized cmd.row = .keyword k.keyword :: xs) (ok : CodeOK xs) :
    cmd.spec = if delimiter ((afterSpaces (xs.flatMap tokenBytes)).headD 0) then
      result cmd k else diagnostic cmd .syntaxError := by
  have src := semantic cmd.ok
  rw [start] at src
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword k.keyword :: unpack xs at src
  have parsed := parse_command src (by cases k <;> decide)
  by_cases empty : (splitArgs (Spec.spaces (unpack xs))).1 = []
  · rw [ite_eq_left ((empty_iff ok).mp empty)]
    rw [empty] at parsed
    cases k <;> rw [Running.spec,Spec.Session.dispatch,Running.positionAt] <;> dsimp only <;> rw [src]
    all_goals
      have valid : Spec.parseStatement cmd.row.source.body = .ok (_,_) := parsed
      simp only [Exit.keyword,Spec.Parser.splitStatement, Spec.Parser.splitStatement.split, Spec.execute,
        valid] <;> rfl
  · rw [ite_eq_right (mt (empty_iff ok).mpr empty)]
    have bad : Spec.parseStatement cmd.row.source.body = .error .syntaxError := by
      rw [parsed]
      cases k <;> simp [Exit.keyword,Spec.Parser.command,Spec.Parser.standalone,empty,
        Interactive.Entry.Flow.parsed]
    cases k <;> rw [Running.spec,Spec.Session.dispatch,Running.positionAt] <;> dsimp only <;> rw [src]
    all_goals
      simp only [Exit.keyword,Spec.Parser.splitStatement,Spec.Parser.splitStatement.split,Spec.execute,
        bad] <;> rfl

theorem correct (k : Exit) (cmd : Running w env shadow) (h : handler (body cmd.row) = k.entry)
    (repair : Correction P) : Matches (Related P) cmd.spec cmd.run := by
  obtain ⟨xs,start,ok⟩ := starts (k := k.keyword) cmd.ok h (by cases k <;> rfl)
  rw [specification k cmd start ok.ok,Running.run]
  have cur := cmd.cursor
  rw [Statement.physical cmd.ok,start] at cur
  change Statement.Cursor _ (keywordByte k.keyword :: xs.flatMap tokenBytes) cmd.cpu at cur
  have rep := cmd.live
  rw [h] at rep
  obtain ⟨g,t,u,enough,fr,actual,kept,path⟩ := k.inspect cur rep.here.rep cmd.enough
  have live := rep.move fr actual kept
  have column := (fr.reg _ (by decide)).trans cmd.column
  have mode := (fr.reg _ (by decide)).trans cmd.mode
  have current := (fr.reg _ (by decide)).trans cmd.number
  rw [path]
  unfold Exit.destination at live
  split
  · rename_i yes
    rw [ite_eq_left yes] at live
    cases k with
    | finish => exact (promptAt env live column (by rw [mode];decide) (gas := g) (by omega)).matches
    | new => exact (Statement.erase (env:=env) live column (by rw [mode];decide) (gas := g) (by omega)).matches
    | system =>
      rw [Statement.Exit.close live.here.rep (gas := g) (by omega)]
      exact .close
    | stop =>
      exact signal_break.reportAt (d := .stopped) (env.state w (.statement cmd.positionAt))
        (.inl (by decide)) live (.stored mode current (live.recordAt cmd.position).small)
        env.bound column (by omega)
  · rename_i no
    rw [ite_eq_right no] at live
    exact repair (env.state w (.statement cmd.positionAt)) live cmd.position mode current env.bound column (by omega)

end GWBasic.Proofs.Text.Control.Exit
