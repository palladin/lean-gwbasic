import GWBasic.Proofs.Text.Loop.Increment
import GWBasic.Proofs.Text.Statement.Handler

/-! The direct and stored forms of NEXT enter the same frame search, even on an empty stack. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active SourceAt)
open Entry.Flow (packed size)
open Entry.Flow.Stack (base)
open Statement (Cursor Command body handler)
open Control.Reference (keep)
open Record (unpack)
open Spec (Code spaces)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {m u : MachineState}
  {s t : CPU.State} {stop gas : Nat} {dst : Int64} {xs : Code} {P : Invariant}

open Control.Stack in
theorem nextCommand (cmd : Command w env) (eq : handler (body cmd.row) = .nextLoop)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following stop)
    (h : Active w env shadow cmd.loc cmd.following textpc%L.nextLoop s m)
    (cur : Cursor stop (body cmd.row) s) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,a⟩ := Control.starts (k:=.nextLoop) cmd.ok eq
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .nextLoop :: unpack xs at parsed
  rw [Command.spec]
  delta Spec.Session.dispatch
  dsimp only
  rw [parsed]
  let st := env.state w cmd.pending
  let pos : Spec.Cursor := ⟨cmd.loc,cmd.row.source.body,cmd.following⟩
  have parse : Spec.parseStatement pos.body = .ok (.nextLoop (spaces (unpack xs)),[]) := by
    change Spec.parseStatement cmd.row.source.body = _
    rw [Spec.parseStatement,parsed];rfl
  change Matches _ (lift env (Spec.execute .terminal st pos)) _
  rw [Spec.execute,parse]
  change Matches _ (lift env (Spec.iterate .terminal st {pos with body:=spaces (unpack xs)})) _
  rw [Spec.iterate,a.source]
  rw [Statement.physical cmd.ok,start] at cur
  change Cursor stop (keywordByte .nextLoop :: packed xs) s at cur
  have len := cur.size
  rw [List.length_cons] at len
  have := cur.fits
  have lead := Entry.leading_le (packed xs)
  have room := h.frames.fits
  unfold Spec.frameLimit at room
  unfold Statement.reserve at enough
  obtain ⟨g,t,u,left,ready,fr,next,path⟩ := Control.Path.callNext h cur (dst:=textpc%L.seekLoop)
    (textstep%L.nextLoop _) (gas:=gas) (need:=cost env.stack) (by unfold cost;omega)
  rw [a.bytes] at next
  rw [path]
  exact search (matched increment) env.stack cmd.pending env.stack ready rfl (src.keep fr)
    (Expression.keyword cmd.ok start) next left

private theorem handlesNext : Statement.Handler.Correct .nextLoop P :=
  fun cmd eq src a cur _ => nextCommand cmd eq src a cur

theorem directNext (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .nextLoop) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq handlesNext

theorem storedNext (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .nextLoop) : Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq handlesNext

end GWBasic.Proofs.Text.Loop
