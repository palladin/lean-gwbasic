import GWBasic.Proofs.Text.Frames.Return
import GWBasic.Proofs.Text.Expression.Call
import GWBasic.Proofs.Text.Statement.Handler

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas)
open Interactive.Entry.Flow (packed size splitArgs mode)
open Statement (Cursor handler body)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow.Stack (base)
open Path

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat} {xs : Code} {dst : Int64}
  {P : Invariant} {fs : List Spec.Frame} {j a : Nat} {f : Spec.Frame} {pending : Spec.Pending}
  {row : Nat}

/-! Induction on the BASIC stack handles any number of intervening FOR frames and the missing-caller diagnostic. -/

section
open Spec.Session (lift)

theorem unwind (h : Active w env shadow loc lines textpc%L.findSub s m)
    (a : Tokens xs) (cur : Cursor stop (packed xs) s) (lo : 1024 ≤ stop - (packed xs).length)
    (stack : env.stack = fs) (pending : Spec.Pending) (body : Code)
    (budget : 3000010 + 18*fs.length ≤ gas) :
    Matches (Related P) (lift env (Spec.returnSub .terminal (env.state w pending)
      ⟨loc,body,lines⟩ (splitArgs (unpack xs)).1))
      (Console.cycle .terminal gas (.running none m)) := by
  induction fs generalizing env s m gas with
  | nil =>
    obtain ⟨j,rfl⟩ := splitGas gas 8
    obtain ⟨t,u,ha,path⟩ := find.empty h stack j
    rw [path,Spec.returnSub,show (env.state w pending).stack = [] from stack]
    exact returnWithoutGoSub.reportAt (d:=.returnWithoutGoSub) (env.state w pending)
      (.inl (by decide)) ha.toLive ha.atLocation env.bound ha.column (by omega)
  | cons f fs ih =>
    rw [List.length_cons] at budget
    obtain ⟨k,rfl⟩ := splitGas gas 18
    obtain ⟨t,u,ha,after,cell,pos,path⟩ := popSub h cur lo stack k
    rw [path,Spec.returnSub,show (env.state w pending).stack = f::fs from stack]
    cases f with
    | sub resume =>
      cases cell with
      | sub tag saved =>
        have bound := h.frames.fits
        rw [stack,List.length_cons] at bound
        unfold Spec.frameLimit at bound
        exact returning ha a after saved pos (by unfold base;omega) pending body (by omega)
    | loop counter =>
      have step := ih ha after rfl (gas:=k) (by omega)
      rw [Spec.returnSub] at step
      exact step

end

/-! RETURN in either command mode. The saved source can be direct even when the RETURN itself is stored. -/

open Statement (Command physical semantic)
open Spec.Session (lift)
open Interactive.Entry.Flow (parse_command)
open Interactive.Entry (leading_le)

theorem returnCommand (cmd : Command w env) (eq : handler (body cmd.row) = .returnSub)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following stop)
    (h : Active w env shadow cmd.loc cmd.following textpc%L.returnSub s m)
    (cur : Cursor stop (body cmd.row) s) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,a⟩ := starts (k:=.returnSub) cmd.ok eq
  have parsed := semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .returnSub :: unpack xs at parsed
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  let st := env.state w cmd.pending
  let pos : Spec.Cursor := ⟨cmd.loc,cmd.row.source.body,cmd.following⟩
  change Matches _ (lift env (Spec.execute .terminal st pos)) _
  have parse := parse_command parsed (by decide)
  change Spec.parseStatement pos.body = _ at parse
  rw [Spec.execute,parse,a.source]
  rw [physical cmd.ok,start] at cur
  change Cursor stop (keywordByte .returnSub :: packed xs) s at cur
  have len := cur.size
  rw [List.length_cons] at len
  have := cur.fits
  have lead := leading_le (packed xs)
  unfold Statement.reserve at enough
  obtain ⟨g,t,u,le,atArg,fr,next,path⟩ := callNext h cur (dst:=textpc%L.findSub)
    (textstep%L.returnSub _) (gas:=gas) (need:=3000190) (by omega)
  rw [a.bytes] at next
  obtain ⟨row,site,_⟩ := siteOf (src.keep fr)
  have low := (buffer (env:=env) atArg.toLive site (Expression.keyword cmd.ok start).suffix).1
  have fits := h.frames.fits
  unfold Spec.frameLimit at fits
  rw [path]
  exact unwind atArg a.rest next low rfl cmd.pending (splitArgs (unpack (spaces xs))).2 (by omega)

private theorem handlesReturn : Statement.Handler.Correct .returnSub P :=
  fun cmd eq src a cur _ => returnCommand cmd eq src a cur

theorem directReturn (cmd : Statement.Direct w env shadow) (eq : handler (body cmd.row) = .returnSub) :
    Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq handlesReturn

theorem storedReturn (cmd : Running w env shadow) (eq : handler (body cmd.row) = .returnSub) :
    Matches (Related P) cmd.spec cmd.run :=
  cmd.handle eq handlesReturn

end GWBasic.Proofs.Text.Control.Stack
