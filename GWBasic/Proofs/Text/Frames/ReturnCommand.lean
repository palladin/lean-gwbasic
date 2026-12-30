import GWBasic.Proofs.Text.Frames.Unwind
import GWBasic.Proofs.Text.Expression.Call

/-! RETURN in either command mode. The saved source can be direct even when the RETURN itself is stored. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Interactive.Entry (Writes)
open Interactive.Entry.Flow.Stack (base count word savedBytes Retains)
open Path
open Statement (Rest)
variable {fs : List Spec.Frame} {i j n a cost : Nat} {b : UInt8} {bs : List UInt8}
  {rs : List XReg} {p : Spec.Cursor} {r : Fragment} {v : CPU.State}
variable {f : Spec.Frame} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (mode)
open Interactive.Entry.Flow renaming address → positionOf
variable {row : Nat}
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

theorem directReturn (cmd : Statement.Direct w env shadow) (eq : handler (body cmd.row) = .returnSub) :
    Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact returnCommand cmd.command eq (.direct cmd.buffer) (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.enough

theorem storedReturn (cmd : Running w env shadow) (eq : handler (body cmd.row) = .returnSub) :
    Matches (Related P) cmd.spec cmd.run := by
  have active := cmd.active
  rw [eq] at active
  exact returnCommand cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    active cmd.cursor cmd.enough


end GWBasic.Proofs.Text.Control.Stack
