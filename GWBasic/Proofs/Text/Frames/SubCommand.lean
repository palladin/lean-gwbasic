import GWBasic.Proofs.Text.Frames.Call
import GWBasic.Proofs.Text.Control.NextChar
import GWBasic.Proofs.Text.Control.Invalid

/-! Calls from a direct command or from a running program use the same return scanner. -/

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

open Spec.Parser (returnPoint)
open Interactive.Entry.Flow (split_spaces reference_none)

verify_text L.goSub .. L.goSub_20

theorem subArgument : Interactive.Entry.Test.Checks exec .X1 textpc%L.goSub_20 textpc%L.goSub_4 GoTo.tests := by
  text_chain L.goSub_4 to L.goSub_20

theorem subTarget : ∀ b : UInt8, Interactive.Entry.Test.select textpc%L.goSub_20 (CPU.widen b) GoTo.tests =
    if digit b then textpc%L.goSub_20 else textpc%L.syntax := by decide +kernel

theorem subCommand (cmd : Command w env) (eq : handler (body cmd.row) = .goSub)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following stop)
    (h : Active w env shadow cmd.loc cmd.following textpc%L.goSub s m)
    (cur : Cursor stop (body cmd.row) s) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,a⟩ := starts (k:=.goSub) cmd.ok eq
  have parsed := semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .goSub :: unpack xs at parsed
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  let st := env.state w cmd.pending
  let pos : Spec.Cursor := ⟨cmd.loc,cmd.row.source.body,cmd.following⟩
  change Matches _ (lift env (Spec.execute .terminal st pos)) _
  have input := Expression.keyword cmd.ok start
  have parse : Spec.parseStatement pos.body = .ok (.goSub (splitArgs (unpack (spaces xs))).1,
      returnPoint false false (unpack (spaces xs))) := by
    have skip := (crossed (.blanks xs) (.start (Expression.afterKeyword start))).2
    change Spec.parseStatement cmd.row.source.body = _
    rw [Spec.parseStatement,parsed,←skip,←a.source,split_spaces]
    rfl
  rw [Spec.execute,parse]
  change Matches _ (lift env (Spec.goSub .terminal st ⟨cmd.loc,returnPoint false false (unpack (spaces xs)),
    cmd.following⟩ (splitArgs (unpack (spaces xs))).1)) _
  rw [physical cmd.ok,start] at cur
  change Cursor stop (keywordByte .goSub :: packed xs) s at cur
  have len := cur.size
  rw [List.length_cons] at len
  have := cur.fits
  have lead := leading_le (packed xs)
  unfold Statement.reserve at enough
  obtain ⟨g,t,u,le,atArg,fr,next,path⟩ := callNext h cur (dst:=textpc%L.goSub_4)
    (textstep%L.goSub _) (gas:=gas) (need:=5000004) (by omega)
  rw [a.bytes] at next
  obtain ⟨j,b,v,lo,ft,atNum,here,step⟩ := test subArgument atArg next (need:=5000000) (gas:=g)
    (by change 5000000+4 ≤ g;omega)
  rw [subTarget] at here
  rw [path,step,Spec.goSub]
  by_cases d : digit (head (spaces xs))
  · rw [ite_eq_left d] at here
    have sz : size (spaces xs) ≤ stop := atNum.size
    obtain ⟨k,c,z,ys,n,left,fc,cur',small,val,⟨tail,num,_⟩,cross,live,run⟩ :=
      Reference.call here.toLive a.rest atNum d (pc:=textpc%L.subSuffix)
        (textstep%L.goSub_20 _) (gas:=j) (need:=4000000) (by omega)
    rw [num,run]
    exact subCall (here.keep fc live) cmd.ok (((src.keep fr).keep ft).keep fc) input cur'
      cross small val cmd.pending left
  · rw [ite_eq_right d] at here
    rw [reference_none a.rest.ascii (mt a.rest.digit_iff.mp d)]
    exact here.syntaxError Repair.correction cmd.pending (by omega)

theorem directSub (cmd : Statement.Direct w env shadow) (eq : handler (body cmd.row) = .goSub) :
    Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact subCommand cmd.command eq (.direct cmd.buffer) (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.enough

theorem storedSub (cmd : Running w env shadow) (eq : handler (body cmd.row) = .goSub) :
    Matches (Related P) cmd.spec cmd.run := by
  have active := cmd.active
  rw [eq] at active
  exact subCommand cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    active cmd.cursor cmd.enough

end GWBasic.Proofs.Text.Control.Stack
