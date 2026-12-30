import GWBasic.Proofs.Text.Control.StackTop
import GWBasic.Proofs.Text.Control.Invalid

/-! Direct statements and stored statements entered with no active
frames report the appropriate error before processing the arguments. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Path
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


open Statement (Command physical semantic)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (parse_command)

theorem underflow {bad ok : Int64} {b : UInt8} {bs : List UInt8} {d : Spec.Diagnostic}
    (h : Active w env shadow loc lines pc s m) (cur : Cursor stop (b::bs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.nextChar
      (s.put .X30 dst.toUInt64.toBitVec))) (site : Lookup dst bad ok)
    (empty : env.stack = []) (msg : Signal bad (encoded d.text)) (plain : d ≠ .syntaxError)
    (pending : Spec.Pending) (budget : Statement.reserve ≤ gas)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (Spec.Session.lift env
      (Spec.report .terminal (env.state w pending) loc d))
      (Console.cycle .terminal gas (.running none m)) := by
  have limit := cur.fits
  have len := cur.size
  rw [List.length_cons] at len
  have le := Interactive.Entry.leading_le bs
  unfold Statement.reserve at budget
  obtain ⟨g,t,u,left,ready,_,_,path⟩ :=
    callNext h cur bl (gas := gas) (need := 219) (by omega) ordinary
  obtain ⟨k,rfl⟩ := splitGas g 8
  obtain ⟨v,a,failed,last⟩ := site.empty ready empty k
  rw [path,last]
  exact msg.reportAt (env.state w pending) (.inl plain) failed.toLive failed.atLocation env.bound failed.column (by omega)

inductive Pop where
  | sub
  | loop

def Pop.handler : Pop → Statement.Handler
  | .sub => .returnSub
  | .loop => .nextLoop

def Pop.key : Pop → Spec.Keyword
  | .sub => .returnSub
  | .loop => .nextLoop

def Pop.error : Pop → Spec.Diagnostic
  | .sub => .returnWithoutGoSub
  | .loop => .nextWithoutFor

theorem Pop.spec (p : Pop) (empty : env.stack = []) (cmd : Command w env)
    (start : normalized cmd.row = .keyword p.key :: xs) :
    cmd.spec = cmd.error p.error := by
  have parsed := semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword p.key :: unpack xs at parsed
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  let st : Spec.State := (env.state w cmd.pending)
  let pos : Spec.Cursor := ⟨cmd.loc,cmd.row.source.body,cmd.following⟩
  have no : st.stack = [] := empty
  cases p with
  | sub =>
    change Spec.Session.lift env (Spec.execute .terminal st pos) = _
    have parse := parse_command parsed (by decide)
    change Spec.parseStatement pos.body = _ at parse
    rw [Spec.execute,parse]
    change Spec.Session.lift env (Spec.returnSub .terminal st
      {pos with body := (splitArgs (spaces (unpack xs))).2} (splitArgs (spaces (unpack xs))).1) = _
    rw [Spec.returnSub,no];rfl
  | loop =>
    have parse : Spec.parseStatement pos.body = .ok (.nextLoop (spaces (unpack xs)),[]) := by
      change Spec.parseStatement cmd.row.source.body = _
      rw [Spec.parseStatement,parsed];rfl
    change Spec.Session.lift env (Spec.execute .terminal st pos) = _
    rw [Spec.execute,parse]
    change Spec.Session.lift env (Spec.iterate .terminal st {pos with body := spaces (unpack xs)}) = _
    rw [Spec.iterate,no,Spec.iterate.loop]
    rfl

theorem Pop.correct (p : Pop) (empty : env.stack = []) (cmd : Command w env) (eq : Statement.handler (body cmd.row) = p.handler)
    (h : Active w env shadow cmd.loc cmd.following p.handler.pc s m)
    (cur : Cursor stop (body cmd.row) s) (budget : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,_⟩ := starts (k := p.key) cmd.ok eq (by cases p <;> rfl)
  rw [p.spec empty cmd start]
  rw [physical cmd.ok,start] at cur
  change Cursor stop (keywordByte p.key :: packed xs) s at cur
  cases p with
  | sub =>
    exact underflow (dst := textpc%L.findSub) (d := .returnWithoutGoSub) h cur (textstep%L.returnSub s)
      find empty returnWithoutGoSub (by decide) cmd.pending budget
  | loop =>
    exact underflow (dst := textpc%L.seekLoop) (d := .nextWithoutFor) h cur (textstep%L.nextLoop s)
      seek empty nextWithoutFor (by decide) cmd.pending budget

theorem Pop.direct (p : Pop) (empty : env.stack = []) (cmd : Statement.Direct w env shadow)
    (eq : Statement.handler (body cmd.row) = p.handler) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact p.correct empty cmd.command eq (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.enough

theorem Pop.stored (p : Pop) (empty : env.stack = []) (cmd : Running w env shadow)
    (eq : Statement.handler (body cmd.row) = p.handler) : Matches (Related P) cmd.spec cmd.run := by
  have active := cmd.active
  rw [eq] at active
  exact p.correct empty cmd.command eq active cmd.cursor cmd.enough

end GWBasic.Proofs.Text.Control.Stack
