import GWBasic.Proofs.Text.Conditional.Value
import GWBasic.Proofs.Text.Control.Invalid
import GWBasic.Proofs.Text.Evaluation.End

/-! Every direct and stored IF splits just the condition for expression parsing and keeps the complete line for the selected arm. -/

namespace GWBasic.Proofs.Text.Conditional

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

open Control (Active Live SourceAt Tail Tokens)
open Expression (Input)
open Control.Path (exec more)
open Statement (Rest)
variable {i n : Nat} {b : UInt8} {r : Fragment} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Spec.Parser (skipSeparators)
open Spec (Token Keyword Value)
open Screen (Aligned)
open Interactive.Entry.Flow (space_free reference_none)
open Interactive.Entry.Packed (Holds)
open Spec.Session (lift)
open Interactive.Entry (get_compared)
open Interactive.Entry.Flow (head_cons Shape ContextMode)
open Interactive.Entry.Store.Extended (width tag tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps
variable {x : Token} {q : ContextMode} {c : Char}
variable {value : Value} {key : Keyword}
open Interactive.Entry.Flow.Conditional (depth found alternative_cons depth_le)
open Evaluation (Focus focus atom bound)
open Expression (Consumed args budget)
open Spec.Session (perform)
open Statement (Command semantic physical)
open Expression.Temps (Count skipCost)
variable {v : Spec.Datum}

theorem spec (cmd : Command w env) (start : normalized cmd.row = .keyword .branch :: xs)
    (a : Tokens xs) : cmd.spec = perform .terminal (env.state w cmd.pending) cmd.loc env
      (Spec.Expression.read w (args (spaces xs))) (checked cmd.loc cmd.following (spaces xs)) := by
  have parsed := semantic cmd.ok
  rw [start] at parsed
  change skipSeparators cmd.row.source.body = .keyword .branch :: unpack xs at parsed
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  have split : Spec.Parser.splitStatement (.keyword .branch :: unpack xs) =
      (.keyword .branch :: unpack xs,[]) := rfl
  rw [split]
  dsimp only
  rw [a.source,Action.bind]
  rfl

theorem correct (cmd : Command w env) (eq : handler (body cmd.row) = .branch)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following stop)
    (h : Active w env shadow cmd.loc cmd.following textpc%L.ifCmd s m)
    (cur : Cursor stop (body cmd.row) s) (scratch : Count m.data 0)
    (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,tokens⟩ := Control.starts (k:=.branch) cmd.ok eq
  rw [spec cmd start tokens]
  rw [physical cmd.ok,start] at cur
  have input := Expression.keyword cmd.ok start
  have full := Tail.start cmd.ok
  rw [start] at full
  have cost := Evaluation.skipBound (full.drop full.shape.step)
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,first,run⟩ := Focus.beginArgs cmd.ok input tokens src h (b:=keywordByte .branch) cur scratch
    (dst:=textpc%L.ifCmd_4) (textstep%L.ifCmd _) j
  rw [run]
  exact evaluate first cmd.pending (by omega)

theorem direct (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .branch) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact correct cmd.command eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.scratch cmd.enough

theorem stored (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .branch) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact correct cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.scratch cmd.enough

end GWBasic.Proofs.Text.Conditional
