import GWBasic.Proofs.Text.Loop.Equals
import GWBasic.Proofs.Text.Control.Invalid

/-! The direct and stored FOR handlers share a single interpreter path from the command byte through loop entry. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Tokens)
open Entry (Frame get_put compared compared_eq located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow.Loop (At span narrowBytes)
open Entry.Flow.Stack (base)
open Entry.Flow.Assignment (name)
open Entry.Packed (Holds width)
open Entry.Scan.Extended.Conversion (startSite limitSite stepSite)
open Statement (Fragment delimiter)
open Expression (Input args rest budget Caller)
open Expression.Temps (skipCost)
open Evaluation (Focus)
open Spec (Code Token spaces Value NumericType Datum Variable)
open Spec.Session (lift perform invalidCounter)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env e : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n depth : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys raw : Code} {i : Fin 26} {kind : NumericType}
  {P : Invariant} {pending : Spec.Pending} {start bound stride v : Value}


open Record (unpack)
open Statement (Command body handler normalized Cursor)
open Control (SourceAt Tail)
open Expression.Temps (Count)

private theorem headerLength (cmd : Command w env) (start : normalized cmd.row = .keyword .forLoop :: xs) :
    (args (spaces xs)).length ≤ 254 := by
  have full := Tail.start cmd.ok
  rw [start] at full
  have begins : Screen.Begins (.keyword .forLoop :: xs) := start ▸ cmd.row.begins.skip
  have input : Input cmd.row (.keyword .forLoop :: xs) :=
    ⟨full,begins.resolve_right (by simp),by simp⟩
  have bound := input.length
  have shorter := (consumedKey full.toTokens).shorter
  omega

theorem forCommand (cmd : Command w env) (eq : handler (body cmd.row) = .forLoop)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following stop)
    (h : Active w env shadow cmd.loc cmd.following textpc%L.forLoop s m)
    (cur : Cursor stop (body cmd.row) s) (scratch : Count m.data 0)
    (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,a⟩ := Control.starts (k:=.forLoop) cmd.ok eq
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .forLoop :: unpack xs at parsed
  have split : Spec.Parser.splitStatement (.keyword .forLoop :: unpack xs) =
      (.keyword .forLoop :: args xs,rest xs) := rfl
  rw [Command.spec]
  delta Spec.Session.dispatch
  dsimp only
  rw [parsed,split]
  change Matches _ (header env w cmd.pending ⟨cmd.loc,rest xs,cmd.following⟩ (spaces (args xs))) _
  rw [←Expression.trimmed a,←Expression.sameRest a]
  rw [Statement.physical cmd.ok,start] at cur
  have input := Expression.keyword cmd.ok start
  have full := Tail.start cmd.ok
  rw [start] at full
  have cost := Evaluation.skipNext full
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,first,run⟩ := Focus.beginArgs cmd.ok input a src h (b:=keywordByte .forLoop) cur scratch
    (dst:=textpc%L.forLoop_4) (textstep%L.forLoop _) j
  rw [run]
  exact readHeader first (headerLength cmd start) cmd.pending (by omega)

theorem directFor (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .forLoop) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact forCommand cmd.command eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.scratch cmd.enough

theorem storedFor (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .forLoop) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact forCommand cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.scratch cmd.enough

end GWBasic.Proofs.Text.Loop
