import GWBasic.Proofs.Text.Print.Boundary
import GWBasic.Proofs.Text.Loop.Keyword
import GWBasic.Proofs.Text.Control.Invalid

/-! The direct and stored PRINT handlers share the item loop. Its initial fuel covers at most 254 argument tokens after the keyword. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}
open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code Datum Value)
open Statement (Fragment)
variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow (head packed size)
open Expression (args rest budget Input Success Top Consumed)
open Expression.Temps (skipCost)
open Spec (spaces)
open Spec.Session (lift)
variable {steps : List Nat} {raw tail : Code} {trailing : Bool} {v : Datum}

open Control (Active)
open Record (unpack)
open Statement (Command body handler normalized Cursor)
open Control (SourceAt Tail)
open Expression.Temps (Count)

private theorem printLength (cmd : Command w env) (start : normalized cmd.row = .keyword .print :: xs) :
    (args (spaces xs)).length ≤ 254 := by
  have full := Tail.start cmd.ok
  rw [start] at full
  have begins : Screen.Begins (.keyword .print :: xs) := start ▸ cmd.row.begins.skip
  have input : Input cmd.row (.keyword .print :: xs) :=
    ⟨full,begins.resolve_right (by simp),by simp⟩
  have bound := input.length
  have shorter := (Loop.consumedKey full.toTokens).shorter
  omega

theorem command (numbers : Numbers) (fmt : Formatted P) (cmd : Command w env) (eq : handler (body cmd.row) = .print)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following stop)
    (h : Active w env shadow cmd.loc cmd.following textpc%L.print s m)
    (cur : Cursor stop (body cmd.row) s) (scratch : Count m.data 0)
    (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,start,a⟩ := Control.starts (k:=.print) cmd.ok eq
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body = .keyword .print :: unpack xs at parsed
  have split : Spec.Parser.splitStatement (.keyword .print :: unpack xs) =
      (.keyword .print :: args xs,rest xs) := rfl
  rw [Command.spec]
  delta Spec.Session.dispatch
  dsimp only
  rw [parsed,split]
  change Matches _ (perform .terminal (env.state w cmd.pending) cmd.loc env
    (Spec.Text.print .terminal w (spaces (args xs))) (Evaluation.resume cmd.loc cmd.following (rest xs))) _
  rw [←Expression.trimmed a,←Expression.sameRest a]
  rw [Statement.physical cmd.ok,start] at cur
  have input := Expression.keyword cmd.ok start
  have full := Tail.start cmd.ok
  rw [start] at full
  have limit := Evaluation.skipNext full
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas 7655
  obtain ⟨g,t,u,low,ready,run⟩ := skip first cmd.ok src h scratch (b:=keywordByte .print) cur a
    limit input (by simpa using input.length) j
  rw [run,setup]
  apply listOK numbers fmt _ false ready (by simp)
  have := printLength cmd start
  have := input.bytes
  change 2328135+0+500000*(args (spaces xs)).length+5*size (spaces xs)+10000*(args (spaces xs)).length+10000 ≤ g
  omega

theorem direct (numbers : Numbers) (fmt : Formatted P) (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .print) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact command numbers fmt cmd.command eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.scratch cmd.enough

theorem stored (numbers : Numbers) (fmt : Formatted P) (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .print) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact command numbers fmt cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.scratch cmd.enough


end GWBasic.Proofs.Text.Print
