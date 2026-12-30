import GWBasic.Proofs.Text.LineInput.Keyword
import GWBasic.Proofs.Text.Control.Marker
import GWBasic.Proofs.Text.Screen.KeySpec
import GWBasic.Proofs.Text.Control.Invalid

/-! The same LINE INPUT proof applies to commands typed at the prompt and commands read from a numbered program. -/

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Expression (args rest budget)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Spec (Symbol Binding)
open Interactive.Entry.Store.Extended (CodeOK)
variable {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat} {prompt : String}
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow renaming address → positionOf
open Answer (Resumed Parked)
open Entry.Flow.Stack.Extended (region saveCursor)
open Control.Stack (siteOf siteBounds buffer origin updateOrigin Kept)
open Entry (encoded output_match)
open Expression (Caller)
open Evaluation (focus)
open Statement (normalized handler body Command)
open Record (unpack)
variable {raw tail zs : Code}
open Expression.Literal (quote Span charBytes)
open Expression (trimmed sameRest)
open Expression.Temps (skipCost)
open Evaluation (bound skipBound skipNext)
open Entry.Flow (begins)
variable {cs : List Char} {closed : Bool}
open Expression (PointerAt)
open Expression.Literal (ending)
open Interactive.Entry.Store (printable_byte)
open Control.Path (nextRegs)

open Screen (mark)
open Entry.Flow (Shape)

theorem spec (cmd : Command w env) (start : normalized cmd.row = mark 163 :: xs)
    (a : Tokens xs) : cmd.spec = run w env cmd.pending cmd.loc cmd.following
      (spaces xs) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body =
    Statement.spelling "LINE" ++ unpack xs at parsed
  have name := Statement.spelled (ds := "LINE".toList) (by decide)
    (Statement.identifier_edge start (by decide)).split
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  have split : Spec.Parser.splitStatement (Statement.spelling "LINE" ++ unpack xs) =
      (Statement.spelling "LINE" ++ (splitArgs (unpack xs)).1,(splitArgs (unpack xs)).2) := rfl
  rw [split,run,args,rest,←a.source,split_spaces]
  dsimp only
  change Spec.identifier (Statement.spelling "LINE" ++ (splitArgs (unpack xs)).1) =
    ("LINE",(splitArgs (unpack xs)).1) at name
  simp only [name]
  rfl

theorem command (inc : Includes P) (cmd : Command w env)
    (start : handler (body cmd.row) = .lineInput)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.lineCommand s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens,aligned⟩ := Control.markerStart cmd.ok start 163
  rw [spec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  have full := Tail.start cmd.ok
  rw [first] at full
  have shape : Shape .code (Statement.spelling "LINE" ++ unpack xs) := full.shape
  have tail : Tail cmd.row xs := full.drop shape.step.step.step.step
  have input : Input cmd.row (spaces xs) := ⟨tail.spaced,aligned.spaces,space_free _⟩
  have cost := skipBound tail
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,h,eq⟩ := Focus.beginArgs cmd.ok input tokens src a (b:=163) cur scratch
    (dst:=textpc%L.lineCommand_4) (textstep%L.lineCommand _) j
  rw [eq]
  exact inputKeyword inc h (by omega)

theorem direct (inc : Includes P) (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .lineInput) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact command inc cmd.command eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.scratch cmd.enough

theorem stored (inc : Includes P) (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .lineInput) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact command inc cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.scratch cmd.enough

end GWBasic.Proofs.Text.LineInput
