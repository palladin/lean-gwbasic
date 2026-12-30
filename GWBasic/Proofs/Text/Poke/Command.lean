import GWBasic.Proofs.Text.Poke.Address
import GWBasic.Proofs.Text.Control.Marker
import GWBasic.Proofs.Text.Screen.KeySpec
import GWBasic.Proofs.Text.Control.Invalid

/-! The POKE command in direct and stored programs. -/

namespace GWBasic.Proofs.Text.Poke

open Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

open Control.Path (nextRegs)
open Temps (skipCost)
open Screen (mark)
variable {bs : List UInt8} {b : UInt8} {raw : Code} {rs : List XReg}

open Evaluation
open Guest (Lookup)
variable {off : Nat} {tail : Code}

theorem spec (cmd : Command w env) (start : normalized cmd.row = mark 159 :: xs)
    (a : Tokens xs) : cmd.spec = run w env cmd.pending cmd.loc cmd.following
      (spaces xs) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body =
    Statement.spelling "POKE" ++ unpack xs at parsed
  have name := Statement.spelled (ds := "POKE".toList) (by decide)
    (Statement.identifier_edge start (by decide)).split
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  have split : Spec.Parser.splitStatement (Statement.spelling "POKE" ++ unpack xs) =
      (Statement.spelling "POKE" ++ (splitArgs (unpack xs)).1,(splitArgs (unpack xs)).2) := rfl
  rw [split,run,args,rest,←a.source,split_spaces]
  dsimp only
  change Spec.identifier (Statement.spelling "POKE" ++ (splitArgs (unpack xs)).1) =
    ("POKE",(splitArgs (unpack xs)).1) at name
  simp only [name]
  rfl

theorem correct (cmd : Command w env)
    (start : handler (body cmd.row) = .poke)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.pokeCommand s m)
    (cur : Cursor last (body cmd.row) s) (scratch : Count m.data 0) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens,aligned⟩ := Control.markerStart cmd.ok start 159
  rw [spec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  have full := Tail.start cmd.ok
  rw [first] at full
  have shape : Shape .code (Statement.spelling "POKE" ++ unpack xs) := full.shape
  have tail : Tail cmd.row xs := full.drop shape.step.step.step.step
  have input : Input cmd.row (spaces xs) := ⟨tail.spaced,aligned.spaces,space_free _⟩
  have cost := skipBound tail
  unfold Statement.reserve at enough
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost xs)
  obtain ⟨t,u,h,eq⟩ := Focus.beginArgs cmd.ok input tokens src a (b:=159) cur scratch
    (dst:=textpc%L.pokeCommand_4) (textstep%L.pokeCommand _) j
  rw [eq]
  exact read h (Nat.le_trans (Evaluation.bound input) (by omega))

theorem direct (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .poke) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact correct cmd.command eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.scratch cmd.enough

theorem stored (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .poke) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact correct cmd.command eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.scratch cmd.enough




end GWBasic.Proofs.Text.Poke
