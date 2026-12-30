import GWBasic.Proofs.Text.Defaults.Loop
import GWBasic.Proofs.Text.Control.Marker
import GWBasic.Proofs.Text.Screen.KeySpec
import GWBasic.Proofs.Text.Control.Invalid

/-! DEFDBL from both statement dispatchers. -/

namespace GWBasic.Proofs.Text.Defaults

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

open Screen (mark)

theorem spec (cmd : Command w env) (start : normalized cmd.row = mark 160 :: xs)
    (a : Tokens xs) : cmd.spec = action w env cmd.pending cmd.loc cmd.following
      (args (spaces xs)).length (args (spaces xs)) (rest (spaces xs)) := by
  have parsed := Statement.semantic cmd.ok
  rw [start] at parsed
  change Spec.Parser.skipSeparators cmd.row.source.body =
    Statement.spelling "DEFDBL" ++ unpack xs at parsed
  have name := Statement.spelled (ds := "DEFDBL".toList) (by decide)
    (Statement.identifier_edge start (by decide)).split
  rw [Command.spec,Spec.Session.dispatch]
  dsimp only
  rw [parsed]
  have split : Spec.Parser.splitStatement (Statement.spelling "DEFDBL" ++ unpack xs) =
      (Statement.spelling "DEFDBL" ++ (splitArgs (unpack xs)).1,(splitArgs (unpack xs)).2) := rfl
  rw [split,args,rest,←a.source,split_spaces]
  dsimp only
  change Spec.identifier (Statement.spelling "DEFDBL" ++ (splitArgs (unpack xs)).1) =
    ("DEFDBL",(splitArgs (unpack xs)).1) at name
  simp only [name]
  rfl

theorem correct (cmd : Command w env) (repair : Correction P)
    (start : handler (body cmd.row) = .doubles)
    (src : SourceAt w shadow cmd.row s cmd.loc cmd.following last)
    (a : Active w env shadow cmd.loc cmd.following textpc%L.defineDouble s m)
    (cur : Cursor last (body cmd.row) s) (enough : Statement.reserve ≤ gas) :
    Matches (Related P) cmd.spec (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨xs,first,tokens,aligned⟩ := Control.markerStart cmd.ok start 160
  rw [spec cmd first tokens]
  rw [Statement.physical cmd.ok,first] at cur
  have full := Tail.start cmd.ok
  rw [first] at full
  have shape : Shape .code (Statement.spelling "DEFDBL" ++ unpack xs) := full.shape
  have tail : Tail cmd.row xs := full.drop shape.step.step.step.step.step.step
  have h : At w env shadow cmd.row cmd.loc cmd.following last (mark 160 :: xs)
      textpc%L.defineDouble s m := ⟨a,src,cur⟩
  have fit : allowance (mark 160 :: xs) ≤ gas + 10 := by
    have le := Nat.le_trans (size full) (Statement.code_bound cmd.row.origin)
    unfold allowance
    unfold Statement.reserve at enough
    omega
  obtain ⟨g,t,u,le,atLetter,_,path⟩ := h.take tail (dst := textpc%L.defineDouble_4)
    (textstep%L.defineDouble s) fit
  rw [path]
  exact ranges repair cmd.ok cmd.pending atLetter tail.spaced aligned.spaces
    (by omega) _ (Screen.trimAgain tokens) (Nat.le_refl _)

theorem direct (repair : Correction P) (cmd : Statement.Direct w env shadow)
    (eq : handler (body cmd.row) = .doubles) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.here
  rw [eq] at here
  exact correct cmd.command repair eq (.direct cmd.buffer)
    (Active.direct cmd.saved cmd.work here) cmd.cursor cmd.enough

theorem stored (repair : Correction P) (cmd : Control.Running w env shadow)
    (eq : handler (body cmd.row) = .doubles) : Matches (Related P) cmd.spec cmd.run := by
  have here := cmd.active
  rw [eq] at here
  exact correct cmd.command repair eq (.stored cmd.position cmd.base cmd.mode cmd.number)
    here cmd.cursor cmd.enough


end GWBasic.Proofs.Text.Defaults
