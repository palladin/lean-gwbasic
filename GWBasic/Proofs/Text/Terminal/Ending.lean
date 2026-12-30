import GWBasic.Proofs.Text.Terminal.Ready
import GWBasic.Proofs.Text.Evaluation.End

/-! A complete argument list leaves the same statement delimiter in both interpreters. Device operations may change the column or width. -/

namespace GWBasic.Proofs.Text.Terminal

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
variable {vs : Args} {key : Setting} {v : Datum}
open Interactive.Entry.Flow (packed head size splitArgs)
open Expression (args rest budget)
open Spec.Session (perform lift)
open Control.Path (exec more reach)
open Interactive.Entry.Test (Case Checks)
open Evaluation (Focus)
open Interactive.Entry.Store.Extended (CodeOK)
open Statement (Rest delimiter)
open Interactive.Entry (encoded encoded_append output_match)
variable {rs : List XReg} {newEnv : Runtime}


structure Ending (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (r : Fragment) (loc : Option Nat) (lines : List Spec.Line) (last : Nat)
    (xs : Code) (pc : Int64) (s : CPU.State) (m : MachineState) : Prop where
  ok : CodeOK r.encoded.body
  done : Rest r xs (rest xs)
  source : SourceAt w shadow r s loc lines last
  active : Active w env shadow loc lines pc s m
  cursor : Cursor last (packed xs) s

def success (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (lines : List Spec.Line) (xs : Code) :=
  lift env (Spec.advance .terminal (env.state w pending) ⟨loc,rest xs,lines⟩)

def failure (w : Spec.Workspace) (env : Runtime) (pending : Spec.Pending)
    (loc : Option Nat) (d : Spec.Diagnostic := .illegal) :=
  lift env (Spec.report .terminal (env.state w pending) loc d)

namespace Ending

theorem atEnd (h : Focus w env shadow r loc lines last n xs pc s m) (done : delimiter (head xs)) :
    Ending w env shadow r loc lines last xs pc s m :=
  ⟨h.ok,h.input.toTail.finish h.input.aligned done,h.source,h.active,h.cursor⟩

theorem move (h : Ending w env shadow r loc lines last xs pc s m)
    (fr : Frame s t rs) (after : Active w newEnv shadow loc lines dst t u)
    (save : ∀ r ∈ [XReg.X1,.X4,.X10,.X12,.X24],r ∉ rs := by decide) :
    Ending w newEnv shadow r loc lines last xs dst t u :=
  ⟨h.ok,h.done,h.source.keep fr (save _ (by decide)) (save _ (by decide)) (save _ (by decide)),
    after,Control.Reference.keep h.cursor fr (save _ (by decide)) (save _ (by decide))⟩

theorem resume (h : Ending w env shadow r loc lines last xs textpc%L.afterStatement s m)
    (enough : 1400000 ≤ gas) :
    Matches (Related P) (success w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) :=
  h.source.resume h.ok h.done h.active h.cursor pending enough

theorem illegal (h : Ending w env shadow r loc lines last xs textpc%L.illegal s m)
    (enough : 211 ≤ gas) :
    Matches (Related P) (failure w env pending loc)
      (Console.cycle .terminal gas (.running none m)) :=
  Control.signal_illegal.reportAt (d := .illegal) (env.state w pending) (.inl (by decide))
    h.active.toLive h.active.atLocation env.bound h.active.column enough

theorem column (h : Ending w env shadow r loc lines last xs pc s m) (fr : Frame s t [.X13])
    (action : Block.atInstruction pc s = .ok (.internal,located dst t))
    (col : Nat) (bound : col ≤ 80) (pos : t.get .X13 = .ofNat 64 col) (gas : Nat)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ b, Ending w (env.move col bound) shadow r loc lines last xs dst t b ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,step,rep,kept⟩ := Block.single h.active.here.rep plain action
  refine ⟨b,h.move fr ?_,Statement.internal_cycle step gas⟩
  exact ⟨h.active.toLive.move fr rep kept,
    h.active.origin.keep (fr.reg _ (by decide)) (fr.reg _ (by decide)) (fr.reg _ (by decide)),
    pos,h.active.frames.same fr.mem⟩

end Ending

end GWBasic.Proofs.Text.Terminal
