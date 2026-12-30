import GWBasic.Proofs.Text.Expression.Binary.Power.Polarity

/-! Keep conversion output in the observable trace, once per operand and in evaluation order. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.MBF (magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {p count bits : Nat} {base acc : Spec.Power.Binary} {rs : List XReg}
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}
open Spec.MBF (Magnitude)
variable {v : Magnitude}
open Interactive.Entry.Scan.Extended.Conversion (Site)
open Interactive.Entry.Scan.Extended.Conversion renaming callRegs → convScratch
open Interactive.Entry.Arithmetic (Other)


inductive Rounded (source value : Value) : List UInt8 → Prop where
  | normal (ok : source.coerceTo .single = .ok value) : Rounded source value []
  | overflow (warn : source.coerceTo .single = .overflow (.ok value)) :
      Rounded source value "Overflow\r\n".toUTF8.data.toList

variable {bs : List UInt8}

theorem Rounded.value (h : Rounded x y bs) : outcome (x.coerceTo .single) = some y := by
  cases h with
  | normal ok => rw [ok];rfl
  | overflow warn => rw [warn];rfl

theorem Rounded.kind (h : Rounded x y bs) : y.kind = .single := coerced_kind h.value

def margin (env : Runtime) (bs : List UInt8) : Nat := if bs.isEmpty then env.column else 0

theorem marginBound (env : Runtime) (bs : List UInt8) : margin env bs ≤ 80 := by
  unfold margin
  split
  · exact env.bound
  · decide

abbrev adjusted (env : Runtime) (bs : List UInt8) :=
  env.move (margin env bs) (marginBound env bs)

theorem Rounded.result (h : Rounded x y bs) (next : Value → Evaluation Value)
    (env : Runtime) (w : Spec.Workspace) (pending : Spec.Pending) (loc : Option Nat)
    (k : Action.Done Datum) :
    perform .terminal (env.state w pending) loc env (evaluated ((x.coerceTo .single).bind next)) k =
      output bs (perform .terminal ((adjusted env bs).state w pending) loc env (evaluated (next y)) k) := by
  cases h with
  | normal ok => rw [ok];rfl
  | overflow warn =>
    rw [warn,Evaluation.bind,Evaluation.bind,evaluated,Spec.Action.liftEval,Action.bind,Action.bind,Action.write,Action.bind,Action.setColumn,evaluated,Action.bind]
    rfl

private theorem emptyOutput {α : Type} {k l : Cycle α} (eq : k = l) : k = output [] l := by
  rw [eq];rfl

theorem convert (h : At n pc s m) (val : Holds s x) (width : s.get .X8 = 4) (column : s.get .X13 = .ofNat 64 env.column)
    (site : Site pc dst) (gas : Nat) (cut : region.cut dst = true := by decide +kernel) :
    ∃ g t u y bs, gas ≤ g ∧ Frame s t (.X13 :: convScratch) ∧ At n dst t u ∧ CPU.PreservesUpper m.data u.data ∧
      Holds t y ∧ Rounded x y bs ∧ t.get .X13 = .ofNat 64 (margin env bs) ∧
      Console.cycle .terminal (gas+403) (.running none m) =
        output bs (Console.cycle .terminal g (.running none u)) := by
  obtain ⟨g,t,le,out⟩ := site.run val (kind := .single) width gas
  generalize gas + 403 = start at out ⊢
  generalize eq : x.coerceTo .single = v at out
  cases out with
  | ok fr held path =>
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region := region) h.rep (path.trans (Block.exit cut g t))
    refine ⟨g,t,u,_,[],le,fr.weaken (by decide),⟨rep,h.area.upper kept⟩,kept,held,.normal eq,
      (fr.reg _ (by decide)).trans column,?_⟩
    exact emptyOutput same
  | error =>
    unfold Value.coerceTo at eq
    split at eq <;> contradiction
  | warning fr col held path =>
    unfold Spec.emit Entry.Scan.Extended.exec at path
    rw [Block.exit cut g t] at path
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region := region) h.rep path
    exact ⟨_,_,_,_,_,le,fr,⟨rep,h.area.upper kept⟩,kept,held,.overflow eq,col,same⟩

end GWBasic.Proofs.Text.Expression.Binary.Power
