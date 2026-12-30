import GWBasic.Proofs.Text.Assignment.Change
import GWBasic.Proofs.Text.Evaluation.End

/-! After a store the original statement resumes at the same delimiter, with its updated workspace. -/

namespace GWBasic.Proofs.Text.Assignment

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
open Spec (Symbol Binding)
open Spec.Action (allocate)
variable {sym : Symbol} {ix steps : List Nat} {tail : Code} {i : Nat}

open Expression.Symbols
open Spec (NumericType Value)
variable {other : Spec.Environment} {row : Binding} {older newer rows : List Binding}
  {j pos : Nat} {ty : NumericType} {letter : Fin 26} {value : Value}

open Entry (Writes)
open Entry.Flow.Assignment (name regs)
variable {x : String} {done : Action.Done Spec.Workspace}


def continueAt (loc : Option Nat) (lines : List Spec.Line) (tail : Code) : Action.Done Spec.Workspace :=
  fun e st work => lift e (Spec.advance .terminal {st with work} ⟨loc,tail,lines⟩)

theorem commit (h : Focus w env shadow r loc lines last n xs pc s m)
    (place : Place env sym ix pos) (endAt : args xs = []) (typed : Typed sym v)
    (write : Writes s t pos (payload v) regs) (after : At n textpc%L.afterStatement t u)
    (high : CPU.PreservesUpper m.data u.data) (enough : 1400000 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (put w sym ix v) (continueAt loc lines (rest xs))) (Console.cycle .terminal gas (.running none u)) := by
  obtain ⟨work,mem,e,col,stack,hl,ml,saved,stored,eq⟩ :=
    change (env:=env) (done:=continueAt loc lines (rest xs)) (pending:=pending) (loc:=loc)
      place typed h.active.toLive write after high
  rw [eq]
  obtain ⟨_,hi,whereAt⟩ := place.bound h.active.saved
  have bound := typed.length
  have fit : pos + (payload v).length ≤ 65536 := by omega
  have old := h.active
  have live : Live work e mem textpc%L.afterStatement t u :=
    ⟨saved,stored,by rw [ml,write.reg _ (by decide)];exact old.limit,
      after.rep,after.area.base,by rw [high.stack];exact old.here.stack,
      (high.memory _ _ (by decide) (by decide)).trans old.here.slot,
      fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  have active : Active work e mem loc lines textpc%L.afterStatement t u :=
    ⟨live,old.origin.keep (write.reg _ (by decide)) (write.reg _ (by decide)) (write.reg _ (by decide)) hl ml,
      by rw [col,write.reg _ (by decide)];exact old.column,by
        rw [stack]
        exact (old.frames.transfer hl ml).preserve
          (fun buf region => write.preserve fit buf (by omega) (by unfold Heap.floor at whereAt;omega))⟩
  have src : SourceAt work mem r t loc lines last := by
    cases h.source with
    | direct buf =>
      have := Statement.code_bound r.origin
      exact .direct (write.preserve fit buf (by rw [List.length_append,List.length_singleton];omega)
        (.inr (by omega)))
    | stored p b m n =>
      exact .stored ⟨hl.trans p.source,ml.trans p.storage⟩ ((write.reg _ (by decide)).trans b)
        ((write.reg _ (by decide)).trans m) ((write.reg _ (by decide)).trans n)
  have tail := h.input.toTail
  refine src.resume h.ok (tail.finish h.input.aligned ((Control.Path.empty tail.toTokens).mp endAt)) active ?_ pending enough
  have cur := h.cursor
  have ok := cur.fits
  have le := cur.size
  refine ⟨ok,le,write.preserve fit cur.data ?_ ?_,(write.reg _ (by decide)).trans cur.ptr,
    (write.reg _ (by decide)).trans cur.head⟩
  · rw [List.length_append,List.length_singleton];omega
  rw [List.length_append,List.length_singleton]
  obtain ⟨pre,sub⟩ := tail.suffix.trans r.suffix
  have size : (Statement.code r.origin).length =
      (pre.flatMap tokenBytes).length + (packed xs).length := by
    rw [Statement.code,←sub,List.flatMap_append,List.length_append]
  rcases whereAt with bank|heap
  · obtain ⟨a,_,low,here,_⟩ := original h.source old.toLive
    right;omega
  rcases Heap.apart h.source old.toLive with stored|direct
  · left;omega
  · right;omega

end GWBasic.Proofs.Text.Assignment
