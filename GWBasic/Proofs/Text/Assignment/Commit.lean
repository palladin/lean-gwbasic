import GWBasic.Proofs.Text.Assignment.Named
import GWBasic.Proofs.Text.Assignment.Bank
import GWBasic.Proofs.Text.Evaluation.End

namespace GWBasic.Proofs.Text.Assignment

open Expression
open Core AArch64 Interactive
open Control (Active Live SourceAt)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (packed head size)
open Statement (Fragment delimiter)
open Spec (Code Datum Symbol Binding Value)
open Temps (At)
open Spec.Session (perform lift)
open Control.Reference (keep)
open Evaluation
open Expression.Symbols
open Entry (Writes)
open Entry.Flow.Assignment (name regs)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs : Code} {P : Invariant} {last : Nat} {a n : Nat} {v : Datum} {pending : Spec.Pending}
  {k : Success} {b : UInt8} {sym : Symbol} {ix : List Nat} {tail : Code} {i : Nat} {row : Binding}
  {j pos : Nat} {value : Value} {x : String} {done : Action.Done Spec.Workspace}

/-! An assignment commits either to a fixed slot or to a previously resolved named cell. -/

def put (w : Spec.Workspace) (s : Symbol) (ix : List Nat) (v : Datum) : Spec.Action Spec.Workspace := do
  if let some var := s.scalar ix then return {w with vars := w.vars.write var (← v.number)}
  let (b, index) ← Spec.Action.resolve w s ix
  let updated := { b with cells := b.cells.setIfInBounds index v }
  Spec.Action.updateEnv fun e => { e with bindings := e.bindings.map fun item =>
    if item.name == s && item.dimensions == b.dimensions then updated else item }
  return w

theorem storeEq : Spec.Action.store w sym ix v = (sym.coerce v >>= put w sym ix) := rfl

theorem putNamed (array : sym.scalar ix = none) (chosen : Symbols.Selected env sym ix row j pos)
    (st : Spec.State) :
    perform .terminal st loc env (put w sym ix v) done = done (update env row j v) st w := by
  rw [put,array]
  simp only [Spec.Action.resolve,Action.bind,Action.environment,chosen.found,chosen.index,
    Action.pure,Action.modifyEnv]
  rw [←chosen.name]
  rfl

theorem change (place : Place env sym ix pos) (typed : Typed sym v)
    (live : Live w env shadow pc s m)
    (write : Writes s t pos (payload v) regs) (after : At n dst t u)
    (high : CPU.PreservesUpper m.data u.data) :
    ∃ (work packed : Spec.Workspace) (e : Runtime), e.column = env.column ∧ e.stack = env.stack ∧
      work.lines = w.lines ∧ packed.lines = shadow.lines ∧ Saved work e packed t u ∧ Stored packed t ∧
      perform .terminal (env.state w pending) loc env (put w sym ix v) done =
        done e (e.state w pending) work := by
  cases place with
  | bank i k a kind =>
    cases v with
    | str x => cases typed with | text eq => rw [eq] at kind;contradiction
    | num value =>
      obtain ⟨saved,mem⟩ := fixed live.saved kind typed write high
      refine ⟨bank w i k value,bank shadow i k value,env,rfl,rfl,rfl,rfl,saved,mem live.stored,?_⟩
      rw [put,a]
      rfl
  | @named row j pos array chosen =>
    obtain ⟨lo,hi⟩ := namedRange chosen live.saved.fits
    exact ⟨w,shadow,update env row j v,rfl,rfl,rfl,rfl,named chosen live.saved typed write after high,
      stored live.stored lo live.saved.table typed write hi,putNamed array chosen _⟩

/-! After a store the original statement resumes at the same delimiter, with its updated workspace. -/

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
