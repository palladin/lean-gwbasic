import GWBasic.Proofs.Text.Terminal.Exceptions
import GWBasic.Proofs.Text.Evaluation.Atom

namespace GWBasic.Proofs.Text.Terminal

open Core AArch64 Interactive
open Control (Active SourceAt Tokens)
open Interactive.Entry (Frame get_put splitGas encoded)
open Kraken.AArch64 (MachineData MachineState XReg)
open Spec (Code spaces Datum)
open Statement (Fragment Cursor delimiter)
open Expression (Input args rest budget Growth trimmed)
open Expression.Temps (Count At Kept skipCost)
open Interactive.Entry.Flow (packed head)
open Spec.Session (perform)
open Interactive.Entry.Store.Extended (CodeOK)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State} {m u : MachineState}
  {e : MachineData} {dst : Int64} {loc : Option Nat} {lines : List Spec.Line}
  {gas n i j a last : Nat} {b : UInt8} {xs ys : Code} {r : Fragment} {P : Invariant}
  {pending : Spec.Pending} {reg : XReg} {vs : Args} {key : Setting} {v : Datum} {tail : Code}
  {k : Action.Done Args} {steps : List Nat} {idx : Nat}

/-! A comma advances by one halfword and one input token. Each new field reduces the remaining expression budget and keeps the continuation of the statement. -/

theorem advance (ok : CodeOK r.encoded.body) (input : Input r (spaces xs)) (tokens : Tokens xs)
    (src : SourceAt w shadow r s loc lines last)
    (active : Active w env shadow loc lines textpc%L.screenField s m)
    (cur : Cursor last (b :: packed xs) s) (scratch : Count m.data n)
    (buf : Slots m.data key vs) (ptr : s.get .X2 = .ofNat 64 (slot vs.length))
    (cap : n + (args (spaces xs)).length ≤ 255) (gas : Nat) :
    ∃ t u, Reader w env shadow r loc lines last n (spaces xs) key vs vs.length textpc%L.screenField_4 t u ∧
      Console.cycle .terminal (gas+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have a : At n textpc%L.screenField s m := ⟨active.here.rep,Expression.Temps.Area.live active scratch⟩
  obtain ⟨t,u,fr,last',c,kept,eq⟩ := a.next tokens cur (dst:=textpc%L.screenField_4)
    (textstep%L.screenField _) gas
  exact ⟨t,u,⟨⟨ok,input,src.keep fr,(Kept.upper (n:=n) kept).active fr active last',c,last'.area.count,cap⟩,
    buf.keep (.upper kept),(fr.reg _ (by decide)).trans ptr⟩,eq⟩

def Loop (P : Invariant) (steps : List Nat) : Prop :=
  ∀ {w shadow env r loc lines last n xs key vs s m gas pending k},
    Reader w env shadow r loc lines last n xs key vs vs.length textpc%L.screenField_4 s m →
    vs.length + steps.length = 4 → vs.length ≤ 3 → (vs.length = 0 → args xs ≠ []) →
    Applies key w env.width pending loc lines (rest xs) k → budget {} xs+80 ≤ gas →
    Matches (Related P) (run key w pending loc k steps vs env xs)
      (Console.cycle .terminal gas (.running none m))

theorem comma (ih : Loop P steps)
    (h : Reader w env shadow r loc lines last n xs key vs idx textpc%L.screenNext s m)
    (len : vs.length = idx+1) (fit : idx < 3) (total : vs.length + steps.length = 4)
    (hit : head xs = 44) (end' : Applies key w env.width pending loc lines (rest xs) k)
    (low : budget {} xs ≤ gas+430) :
    Matches (Related P) (after key w loc k steps vs env (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨ts,rfl⟩ : ∃ ts, xs = .char ',' :: ts := Control.Path.symbol h.focus.input.toTail.toTokens hit
  obtain ⟨input,ate,first⟩ := h.focus.input.punct (by decide)
  have cost := Expression.Calls.price {} h.focus.input ate
  obtain ⟨j,rfl⟩ := splitGas gas (skipCost ts+2)
  obtain ⟨a,ha,ka,ea⟩ := h.focus.machine.step (textstep%L.screenNext _) (j+skipCost ts+1)
  obtain ⟨b,hb,kb,eb⟩ := ha.step (textstep%L.screenNext_4 _) (j+skipCost ts)
  let t := s.put .X2 (s.get .X2 + 2)
  have fr : Frame s t [.X2] := Frame.refl.put (by decide)
  have ptr : t.get .X2 = .ofNat 64 (slot vs.length) := by
    rw [show slot vs.length = slot idx + 2 by unfold slot;omega,BitVec.ofNat_add]
    simp only [t,get_put,ite_true,h.ptr];rfl
  have high := ka.trans kb
  have hf := h.focus.move fr hb high
  obtain ⟨y,u,next,eq⟩ := advance hf.ok input h.focus.input.toTail.toTokens.tail hf.source hf.active
    (b:=44) hf.cursor hf.counter (h.buf.keep (.upper high)) ptr
    (by have := h.focus.capacity;have := ate.shorter;omega) j
  rw [←Nat.add_assoc j,ea,eb,eq,first,after,←trimmed h.focus.input.toTail.toTokens.tail]
  rw [←ate.next] at end'
  exact ih next total (by omega) (by omega) end' (by omega)

/-! The atom and byte conversion both return with the caller's slot pointer, screen fields and width intact. Convert the value before interpreting the delimiter. -/

theorem finish (h : Reader w env shadow r loc lines last n xs key vs idx textpc%L.screenApply s m)
    (len : vs.length = idx+1) (bound : idx < 3) (no : head xs ≠ 44)
    (end' : Applies key w env.width pending loc lines (rest xs) k) (enough : 2000011 ≤ gas) :
    Matches (Related P) (after key w loc k steps vs env (env.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 5
  obtain ⟨g,t,u,le,next,eq⟩ := h.finishField j
  rw [eq]
  rw [endPC] at next
  have empty : args xs = [] ↔ delimiter (head xs) := Control.Path.empty h.focus.input.toTail.toTokens
  by_cases done : delimiter (head xs)
  · rw [ite_eq_left done] at next
    rw [empty.mpr done,after,end' env vs xs rfl rfl]
    exact respond next.focus next.buf done (by omega)
  rw [ite_eq_right done] at next
  have absent : ¬∃ ts, args xs = .char ',' :: ts := mt (h.focus.input.toTail.toTokens.begins 44).mpr no
  unfold after
  split
  · rename_i eq;exact (done (empty.mp eq)).elim
  · rename_i eq;exact (absent ⟨_,eq⟩).elim
  exact trailing next len (by omega) (by omega)

theorem width_kept {env e : Spec.Environment} (h : Growth env e) : e.width = env.width := by
  induction h with
  | start => rfl
  | add _ _ _ ih => exact ih

theorem value (ih : Loop P steps)
    (h : Reader w env shadow r loc lines last n xs key vs vs.length textpc%L.screenField_40 s m)
    (fit : vs.length < 3) (total : vs.length + steps.length = 3)
    (end' : Applies key w env.width pending loc lines (rest xs) k) (enough : budget {} xs+67 ≤ gas) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (Spec.Expression.read w (args xs))
      (convert key w loc k steps vs)) (Console.cycle .terminal gas (.running none m)) := by
  apply Evaluation.atom h.focus pending _ h.focus.input.spaces (dst:=textpc%L.screenField_44)
    (textstep%L.screenField_40 _) enough
  intro e ys t u count v g used top result pay
  change budget {} ys ≤ g + 41 at pay
  dsimp only [convert]
  apply Expression.Coercion.byteCall Control.Repair.correction pending _ top result.result
    (next:=textpc%L.screenField_48) (textstep%L.screenField_44 _) (need:=g-381)
    (by unfold budget at pay;omega) (by unfold budget at pay;omega)
  intro z a i j ready val limit low
  obtain ⟨growth,memory⟩ := ready.saved.history _ _ rfl
  have ptr := (ready.saved.reg _ rfl).trans h.ptr
  have width : e.width = env.width := width_kept growth
  rw [←width,←used.next] at end'
  obtain ⟨left,rfl⟩ := splitGas j 3 (by unfold budget at pay;omega)
  obtain ⟨b,hb,buf,eb⟩ := record (Evaluation.focus ready) (h.buf.keep memory.fields) fit ptr val limit (left+2)
  have read : Reader w e shadow r loc lines last count ys key (vs++[some i]) vs.length
      textpc%L.screenField_52 z b := ⟨hb,buf,ptr⟩
  obtain ⟨y,c,hc,ec⟩ := read.separator left
  rw [eb,ec]
  by_cases test : head ys = 44
  · rw [ite_eq_left test] at hc
    exact comma ih hc (by simp) fit (by simp;omega) test end' (by omega)
  rw [ite_eq_right test] at hc
  exact finish hc (by simp) fit test end' (by unfold budget at pay;omega)

end GWBasic.Proofs.Text.Terminal
