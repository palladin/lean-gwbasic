import GWBasic.Proofs.Text.Terminal.Comma
import GWBasic.Proofs.Text.Evaluation.Atom

/-! The atom and byte conversion both return with the caller's slot pointer, screen fields and width intact. Convert the value before interpreting the delimiter. -/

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
open Spec.Text (colorCode)
open Evaluation (resume)
variable {raw tail : Code} {k : Action.Done Args} {steps : List Nat}
open Expression.Temps (At Kept skipCost)
variable {cs : List Case} {idx : Nat}
open Expression (Consumed Growth trimmed)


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
