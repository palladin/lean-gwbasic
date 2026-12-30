import GWBasic.Proofs.Text.Terminal.Value

/-! The fourth iteration can only report a full buffer. Each earlier iteration reads a value or omits a field, or stops at a delimiter. -/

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


theorem correctLoop (steps : List Nat) : Loop P steps := by
  induction steps with
  | nil =>
    intro w shadow env r loc lines last n xs key vs s m gas pending k h total bound
    simp only [List.length_nil] at total
    omega
  | cons i steps ih =>
    intro w shadow env r loc lines last n xs key vs s m gas pending k h total bound first end' enough
    rw [List.length_cons] at total
    obtain ⟨j,rfl⟩ := splitGas gas 9
    obtain ⟨t,a,ha,ea⟩ := h.limit bound (j+7)
    rw [ea]
    by_cases large : 3 ≤ vs.length
    · rw [ite_eq_left large] at ha
      rw [full large]
      exact ha.focus.active.syntaxError Control.Repair.correction pending (by unfold budget at enough;omega)
    rw [ite_eq_right large] at ha
    obtain ⟨g,y,u,le,next,eq⟩ := ha.beginField j
    rw [eq]
    rw [beginPC] at next
    have tokens := h.focus.input.toTail.toTokens
    have fit : vs.length < 3 := by omega
    by_cases done : delimiter (head xs)
    · rw [ite_eq_left done] at next
      have empty : args xs = [] := (Control.Path.empty tokens).mpr done
      rw [missing fit empty]
      exact absentField next (fun zero => first zero empty) bound (by unfold budget at enough;omega)
    rw [ite_eq_right done] at next
    have present : (args xs).isEmpty = false := List.isEmpty_eq_false_iff.mpr (mt (Control.Path.empty tokens).mp done)
    have test : ((args xs).head? == some (.char ',')) = true ↔ head xs = 44 := by
      rw [beq_iff_eq,List.head?_eq_some_iff]
      exact (tokens.begins 44).symm
    rw [one fit present]
    simp only [test]
    by_cases hit : head xs = 44
    · rw [ite_eq_left hit] at next
      rw [ite_eq_left hit]
      exact comma ih (vs:=vs++[none]) ⟨next.focus,next.buf.omit,next.ptr⟩
        (by simp) fit (by simp;omega) hit end' (by omega)
    rw [ite_eq_right hit] at next
    rw [ite_eq_right hit]
    exact value ih next fit (by omega) end' (by omega)

theorem read (h : Reader w env shadow r loc lines last n xs key [] 0 textpc%L.screenField_4 s m)
    (enough : budget {} xs+80 ≤ gas) :
    Matches (Related P) (control key w env pending loc lines xs)
      (Console.cycle .terminal gas (.running none m)) := by
  by_cases empty : args xs = []
  · obtain ⟨j,rfl⟩ := splitGas gas 9
    obtain ⟨t,a,ha,ea⟩ := h.limit (by decide) (j+7)
    rw [ite_eq_right (by decide)] at ha
    obtain ⟨g,y,u,le,next,eq⟩ := ha.beginField j
    rw [ea,eq]
    rw [beginPC,ite_eq_left ((Control.Path.empty h.focus.input.toTail.toTokens).mp empty)] at next
    exact bare next empty (by unfold budget at enough;omega)
  have trim := h.focus.input.spaces
  have present : (spaces (args xs)).isEmpty = false := by
    rw [trim];exact List.isEmpty_eq_false_iff.mpr empty
  obtain ⟨k,eq,end'⟩ := parse (env:=env) (w:=w) (pending:=pending) (loc:=loc) (lines:=lines)
    (tail:=rest xs) key present
  rw [control,eq,setup trim]
  exact correctLoop (List.range' 0 4) h (by decide) (by decide) (fun _ => empty) end' enough

end GWBasic.Proofs.Text.Terminal
