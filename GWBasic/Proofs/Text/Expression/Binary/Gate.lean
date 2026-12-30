import GWBasic.Proofs.Text.Expression.Binary.Arithmetic

/-! AND and OR convert operands in order. All other operators first select their operand types. -/

namespace GWBasic.Proofs.Text.Expression

namespace Binary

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


def logic : Infix → Bool
  | .andBits | .orBits => true
  | _ => false

def ordinaryPC : Infix → Int64
  | .power => textpc%L.exponentiate
  | _ => textpc%L.numericReduce

verify_text L.reduceTyped .. L.reduceTyped_40
verify_text L.stringLeft .. L.stringLeft_4

open Interactive.Entry hiding exec more

private theorem more {t : CPU.State} {pc dst : Int64} {gas : Nat} {s : CPU.State}
    (step : Block.atInstruction pc s = .ok (.internal,located dst t))
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) : exec (gas+1) pc s = exec gas dst t :=
  silent step (by simp [Control.Path.region,plain])

private def logicalOps : List Test.Case := [
  ⟨.eq,238,textpc%L.logical⟩,⟨.eq,239,textpc%L.logical⟩]

private theorem branches : Test.Checks exec .X8 textpc%L.reduceTyped_16 textpc%L.reduceTyped logicalOps := by
  text_chain L.reduceTyped to L.reduceTyped_16

theorem logicalPath (tag : s.get .X8 = CPU.widen (byte op)) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.reduceTyped s
      (if logic op then textpc%L.logical else textpc%L.reduceTyped_16) t := by
  obtain ⟨t,fr,path⟩ := Path.test branches s
  have eq : Test.select textpc%L.reduceTyped_16 (CPU.widen (byte op)) logicalOps =
      if logic op then textpc%L.logical else textpc%L.reduceTyped_16 := by
    cases op with
    | arithmetic x => cases x <;> first | decide | rename_i rel; cases rel <;> decide
    | _ => decide
  rw [tag,eq] at path
  exact ⟨t,fr,path⟩

theorem numericPath (tag : s.get .X8 = CPU.widen (byte op)) :
    ∃ t, Frame s t [] ∧ Path 3 textpc%L.reduceTyped_32 s (ordinaryPC op) t := by
  let c := compared s .X8 94
  have first := (Path.step (textstep%L.reduceTyped_32 s)).add
    (Path.step (textstep%L.reduceTyped_36 c))
  refine ⟨c,Frame.refl.cmp,?_⟩
  have eq : c.equal = true ↔ op = .power := by
    simp only [c,compared_eq,tag]
    cases op with
    | arithmetic x => simp only [reduceCtorEq];cases x <;> first | decide | rename_i rel; cases rel <;> decide
    | andBits | orBits => simp only [reduceCtorEq];decide
    | power => exact iff_of_true rfl rfl
  by_cases power : op = .power
  · rw [ite_eq_left (eq.mpr power)] at first
    rw [power];exact first.extend (by decide)
  · rw [ite_eq_right (mt eq.mp power)] at first
    rw [show ordinaryPC op = textpc%L.numericReduce by cases op <;> first | rfl | exact False.elim (power rfl)]
    exact first.add (Path.step (textstep%L.reduceTyped_40 c))

end Binary

end GWBasic.Proofs.Text.Expression
