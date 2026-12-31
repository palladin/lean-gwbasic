import GWBasic.Proofs.Text.Expression.Binary.Arithmetic

namespace GWBasic.Proofs.Text.Expression.Binary

open Core AArch64 Interactive
open Interactive.Entry (Frame located compared compared_eq)
open Kraken.AArch64 (MachineData)
open Control.Path (exec)
open Control.Path renaming more → silent
open Spec (Datum Relation Value)
open Spec.Expression (Infix)

variable {s t : CPU.State} {d : MachineData} {pc dst : Int64} {a n gas : Nat} {x y : Value}
  {op : Infix} {left right : Datum} {rel : Relation}

/-! AND and OR convert operands in order. All other operators first select their operand types. -/

section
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

end

/-! Check the actual width tags of the two operands. A mixed pair transfers to the type-error handler. -/

def isString : Datum → Bool
  | .str _ => true
  | .num _ => false

def typePC (left right : Datum) : Int64 :=
  if isString left then
    if !isString right then textpc%L.typeMismatch else textpc%L.stringLeft_8
  else
    if isString right then textpc%L.typeMismatch else textpc%L.reduceTyped_32

theorem leftTag (val : Returned s d left) : (s.get .X15 == 1) = isString left := by
  cases val with
  | str tag _ => rw [tag];rfl
  | @num v val => rw [val.width_eq];cases v.kind <;> rfl

theorem rightTag (val : Right a n s d right) : (s.get .X5 == 1) = isString right := by
  cases val with
  | str tag _ _ => rw [tag];rfl
  | @num v val => rw [val.code];cases v.kind <;> rfl

theorem types (lhs : Returned s d left) (rhs : Right a n s d right) :
    ∃ t, Frame s t [] ∧ Path 4 textpc%L.reduceTyped_16 s (typePC left right) t := by
  let c := compared s .X15 1
  let t := compared c .X5 1
  have x : c.equal = isString left := leftTag lhs
  have y : t.equal = isString right := rightTag (s := s) rhs
  have first := (Path.step (textstep%L.reduceTyped_16 s)).add
    (Path.step (textstep%L.reduceTyped_20 c))
  refine ⟨t,Frame.refl.cmp.cmp,?_⟩
  rw [x] at first
  rw [typePC]
  split
  · rename_i string
    rw [ite_eq_left string] at first
    have path := (first.add (Path.step (textstep%L.stringLeft c))).add (Path.step (textstep%L.stringLeft_4 t))
    rw [y] at path
    exact path
  · rename_i num
    rw [ite_eq_right num] at first
    have path := (first.add (Path.step (textstep%L.reduceTyped_24 c))).add
      (Path.step (textstep%L.reduceTyped_28 t))
    rw [y] at path
    exact path

end GWBasic.Proofs.Text.Expression.Binary
