import GWBasic.Proofs.Interactive.Print.Expression
import GWBasic.Proofs.Interactive.Print.Separator
import GWBasic.Proofs.Interactive.Print.String

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)
open Expression (reserve)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop n : Nat} {xs : Code}

verify_pc L.printFirst .. L.item_20
verify_pc L.nextItem .. L.nextItem_24

private theorem regular : Test.Chain .X1 pc%L.item pc%L.printFirst (boundaryTests pc%L.printEol) := by
  test_chain L.printFirst to L.item

private theorem suppressed : Test.Chain .X1 pc%L.nextItem_24 pc%L.nextItem (boundaryTests pc%L.afterStatement) := by
  test_chain L.nextItem to L.nextItem_24

private theorem boundary (suppress : Bool) (cur : Cursor stop xs m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) (entry suppress) m =
      exec g (if (splitArgs xs).1 = [] then (if suppress then pc%L.afterStatement else pc%L.printEol) else pc%L.item) t ∧
      Frame m t [] ∧ Cursor stop xs t := by
  cases suppress with
  | false => exact cur.testEnd regular (by omega : gas+6 ≤ gas+7)
  | true =>
    obtain ⟨g,t,left,run,fr,next⟩ := cur.testEnd suppressed (by omega : gas+1+6 ≤ gas+7)
    by_cases empty : (splitArgs xs).1 = []
    · rw [ite_eq_left empty] at run ⊢
      exact ⟨g,t,by omega,run,fr,next⟩
    rw [ite_eq_right empty] at run ⊢
    obtain ⟨k, rfl⟩ := splitGas g 1
    rw [more (step%L.nextItem_24 _)] at run
    exact ⟨k,t,by omega,run,fr,next⟩

private def tests : List Test.Case := [⟨.eq,59,pc%L.separator⟩,⟨.eq,44,pc%L.comma⟩,⟨.eq,34,pc%L.printString⟩]

private theorem branches : Test.Chain .X1 pc%L.item_24 pc%L.item tests := by
  test_chain L.item to L.item_24

private theorem select : ∀ b : UInt8, Test.select pc%L.item_24 (CPU.widen b) tests =
    if b = 59 then pc%L.separator else if b = 44 then pc%L.comma else if b = 34 then pc%L.printString else pc%L.item_24 := by decide +kernel

private theorem item (ops : Expression.Operators) (ih : Loop n) (suppress : Bool) (h : Status s p stop m)
    (cur : Cursor stop xs m) (shape : Reach xs) (free : spaces xs = xs)
    (ne : (splitArgs xs).1 ≠ []) (length : (splitArgs xs).1.length ≤ n+1)
    (lo : budget p xs ≤ gas+7) :
    Sim (render s p xs (n+1) suppress) (exec gas pc%L.item m) := by
  have base : 6 ≤ gas := by unfold budget at lo; omega
  obtain ⟨k, rfl⟩ := splitGas gas 6
  obtain ⟨g,t,left,run,fr,next⟩ := cur.tests branches k
  rw [select] at run
  have step : exec (k+6) pc%L.item m = _ := run
  have ctx := h.keep fr
  have fuel : budget p xs ≤ g+13 := by omega
  rw [step]
  by_cases semi : head xs = 59
  · rw [ite_eq_left semi]
    obtain ⟨_,rfl⟩ := (head_char (b := 59) cur.ok (by decide) (by decide)).mp semi
    exact semicolon ih suppress ctx next shape length fuel
  rw [ite_eq_right semi]
  by_cases sep : head xs = 44
  · rw [ite_eq_left sep]
    obtain ⟨_,rfl⟩ := (head_char (b := 44) cur.ok (by decide) (by decide)).mp sep
    exact comma ih suppress ctx next shape length fuel
  rw [ite_eq_right sep]
  by_cases quote : head xs = 34
  · rw [ite_eq_left quote]
    obtain ⟨_,rfl⟩ := (head_char (b := 34) cur.ok (by decide) (by decide)).mp quote
    exact stringItem ih suppress ctx next shape length fuel
  rw [ite_eq_right quote]
  exact numberItem ops ih suppress ctx next shape free ne semi sep quote length fuel

theorem loop (ops : Expression.Operators) (n : Nat) : Loop n := by
  intro s p stop xs m gas suppress h cur shape free length lo
  have base : reserve p + 27 ≤ gas := by unfold budget at lo; omega
  obtain ⟨j, rfl⟩ := splitGas gas 7
  obtain ⟨g,t,left,run,fr,next⟩ := boundary suppress cur j
  rw [run]
  by_cases empty : (splitArgs xs).1 = []
  · rw [ite_eq_left empty]
    exact done _ suppress (h.keep fr) next shape empty (by omega)
  rw [ite_eq_right empty]
  cases n with
  | zero => exact (empty (List.length_eq_zero_iff.mp (by omega))).elim
  | succ k => exact item ops (loop ops k) suppress (h.keep fr) next shape free empty length (by omega)
termination_by n

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
