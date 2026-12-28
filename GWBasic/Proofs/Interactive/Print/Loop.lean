import GWBasic.Proofs.Interactive.Print.Expression
import GWBasic.Proofs.Interactive.Print.Separator
import GWBasic.Proofs.Interactive.Print.String

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Spec (Code spaces)
open Expression (reserve)

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop n : Nat} {xs : Code}

verify_pc 7444 .. 7488
verify_pc 7840 .. 7864

private theorem regular : Test.Chain .X1 7468 7444 (boundaryTests 7868) := by
  test_chain 7444 to 7468

private theorem suppressed : Test.Chain .X1 7864 7840 (boundaryTests 4296) := by
  test_chain 7840 to 7864

private theorem boundary (suppress : Bool) (cur : Cursor stop xs m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+7) (entry suppress) m =
      exec g (if (splitArgs xs).1 = [] then (if suppress then 4296 else 7868) else 7468) t ∧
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
    rw [more (at7864 _)] at run
    exact ⟨k,t,by omega,run,fr,next⟩

private def tests : List Test.Case := [⟨.eq,59,7812⟩,⟨.eq,44,7748⟩,⟨.eq,34,7632⟩]

private theorem branches : Test.Chain .X1 7492 7468 tests := by
  test_chain 7468 to 7492

private theorem select : ∀ b : UInt8, Test.select 7492 (CPU.widen b) tests =
    if b = 59 then 7812 else if b = 44 then 7748 else if b = 34 then 7632 else 7492 := by decide +kernel

private theorem item (ih : Loop n) (suppress : Bool) (h : Status s p stop m)
    (cur : Cursor stop xs m) (shape : Reach xs) (free : spaces xs = xs)
    (ne : (splitArgs xs).1 ≠ []) (length : (splitArgs xs).1.length ≤ n+1)
    (lo : budget p xs ≤ gas+7) :
    Sim (render s p xs (n+1) suppress) (exec gas 7468 m) := by
  have base : 6 ≤ gas := by unfold budget at lo; omega
  obtain ⟨k, rfl⟩ := splitGas gas 6
  obtain ⟨g,t,left,run,fr,next⟩ := cur.tests branches k
  rw [select] at run
  have step : exec (k+6) 7468 m = _ := run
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
  exact numberItem ih suppress ctx next shape free ne semi sep quote length fuel

theorem loop (n : Nat) : Loop n := by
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
  | succ k => exact item (loop k) suppress (h.keep fr) next shape free empty length (by omega)
termination_by n

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
