import GWBasic.Proofs.Interactive.Input.Normalize
import GWBasic.Proofs.Interactive.Input.Region

namespace GWBasic.Proofs.Interactive.Entry.Flow.Input

open GWBasic.Core GWBasic.AArch64

variable {m : CPU.State} {b : UInt8}

both_images

verify_pc L.answerChar .. L.answerChar_88

def actionPC : Action → Int64
  | .skip => pc%L.answerChar
  | .reject => pc%L.redoInput
  | .copy => pc%L.keepAnswer
  | .comma => pc%L.fieldComma
  | .suffix => pc%L.fieldSuffix
  | .point => pc%L.answerChar_84

private def delimiter : List Test.Case := [⟨.eq,0,pc%L.answerEnd⟩,⟨.eq,44,pc%L.fieldComma⟩]
private def tests : List Test.Case :=
  [⟨.eq,32,pc%L.answerChar⟩,⟨.eq,37,pc%L.redoInput⟩,⟨.eq,35,pc%L.fieldSuffix⟩,
   ⟨.eq,33,pc%L.fieldSuffix⟩,⟨.ne,46,pc%L.keepAnswer⟩]

private theorem first : Test.Checks exec .X1 pc%L.answerChar_28 pc%L.answerChar_12 delimiter := by
  input_chain L.answerChar_12 to L.answerChar_28

private theorem middle : Test.Checks exec .X1 pc%L.answerChar_76 pc%L.answerChar_36 tests := by
  input_chain L.answerChar_36 to L.answerChar_76

private theorem delimiterPC : ∀ b : UInt8, Test.select pc%L.answerChar_28 (CPU.widen b) delimiter =
    if b = 0 then pc%L.answerEnd else if b = 44 then pc%L.fieldComma else pc%L.answerChar_28 :=
  by decide +kernel

private theorem middlePC (q : Mode) : ∀ b : UInt8, b ≠ 44 → q ≠ .done →
    Test.select pc%L.answerChar_76 (CPU.widen b) tests =
    if b = 46 then pc%L.answerChar_76 else actionPC (action q b) := by
  cases q <;> decide +kernel

/-- Dispatch tests operate on the next raw byte, before tokenization.
The X6 comparisons distinguish an ignored decimal point from the first. -/
theorem classify (q : Mode) (value : m.get .X1 = CPU.widen b) (mode : m.get .X6 = modeByte q)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+18) pc%L.answerChar_12 m =
      exec g (if b = 0 then pc%L.answerEnd else actionPC (action q b)) t ∧ Frame m t [] := by
  obtain ⟨j,a,left,fr,step⟩ := first.runSegment m (gas+14)
  rw [value,delimiterPC] at step
  have go : exec (gas+18) pc%L.answerChar_12 m = _ := step
  rw [go]
  by_cases zero : b = 0
  · rw [ite_eq_left zero,ite_eq_left zero]; exact ⟨j,a,by omega,rfl,fr⟩
  rw [ite_eq_right zero,ite_eq_right zero]
  by_cases comma : b = 44
  · subst b; exact ⟨j,a,by omega,rfl,fr⟩
  rw [ite_eq_right comma]
  obtain ⟨k,rfl⟩ := splitGas j 2
  input_pc L.answerChar_28 .. L.answerChar_32
  have eq : (compared a .X6 2).equal = true ↔ q = .done := by
    rw [compared_eq,fr.reg _ (by decide),mode]
    cases q <;> decide
  by_cases done : q = .done
  · rw [ite_eq_left (eq.mpr done),show action q b = .skip by simp [action,comma,done]]
    exact ⟨k,_,by omega,rfl,fr.cmp⟩
  rw [ite_eq_right (mt eq.mp done)]
  obtain ⟨l,rfl⟩ := splitGas k 10
  obtain ⟨u,t,spare,ft,branch⟩ := middle.runSegment (compared a .X6 2) l
  rw [get_compared,fr.reg _ (by decide),value,middlePC q b comma done] at branch
  have test : exec (l+10) pc%L.answerChar_36 (compared a .X6 2) = _ := branch
  rw [test]
  have keep := fr.cmp.trans ft
  by_cases point : b = 46
  · subst b
    rw [ite_eq_left rfl]
    obtain ⟨v,rfl⟩ := splitGas u 2
    input_pc L.answerChar_76 .. L.answerChar_80
    rw [compared_eq,keep.reg _ (by decide),mode]
    refine ⟨v,compared t .X6 1,by omega,?_,keep.cmp⟩
    cases q <;> first | rfl | contradiction
  rw [ite_eq_right point]
  exact ⟨u,t,by omega,rfl,keep⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Flow.Input
