import GWBasic.Proofs.Interactive.Division.Compute

/-! Division and logical operations share both integer conversions.
The numeric image goes straight to division. The text image also checks
the two logical operator tags after restoring the operator in X5. -/

namespace GWBasic.Proofs.Interactive.Entry

open AArch64

namespace Arithmetic.IntDivision

theorem dividePath {s : CPU.State} {rem : Bool} (_ : s.get .X5 = CPU.widen (operator rem))
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [] ∧ exec (gas+4) pc%L.intDivide_64 s = exec g pc%L.divideOperands t :=
  ⟨_,s,by exact Nat.le_add_right _ 4,.refl,rfl⟩

end Arithmetic.IntDivision

namespace Scan.Extended.Arithmetic.IntDivision

private def tests : List Test.Case := [
  ⟨.eq,238,textpc%L.logicalOperands⟩,⟨.eq,239,textpc%L.logicalOperands⟩]

private theorem checks : Test.Chain .X5 textpc%L.divideOperands textpc%L.intDivide_64 tests := by
  scan_chain L.intDivide_64 to L.divideOperands

theorem dividePath {s : CPU.State} {rem : Bool} (op : s.get .X5 = CPU.widen (operator rem))
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [] ∧ exec (gas+4) textpc%L.intDivide_64 s = exec g textpc%L.divideOperands t := by
  obtain ⟨g,t,le,fr,path⟩ := checks.run s gas
  rw [op,show Test.select textpc%L.divideOperands (CPU.widen (operator rem)) tests =
    textpc%L.divideOperands by cases rem <;> decide] at path
  exact ⟨g,t,le,fr,path⟩

theorem logicalPath {s : CPU.State} {b : UInt8} (op : s.get .X5 = CPU.widen b)
    (tag : b = 238 ∨ b = 239) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [] ∧ exec (gas+4) textpc%L.intDivide_64 s = exec g textpc%L.logicalOperands t := by
  obtain ⟨g,t,le,fr,path⟩ := checks.run s gas
  rw [op,show Test.select textpc%L.divideOperands (CPU.widen b) tests =
    textpc%L.logicalOperands by rcases tag with rfl|rfl <;> decide] at path
  exact ⟨g,t,le,fr,path⟩

end Scan.Extended.Arithmetic.IntDivision

end GWBasic.Proofs.Interactive.Entry
