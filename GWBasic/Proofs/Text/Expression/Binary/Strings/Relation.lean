import GWBasic.Proofs.Text.Expression.Binary.Strings.Lexicographic
import GWBasic.Proofs.Interactive.Comparison.Select

/-! The strict order cases share the arithmetic branches. Equal strings have their own three tests. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Arithmetic.Comparison

open AArch64
open Spec (Relation)
open Text.Expression.Binary.Strings (decision)

variable {s : CPU.State} {gas n : Nat} {rel : Relation}

verify_text L.compareLength_8 .. L.compareLength_32

private def equalCodes : List Test.Case := [
  ⟨.eq,61,textpc%L.trueValue⟩,⟨.eq,121,textpc%L.trueValue⟩,⟨.eq,123,textpc%L.trueValue⟩]

private theorem equalTests : Test.Chain .X5 textpc%L.compareLength_32 textpc%L.compareLength_8 equalCodes := by
  scan_chain L.compareLength_8 to L.compareLength_32

theorem stringRelation (o : Ordering)
    (tag : s.get .X5 = CPU.widen (Text.Expression.Binary.byte (.arithmetic (.test rel))))
    (lo : n+13 ≤ gas) :
    Decision s (exec gas (decision o) s) n (rel.holds o) := by
  cases o with
  | lt => exact decideRelation .lt tag lo
  | gt => exact decideRelation .gt tag lo
  | eq =>
    obtain ⟨k,rfl⟩ := splitGas gas 6
    obtain ⟨g,t,left,fr,run⟩ := equalTests.run s k
    have result : Test.select textpc%L.compareLength_32
        (CPU.widen (Text.Expression.Binary.byte (.arithmetic (.test rel)))) equalCodes =
        if rel.holds .eq then textpc%L.trueValue else textpc%L.compareLength_32 := by
      cases rel <;> decide
    rw [tag,result] at run
    rw [decision,show k+6 = k+equalCodes.length*2 from rfl,run]
    cases eq : rel.holds .eq with
    | true => exact (answer t true (by omega : n+6 ≤ g)).before fr
    | false =>
      obtain ⟨j,rfl⟩ := splitGas g 1
      rw [ite_eq_right (by decide),more (textstep%L.compareLength_32 _)]
      exact (answer t false (by omega : n+6 ≤ j)).before fr

end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Arithmetic.Comparison
