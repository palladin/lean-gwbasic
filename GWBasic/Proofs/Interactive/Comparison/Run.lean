import GWBasic.Proofs.Interactive.Comparison.Order
import GWBasic.Proofs.Interactive.Addition.Float

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Spec (Value Relation)
open Spec.MBF
open_packed

variable {s : CPU.State} {p : Precision} {gas n : Nat} {l r : Value} {rel : Relation}

/-- Widening a value for comparison or division preserves its sign.
In particular a zero magnitude cannot acquire a negative sign. -/
theorem promoteSign {v : Value} (fits : Fits p v) : (promote p v).negative = v.negative := by
  cases v with
  | double => cases p <;> first | rfl | exact False.elim (by cases fits rfl)
  | single f =>
    cases p with
    | single => rfl
    | double => exact (Conversion.widenWord f.bits).1
  | integer z =>
    have val : promote p (.integer z) = pack p (z < 0) (fromNat p z.toInt.natAbs) := by
      cases p <;> rfl
    rw [val]
    obtain ⟨stor,aligned,zero⟩ := Conversion.fromSmall p (Conversion.intBound z)
    rcases stor with eq | ⟨ok,pos,hi⟩
    · have h := Conversion.intZero z (zero (by rw [eq]))
      rw [h,eq]
      cases p <;> cases decide (z < 0) <;> rfl
    cases p with
    | single => exact (GWBasic.Proofs.Interactive.Entry.Conversion.single_pack ok pos hi aligned (z < 0)).1
    | double => exact (GWBasic.Proofs.Interactive.Entry.Conversion.double_pack ok pos hi aligned (z < 0)).1

verify_pc L.sumPromote_68

/-- All six comparisons use the same path through operand promotion. -/
theorem compareRun (left : Holds s l) (right : Other s r)
    (oper : s.get .X8 = Flow.Expression.opWord (.test rel)) (lo : n+751 ≤ gas) :
    Outcome s (exec gas pc%L.sumFloat s) n (Spec.applyOp (.test rel) l r) := by
  obtain ⟨j,rfl⟩ := splitGas gas 724
  obtain ⟨g,t,leftGas,run,fr,tag,lhs,rhs,sg,a,b⟩ := operands left right
    (op := Flow.Expression.byte (.test rel)) oper j
  let p := precision l.kind r.kind
  have fit₁ : Fits p l := by intro h; simp [p,precision,h]
  have fit₂ : Fits p r := by intro h; simp [p,precision,h]
  rw [promoteSign fit₁] at lhs
  rw [promoteSign fit₂] at sg
  obtain ⟨k,rfl⟩ := splitGas g 3
  rw [run]
  scan_pc L.sumPromote_60 .. L.sumPromote_64
  rw [ite_eq_right (by rw [compared_ge,tag]; cases rel <;> decide)]
  rw [more (step%L.sumPromote_68 _),ite_eq_left (by rw [compared_eq,tag]; cases rel <;> decide)]
  have cmp : Frame t (compared t .X5 47) [] := Frame.refl.cmp
  have saved : Second (compared t .X5 47) (magnitude (promote p l)) l.negative :=
    ⟨lhs.sign,lhs.expo,lhs.man⟩
  exact (Comparison.compareValues saved (rhs.frame cmp) sg a b (rel := rel) tag
    (by omega : n+24 ≤ k)).before fr.cmp

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
