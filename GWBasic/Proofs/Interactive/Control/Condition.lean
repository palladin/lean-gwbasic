import GWBasic.Proofs.Interactive.Control.Alternative
import GWBasic.Proofs.Interactive.Expression.Reduce

namespace GWBasic.Proofs.Interactive.Entry.Flow.Conditional

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value spaces)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat} {xs : Code} {v : Value}

verify_pc L.ifCmd .. L.condition_8

private theorem isZero (val : Holds m v) : m.get .X17 = 0 ↔ v.isZero = true := by
  rw [Arithmetic.eqZero]
  have mag := val.2
  cases v with
  | integer z =>
    rw [mag.2,Value.isZero,beq_iff_eq,Int.natAbs_eq_zero]
  | single f | double f => rw [Number.mantissa mag]; simp [Value.isZero,Spec.MBF.magnitude]

theorem condition (h : Status s p stop m) (cur : Cursor stop xs m)
    (src : Reach xs) (free : spaces xs = xs) (val : Holds m v) (lo : 725000 ≤ gas) :
    Sim (Spec.takeArm .terminal s p (if v.isZero then Spec.alternative 0 xs else xs))
      (exec gas pc%L.condition m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 3
  have cmp : Frame m (compared m .X17 0) [] := Frame.refl.cmp
  have test : (compared m .X17 0).equal = true ↔ v.isZero = true := by
    rw [compared_eq,beq_iff_eq,isZero val]
  execute_pc L.condition .. L.condition_4
  by_cases zero : v.isZero = true
  · rw [ite_eq_left zero,ite_eq_right (by simp; exact test.mpr zero)]
    execute_pc L.condition_8 .. L.condition_8
    have fr : Frame m ((compared m .X17 0).put .X6 0) [.X6] := (cmp.weaken (by decide)).put (by decide)
    have len : xs.length ≤ 255 := Nat.le_trans (length_le_weight _) src.bound
    exact findElse (h.keep fr) (cur.keep fr) src.shape src.bound (n := 0) (by simp [get_put])
      (by omega) (by omega)
  rw [ite_eq_right zero,ite_eq_left (by simp; exact Bool.eq_false_iff.mpr (mt test.mp zero))]
  exact takeArm (h.keep cmp) (cur.keep cmp) src free (by omega)

theorem trimmed (ok : Store.CodeOK (spaces xs)) : spaces (spaces xs) = spaces xs := by
  apply spaces_eq
  intro eq
  obtain ⟨tail,e⟩ := (head_space ok).mp eq
  exact space_free _ _ e

private theorem invalid (s : Spec.State) (p : Spec.Cursor) (v : Value)
    (noGoto : ¬∃ tail, xs = .keyword .goTo :: tail)
    (noThen : ¬∃ tail, xs = .keyword .thenDo :: tail) :
    Spec.chooseArm .terminal s p v xs = Spec.report .terminal s p.line .syntaxError := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    cases x <;> first | rfl | (rename_i k; cases k <;> first | rfl | simp_all)

theorem chooseArm (fixLine : Correction) (h : Status s p stop m) (cur : Cursor stop xs m)
    (src : Reach xs) (free : spaces xs = xs) (val : Holds m v) (lo : 1160010 ≤ gas) :
    Sim (Spec.chooseArm .terminal s p v xs) (exec gas pc%L.ifCmd_8 m) := by
  obtain ⟨j,rfl⟩ := splitGas gas 5
  let a := compared m .X1 137
  have fa : Frame m a [] := Frame.refl.cmp
  have isGoto : a.equal = true ↔ ∃ tail, xs = .keyword .goTo :: tail := by
    rw [show a.equal = _ from compared_eq m .X1 137,beq_iff_eq,cur.val]
    exact (Scan.byte_eq (v := keywordByte .goTo)).trans (head_keyword cur.ok)
  execute_pc L.ifCmd_8 .. L.ifCmd_12
  by_cases g : ∃ tail, xs = .keyword .goTo :: tail
  · rw [ite_eq_left (isGoto.mpr g)]
    obtain ⟨tail,rfl⟩ := g
    exact condition (h.keep fa) (cur.keep fa) src free (val.frame fa) (by omega)
  rw [ite_eq_right (mt isGoto.mp g)]
  let b := compared a .X1 205
  have fb : Frame m b [] := fa.cmp
  have thenDo : b.equal = true ↔ ∃ tail, xs = .keyword .thenDo :: tail := by
    rw [show b.equal = _ from compared_eq a .X1 205,beq_iff_eq,get_compared,cur.val]
    exact (Scan.byte_eq (v := keywordByte .thenDo)).trans (head_keyword cur.ok)
  execute_pc L.ifCmd_16 .. L.ifCmd_20
  by_cases th : ∃ tail, xs = .keyword .thenDo :: tail
  · rw [ite_eq_right (by change ¬(!b.equal) = true; simp [thenDo.mpr th])]
    obtain ⟨tail,rfl⟩ := th
    obtain ⟨k,t,fuel,step,fr,next⟩ := afterKeyword (cur.keep fb) pc%L.condition
      (by omega : 725000+11500 ≤ j)
    rw [more (step%L.ifCmd_24 _)]
    have enter : exec j pc%L.nextChar (b.put .X30 pc%L.condition) = _ := step
    rw [enter]
    exact condition ((h.keep fb).keep fr) next src.tail.spaces (trimmed next.ok) ((val.frame fb).frame fr) fuel
  rw [ite_eq_left (by change (!b.equal) = true; simp [Bool.eq_false_iff.mpr (mt thenDo.mp th)]),
    invalid s p v g th]
  exact fixLine (h.keep fb) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Conditional
