import GWBasic.Proofs.Text.Scalar.Bank

/-! Compute the scalar address in X19 and the value width in X15. A type suffix consumes one byte, otherwise the next character is read again by skipSpace. -/

namespace GWBasic.Proofs.Text.Scalar

open Core AArch64 Interactive
open Control (Active Live Tokens Tail SourceAt)
open Interactive.Entry (Frame located get_put compared compared_eq get_compared splitGas leading)
open Interactive.Entry.Flow (packed head size splitArgs space_free)
open Interactive.Entry.Flow.Assignment (name)
open Kraken.AArch64 (MachineState XReg)
open Spec (Code Token spaces NumericType)
open Statement (Fragment Cursor)
open Expression (Input args rest Consumed)
open Defaults (alpha letter)
open Screen (Edge)
variable {xs ys zs : Code} {r : Fragment} {i : Fin 26} {kind : NumericType} {b : UInt8}
open Expression (Path PointerAt extendStep)
open Control.Path (exec more)
variable {s t : CPU.State} {pc dst : Int64} {gas last : Nat} {bs : List UInt8}
open Entry.Flow.Expression.Scalar (suffix)
open Entry.Packed (width)

abbrev writes : List XReg := [.X15,.X19,.X20]

private theorem locate (k : NumericType) (ix : s.get .X19 = .ofNat 64 i.val) (ch : s.get .X1 = CPU.widen b) :
    ∃ t, Frame s t writes ∧ t.get .X15 = width k ∧ t.get .X19 = .ofNat 64 (slot i k) ∧
      Path 6 (bank k) s (if k = .single ∧ b ≠ 33 then textpc%L.skipSpace else textpc%L.nextChar) t := by
  cases k with
  | integer =>
    have p := steps% L.integerSlot .. L.integerSlot_12 from s
    refine ⟨_,?_,?_,?_,p.extend (by decide)⟩
    · keep_registers
    · simp [get_put]; rfl
    · simp [get_put,ix,slot,BitVec.shiftLeft_eq_mul_twoPow,-BitVec.mul_twoPow_eq_shiftLeft,
        BitVec.ofNat_add,BitVec.ofNat_mul]
      all_goals rw [BitVec.mul_comm];rfl
  | double =>
    have p := steps% L.doubleSlot .. L.doubleSlot_8 from s
    refine ⟨_,?_,?_,?_,p.extend (by decide)⟩
    · keep_registers
    · simp [get_put]; rfl
    · simp [get_put,ix,slot,BitVec.shiftLeft_eq_mul_twoPow,-BitVec.mul_twoPow_eq_shiftLeft,
        BitVec.ofNat_add,BitVec.ofNat_mul]
      all_goals rw [BitVec.mul_comm];rfl
  | single =>
    have p := steps% L.scalar_48 .. L.scalar_64 from s
    have test : (s.get .X1 == 33) = true ↔ b = 33 := by
      rw [ch,beq_iff_eq]; exact Entry.Scan.byte_eq (v:=33)
    simp only [compared_eq,get_put,ite_true,ite_false,reduceCtorEq,test,true_and] at p ⊢
    by_cases bang : b = 33
    · rw [ite_eq_left bang] at p
      rw [ite_eq_right (not_not_intro bang)]
      refine ⟨_,?_,?_,?_,p.extend (by decide)⟩
      · keep_registers
      · simp [get_compared,get_put];rfl
      · simp [get_compared,get_put,ix,slot,BitVec.shiftLeft_eq_mul_twoPow,-BitVec.mul_twoPow_eq_shiftLeft,
          BitVec.ofNat_add,BitVec.ofNat_mul]
        all_goals rw [BitVec.mul_comm];rfl
    · rw [ite_eq_right bang] at p
      rw [ite_eq_left bang]
      refine ⟨_,?_,?_,?_,extendStep p (textstep%L.scalar_68 _)⟩
      · keep_registers
      · simp [get_compared,get_put];rfl
      · simp [get_compared,get_put,ix,slot,BitVec.shiftLeft_eq_mul_twoPow,-BitVec.mul_twoPow_eq_shiftLeft,
          BitVec.ofNat_add,BitVec.ofNat_mul]
        all_goals rw [BitVec.mul_comm];rfl

theorem layout (ix : s.get .X19 = .ofNat 64 i.val) (cur : Cursor last (packed xs) s) :
    let k := (suffix (head xs)).getD .single
    ∃ t, Frame s t writes ∧ t.get .X15 = width k ∧ t.get .X19 = .ofNat 64 (slot i k) ∧
      Path 10 textpc%L.scalar_32 s
        (if (suffix (head xs)).isSome then textpc%L.nextChar else textpc%L.skipSpace) t := by
  obtain ⟨a,fr,begin⟩ := select cur
  let k := (suffix (head xs)).getD .single
  obtain ⟨t,ft,w,p,end'⟩ := locate k ((fr.reg _ (by decide)).trans ix)
    ((fr.reg _ (by decide)).trans cur.head)
  have last : ∀ b : UInt8,
      (if (suffix b).getD .single = .single ∧ b ≠ 33 then (textpc%L.skipSpace : Int64) else textpc%L.nextChar) =
      (if (suffix b).isSome then textpc%L.nextChar else textpc%L.skipSpace) := by decide +kernel
  rw [← last]
  exact ⟨t,(fr.weaken (by decide)).trans ft,w,p,begin.add end'⟩

end GWBasic.Proofs.Text.Scalar
