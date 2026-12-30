import GWBasic.Proofs.Interactive.Addition.Promote
import GWBasic.Proofs.Interactive.Multiplication.Run

/-! Floating-point operations share the widening and magnitude code, with subtraction reversing the second sign. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add
open_packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

variable {l r : Value} {op : BinaryOp}

verify_pc L.sumPromote_60 .. L.sumPromote_64
verify_pc L.sumFloatOp .. L.sumSign_12

private theorem flip (opCode : s.get .X5 = opWord op) (sgr : s.get .X23 = signWord neg)
    (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.sumSign s = exec g pc%L.sumOrder t ∧
      Frame s t [.X0,.X23] ∧ t.get .X23 = signWord (if op == .minus then !neg else neg) := by
  scan_pc L.sumSign .. L.sumSign_4
  cases op with
  | plus | times =>
    rw [ite_eq_left (by simp [compared_eq,opCode,isMinus])]
    exact ⟨_,_,by omega,rfl,Frame.refl.cmp,sgr⟩
  | minus =>
    rw [ite_eq_right (by simp [compared_eq,opCode,isMinus])]
    scan_pc L.sumSign_8 .. L.sumSign_12
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put,get_compared,sgr]; exact notSign neg

theorem floatRun (left : Holds s l) (right : Other s r) (oper : s.get .X8 = opWord op)
    (lo : n+1753 ≤ gas) :
    Done s (exec gas pc%L.sumFloat s) n (floating op (precision l.kind r.kind) l r) := by
  obtain ⟨j,rfl⟩ := splitGas gas 724
  obtain ⟨g,w,le,go,fw,tag,lhs,num',sg',ok,ok'⟩ := operands left right (op := byte op) oper j
  let p := precision l.kind r.kind
  change w.get .X5 = opWord op at tag
  rw [go]
  obtain ⟨k,rfl⟩ := splitGas g 4
  let c := compared (compared w .X5 47) .X5 42
  have frame : Frame s c regs := fw.cmp.cmp
  have cmp : Frame w c [] := Frame.refl.cmp.cmp
  scan_pc L.sumPromote_60 .. L.sumPromote_64
  have small : (!decide (47 ≤ w.get .X5)) = true := by rw [tag]; cases op <;> decide
  rw [compared_ge, ite_eq_left small]
  scan_pc L.sumFloatOp .. L.sumFloatOp_4
  unfold floating
  dsimp only
  by_cases mul : op = .times
  · rw [ite_eq_left (by simp [compared_eq,get_compared,tag,isTimes,mul]),ite_eq_left mul]
    exact (Multiply.run (n := n) (gas := k) (s := c) ⟨lhs.sign,lhs.expo,lhs.man⟩ (num'.frame cmp) sg' ok ok' (by omega)).before frame
  rw [ite_eq_right (by simp [compared_eq,get_compared,tag,isTimes,mul]),ite_eq_right mul]
  obtain ⟨z,rfl⟩ := splitGas k 4
  obtain ⟨g,y,enough,final,fy,sg⟩ := flip (s := c) tag sg' z
  have saved : Second y (magnitude (promote p l)) (promote p l).negative :=
    ⟨(fy.reg _ (by decide)).trans lhs.sign,(fy.reg _ (by decide)).trans lhs.expo,
      by rw [fy.reg _ (by decide),cmp.reg _ (by decide),lhs.man]⟩
  change Done s (exec (z+4) pc%L.sumSign c) n _
  rw [final]
  exact ((orderRun (gas := g) (n := n) saved ((num'.frame cmp).frame fy) sg ok ok'
    (by omega)).before fy).before frame


end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
