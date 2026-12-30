import GWBasic.Proofs.Text.Expression.Binary.Power.Bits

/-! Inspect the next bit after computing its square root. A set bit calls the same multiplication routine as the integral part. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec (Value Evaluation)
open Spec.Power
variable {x y : Binary} {a b i j n m : Nat}

open Core AArch64 Interactive
open Control.Path (exec)
open Control.Path renaming more → silent
open Interactive.Entry (Frame compared get_put get_compared compared_eq compared_ge compared_lt tested_eq get_tested splitGas)
open Kraken.AArch64 (XReg)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {u v : Word} {rs : List XReg}

namespace Fraction
variable {bits : Nat}


theorem choose (hx : Normal x) (hy : Normal y) (lhs : Acc s x) (rhs : Factor s y)
    (value : s.get .X3 = word bits (i+1)) (len : i < 64) :
    ∃ t, Frame s t callRegs ∧ Acc t (if bits.testBit i then product x y else x) ∧
      Path 11 textpc%L.rejectRoot_12 s textpc%L.skipRoot t := by
  have p := steps% L.rejectRoot_12 .. L.rejectRoot_16 from s
  simp only [compared_lt,value,Bool.not_eq_true',decide_eq_false_iff_not,sign bits i len] at p
  have fr : Frame s (compared s .X3 0) [] := Frame.refl.cmp
  split
  · rename_i yes
    rw [ite_eq_right (fun no => no yes)] at p
    obtain ⟨t,ft,ans,q⟩ := call (dst := textpc%L.skipRoot) hx hy
      (lhs.frame fr) (rhs.frame fr) (textstep%L.rejectRoot_20 _)
    exact ⟨t,(fr.weaken (by decide)).trans ft,ans,p.add q⟩
  · rename_i no
    rw [ite_eq_left no] at p
    exact ⟨_,fr.weaken (by decide),lhs.frame fr,p.extend (by decide)⟩

abbrev regs : List XReg := .X3 :: (Root.rootRegs ++ callRegs)

theorem oneBit (hx : Normal x) (hy : Fits 128 y) (lhs : Acc s x) (rhs : Factor s y)
    (value : s.get .X3 = word bits (i+1)) (len : i < 64) :
    ∃ t, Frame s t regs ∧ Acc t (if bits.testBit i then product x (root y) else x) ∧
      Factor t (root y) ∧ t.get .X3 = word bits i ∧
      Path 727 textpc%L.powerRoot s
        (if word bits i ≠ 0 then textpc%L.powerRoot else textpc%L.powerReady) t := by
  obtain ⟨u,fu,a,p⟩ := Root.run hy rhs
  obtain ⟨v,fv,val,q⟩ := choose hx hy.normal.root (lhs.frame fu) a
    ((fu.reg _ (by decide)).trans value) len
  have fr : Frame s v (Root.rootRegs ++ callRegs) := (fu.weaken (by decide)).trans (fv.weaken (by decide))
  have r := steps% L.skipRoot .. L.skipRoot_4 from v
  have eq := (fr.reg .X3 (by decide)).trans value
  simp only [get_put,ite_true,BitVec.shiftLeft_zero,eq,next bits i len,bne_iff_ne] at r
  have last : Frame v (v.put .X3 (word bits i)) [.X3] := Frame.refl.put (by decide)
  refine ⟨_,(fr.weaken (by decide)).trans (last.weaken (by decide)),val.frame last,
    (a.frame fv).frame last,?_,(p.add q).add r⟩
  rw [get_put,ite_eq_left rfl]

end Fraction

end GWBasic.Proofs.Text.Expression.Binary.Power
