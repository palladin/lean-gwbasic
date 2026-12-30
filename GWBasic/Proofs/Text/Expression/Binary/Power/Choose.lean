import GWBasic.Proofs.Text.Expression.Binary.Power.Square

/-! The least significant bit selects a multiplication by the current factor. The other bits remain in X7. -/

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


abbrev callRegs : List XReg := [.X30,.X19,.X16,.X8]

theorem call (hx : Normal x) (hy : Normal y) (lhs : Acc s x) (rhs : Factor s y)
    (bl : Block.atInstruction pc s = .ok (.internal, Interactive.Entry.located
      textpc%L.powerAccumulate (s.put .X30 dst.toUInt64.toBitVec)))
    (ok : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t, Frame s t callRegs ∧ Acc t (product x y) ∧ Path 9 pc s dst t := by
  have fr : Frame s (s.put .X30 dst.toUInt64.toBitVec) [.X30] := Frame.refl.put (by decide)
  obtain ⟨t,ft,ans,p⟩ := accumulate hx hy (lhs.frame fr) (rhs.frame fr)
  rw [show CPU.returnPC (s.put .X30 dst.toUInt64.toBitVec) .X30 = dst by
    unfold CPU.returnPC;rw [get_put,ite_eq_left rfl]] at p
  exact ⟨t,(fr.weaken (by decide)).trans (ft.weaken (by decide)),ans,(Path.step bl ok).add p⟩

theorem bitZero (v : Word) : ((v &&& 1) == 0) = true ↔ v.toNat % 2 = 0 := by
  rw [beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_and]
  change (v.toNat &&& 1) = 0 ↔ _
  rw [Nat.and_one_is_mod]

theorem choose (hx : Normal x) (hy : Normal y) (lhs : Acc s x) (rhs : Factor s y)
    (count : (s.get .X7).toNat = n) :
    ∃ t, Frame s t callRegs ∧ Acc t (if n % 2 = 1 then product x y else x) ∧
      Path 11 textpc%L.powerInteger_4 s textpc%L.squareFactor t := by
  have p := steps% L.powerInteger_4 .. L.powerInteger_8 from s
  simp only [tested_eq,bitZero,count] at p
  have fr : Frame s (CPU.tested s .X7 1) [] := Frame.refl.test
  by_cases odd : n % 2 = 1
  · rw [ite_eq_right (by omega)] at p
    rw [ite_eq_left odd]
    obtain ⟨t,ft,ans,q⟩ := call (dst := textpc%L.squareFactor) hx hy
      (lhs.frame fr) (rhs.frame fr) (textstep%L.powerInteger_12 _)
    exact ⟨t,(fr.weaken (by decide)).trans ft,ans,p.add q⟩
  · rw [ite_eq_left (by omega)] at p
    rw [ite_eq_right odd]
    exact ⟨_,fr.weaken (by decide),lhs.frame fr,p.extend (by decide)⟩

end GWBasic.Proofs.Text.Expression.Binary.Power
