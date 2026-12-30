import GWBasic.Proofs.Text.Expression.Binary.Power.Digit

/-! Induction over all 64 root positions, from the leading bit through the least significant bit. -/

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

namespace Root
open Interactive.Entry.Arithmetic.Multiply (highProduct_toNat)


theorem digits (h : Radicand s n) (val : (s.get .X7).toNat = m)
    (test : (s.get .X19).toNat = 2^i) (room : m + 2^(i+1) ≤ 2^64) :
    ∃ t, Frame s t regs ∧ (t.get .X7).toNat = rootBits n (i+1) m ∧
      Path (11*(i+1)) textpc%L.rootBit s textpc%L.rejectRoot_8 t := by
  induction i using Nat.strongRecOn generalizing s m with
  | ind i ih =>
    obtain ⟨u,fu,chosen,p⟩ := accept h val test room
    obtain ⟨v,fv,next,q⟩ := shift ((congrArg BitVec.toNat (fu.reg .X19 (by decide))).trans test)
    have fr : Frame s v regs := (fu.weaken (by decide)).trans (fv.weaken (by decide))
    rw [rootBits]
    dsimp only
    cases i with
    | zero =>
      rw [ite_eq_left rfl] at q
      rw [rootBits]
      exact ⟨v,fr,by rw [fv.reg .X7 (by decide),chosen],p.add q⟩
    | succ i =>
      rw [ite_eq_right (by omega)] at q
      rw [Nat.pow_succ,Nat.mul_div_cancel _ (by decide)] at next
      have newRoom : (v.get .X7).toNat + 2^(i+1) ≤ 2^64 := by
        rw [fv.reg .X7 (by decide),chosen]
        rw [Nat.pow_succ _ (i+1)] at room
        split <;> omega
      obtain ⟨t,ft,ans,steps⟩ := ih i (by omega) (h.frame fr) rfl next newRoom
      rw [fv.reg .X7 (by decide),chosen] at ans
      exact ⟨t,fr.trans ft,ans,((p.add q).add steps).extend (by omega)⟩

end Root

end GWBasic.Proofs.Text.Expression.Binary.Power
