import GWBasic.Proofs.Text.Expression.Binary.Power.Trial

/-! Try one new root bit without disturbing the radicand or the bits already selected. -/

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


abbrev regs : List XReg := [.X7,.X19,.X20,.X21]

theorem accept (h : Radicand s n) (val : (s.get .X7).toNat = m)
    (test : (s.get .X19).toNat = 2^i) (room : m + 2^(i+1) ≤ 2^64) :
    let x := m+2^i
    ∃ t, Frame s t [.X7,.X20,.X21] ∧ (t.get .X7).toNat = (if x*x ≤ n then x else m) ∧
      Path 9 textpc%L.rootBit s textpc%L.rejectRoot t := by
  let v := s.get .X7 + s.get .X19
  have sum : v.toNat = m+2^i := by
    rw [Nat.pow_succ] at room
    have := Nat.two_pow_pos i
    unfold v
    rw [BitVec.toNat_add,val,test,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨t,ft,eq,p⟩ := trial h (v := v) rfl
  dsimp only
  rw [sum] at p
  split
  · rename_i ok
    rw [ite_eq_left ok] at p
    have q := extendStep p (textstep%L.acceptRoot _)
    refine ⟨_,(ft.weaken (by decide)).put (by decide),?_,q⟩
    rw [get_put,ite_eq_left rfl,eq,sum]
  · rename_i no
    rw [ite_eq_right no] at p
    exact ⟨t,ft.weaken (by decide),by rw [ft.reg _ (by decide),val],p.extend (by decide)⟩

theorem shift (test : (s.get .X19).toNat = 2^i) :
    ∃ t, Frame s t [.X19] ∧ (t.get .X19).toNat = 2^i/2 ∧ Path 2 textpc%L.rejectRoot s
      (if i = 0 then textpc%L.rejectRoot_8 else textpc%L.rootBit) t := by
  have p := steps% L.rejectRoot .. L.rejectRoot_4 from s
  have count : (s.get .X19 >>> (1 : Nat)).toNat = 2^i/2 := by
    rw [BitVec.toNat_ushiftRight,test,Nat.shiftRight_eq_div_pow]
  have next : ((s.get .X19 >>> (1 : Nat)) != 0) = true ↔ i ≠ 0 := by
    rw [bne_iff_ne,ne_eq,←BitVec.toNat_inj,count]
    cases i with
    | zero => decide
    | succ i =>
      have := Nat.two_pow_pos i
      rw [Nat.pow_succ]
      change (¬ _ = 0) ↔ _
      omega
  simp only [get_put,ite_true,next,ite_not] at p
  refine ⟨_,Frame.refl.put (by decide),?_,p⟩
  rw [get_put,ite_eq_left rfl,count]

end Root

end GWBasic.Proofs.Text.Expression.Binary.Power
