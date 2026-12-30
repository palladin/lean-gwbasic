import GWBasic.Proofs.Text.Expression.Binary.Power.Truncate

/-! Check the precision switch and both pairs of physical shift instructions. -/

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

open Spec.MBF (Magnitude largest)
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
variable {neg : Bool}


theorem signed (hx : Fits (2^40+1) x) : (exp x).toInt = x.e := by
  obtain ⟨_,lo,hi⟩ := hx
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

theorem truncate (hx : Fits (2^40+1) x) (h : Acc s x) (tag : s.get .X15 = 4)
    (expo : s.get .X14 = .ofInt 64 (x.e+129)) (sign : s.get .X23 = signWord neg)
    (lo : 1 ≤ x.e + 129) (hi : x.e + 129 < 256) :
    ∃ t, Frame s t [.X17] ∧ Holds t (Spec.MBF.pack .single neg (scaled x)) ∧
      Path 5 textpc%L.powerFits s textpc%L.atomReady t := by
  have p := steps% L.powerFits .. L.powerFits_4 from s
  simp only [compared_lt,h.e,signed hx,show (23:Word).toInt = 23 from rfl,
    Bool.not_eq_true',decide_eq_false_iff_not] at p
  obtain ⟨ml,mh,z⟩ := aligned hx.normal
  have ok : Storable .single (scaled x) :=
    .inr ⟨⟨ml,mh⟩,lo,show x.e+129 ≤ 255 by omega⟩
  suffices ∃ t, Frame s t [.X17] ∧ (t.get .X17).toNat = (scaled x).m ∧
      Path 5 textpc%L.powerFits s textpc%L.atomReady t by
    obtain ⟨t,fr,m,q⟩ := this
    exact ⟨t,fr,Entry.Conversion.packHolds
      ⟨(fr.reg _ (by decide)).trans tag,(fr.reg _ (by decide)).trans expo,m⟩
      ok z (by omega) ((fr.reg _ (by decide)).trans sign),q⟩
  by_cases small : x.e < 23
  · rw [ite_eq_right (fun k => k small)] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.powerFits_8 _)) (textstep%L.powerFits_12 _)) (textstep%L.powerFits_16 _)
    refine ⟨_,?_,?_,q⟩
    · keep_registers
    simp only [get_put,get_compared,ite_true,h.m,BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight,hx.normal.word]
    rw [Nat.mod_eq_of_lt (by unfold scaled at mh;rw [ite_eq_left small] at mh;exact Nat.lt_trans mh (by decide))]
    unfold scaled;rw [ite_eq_left small]
  · rw [ite_eq_left small] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.scaleFull _)) (textstep%L.scaleFull_4 _)) (textstep%L.scaleFull_8 _)
    refine ⟨_,?_,?_,q⟩
    · keep_registers
    simp only [get_put,get_compared,ite_true,h.m,BitVec.toNat_shiftLeft,
      BitVec.toNat_ushiftRight,hx.normal.word]
    rw [Nat.mod_eq_of_lt (by unfold scaled at mh;rw [ite_eq_right small] at mh;exact Nat.lt_trans mh (by decide))]
    unfold scaled;rw [ite_eq_right small]

end GWBasic.Proofs.Text.Expression.Binary.Power
