import GWBasic.Proofs.Text.Print.Using.Drop

/-! Combine the decimal exponent with the number of fractional places. Positive shifts are kept as a count of trailing zeros. -/

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas encoded Scratch)
open Control.Path (exec more)
open Expression (Path)
open Expression.Temps (At)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j k places width len : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg} {cs ds : List Char} {c : Char}
  {v : Spec.Value} {neg : Bool} {d e : MachineData} {p q : Word}
open Entry (Writes get_write)
open Expression.Builtin.Str (fixed)
variable {z : Nat} {a : CPU.State}
open Expression.Calls (Space Slot)
open Spec.Text (Field)
variable {fmt : Field}


variable {exp : Int}

theorem unitsSmall (positive : exp ≤ 68) (small : z ≤ 10^16) : units z exp < 10^90 := by
  by_cases le : 0 ≤ exp
  · rw [unitsLeft le]
    have := Nat.mul_le_mul small (Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : exp.toNat ≤ 68))
    omega
  rw [unitsRight (by omega)]
  have := discardSmall z (-exp).toNat
  omega

theorem shift (exp : Int) (lo : -80 ≤ exp) (hi : exp ≤ 68) (pos : 0 < z) (small : z ≤ 10^16)
    (value : s.get .X17 = .ofNat 64 z) (ex : s.get .X16 = .ofInt 64 exp)
    (sign : s.get .X23 = Entry.Packed.signWord neg) (decimal : s.get .X7 = .ofNat 64 places) :
    ∃ t, Frame s t (.X5::dropRegs) ∧ Path 407 textpc%L.shiftField_8 s textpc%L.renderField t ∧
      Render t (units z exp) places neg := by
  let r := s.put .X5 10
  let a := compared r .X16 0
  have f : Frame s a [.X5] := (Frame.refl.put (by decide)).cmp
  have ten : a.get .X5 = 10 := by simp [a,r,get_compared,get_put]
  have cmp : (!a.signedLT) = true ↔ 0 ≤ exp := by
    rw [Entry.compared_lt,show r.get .X16 = s.get .X16 by simp [r,get_put],ex,
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),Bool.not_eq_true',decide_eq_false_iff_not,
      show (0 : Word).toInt = 0 from rfl];omega
  have path := steps% L.shiftField_8 .. L.shiftField_16 from s
  by_cases posExp : 0 ≤ exp
  · rw [ite_eq_left (cmp.mpr posExp)] at path
    rw [unitsLeft posExp]
    refine ⟨a,f.weaken (by decide),path.extend (by decide),⟨⟨z,exp.toNat,by omega,by omega,by omega,
      (f.reg _ (by decide)).trans value,?_,rfl⟩,(f.reg _ (by decide)).trans sign,
      (f.reg _ (by decide)).trans decimal,ten⟩⟩
    rw [f.reg _ (by decide),ex,←BitVec.toNat_inj,BitVec.toNat_ofInt,BitVec.toNat_ofNat]
    omega
  rw [ite_eq_right (mt cmp.mp posExp)] at path
  obtain ⟨k,ek⟩ : ∃ k : Nat, exp = -((k+1 : Nat) : Int) := ⟨(-exp).toNat-1,by omega⟩
  have left : a.get .X16 = negative (k+1) := by rw [f.reg _ (by decide),ex,ek];rfl
  obtain ⟨t,fr,run,out,last⟩ := drop ten ((f.reg _ (by decide)).trans value) small left (by omega)
  rw [unitsRight (by omega),show (-exp).toNat = k+1 by omega]
  have := discardSmall z (k+1)
  exact ⟨t,(f.weaken (by decide)).trans (fr.weaken (by decide)),(path.add run).extend (by omega),
    ⟨⟨_,0,by omega,by decide,fun _ => rfl,out,last,by simp⟩,
      (fr.reg _ (by decide)).trans ((f.reg _ (by decide)).trans sign),
      (fr.reg _ (by decide)).trans ((f.reg _ (by decide)).trans decimal),
      (fr.reg _ (by decide)).trans ten⟩⟩

end GWBasic.Proofs.Text.Print.Using
