import GWBasic.Proofs.Text.Print.Using.Finish

/-! The signed decimal shift is stored in X16. A negative shift consumes digits from the significand and rounds once. -/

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


verify_text L.usingFloat .. L.usingRounded_12
verify_text L.shiftField_4 .. L.usingZero_4


abbrev dropRegs : List XReg := [.X0,.X16,.X17,.X20]

def negative (k : Nat) : Word := .ofInt 64 (-(k : Int))

theorem raised (k : Nat) : negative (k+1) + 1 = negative k := by
  rw [negative,negative,show (1 : Word) = .ofInt 64 1 by rfl,←BitVec.ofInt_add]
  congr 1;omega

theorem once (ten : s.get .X5 = 10) (val : s.get .X17 = .ofNat 64 z)
    (small : z ≤ 10^16) (shift : s.get .X16 = negative (k+1)) (enough : k < 80) :
    ∃ t, Frame s t dropRegs ∧ Path 5 textpc%L.dropPlace s
      (if k = 0 then textpc%L.dropPlace_20 else textpc%L.dropPlace) t ∧
      t.get .X17 = .ofNat 64 (z/10) ∧ t.get .X0 = .ofNat 64 (z%10) ∧ t.get .X16 = negative k := by
  let a := s.put .X20 (s.get .X17 / s.get .X5)
  let b := a.put .X0 (a.get .X17 - a.get .X20*a.get .X5)
  let c := b.put .X17 (b.get .X20)
  let t := c.put .X16 (c.get .X16+1)
  have f : Frame s t dropRegs :=
    (((Frame.refl.put (by decide)).put (by decide)).put (by decide)).put (by decide)
  have d : a.get .X20 = .ofNat 64 (z/10) := by
    rw [show a.get .X20 = s.get .X17/s.get .X5 by simp [a,get_put],val,ten]
    exact Entry.Display.divNat (by omega) (by decide : 10 < 2^64)
  have count : t.get .X16 = negative k := by
    rw [show t.get .X16 = s.get .X16 + 1 by simp [t,c,b,a,get_put],shift,raised]
  refine ⟨t,f,?_,?_,?_,count⟩
  · have eq : (t.get .X16 != 0) = true ↔ k ≠ 0 := by
      rw [count,bne_iff_ne]
      apply not_congr
      constructor
      · intro same
        have h := congrArg BitVec.toInt same
        rw [negative,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),
          show (0 : Word).toInt = 0 from rfl] at h
        omega
      · intro same;subst k;rfl
    have path := steps% L.dropPlace .. L.dropPlace_16 from s
    have back : (if t.get .X16 != 0 then (textpc%L.dropPlace : Int64) else textpc%L.dropPlace_20) =
        if k = 0 then textpc%L.dropPlace_20 else textpc%L.dropPlace := by simp only [eq,ne_eq,ite_not]
    rw [←back];exact path
  · simp [t,c,b,get_put,d]
  have fa : Frame s a [.X20] := Frame.refl.put (by decide)
  rw [show t.get .X0 = a.get .X17 - a.get .X20*a.get .X5 by simp [t,c,b,get_put],
    fa.reg _ (by decide),val,d,fa.reg _ (by decide),ten]
  exact Entry.Display.modNat (by omega) (by decide : 10 < 2^64)

end GWBasic.Proofs.Text.Print.Using
