import GWBasic.Proofs.Text.Print.Using.Buffer

/-! The value about to be written is X17 times a power of ten. An outstanding power supplies a zero without forming the product in a register. -/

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


structure Carry (s : CPU.State) (z : Nat) : Prop where
  repr : ∃ a k : Nat, a < 2^64 ∧ k < 2^64 ∧ (a = 0 → k = 0) ∧
    s.get .X17 = .ofNat 64 a ∧ s.get .X16 = .ofNat 64 k ∧ z = a * 10^k

theorem Carry.zero (h : Carry s z) : s.get .X17 = 0 ↔ z = 0 := by
  obtain ⟨a,k,lo,_,_,val,_,eq⟩ := h.repr
  rw [val,eq,Nat.mul_eq_zero]
  exact (Entry.Store.ofNat_eq (y:=0) lo (by decide)).trans (or_iff_left (Nat.ne_of_gt (Nat.pow_pos (by decide)))).symm

theorem Carry.stop (h : Carry s 0) : s.get .X16 = 0 := by
  obtain ⟨a,k,_,_,cond,_,ex,eq⟩ := h.repr
  have off := (Nat.mul_eq_zero.mp eq.symm).resolve_right (Nat.ne_of_gt (Nat.pow_pos (by decide)))
  rw [ex,cond off];rfl

theorem Carry.keep (h : Carry s z) (same : ∀ r ∈ [XReg.X16,.X17], t.get r = s.get r) :
    Carry t z := by
  obtain ⟨a,k,lo,hi,cond,val,ex,eq⟩ := h.repr
  exact ⟨a,k,lo,hi,cond,(same _ (by decide)).trans val,(same _ (by decide)).trans ex,eq⟩

abbrev extractRegs : List XReg := [.X0,.X16,.X17,.X20]

theorem extract (h : Carry s z) (ten : s.get .X5 = 10) :
    ∃ t, Frame s t extractRegs ∧ Path 4 textpc%L.fixedFieldDigit s textpc%L.fieldPut t ∧
      t.get .X0 = .ofNat 64 (z % 10) ∧ Carry t (z/10) := by
  obtain ⟨a,k,lo,hi,cond,val,ex,rfl⟩ := h.repr
  have p := Path.step (textstep%L.fixedFieldDigit s)
  cases k with
  | zero =>
    rw [ite_eq_left (by rw [ex];rfl)] at p
    have q := steps% L.fieldDivide .. L.fieldDivide_8 from s
    let r := s.put .X20 (s.get .X17 / s.get .X5)
    let y := r.put .X0 (r.get .X17 - r.get .X20 * r.get .X5)
    let t := y.put .X17 (y.get .X20)
    have fr : Frame s t extractRegs := ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
    have div : r.get .X20 = .ofNat 64 (a/10) := by
      rw [show r.get .X20 = s.get .X17 / s.get .X5 by simp [r,get_put],val,ten]
      exact Entry.Display.divNat lo (by decide : 10 < 2^64)
    rw [Nat.pow_zero,Nat.mul_one]
    refine ⟨t,fr,p.add q,?_,⟨a/10,0,by omega,by decide,fun _ => rfl,?_,?_,by simp⟩⟩
    · have f : Frame s r [.X20] := Frame.refl.put (by decide)
      rw [show t.get .X0 = r.get .X17 - r.get .X20 * r.get .X5 by simp [t,y,get_put],
        f.reg .X17 (by decide),val,div,f.reg .X5 (by decide),ten]
      exact Entry.Display.modNat lo (by decide : 10 < 2^64)
    · simp [t,y,get_put,div]
    · simp [t,y,r,get_put,ex]
  | succ k =>
    rw [ite_eq_right (by rw [ex,beq_iff_eq];exact mt (Entry.Store.ofNat_eq (y:=0) hi (by decide)).mp (by omega))] at p
    have q := steps% L.fixedFieldDigit_4 .. L.fixedFieldDigit_12 from s
    simp only [get_put,reduceCtorEq,ite_false] at q
    let t := (s.put .X0 0).put .X16 (s.get .X16-1)
    have fr : Frame s t extractRegs := (Frame.refl.put (by decide)).put (by decide)
    rw [Nat.pow_succ,←Nat.mul_assoc,Nat.mul_mod_left,Nat.mul_div_cancel _ (by decide)]
    refine ⟨t,fr,p.add q,by simp [t,get_put],⟨a,k,lo,by omega,by intro e;have := cond e;omega,?_,?_,rfl⟩⟩
    · simp [t,get_put,val]
    rw [show t.get .X16 = s.get .X16 - 1 by simp [t,get_put],ex,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

end GWBasic.Proofs.Text.Print.Using
