import GWBasic.Proofs.Text.Expression.Binary.Power.Root

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec.Power
open Core AArch64 Interactive
open Interactive.Entry (Frame compared get_put compared_lt)
open Kraken.AArch64 (XReg)

variable {x y : Binary} {a b i : Nat} {s t : CPU.State} {dst : Int64} {u v : Word}

namespace Fraction

variable {bits : Nat}

/-! The next fractional bit is in the sign position. Once the shifted register is zero, all remaining factors can be skipped. -/

def word (bits i : Nat) : Word := (BitVec.ofNat 64 bits) <<< (64-i)

theorem final (bits : Nat) : word bits 0 = 0 := by
  simp [word]

theorem sign (bits i : Nat) (len : i < 64) :
    (word bits (i+1)).toInt < (0 : Word).toInt ↔ bits.testBit i = true := by
  rw [show (0:Word).toInt = 0 from rfl,←decide_eq_true_eq (p := (word bits (i+1)).toInt < 0),←BitVec.msb_eq_toInt,
    word,BitVec.msb_shiftLeft]
  simp [BitVec.getMsbD,BitVec.getLsbD_ofNat,show 63-(63-i) = i by omega,
    show 63-i < 64 by omega]
  exact fun _ => len

theorem next (bits i : Nat) (len : i < 64) :
    word bits (i+1) + word bits (i+1) = word bits i := by
  have two (x : Word) : x+x = x <<< (1:Nat) := by
    rw [←BitVec.toNat_inj,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    congr 1
    omega
  rw [two,word,word,←BitVec.shiftLeft_add,show 64-(i+1)+1 = 64-i by omega]

theorem skip (zero : word bits i = 0) (len : i ≤ 64) : fraction bits i x y = y := by
  induction i generalizing x with
  | zero => rfl
  | succ i ih =>
    have off : ¬bits.testBit i = true := by
      rw [←sign bits i (by omega),zero];exact Int.lt_irrefl _
    have rest : word bits i = 0 := by rw [←next bits i (by omega),zero];rfl
    rw [fraction]
    dsimp only
    rw [ite_eq_right off]
    exact ih rest (by omega)

/-! Inspect the next bit after computing its square root. A set bit calls the same multiplication routine as the integral part. -/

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

/-! A full fractional exponent needs at most 32 square roots. An all-zero suffix stops at the instruction that restores the saved sign. -/

theorem loop (hx : Normal x) (hy : Fits 128 y) (lhs : Acc s x) (rhs : Factor s y)
    (value : s.get .X3 = word bits i) (len : i ≤ 64) :
    ∃ t, Frame s t regs ∧ Acc t (fraction bits i y x) ∧ Path (727*i)
      (if word bits i ≠ 0 then textpc%L.powerRoot else textpc%L.powerReady)
      s textpc%L.powerReady t := by
  induction i using Nat.strongRecOn generalizing s x y with
  | ind i ih =>
    by_cases zero : word bits i = 0
    · rw [skip zero len,ite_eq_right (fun ne => ne zero)]
      exact ⟨s,.refl,lhs,Path.refl⟩
    rw [ite_eq_left zero]
    cases i with
    | zero => exact False.elim (zero (final bits))
    | succ i =>
      obtain ⟨t,ft,a,b,v,p⟩ := oneBit hx hy lhs rhs value (by omega)
      have norm : Normal (if bits.testBit i then product x (root y) else x) := by
        split
        · exact hx.product hy.normal.root
        · exact hx
      obtain ⟨u,fu,ans,q⟩ := ih i (by omega) norm hy.root a b v (by omega)
      rw [fraction]
      exact ⟨u,ft.trans fu,ans,(p.add q).extend (by omega)⟩

theorem run (hx : Normal x) (hy : Fits 128 y) (lhs : Acc s x) (rhs : Factor s y)
    (value : (s.get .X3).toNat = bits) (small : bits < 2^32) :
    ∃ t, Frame s t regs ∧ Acc t (if bits = 0 then x else fraction bits 32 y x) ∧
      Path 23266 textpc%L.powerFraction_4 s textpc%L.powerReady t := by
  have p := Path.step (textstep%L.powerFraction_4 s)
  have check : (s.get .X3 == 0) = true ↔ bits = 0 := by
    rw [beq_iff_eq,←BitVec.toNat_inj,value];rfl
  simp only [check] at p
  split
  · rename_i zero
    rw [ite_eq_left zero] at p
    exact ⟨s,.refl,lhs,p.extend (by decide)⟩
  · rename_i nz
    rw [ite_eq_right nz] at p
    have q := extendStep p (textstep%L.powerFraction_8 _)
    have init : s.get .X3 <<< (32 : Nat) = word bits 32 := by
      rw [←value,word,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    have neq : word bits 32 ≠ 0 := by
      rw [←init,ne_eq,←BitVec.toNat_inj,BitVec.toNat_shiftLeft,value,Nat.shiftLeft_eq]
      change _ ≠ 0;omega
    rw [init] at q
    have fr : Frame s (s.put .X3 (word bits 32)) [.X3] := Frame.refl.put (by decide)
    obtain ⟨t,ft,ans,r⟩ := loop hx hy (lhs.frame fr) (rhs.frame fr)
      (show (s.put .X3 (word bits 32)).get .X3 = word bits 32 by rw [get_put,ite_eq_left rfl]) (by decide)
    rw [ite_eq_left neq] at r
    exact ⟨t,(fr.weaken (by decide)).trans ft,ans,q.add r⟩

end Fraction
end GWBasic.Proofs.Text.Expression.Binary.Power
