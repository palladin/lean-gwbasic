import GWBasic.Proofs.Text.Expression.Binary.Power.Instructions
import GWBasic.Proofs.Interactive.Multiplication.Bounds
import GWBasic.Proofs.Text.Expression.Steps

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec.Power
open Core AArch64 Interactive
open Interactive.Entry (Frame get_put get_compared compared_lt tested_eq)
open Kraken.AArch64 (XReg)

variable {x y : Binary} {a i n m : Nat} {s t : CPU.State} {pc dst : Int64} {u v : Word}
  {rs : List XReg}

/-! The high half of the 128-bit product determines whether the binary exponent increases. The low half supplies the extra bit when it does not. -/

section
open Interactive.Entry.Arithmetic.Multiply (highProduct_toNat)

def man (x : Binary) : Word := .ofNat 64 x.m
def exp (x : Binary) : Word := .ofInt 64 x.e

theorem Normal.word (h : Normal x) : (man x).toNat = x.m :=
  Nat.mod_eq_of_lt h.2

theorem carry (hx : Normal x) (hy : Normal y) :
    (CPU.highProduct (man x) (man y)).toInt < (0 : Word).toInt ↔ 2^127 ≤ x.m*y.m := by
  rw [show (0 : Word).toInt = 0 by rfl, BitVec.toInt_eq_toNat_cond,
    highProduct_toNat,hx.word,hy.word]
  have hi := Nat.mul_lt_mul_of_lt_of_lt hx.2 hy.2
  split <;> omega

theorem high (hx : Normal x) (hy : Normal y) (c : 2^127 ≤ x.m*y.m) :
    CPU.highProduct (man x) (man y) = man (product x y) ∧
    exp x + exp y + 1 = exp (product x y) := by
  constructor
  · rw [←BitVec.toNat_inj, highProduct_toNat, hx.word, hy.word, (hx.product hy).word]
    simp only [product,ite_eq_left c,Nat.shiftRight_eq_div_pow]
  · simp only [product,exp,ite_eq_left c,BitVec.ofInt_add];rfl

theorem low (hx : Normal x) (hy : Normal y) (c : ¬2^127 ≤ x.m*y.m) :
    ((man x * man y) >>> (63 : Nat)) + (CPU.highProduct (man x) (man y) <<< (1 : Nat)) =
      man (product x y) ∧ exp x + exp y = exp (product x y) := by
  constructor
  · rw [←BitVec.toNat_inj, (hx.product hy).word]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
      highProduct_toNat, BitVec.toNat_mul,hx.word,hy.word,product,ite_eq_right c,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  · simp only [product,exp,ite_eq_right c,Int.add_zero,BitVec.ofInt_add]

end

/-! Register frames for the power routine’s accumulator and factor. -/

structure Acc (s : CPU.State) (x : Binary) : Prop where
  m : s.get .X16 = man x
  e : s.get .X8 = exp x

structure Factor (s : CPU.State) (x : Binary) : Prop where
  m : s.get .X17 = man x
  e : s.get .X14 = exp x

theorem Acc.frame (h : Acc s x) (fr : Frame s t rs) (m : XReg.X16 ∉ rs := by decide)
    (e : XReg.X8 ∉ rs := by decide) : Acc t x :=
  ⟨(fr.reg _ m).trans h.m,(fr.reg _ e).trans h.e⟩

theorem Factor.frame (h : Factor s x) (fr : Frame s t rs) (m : XReg.X17 ∉ rs := by decide)
    (e : XReg.X14 ∉ rs := by decide) : Factor t x :=
  ⟨(fr.reg _ m).trans h.m,(fr.reg _ e).trans h.e⟩

/-! One call to powerAccumulate produces the normalized product. It preserves the factor and returns via X30. -/

theorem accumulate (hx : Normal x) (hy : Normal y) (lhs : Acc s x) (rhs : Factor s y) :
    ∃ t, Frame s t [.X19,.X16,.X8] ∧ Acc t (product x y) ∧
      Path 8 textpc%L.powerAccumulate s (CPU.returnPC s .X30) t := by
  have p := steps% L.powerAccumulate .. L.powerAccumulate_16 from s
  simp only [compared_lt,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,lhs.m,lhs.e,rhs.m,rhs.e,
    decide_eq_true_eq,carry hx hy] at p
  by_cases c : 2^127 ≤ x.m*y.m
  · rw [ite_eq_left c] at p
    have q := extendStep (extendStep p (textstep%L.powerCarry _)) (textstep%L.powerCarry_4 _)
    simp only [CPU.returnPC,get_put,get_compared,ite_true,reduceCtorEq,ite_false] at q
    refine ⟨_,?_,⟨?_,?_⟩,q.extend (by decide)⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false, (high hx hy c).1,(high hx hy c).2]
  · rw [ite_eq_right c] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.powerAccumulate_20 _))
      (textstep%L.powerAccumulate_24 _)) (textstep%L.powerAccumulate_28 _)
    simp only [CPU.returnPC,get_put,get_compared,ite_true,reduceCtorEq,ite_false] at q
    refine ⟨_,?_,⟨?_,?_⟩,q⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,(low hx hy c).1,(low hx hy c).2]

/-! Each square shifts X7 to the next integer bit. X16 and X8 keep the accumulated power. -/

theorem square (h : Normal x) (rhs : Factor s x) :
    ∃ t, Frame s t [.X7,.X19,.X17,.X14] ∧ Factor t (product x x) ∧
      t.get .X7 = s.get .X7 >>> (1 : Nat) ∧ Path 9 textpc%L.squareFactor s textpc%L.powerInteger t := by
  have p := steps% L.squareFactor .. L.squareFactor_20 from s
  simp only [compared_lt,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    rhs.m,rhs.e,decide_eq_true_eq,carry h h] at p
  by_cases c : 2^127 ≤ x.m*x.m
  · rw [ite_eq_left c] at p
    have q := extendStep (extendStep p (textstep%L.squareCarry _)) (textstep%L.squareCarry_4 _)
    simp only [get_compared,get_put,ite_true,reduceCtorEq,ite_false] at q
    refine ⟨_,?_,⟨?_,?_⟩,?_,q.extend (by decide)⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,(high h h c).1,(high h h c).2]
  · rw [ite_eq_right c] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.squareFactor_24 _)) (textstep%L.squareFactor_28 _)) (textstep%L.squareFactor_32 _)
    simp only [get_compared,get_put,ite_true,reduceCtorEq,ite_false] at q
    refine ⟨_,?_,⟨?_,?_⟩,?_,q⟩
    · keep_registers
    all_goals simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,(low h h c).1,(low h h c).2]

/-! The least significant bit selects a multiplication by the current factor. The other bits remain in X7. -/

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

/-! Induction on the number of remaining exponent bits accounts for the complete repeated-squaring loop and every taken and skipped multiply. -/

abbrev wholeRegs : List XReg := [.X7,.X17,.X14,.X30,.X19,.X16,.X8]

theorem wholeLoop (hx : Normal x) (hy : Normal y) (lhs : Acc s x) (rhs : Factor s y)
    (count : (s.get .X7).toNat = n) (room : n < 2^i) :
    ∃ t, Frame s t wholeRegs ∧ Acc t (whole y n x) ∧
      Path (21*i+1) textpc%L.powerInteger s textpc%L.powerFraction t := by
  induction i using Nat.strongRecOn generalizing s x y n with
  | ind i ih =>
    have p := Path.step (textstep%L.powerInteger s)
    have check : (s.get .X7 == 0) = true ↔ n = 0 := by
      rw [beq_iff_eq,←BitVec.toNat_inj,count];rfl
    simp only [check] at p
    rw [whole]
    by_cases zero : n = 0
    · rw [ite_eq_left zero] at p
      rw [dite_eq_left zero]
      exact ⟨s,.refl,lhs,p.extend (by omega)⟩
    · rw [ite_eq_right zero] at p
      rw [dite_eq_right zero]
      cases i with
      | zero => simp at room;omega
      | succ i =>
        obtain ⟨u,fu,val,q⟩ := choose hx hy lhs rhs count
        obtain ⟨v,fv,next,bits,r⟩ := square hy (rhs.frame fu)
        have small : n/2 < 2^i := by rw [Nat.pow_succ] at room;omega
        have digit : (v.get .X7).toNat = n/2 := by
          rw [bits,fu.reg _ (by decide),BitVec.toNat_ushiftRight,count,Nat.shiftRight_eq_div_pow]
        have norm : Normal (if n % 2 = 1 then product x y else x) := by
          split
          · exact hx.product hy
          · exact hx
        obtain ⟨t,ft,ans,loop⟩ := ih i (by omega) norm (hy.product hy) (val.frame fv) next digit small
        exact ⟨t,((fu.weaken (by decide)).trans (fv.weaken (by decide))).trans ft,ans,
          (((p.add q).add r).add loop).extend (by omega)⟩

end GWBasic.Proofs.Text.Expression.Binary.Power
