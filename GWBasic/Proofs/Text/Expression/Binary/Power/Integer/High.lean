import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Times
import GWBasic.Proofs.Text.Expression.Scanned

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Temps (At)
open Spec (Datum Value)
open Spec.Power
open Interactive.Entry.Packed (Number signWord)
open Spec.MBF (Magnitude)

variable {s t : CPU.State} {m u : MachineState} {d : MachineData} {pc dst : Int64}
  {n i j gas need : Nat} {b : UInt8} {x : Value} {left : Datum} {last : Nat} {k : Action.Done Datum}
  {p : Nat} {neg : Bool} {v : Magnitude}

namespace Integer

open Spec.MBF.Product (guardBits normalize)
open Entry.Arithmetic.Multiply (guardNormal)
open Entry (get_tested tested_eq)

variable {ep : Int64} {z : Value} {num e : Nat}

/-! Check the rounded exponent before returning through X8. The saturated result keeps the product sign. -/

theorem checked (h : At n textpc%L.roundedFinish_12 s m)
    (num : Number .single (v.rounded .single true) s)
    (sign : s.get .X23 = signWord neg) (norm : Entry.Packed.Normal .single v.m)
    (pos : 0 < v.e) (hi : v.e ≤ 382)
    (link : CPU.returnPC s .X8 = dst) (valid : addressOK ImageIndex.codeSize dst)
    (enough : need+3 ≤ gas) :
    Times n need gas textpc%L.roundedFinish_12 dst s m neg (Spec.MBF.finish .single neg v) := by
  obtain ⟨good,lower,upper⟩ := Entry.Packed.Rounding.rounded_normal (x := v) norm true
  have expo : (s.get .X14).toNat = (v.rounded .single true).e.toNat := by
    rw [num.exponent,BitVec.toNat_ofInt];omega
  have cond : (256:Word) ≤ s.get .X14 ↔ (v.rounded .single true).e > 255 := by
    rw [BitVec.le_def,expo,show (256:Word).toNat = 256 from rfl];omega
  have q := steps% L.roundedFinish_12 .. L.roundedFinish_16 from s
  simp only [compared_ge,decide_eq_true_eq,cond] at q
  have f : Frame s (compared s .X14 256) [] := Frame.refl.cmp
  rw [Spec.MBF.finish]
  dsimp only
  by_cases over : (v.rounded .single true).e > 255
  · rw [ite_eq_left over] at q ⊢
    exact Times.path h f q (.overflow num.code sign) (by omega)
  rw [ite_eq_right over] at q ⊢
  obtain ⟨i,rfl⟩ := splitGas gas 2
  obtain ⟨g,u,le,hu,k,eq⟩ := h.walk q i
  obtain ⟨j,rfl⟩ := splitGas g 1
  obtain ⟨b,hb,k',eq'⟩ := returnLink hu link j valid
  have packed := Entry.Conversion.single_pack (x := v.rounded .single true) good (by omega) (by omega)
    (Entry.Scan.Extended.Arithmetic.aligned (x := v) norm) neg
  exact ⟨h,_,_,_,_,by omega,f.weaken (by decide),hb,k.trans k',
    .ok (packed.2 _ (num.frame f) sign) rfl (fun hn => packed.1.trans hn),eq.trans eq'⟩

theorem rounded (h : At n textpc%L.roundedFinish_4 s m)
    (num : Number .single v s) (sign : s.get .X23 = signWord neg)
    (norm : Entry.Packed.Normal .single v.m) (pos : 0 < v.e) (hi : v.e ≤ 382)
    (link : CPU.returnPC s .X30 = dst) (valid : addressOK ImageIndex.codeSize dst)
    (enough : need+33 ≤ gas) :
    Times n need gas textpc%L.roundedFinish_4 dst s m neg (Spec.MBF.finish .single neg v) := by
  obtain ⟨i,rfl⟩ := splitGas gas 30
  have p := steps% L.roundedFinish_4 .. L.roundedFinish_8 from s
  let z := (s.put .X8 (s.get .X30)).put .X30 textpc%L.roundedFinish_12
  have f : Frame s z [.X8,.X30] := by unfold z;keep_registers
  obtain ⟨g,b,le,hb,k,eq⟩ := h.walk p (i+28)
  obtain ⟨j,rfl⟩ := splitGas g 28
  obtain ⟨g',t,le',ft,res,run⟩ := Entry.Scan.Extended.Packed.Rounding.round (num.frame f) norm true j
  rw [show CPU.returnPC z .X30 = textpc%L.roundedFinish_12 by simp [z,CPU.returnPC,get_put];rfl] at run
  obtain ⟨u,hu,k',eq'⟩ := scanned hb (Entry.Scan.Extended.segment_exec run)
  have frame : Frame s t [.X0,.X8,.X14,.X17,.X19,.X20,.X21,.X22,.X30] :=
    (f.weaken (by decide)).trans (ft.weaken (by decide))
  have ret : CPU.returnPC t .X8 = dst := by
    rw [CPU.returnPC,ft.reg _ (by decide)]
    simp [z,get_put];exact link
  exact (checked hu res ((frame.reg _ (by decide)).trans sign) norm pos hi ret valid
    (need := need) (gas := g') (by omega)).before h frame (k.trans k') (eq.trans eq')

/-! The guard nibble 9 is treated as an exact half before ties-to-even rounding. -/

theorem guard (h : At n textpc%L.roundedGuard s m) (num : Number .single v s)
    (norm : Entry.Packed.Normal .single v.m) (pos : 0 < v.e) (hi : v.e ≤ 382)
    (sign : s.get .X23 = signWord neg) (link : CPU.returnPC s .X30 = dst)
    (valid : addressOK ImageIndex.codeSize dst) (enough : need+39 ≤ gas) :
    Times n need gas textpc%L.roundedGuard dst s m neg
      (Spec.MBF.finish .single neg ⟨guardBits v.m,v.e⟩) := by
  have p := steps% L.roundedGuard .. L.roundedGuard_12 from s
  have cond : ((s.get .X17 >>> (4:Nat) &&& 15) == 9) = true ↔ v.m/16%16 = 9 := by
    rw [beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_ushiftRight,
      num.mantissa,Nat.shiftRight_eq_div_pow]
    change v.m/16 &&& (2^4-1) = 9 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,cond] at p
  have range := (s.get .X17).isLt
  rw [num.mantissa] at range
  suffices ∃ t, Frame s t [.X0,.X17] ∧ (t.get .X17).toNat = guardBits v.m ∧
      Path 6 textpc%L.roundedGuard s textpc%L.roundedFinish_4 t by
    obtain ⟨t,fr,man,path⟩ := this
    obtain ⟨i,rfl⟩ := splitGas gas 6
    obtain ⟨g,u,le,hu,k,eq⟩ := h.walk path i
    have val : Number .single ⟨guardBits v.m,v.e⟩ t :=
      ⟨(fr.reg _ (by decide)).trans num.code,(fr.reg _ (by decide)).trans num.exponent,man⟩
    exact (rounded hu val ((fr.reg _ (by decide)).trans sign) (guardNormal norm) pos hi
      (by rw [CPU.returnPC,fr.reg _ (by decide)];exact link) valid (need := need) (gas := g) (by omega)).before
        h fr k eq
  by_cases nine : v.m / 16 % 16 = 9
  · rw [ite_eq_right (fun k => k nine)] at p
    have q := extendStep (extendStep p (textstep%L.roundedGuard_16 _)) (textstep%L.roundedFinish _)
    refine ⟨_,?_,?_,q⟩
    · keep_registers
    simp [get_put,get_compared,guardBits,BitVec.toNat_shiftLeft,BitVec.toNat_sub,
      BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,num.mantissa,nine]
    omega
  rw [ite_eq_left nine] at p
  have q := extendStep p (textstep%L.roundedFinish _)
  refine ⟨_,?_,?_,q.extend (by decide)⟩
  · keep_registers
  simp [get_put,get_compared,guardBits,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,num.mantissa,nine]
  omega

/-! Relate the significand test and possible extra left shift to MBF normalization, including the exponent-129 underflow case. -/

theorem bit31 {x : Word} (hi : x.toNat < 2^32) :
    (x &&& 2147483648 == 0) = true ↔ x.toNat < 2^31 := by
  rw [beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_and]
  change x.toNat &&& 2^31 = 0 ↔ _
  rw [Nat.eq_iff_testBit_eq]
  simp only [Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
  simp
  have flag : (x.toNat.testBit 31 = true) ↔ 2^31 ≤ x.toNat := by
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq];omega
  constructor
  · intro no
    have := mt flag.mpr (fun p => no 31 p rfl)
    omega
  · rintro low i test rfl
    have := flag.mp test
    omega

inductive Prepared : Int64 → CPU.State → Magnitude → Prop where
  | empty {cpu} : Prepared textpc%L.emptyProduct cpu ⟨0,0⟩
  | ready {cpu : CPU.State} {k delta : Nat} (norm : Entry.Packed.Normal .single k) (lo : 0 < delta)
      (hi : delta ≤ 382) (mag : (cpu.get .X17).toNat = k) (expo : (cpu.get .X14).toNat = delta) :
      Prepared textpc%L.roundedGuard cpu ⟨guardBits k,delta⟩

abbrev temp : List XReg := [.X14,.X17]

theorem normalizeHigh (expo : (s.get .X14).toNat = e) (man : (s.get .X17).toNat = num)
    (lo : 129 ≤ e) (hi : e ≤ 510) (low : 2^30 ≤ num) (upper : num < 2^32) :
    ∃ ep t, Frame s t temp ∧ Path 6 textpc%L.roundedProduct_16 s ep t ∧
      Prepared ep t (Spec.MBF.Product.normalize .single e num) := by
  have p := steps% L.roundedProduct_16 .. L.roundedProduct_24 from s
  have test := bit31 (x := s.get .X17) (by rw [man];exact upper)
  simp only [tested_eq,get_put,reduceCtorEq,ite_false,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,test,man] at p
  unfold Spec.MBF.Product.normalize
  rw [ite_eq_right (by change ¬ (num = 0 ∨ e < 129);omega)]
  rw [show Spec.MBF.Precision.single.width+7 = 31 by rfl]
  by_cases small : num < 2^31
  · rw [ite_eq_left small]
    rw [ite_eq_right (fun k => k small)] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.roundedProduct_28 _)) (textstep%L.roundedProduct_32 _)) (textstep%L.roundedProduct_36 _)
    have diff : ((s.get .X14-128)-1).toNat = e-129 := by
      simp only [BitVec.toNat_sub,expo,show (1:Word).toNat = 1 from rfl,show (128:Word).toNat = 128 from rfl];omega
    have z : ((s.get .X14 - 128 - 1 == 0) = true) ↔ e<130 := by
      rw [beq_iff_eq,←BitVec.toNat_inj,diff,show (0:Word).toNat = 0 from rfl];omega
    simp only [get_put,get_tested,reduceCtorEq,ite_false,ite_true,z] at q
    split
    · rename_i under
      rw [ite_eq_left under] at q
      refine ⟨_,_,?_,q,.empty⟩
      keep_registers
    · rename_i normal
      rw [ite_eq_right normal] at q
      rw [show (e:Int) - 129 = ((e-129:Nat):Int) by omega]
      refine ⟨_,_,?_,q,.ready ?_ (by omega) (by omega) ?_ ?_⟩
      · keep_registers
      · change 2^31 ≤ num*2 ∧ num*2 < 2^32;omega
      · simp only [get_put,get_tested,reduceCtorEq,ite_false,ite_true,BitVec.toNat_shiftLeft,man,Nat.shiftLeft_eq]
        omega
      · simp only [get_put,ite_true,diff]
  rw [ite_eq_right small]
  rw [ite_eq_left small] at p
  rw [show (e:Int) - 128 = ((e-128:Nat):Int) by omega]
  refine ⟨_,_,?_,p.extend (by decide),.ready ?_ (by omega) (by omega) ?_ ?_⟩
  · keep_registers
  · exact ⟨by change 2^31 ≤ num;omega,upper⟩
  · simp [get_tested,get_put,man]
  · simp [get_tested,get_put,BitVec.toNat_sub,expo];omega

/-! Extract the upper half of the 64-bit product and check the cutoff before normalization. -/

theorem prepare (expo : (s.get .X14).toNat = e) (man : (s.get .X17).toNat / 2^32 = num)
    (hi : e ≤ 510) (bounds : num = 0 ∨ 2^30 ≤ num ∧ num < 2^32) :
    ∃ ep t, Frame s t temp ∧ Path 10 textpc%L.roundedProduct s ep t ∧
      Prepared ep t (Spec.MBF.Product.normalize .single e num) := by
  have p := steps% L.roundedProduct .. L.roundedProduct_4 from s
  have value : (s.get .X17 >>> (32:Nat)).toNat = num := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,man]
  have z : ((s.get .X17 >>> (32:Nat)) == 0) = true ↔ num = 0 := by
    rw [beq_iff_eq,←BitVec.toNat_inj,value];rfl
  simp only [get_put,ite_true,z] at p
  rcases bounds with zero | ⟨low,upper⟩
  · rw [ite_eq_left zero] at p
    rw [Spec.MBF.Product.normalize,ite_eq_left (.inl zero)]
    refine ⟨_,_,?_,p.extend (by decide),.empty⟩
    keep_registers
  rw [ite_eq_right (by omega : num ≠ 0)] at p
  have q := extendStep (extendStep p (textstep%L.roundedProduct_8 _)) (textstep%L.roundedProduct_12 _)
  have cond : ¬ (129:Word) ≤ s.get .X14 ↔ e<129 := by
    rw [BitVec.le_def,expo,show (129:Word).toNat = 129 from rfl];omega
  simp only [compared_ge,get_put,reduceCtorEq,ite_false,Bool.not_eq_true',decide_eq_false_iff_not,cond] at q
  by_cases small : e < 129
  · rw [ite_eq_left small] at q
    rw [Spec.MBF.Product.normalize,ite_eq_left (.inr small)]
    refine ⟨_,_,?_,q.extend (by decide),.empty⟩
    keep_registers
  rw [ite_eq_right small] at q
  let t := compared (s.put .X17 (s.get .X17 >>> (32:Nat))) .X14 129
  have f : Frame s t temp := by unfold t;keep_registers
  obtain ⟨ep,u,fr,last,out⟩ := normalizeHigh (s := t) (e := e) (num := num)
    (by simp [t,get_put,get_compared,expo]) (by simp [t,get_put,get_compared,value]) (by omega) hi low upper
  have path := q.add last
  exact ⟨_,_,f.trans fr,path,out⟩

theorem prepared (h : At n pc s m) (entry : Prepared pc s v) (tag : s.get .X15 = 4)
    (sign : s.get .X23 = signWord neg) (link : CPU.returnPC s .X30 = dst)
    (valid : addressOK ImageIndex.codeSize dst) (enough : need+39 ≤ gas) :
    Times n need gas pc dst s m neg (Spec.MBF.finish .single neg v) := by
  cases entry with
  | empty => exact empty h tag link (by omega)
  | @ready z k d norm lo hi mant expo =>
    have number : Number .single ⟨k,d⟩ s := by
      refine ⟨tag,?_,mant⟩
      rw [←BitVec.toNat_inj,expo]
      change d = (BitVec.ofInt 64 d).toNat
      rw [BitVec.ofInt_natCast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have ok := guard (v := ⟨k,d⟩) (need := need) (gas := gas) h number norm
      (by change 0 < (d:Int);omega) (by change (d:Int) ≤ 382;omega) sign link valid enough
    dsimp only at ok
    exact ok

end Integer
end GWBasic.Proofs.Text.Expression.Binary.Power
