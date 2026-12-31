import GWBasic.Proofs.Text.Expression.Binary.Power.Whole

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Spec.Power
open Core AArch64 Interactive
open Interactive.Entry (Frame get_put get_compared compared_eq compared_ge tested_eq get_tested)
open Kraken.AArch64 (XReg)

variable {x : Binary} {a i n m : Nat} {s t : CPU.State} {u v : Word} {rs : List XReg}

namespace Root

open Interactive.Entry.Arithmetic.Multiply (highProduct_toNat)

/-! Compare the candidate square against the radicand in two halves. Only equal high words require a low-word comparison. -/

structure Radicand (s : CPU.State) (n : Nat) : Prop where
  high : (s.get .X17).toNat = n / 2^64
  low : (s.get .X5).toNat = n % 2^64

theorem Radicand.frame (h : Radicand s n) (fr : Frame s t rs) (hi : XReg.X17 ∉ rs := by decide)
    (lo : XReg.X5 ∉ rs := by decide) : Radicand t n :=
  ⟨by rw [fr.reg _ hi,h.high],by rw [fr.reg _ lo,h.low]⟩

theorem trial (h : Radicand s n) (sum : s.get .X7 + s.get .X19 = v) :
    ∃ t, Frame s t [.X20,.X21] ∧ t.get .X20 = v ∧ Path 8 textpc%L.rootBit s
      (if v.toNat*v.toNat ≤ n then textpc%L.acceptRoot else textpc%L.rejectRoot) t := by
  have p := steps% L.rootBit .. L.rootBit_12 from s
  simp only [compared_ge,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    sum,Bool.not_eq_true',decide_eq_false_iff_not,BitVec.le_def,h.high,highProduct_toNat] at p
  by_cases less : v.toNat*v.toNat/2^64 < n/2^64
  · rw [ite_eq_left (by omega)] at p
    rw [ite_eq_left (by omega)]
    refine ⟨_,?_,?_,p.extend (by decide)⟩
    · keep_registers
    · simp [get_put,get_compared]
  rw [ite_eq_right (by omega)] at p
  have q := extendStep p (textstep%L.rootBit_16 _)
  have different : (CPU.highProduct v v == s.get .X17) = false ↔ v.toNat*v.toNat/2^64 ≠ n/2^64 := by
    rw [beq_eq_false_iff_ne,ne_eq,←BitVec.toNat_inj,highProduct_toNat,h.high]
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,Bool.not_eq_true',different] at q
  by_cases ne : v.toNat*v.toNat/2^64 ≠ n/2^64
  · rw [ite_eq_left ne] at q
    rw [ite_eq_right (by omega)]
    refine ⟨_,?_,?_,q.extend (by decide)⟩
    · keep_registers
    · simp [get_put,get_compared]
  rw [ite_eq_right ne] at q
  have endAt := extendStep (extendStep (extendStep q (textstep%L.rootBit_20 _)) (textstep%L.rootBit_24 _)) (textstep%L.rootBit_28 _)
  simp only [compared_ge,get_compared,get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,
    Bool.not_eq_true',decide_eq_false_iff_not,BitVec.le_def,BitVec.toNat_mul,h.low] at endAt
  by_cases small : v.toNat*v.toNat ≤ n
  · rw [ite_eq_right (by omega)] at endAt
    rw [ite_eq_left small]
    refine ⟨_,?_,?_,endAt⟩
    · keep_registers
    · simp [get_compared,get_put]
  · rw [ite_eq_left (by omega)] at endAt
    rw [ite_eq_right small]
    refine ⟨_,?_,?_,endAt⟩
    · keep_registers
    · simp [get_compared,get_put]

/-! Try one new root bit without disturbing the radicand or the bits already selected. -/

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

/-! Induction over all 64 root positions, from the leading bit through the least significant bit. -/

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

/-! Select the correct 128-bit radicand from the parity of the signed exponent. Arithmetic right shift rounds half of a negative exponent down. -/

def input (x : Binary) : Nat := x.m <<< (if x.e % 2 == 0 then 63 else 64)

theorem parity (x : Binary) : ((exp x &&& 1) == 0) = true ↔ (x.e % 2 == 0) = true := by
  rw [bitZero,exp,BitVec.toNat_ofInt,beq_iff_eq]
  omega

theorem half (hx : Fits 128 x) : (exp x).sshiftRight 1 = BitVec.ofInt 64 (x.e / 2) := by
  have ⟨_,lo,hi⟩ := hx
  rw [BitVec.sshiftRight_eq,exp,BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega),
    Int.shiftRight_eq_div_pow]
  rfl

theorem prepare (hx : Normal x) (rhs : Factor s x) :
    ∃ t, Frame s t [.X5,.X17] ∧ Radicand t (input x) ∧
      Path 5 textpc%L.powerRoot s textpc%L.rootOdd t := by
  have p := steps% L.powerRoot .. L.powerRoot_8 from s
  simp only [tested_eq,get_put,reduceCtorEq,ite_false,rhs.e,Bool.not_eq_true',
    Bool.eq_iff_iff.mpr (parity x),Bool.eq_false_iff,ne_eq] at p
  by_cases even : (x.e % 2 == 0) = true
  · rw [ite_eq_right (fun h => h even)] at p
    have q := extendStep (extendStep p (textstep%L.powerRoot_12 _)) (textstep%L.powerRoot_16 _)
    refine ⟨_,?_,⟨?_,?_⟩,q⟩
    · keep_registers
    all_goals
      simp only [get_put,get_tested,ite_true,reduceCtorEq,ite_false,rhs.m,
        BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,hx.word,input,ite_eq_left even,
        Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq] <;> omega
  · rw [ite_eq_left even] at p
    refine ⟨_,?_,⟨?_,?_⟩,p.extend (by decide)⟩
    · keep_registers
    all_goals
      simp only [get_put,get_tested,ite_true,reduceCtorEq,ite_false,rhs.m,hx.word,
        input,ite_eq_right even,Nat.shiftLeft_eq,show (0:Word).toNat = 0 from rfl] <;> omega

/-! The 64 candidate tests compute exactly the next square root, including the final bit. The exponent is halved in X14. -/

abbrev rootRegs : List XReg := [.X5,.X17,.X14,.X7,.X19,.X20,.X21]

theorem start (h : Radicand s n) (e : s.get .X14 = exp x) (hx : Fits 128 x) :
    ∃ t, Frame s t [.X7,.X14,.X19] ∧ Radicand t n ∧
      t.get .X14 = exp (root x) ∧ (t.get .X7).toNat = 0 ∧ (t.get .X19).toNat = 2^63 ∧
      Path 4 textpc%L.rootOdd s textpc%L.rootBit t := by
  have p := steps% L.rootOdd .. L.rootOdd_12 from s
  simp only [get_put,ite_true,e,half hx] at p
  refine ⟨_,?_,h.frame (rs := [.X7,.X14,.X19]) ?_,?_,?_,?_,p⟩
  · keep_registers
  · keep_registers
  all_goals simp only [get_put,ite_true,reduceCtorEq,ite_false] <;> rfl

theorem run (hx : Fits 128 x) (rhs : Factor s x) :
    ∃ t, Frame s t rootRegs ∧ Factor t (root x) ∧
      Path 714 textpc%L.powerRoot s textpc%L.rejectRoot_12 t := by
  obtain ⟨u,fu,h,p⟩ := prepare hx.normal rhs
  obtain ⟨v,fv,rad,e,zero,first,q⟩ := start h ((fu.reg _ (by decide)).trans rhs.e) hx
  obtain ⟨t,ft,ans,r⟩ := digits rad zero first (by decide)
  have f : Frame s t rootRegs :=
    ((fu.weaken (by decide)).trans (fv.weaken (by decide))).trans (ft.weaken (by decide))
  have done := extendStep ((p.add q).add r) (textstep%L.rejectRoot_8 _)
  have value : t.get .X7 = man (root x) := by
    rw [←BitVec.toNat_inj,hx.normal.root.word,ans]
    simp only [root,input]
  refine ⟨_,f.put (by decide),⟨?_,?_⟩,done⟩
  · rw [get_put,ite_eq_left rfl,value]
  · rw [get_put,ite_eq_right (by decide),ft.reg _ (by decide),e]

end Root
end GWBasic.Proofs.Text.Expression.Binary.Power
