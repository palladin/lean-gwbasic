import GWBasic.Proofs.Text.Expression.Binary.Power.Loops

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas compared compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Temps (At)
open Spec (Datum Value)
open Spec.MBF (magnitude Magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Number signWord Storable)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {a n i j gas need : Nat}
  {b : UInt8} {x y : Value} {last : Nat} {r : Statement.Fragment} {k : Action.Done Datum}
  {p count bits : Nat} {base : Spec.Power.Binary} {rs : List XReg} {neg : Bool} {v : Magnitude}

/-! Describe the exponent split and prove why clipping at 2^32 preserves the low bit used for the sign. -/

def natural (v : Magnitude) := (v.m <<< (v.e-160).toNat) >>> (160-v.e).toNat
def clipped (v : Magnitude) := min (natural v) (2^32)
def lowBits (v : Magnitude) :=
  if v.e ≥ 160 then 0 else ((v.m <<< 32) >>> (160-v.e).toNat) % 2^32
def factorOf (v : Magnitude) : Spec.Power.Binary := ⟨v.m <<< 32,v.e-129⟩

theorem clip_le (v : Magnitude) : clipped v ≤ 2^32 := Nat.min_le_right ..

theorem bits_lt (v : Magnitude) : lowBits v < 2^32 := by
  unfold lowBits;split
  · decide
  exact Nat.mod_lt _ (by decide)

theorem bounds (ok : Storable .single v) (nz : v.m ≠ 0) :
    2^31 ≤ v.m ∧ v.m < 2^32 ∧ 0 < v.e ∧ v.e ≤ 255 := by
  rcases ok with rfl | ⟨norm,lo,hi⟩
  · exact False.elim (nz rfl)
  exact ⟨norm.1,norm.2,lo,hi⟩

theorem factorFit (ok : Storable .single v) (nz : v.m ≠ 0) : Fits 128 (factorOf v) := by
  obtain ⟨a,b,c,d⟩ := bounds ok nz
  have ml : 2^63 ≤ v.m <<< 32 := by rw [Nat.shiftLeft_eq];omega
  have mh : v.m <<< 32 < 2^64 := by rw [Nat.shiftLeft_eq];omega
  exact ⟨⟨ml,mh⟩,show -(128:Int) ≤ v.e-129 by omega,show v.e-129 < 128 by omega⟩

theorem large (ok : Storable .single v) (nz : v.m ≠ 0) (hi : 161 ≤ v.e) :
    clipped v = 2^32 ∧ lowBits v = 0 ∧ natural v % 2 = 0 := by
  obtain ⟨a,b,c,d⟩ := bounds ok nz
  have eq : natural v = 2 * (v.m <<< (v.e-161).toNat) := by
    rw [natural,show (160-v.e).toNat = 0 by omega, Nat.shiftRight_zero,
        show (v.e-160).toNat = (v.e-161).toNat + 1 by omega,Nat.shiftLeft_succ]
  have lt : 2^31 ≤ v.m <<< (v.e-161).toNat := by
    rw [Nat.shiftLeft_eq]
    exact Nat.le_trans a (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  exact ⟨Nat.min_eq_right (by rw [eq];omega),ite_eq_left (by omega),by rw [eq];omega⟩

theorem ordinaryParts (ok : Storable .single v) (nz : v.m ≠ 0) (hi : v.e < 161) :
    clipped v = v.m >>> (160-v.e).toNat ∧
    lowBits v = ((v.m <<< 32) >>> (160-v.e).toNat) % 2^32 ∧ clipped v = natural v := by
  have b := (bounds ok nz).2.1
  have eq : natural v = v.m >>> (160-v.e).toNat := by
    rw [natural,show (v.e-160).toNat = 0 by omega,Nat.shiftLeft_zero]
  have lt : natural v ≤ 2^32 := by
    rw [eq,Nat.shiftRight_eq_div_pow]
    exact Nat.le_trans (Nat.div_le_self ..) (Nat.le_of_lt b)
  rw [clipped,Nat.min_eq_left lt,eq]
  refine ⟨rfl,?_,rfl⟩
  unfold lowBits
  split
  · rw [show (160-v.e).toNat = 0 by omega,Nat.shiftRight_zero,Nat.shiftLeft_eq];omega
  rfl

theorem parity (ok : Storable .single v) (nz : v.m ≠ 0) : clipped v % 2 = natural v % 2 := by
  by_cases hi : 161 ≤ v.e
  · obtain ⟨a,_,b⟩ := large ok nz hi
    rw [a,b]
  rw [(ordinaryParts ok nz (by omega)).2.2]

/-! Verify every non-memory instruction surrounding the save, split and reload of a real exponent. -/

verify_text L.powerSave_12 .. L.powerSave_28
verify_text L.powerSplit .. L.largePower
verify_text L.powerSignCheck_4 .. L.powerSignCheck_16
verify_text L.powerIllegal_4 .. L.powerIllegal_4
verify_text L.powerBase_4 .. L.powerBase_4
verify_text L.powerBase_16 .. L.powerBase_28
verify_text L.powerOne_4 .. L.zeroPowerNegative_4
verify_text L.nonzeroBase .. L.nonzeroBase_20

abbrev partRegs : List XReg := [.X3,.X7,.X20]

structure Parts (s : CPU.State) (v : Magnitude) : Prop where
  count : (s.get .X7).toNat = clipped v
  bits : (s.get .X3).toNat = lowBits v
  exponent : (s.get .X14).toNat = v.e.toNat

theorem Parts.frame (h : Parts s v) (fr : Frame s t rs) (c : XReg.X7 ∉ rs := by decide)
    (b : XReg.X3 ∉ rs := by decide) (e : XReg.X14 ∉ rs := by decide) : Parts t v := by
  constructor
  · rw [fr.reg _ c,h.count]
  · rw [fr.reg _ b,h.bits]
  · rw [fr.reg _ e,h.exponent]

/-! For shifts below 64 use the two variable shifts and the 32-bit move. Larger shifts give two zero fields. -/

theorem shifted (ok : Storable .single v) (nz : v.m ≠ 0) (hi : v.e < 161)
    (mant : (s.get .X17).toNat = v.m) (expo : (s.get .X14).toNat = v.e.toNat)
    (shift : (s.get .X20).toNat = (160-v.e).toNat) (lt : (160-v.e).toNat < 64) :
    ∃ t, Frame s t partRegs ∧ Parts t v ∧ Path 5 textpc%L.powerSplit_36 s textpc%L.powerSignCheck t := by
  obtain ⟨cnt,bits,_⟩ := ordinaryParts ok nz hi
  have bound := (bounds ok nz).2.1
  have wide : v.m <<< 32 < 2^64 := by rw [Nat.shiftLeft_eq];omega
  have path := steps% L.powerSplit_36 .. L.powerSplit_52 from s
  refine ⟨_,?_,⟨?_,?_,?_⟩,path⟩
  · keep_registers
  · simp only [get_put,ite_true,reduceCtorEq,ite_false,BitVec.toNat_ushiftRight,
      mant,shift,Nat.mod_eq_of_lt lt,cnt]
  · simp only [get_put,ite_true,reduceCtorEq,ite_false,BitVec.take,BitVec.zeroExtend,
      BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,
      mant,shift,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt wide,bits]
    omega
  · simp [get_put,expo]

theorem tiny (ok : Storable .single v) (nz : v.m ≠ 0) (hi : v.e < 161)
    (big : 64 ≤ (160-v.e).toNat) : clipped v = 0 ∧ lowBits v = 0 := by
  obtain ⟨cnt,bits,_⟩ := ordinaryParts ok nz hi
  have bound := (bounds ok nz).2.1
  have wide : v.m <<< 32 < 2^64 := by rw [Nat.shiftLeft_eq];omega
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) big
  rw [cnt,bits,Nat.shiftRight_eq_zero _ _ (by omega),Nat.shiftRight_eq_zero _ _ (by omega)]
  exact ⟨rfl,rfl⟩

/-! The nonzero exponent path through the guard, variable shift and large-exponent branch. -/

theorem measure (ok : Storable .single v) (nz : v.m ≠ 0) (hi : v.e < 161)
    (mant : (s.get .X17).toNat = v.m) (expo : (s.get .X14).toNat = v.e.toNat)
    (c : s.get .X7 = 0) (b : s.get .X3 = 0) :
    ∃ t, Frame s t partRegs ∧ Parts t v ∧ Path 9 textpc%L.powerSplit_20 s textpc%L.powerSignCheck t := by
  have pos := (bounds ok nz).2.2.1
  have shift : ((160:Word) - s.get .X14).toNat = (160-v.e).toNat := by
    rw [BitVec.toNat_sub,expo,show (160:Word).toNat = 160 from rfl];omega
  have q := steps% L.powerSplit_20 .. L.powerSplit_32 from s
  simp only [compared_ge,get_put,ite_true,reduceCtorEq,ite_false,decide_eq_true_eq,
    BitVec.le_def,BitVec.shiftLeft_zero,shift,show (64:Word).toNat = 64 from rfl] at q
  by_cases big : 64 ≤ (160-v.e).toNat
  · rw [ite_eq_left big] at q
    obtain ⟨cnt,bits⟩ := tiny ok nz hi big
    refine ⟨_,?_,⟨?_,?_,?_⟩,q.extend (by decide)⟩
    · keep_registers
    all_goals simp [get_put,get_compared,c,b,cnt,bits,expo]
  rw [ite_eq_right big] at q
  let t := compared ((s.put .X20 160).put .X20 (160-s.get .X14)) .X20 64
  have f : Frame s t [.X20] := by unfold t;keep_registers
  obtain ⟨u,fr,h,r⟩ := shifted ok nz hi (s := t) (by rw [f.reg _ (by decide),mant])
    (by rw [f.reg _ (by decide),expo]) (by simp [t,get_put,get_compared];exact shift) (by omega)
  have path := q.add r
  exact ⟨_,(f.weaken (by decide)).trans fr,h,path⟩

theorem splitExponent (ok : Storable .single v) (nz : v.m ≠ 0)
    (num : Number .single v s) :
    ∃ t, Frame s t partRegs ∧ Parts t v ∧ Path 14 textpc%L.powerSplit s textpc%L.powerSignCheck t := by
  obtain ⟨_,_,lo,hi⟩ := bounds ok nz
  have expo : (s.get .X14).toNat = v.e.toNat := by rw [num.exponent,BitVec.toNat_ofInt];omega
  have nonzero : ¬ (s.get .X17 == 0) = true := by
    rw [beq_iff_eq,←BitVec.toNat_inj,num.mantissa];exact nz
  have first := Path.step (textstep%L.powerSplit s)
  rw [ite_eq_right nonzero] at first
  have q := extendStep (extendStep (extendStep (extendStep first (textstep%L.powerSplit_4 _)) (textstep%L.powerSplit_8 _)) (textstep%L.powerSplit_12 _)) (textstep%L.powerSplit_16 _)
  have check : ¬(161:Word) ≤ s.get .X14 ↔ v.e < 161 := by
    rw [BitVec.le_def,expo,show (161:Word).toNat = 161 from rfl];omega
  simp only [compared_ge,get_put,reduceCtorEq,ite_false,decide_eq_true_eq] at q
  by_cases big : (161:Word) ≤ s.get .X14
  · rw [ite_eq_left big] at q
    have r := extendStep q (textstep%L.largePower _)
    obtain ⟨cnt,bits,_⟩ := large ok nz (by have notSmall : ¬ v.e < 161 := fun h => check.mpr h big;omega)
    refine ⟨_,?_,⟨?_,?_,?_⟩,r.extend (by decide)⟩
    · keep_registers
    all_goals simp [get_put,get_compared,cnt,bits,expo]
  rw [ite_eq_right big] at q
  let t := compared ((s.put .X7 0).put .X3 0) .X14 161
  have f : Frame s t [.X7,.X3] := by unfold t;keep_registers
  obtain ⟨u,fr,h,r⟩ := measure ok nz (check.mp big) (s := t)
    (by rw [f.reg _ (by decide),num.mantissa]) (by rw [f.reg _ (by decide),expo])
    (by simp [t,get_put,get_compared]) (by simp [t,get_put,get_compared])
  have path := q.add r
  exact ⟨_,(f.weaken (by decide)).trans fr,h,path⟩

/-! Initialize the power accumulator and normalize the saved base. The low bit of the whole exponent selects the output sign. -/

theorem lowSign (neg : Bool) (x : Word) (k : Nat) (eq : x.toNat % 2 = k % 2) :
    signWord neg &&& x = signWord (neg && k % 2 == 1) := by
  cases neg
  · simp [signWord]
  rw [←BitVec.toNat_inj,BitVec.toNat_and]
  change 1 &&& x.toNat = _
  rw [Nat.and_comm,Nat.and_one_is_mod,eq]
  by_cases odd : k%2=1
  · simp [signWord,odd]
  · simp [signWord,show k%2=0 by omega]

theorem unbiased (e : Int) : BitVec.ofInt 64 e - 129 = BitVec.ofInt 64 (e - 129) := by
  rw [Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]
  rfl

theorem initial (h : At n textpc%L.nonzeroBase s m) (sp : Space m.data p) (hi : p+32 ≤ 262144)
    (ok : Storable .single (magnitude x)) (nz : (magnitude x).m ≠ 0)
    (valid : Storable .single (magnitude y)) (pos : (magnitude y).m ≠ 0)
    (mant : (s.get .X17).toNat = (magnitude x).m) (expo : s.get .X14 = .ofInt 64 (magnitude x).e)
    (sign : s.get .X23 = signWord x.negative) (count : (s.get .X7).toNat = clipped (magnitude y))
    (bits : (s.get .X3).toNat = lowBits (magnitude y))
    (flag : Slot m.data (p+24) (signWord y.negative)) (enough : need+24567 ≤ gas) :
    Run n p need gas textpc%L.nonzeroBase s m
      (answer (factorOf (magnitude x)) (clipped (magnitude y)) (lowBits (magnitude y))
        (x.negative && natural (magnitude y) % 2 == 1) y.negative) := by
  obtain ⟨i,rfl⟩ := splitGas gas 7
  have fit := factorFit ok nz
  have manEq : s.get .X17 <<< (32 : Nat) = man (factorOf (magnitude x)) := by
    rw [←BitVec.toNat_inj,fit.normal.word,BitVec.toNat_shiftLeft,mant,
      Nat.mod_eq_of_lt (show (magnitude x).m <<< 32 < 2^64 from fit.normal.2)]
    rfl
  have expEq : s.get .X14 - 129 = exp (factorOf (magnitude x)) := by
    rw [expo,unbiased];rfl
  have sg := lowSign x.negative (s.get .X7) (natural (magnitude y)) (by rw [count,parity valid pos])
  let t := (((((s.put .X23 (signWord (x.negative && natural (magnitude y) % 2 == 1))).put .X16 1).put
    .X16 (1 <<< (63:Nat))).put .X8 0).put .X17 (man (factorOf (magnitude x)))).put .X14 (exp (factorOf (magnitude x)))
  have f : Frame s t [.X23,.X16,.X8,.X17,.X14] := by unfold t;keep_registers
  have work : Path 6 textpc%L.nonzeroBase s textpc%L.nonzeroBase_24 t := by
    have q := steps% L.nonzeroBase .. L.nonzeroBase_20 from s
    simp only [get_put,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,sign,sg,manEq,expEq] at q
    exact q
  obtain ⟨g,b,le,hb,k,eq⟩ := h.walk work (i+1)
  obtain ⟨j,rfl⟩ := splitGas g 1
  obtain ⟨u,last,sp',mem,l,r,keep,eq'⟩ := Calls.store hb (sp.keep k) .X17 .X14 0
    (cap := p+32) (by omega) hi j
  have rhs : Factor t (factorOf (magnitude x)) := by constructor <;> simp [t,get_put]
  have init : Acc t ⟨2^63,0⟩ := by constructor <;> simp [t,get_put,man,exp]
  rw [rhs.m] at l
  rw [rhs.e] at r
  have inv := keep _ _ hi (by omega) (flag.keep hi k (by have := sp.lower;omega))
  exact (loops last sp' hi fit (clip_le _) (bits_lt _) init rhs
    (by rw [f.reg _ (by decide),count]) (by rw [f.reg _ (by decide),bits])
    (neg := x.negative && natural (magnitude y) % 2 == 1) (by simp [t,get_put])
    inv l r (need := need) (gas := j) (by omega)).before h f ((Calls.Preserved.upper k).trans mem) (eq.trans eq')

end GWBasic.Proofs.Text.Expression.Binary.Power
