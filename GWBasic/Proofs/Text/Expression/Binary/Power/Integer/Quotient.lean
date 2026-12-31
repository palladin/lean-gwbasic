import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.High

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open Temps (At)
open Spec (Datum Value)
open Spec.MBF (magnitude Magnitude)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord)
open Interactive.Entry.Scan.Extended renaming exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
open Interactive.Entry.Arithmetic (Other)

variable {s t : CPU.State} {m u : MachineState} {d : MachineData} {dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {left right : Datum} {w : Spec.Workspace}
  {r : Statement.Fragment} {k : Action.Done Datum} {p bits : Nat} {rs : List XReg} {neg : Bool}
  {v : Magnitude}

namespace Integer

open Spec.MBF.Product (multiply)

variable {ep : Int64} {z : Value} {num e : Nat} {power : Int}

/-! Every single-precision multiply in the integer exponent loop implements the specification's exact MBF product. -/

theorem binary (l : x.kind = .single) (r : y.kind = .single) :
    Value.binary .times x y =
      Spec.MBF.finish .single (x.negative != y.negative) (multiply .single (magnitude x) (magnitude y)) := by
  cases x <;> cases y <;> first | contradiction | rfl

theorem times (h : At n textpc%L.roundedProduct s m) (l : x.kind = .single) (r : y.kind = .single)
    (tag : s.get .X15 = 4) (sign : s.get .X23 = signWord (x.negative != y.negative))
    (expo : s.get .X14 = .ofInt 64 (magnitude x).e + .ofInt 64 (magnitude y).e)
    (mag : (s.get .X17).toNat = (magnitude x).m * (magnitude y).m)
    (link : CPU.returnPC s .X30 = dst) (valid : addressOK ImageIndex.codeSize dst)
    (enough : need+49 ≤ gas) :
    Times n need gas textpc%L.roundedProduct dst s m (x.negative != y.negative) (Value.binary .times x y) := by
  have lhs := singleValid l
  have rhs := singleValid r
  obtain ⟨lx,hx,_⟩ := Entry.Arithmetic.limits lhs
  obtain ⟨ly,hy,_⟩ := Entry.Arithmetic.limits rhs
  have exp : (s.get .X14).toNat = (magnitude x).e.toNat + (magnitude y).e.toNat := by
    rw [expo,←BitVec.ofInt_add,BitVec.toNat_ofInt];omega
  have product := Entry.Arithmetic.Multiply.range lhs rhs
  obtain ⟨ep,t,fr,q,shape⟩ := prepare (num := (magnitude x).m * (magnitude y).m / 2^32) exp
    (by rw [mag]) (by omega) product
  obtain ⟨i,rfl⟩ := splitGas gas 10
  obtain ⟨g,u,le,hu,k,eq⟩ := h.walk q i
  have after := prepared hu shape ((fr.reg _ (by decide)).trans tag)
    ((fr.reg _ (by decide)).trans sign) (by rw [CPU.returnPC,fr.reg _ (by decide)];exact link)
    valid (need := need) (gas := g) (by omega)
  rw [binary l r]
  exact after.before h fr k eq

theorem productWord {a b : Word} (l : x.kind = .single) (r : y.kind = .single)
    (left : a.toNat = (magnitude x).m) (right : b.toNat = (magnitude y).m) :
    (a*b).toNat = (magnitude x).m * (magnitude y).m := by
  have bound := Entry.Arithmetic.Multiply.upper (singleValid l) (singleValid r)
  rw [BitVec.toNat_mul,left,right]
  exact Nat.mod_eq_of_lt bound

/-! The fixed-width loop starts with 16 exponent bits followed by one stop bit. Leading zero squares leave the seed unchanged. -/

def seed := Value.fromInteger .single 1

def bitsOf (power : Int) (i : Nat) : Word :=
  Fraction.word power.natAbs i ||| ((1:Word) <<< (63-i))

theorem nextBits (power : Int) (le : i < 16) :
    bitsOf power (i+1) <<< (1:Nat) = bitsOf power i := by
  rw [bitsOf,bitsOf,Fraction.word,Fraction.word,BitVec.shiftLeft_or_distrib,
    ← BitVec.shiftLeft_add,← BitVec.shiftLeft_add,show 64-(i+1)+1 = 64-i by omega,
    show 63-(i+1)+1 = 63-i by omega]

theorem continues (power : Int) (le : i ≤ 16) : bitsOf power i ≠ 0 := by
  intro eq
  have bit := congrArg (fun x : Word => x.getLsbD (63-i)) eq
  simp [bitsOf,show 63-i < 64 by omega] at bit

theorem done (power : Int) : bitsOf power 0 <<< (1:Nat) = 0 := by
  rw [bitsOf,Fraction.final];rfl

theorem highBit (power : Int) (le : i < 16) :
    (bitsOf power (i+1)).toInt < (0:Word).toInt ↔ power.natAbs.testBit i = true := by
  rw [←Fraction.sign power.natAbs i (by omega),show (0:Word).toInt = 0 from rfl,
    ←decide_eq_true_eq (p := (bitsOf power (i+1)).toInt < 0),
    ←decide_eq_true_eq (p := (Fraction.word power.natAbs (i+1)).toInt < 0),
    ←BitVec.msb_eq_toInt,←BitVec.msb_eq_toInt,bitsOf,BitVec.msb_or]
  have z : ((1:Word) <<< (63-(i+1))).msb = false := by
    rw [BitVec.msb_shiftLeft]
    simp [BitVec.getMsbD];omega
  rw [z,Bool.or_false]

theorem seedProduct : Value.binary .times seed seed = (seed,false) := by decide +kernel

theorem padded (x : Value) (power : Int) (le : power.natAbs.log2+1 ≤ i) :
    integer.go x power i seed = integer x power := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases small : i < power.natAbs.log2+1
    · rw [show i+1 = power.natAbs.log2+1 by omega];rfl
    have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := power.natAbs))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show power.natAbs.log2+1 ≤ i by omega)))
    rw [integer.go,seedProduct,z]
    exact ih (by omega)

theorem width16 (l : Int16) : l.toInt.natAbs.log2+1 ≤ 16 := by
  by_cases z : l.toInt.natAbs = 0
  · rw [z];decide
  have lo := l.le_toInt
  have hi := l.toInt_lt
  exact Nat.succ_le_of_lt ((Nat.log2_lt z).mpr (by omega))

/-! Registers that survive every square, including the original single and the signs of both operands. -/

def signs (power : Int) (neg : Bool) : Word :=
  signWord (decide (power < 0)) ||| (signWord neg <<< (1:Nat))

theorem baseSign (power : Int) (neg : Bool) :
    signs power neg >>> (1:Nat) = signWord neg := by
  unfold signs
  cases decide (power < 0) <;> cases neg <;> rfl

theorem exponentSign (power : Int) (neg : Bool) :
    signs power neg &&& 1 = signWord (decide (power < 0)) := by
  unfold signs
  cases decide (power < 0) <;> cases neg <;> rfl

structure State (s : CPU.State) (x : Value) (power : Int) (i : Nat) : Prop where
  single : x.kind = .single
  mant : (s.get .X7).toNat = (magnitude x).m
  expo : s.get .X5 = BitVec.ofInt 64 (magnitude x).e
  both : s.get .X3 = signs power x.negative
  bits : s.get .X16 = bitsOf power i
  width : s.get .X15 = 4

theorem State.keep (h : State s x power i) (fr : Frame s t rs) (sub : rs ⊆ changed := by decide) :
    State t x power i := by
  have f := fr.weaken sub
  exact ⟨h.single,by rw [f.reg _ (by decide),h.mant],(f.reg _ (by decide)).trans h.expo,
    (f.reg _ (by decide)).trans h.both,(f.reg _ (by decide)).trans h.bits,(f.reg _ (by decide)).trans h.width⟩

theorem enter (single : x.kind = .single) (val : Holds s x) {l : Int16} (exp : Other s (.integer l)) :
    ∃ t, Frame s t regs ∧ State t x l.toInt 16 ∧ Number .single (magnitude seed) t ∧
      Path 8 textpc%L.integerPower s textpc%L.integerBit t := by
  have p := steps% L.integerPower .. L.integerPower_28 from s
  obtain ⟨num,_⟩ := Entry.Scan.Extended.Arithmetic.number (p := .single) val single
  have sg : s.get .X3 = signWord (decide (l.toInt < 0)) := by
    simp [exp.sign,Value.negative,Int16.lt_iff_toInt_lt]
  have mag : s.get .X16 = .ofNat 64 l.toInt.natAbs := by
    rw [show l.toInt.natAbs = (s.get .X16).toNat from exp.man.symm,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨_,?_,⟨single,?_,?_,?_,?_,?_⟩,?_,p⟩
  · keep_registers
  · simp [get_put,num.mantissa]
  · simp [get_put,num.exponent]
  · simp [get_put,sg,val.1,signs]
  · simp [get_put,mag,bitsOf,Fraction.word]
  · simp [get_put];exact num.code
  exact ⟨by simp [get_put];exact num.code,by simp [get_put];rfl,by simp [get_put];rfl⟩

/-! For every nonterminal bit the loop resets the sign before squaring. Only the magnitude of the initial seed is needed. -/

theorem squaring (h : At n textpc%L.integerBit s m) (state : State s x power (i+1)) (lo : i < 16)
    (single : y.kind = .single) (num : Number .single (magnitude y) s) (enough : need+55 ≤ gas) :
    Times n need gas textpc%L.integerBit textpc%L.integerBit_24 s m false (Value.binary .times y y) := by
  have p := steps% L.integerBit .. L.integerBit_4 from s
  simp only [get_put,ite_true,state.bits,nextBits power lo] at p
  rw [ite_eq_right (by rw [beq_iff_eq];exact continues power (by omega))] at p
  have q := extendStep (extendStep (extendStep (extendStep p (textstep%L.integerBit_8 _)) (textstep%L.integerBit_12 _)) (textstep%L.integerBit_16 _)) (textstep%L.integerBit_20 _)
  let t := (((((s.put .X0 (bitsOf power i)).put .X23 0).put .X17 (s.get .X17*s.get .X17)).put
    .X14 (s.get .X14+s.get .X14))).put .X30 textpc%L.integerBit_24
  have f : Frame s t changed := by unfold t;keep_registers
  have path : Path 6 textpc%L.integerBit s textpc%L.roundedProduct t := by
    simp only [get_put,reduceCtorEq,ite_false,BitVec.shiftLeft_zero] at q
    exact q
  obtain ⟨j,rfl⟩ := splitGas gas 6
  obtain ⟨g,u,le,hu,k,eq⟩ := h.walk path j
  have sq := times hu single single ((f.reg _ (by decide)).trans state.width)
    (by simp [t,get_put,signWord]) (by simp [t,get_put,num.exponent])
    (by simp [t,get_put];exact productWord single single num.mantissa num.mantissa)
    (dst := textpc%L.integerBit_24) (by simp [CPU.returnPC,t,get_put];rfl)
    (by decide +kernel) (need := need) (gas := g) (by omega)
  rw [bne_self_eq_false] at sq
  exact sq.before h f k eq

theorem multiplyBase (h : At n textpc%L.integerBit_32 s m) (state : State s x power (i+1))
    (single : y.kind = .single) (num : Number .single (magnitude y) s) (pos : y.negative = false)
    (enough : need+53 ≤ gas) :
    Times n need gas textpc%L.integerBit_32 textpc%L.skipProduct s m (y.negative != x.negative)
      (Value.binary .times y x) := by
  have q := steps% L.integerBit_32 .. L.integerBit_44 from s
  let t := (((s.put .X23 (signWord x.negative)).put .X17 (s.get .X17*s.get .X7)).put
    .X14 (s.get .X14+s.get .X5)).put .X30 textpc%L.skipProduct
  have f : Frame s t changed := by unfold t;keep_registers
  have path : Path 4 textpc%L.integerBit_32 s textpc%L.roundedProduct t := by
    simp only [get_put,reduceCtorEq,ite_false,BitVec.shiftLeft_zero,state.both,baseSign] at q
    exact q
  obtain ⟨j,rfl⟩ := splitGas gas 4
  obtain ⟨g,u,le,hu,k,eq⟩ := h.walk path j
  have multiply := times hu single state.single ((f.reg _ (by decide)).trans state.width)
    (by simp [t,get_put,pos]) (by simp [t,get_put,num.exponent,state.expo])
    (by simp [t,get_put];exact productWord single state.single num.mantissa state.mant)
    (dst := textpc%L.skipProduct) (by simp [CPU.returnPC,t,get_put];rfl)
    (by decide +kernel) (need := need) (gas := g) (by omega)
  exact multiply.before h f k eq

/-! A negative integer power uses the ordinary MBF digit-division routine with numerator one. -/

open Entry.Scan.Extended.Arithmetic (result)

def inverse (y : Value) :=
  if (magnitude y).m = 0 then Spec.divZero .single false else
  result (Spec.MBF.finish .single y.negative (Spec.MBF.divide .single ⟨2^31,129⟩ (magnitude y)))

theorem inverseSpec (single : y.kind = .single) :
    Spec.applyOp .divide (.integer 1) y = inverse y := by
  cases y with
  | integer | double => contradiction
  | single f =>
    let v := Value.single f
    change (if (magnitude v).m == 0 then Spec.divZero .single false else
      let (z,w) := Spec.MBF.finish .single (false != v.negative)
        (Spec.MBF.divide .single ⟨2^31,129⟩ (magnitude v))
      if w then .overflow (.ok z) else .ok z) = inverse v
    simp only [inverse,beq_iff_eq,Bool.false_bne]
    split
    · rfl
    unfold result
    generalize Spec.MBF.finish _ _ _ = p
    cases p;rfl

theorem quotient (tag : s.get .X15 = 4) (sign : s.get .X23 = signWord y.negative)
    (expo : s.get .X14 = 258 - BitVec.ofInt 64 (magnitude y).e)
    (num : (s.get .X16).toNat = 2^31) (den : (s.get .X17).toNat = (magnitude y).m)
    (single : y.kind = .single) (nz : (magnitude y).m ≠ 0) (enough : need+599 ≤ gas) :
    Outcome s (scanRun gas textpc%L.divideStart s) need (inverse y) := by
  obtain ⟨a,b,c,d⟩ := bounds (singleValid single) nz
  have pos : 0 < 129 - (magnitude y).e + 129 := by omega
  have e : s.get .X14 = BitVec.ofInt 64 (129 - (magnitude y).e + 129) := by
    rw [expo,show 129 - (magnitude y).e + 129 = 258 - (magnitude y).e by omega,
      Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]
    rfl
  have done := Entry.Scan.Extended.Arithmetic.Divide.quotient (p := .single)
    (x := ⟨2^31,129⟩) (y := magnitude y) tag sign e num den ⟨by decide,by decide⟩ ⟨a,b⟩ pos (by omega) enough
  rw [inverse,ite_eq_right nz,Spec.MBF.divide]
  dsimp only
  rw [ite_eq_right (by simp;omega)]
  exact done.outcome

end Integer
end GWBasic.Proofs.Text.Expression.Binary.Power
