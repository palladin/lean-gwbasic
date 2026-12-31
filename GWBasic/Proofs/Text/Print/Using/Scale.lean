import GWBasic.Proofs.Text.Print.Using.Finish

namespace GWBasic.Proofs.Text.Print.Using

open Core AArch64 Interactive
open Entry (Frame get_put get_compared compared compared_eq compared_ge splitGas)
open Expression (Path)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m : MachineState} {s t : CPU.State} {i j k places : Nat} {b : UInt8} {c : Char}
  {neg : Bool} {d e : MachineData} {q : Word} {z : Nat} {a : CPU.State}

/-! The signed decimal shift is stored in X16. A negative shift consumes digits from the significand and rounds once. -/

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

/-! Discard exactly the required number of digits. Only the final remainder controls the round-up. -/

theorem roundLast (q : s.get .X17 = .ofNat 64 (z/10)) (r : s.get .X0 = .ofNat 64 (z%10))
    (endAt : s.get .X16 = negative 0) :
    ∃ t, Frame s t dropRegs ∧ Path 4 textpc%L.dropPlace_20 s textpc%L.renderField t ∧
      t.get .X17 = .ofNat 64 (discard z 1) ∧ t.get .X16 = 0 := by
  let a := compared s .X0 5
  have cmp : (!a.ge) = true ↔ z%10 < 5 := by
    rw [compared_ge,r,Bool.not_eq_true',decide_eq_false_iff_not]
    exact (not_congr (Entry.Store.ofNat_ge (x:=5) (y:=z%10) (by decide) (by omega))).trans (by omega)
  have f : Frame s a [] := Frame.refl.cmp
  have path := steps% L.dropPlace_20 .. L.dropPlace_24 from s
  rw [lastDigit]
  by_cases lt : z%10 < 5
  · rw [ite_eq_left (cmp.mpr lt)] at path
    rw [ite_eq_left lt]
    exact ⟨a,f.weaken (by decide),path.extend (by decide),(f.reg _ (by decide)).trans q,
      (f.reg _ (by decide)).trans endAt⟩
  rw [ite_eq_right (mt cmp.mp lt)] at path
  rw [ite_eq_right lt]
  let t := a.put .X17 (a.get .X17+1)
  have ft : Frame s t [.X17] := Frame.refl.cmp.put (by decide)
  refine ⟨t,ft.weaken (by decide),path.add (steps% L.dropPlace_28 .. L.dropPlace_32 from a),
    ?_,(ft.reg _ (by decide)).trans endAt⟩
  simp [t,get_put,f.reg .X17 (by decide),q,BitVec.ofNat_add]

theorem discardSmall (z k : Nat) : discard z k ≤ z := by
  induction k generalizing z with
  | zero => simp [discard]
  | succ k ih =>
    cases k with
    | zero => rw [lastDigit];split <;> omega
    | succ k =>
      rw [dropDigit]
      exact Nat.le_trans (ih _) (Nat.div_le_self _ _)

theorem drop (ten : s.get .X5 = 10) (val : s.get .X17 = .ofNat 64 z)
    (small : z ≤ 10^16) (shift : s.get .X16 = negative (k+1)) (enough : k < 80) :
    ∃ t, Frame s t dropRegs ∧ Path (5*(k+1)+4) textpc%L.dropPlace s textpc%L.renderField t ∧
      t.get .X17 = .ofNat 64 (discard z (k+1)) ∧ t.get .X16 = 0 := by
  induction k generalizing s z with
  | zero =>
    obtain ⟨a,f,path,q,r,endAt⟩ := once ten val small shift enough
    rw [ite_eq_left rfl] at path
    obtain ⟨t,fr,run,out,last⟩ := roundLast q r endAt
    exact ⟨t,f.trans fr,path.add run,out,last⟩
  | succ k ih =>
    obtain ⟨a,f,path,q,_,ex⟩ := once ten val small shift enough
    rw [ite_eq_right (by omega)] at path
    obtain ⟨t,fr,run,out,last⟩ := ih ((f.reg _ (by decide)).trans ten) q (by omega) ex (by omega)
    rw [dropDigit]
    exact ⟨t,f.trans fr,(path.add run).extend (by omega),out,last⟩

/-! Combine the decimal exponent with the number of fractional places. Positive shifts are kept as a count of trailing zeros. -/

section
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

end

/-! In mode 2 the shared MBF formatter returns the rounded significand and biased exponent before ordinary digit generation. -/

open Spec.MBF (Precision Magnitude decimalDigits)
open Entry (widthCode)
open Entry.Scan.Extended.Format

variable {prec : Precision} {x : Magnitude} {power : Int}

structure Rounded (s : CPU.State) (prec : Precision) (z : Nat) (power : Int) : Prop where
  code : s.get .X15 = widthCode prec
  exponent : s.get .X16 = bias power
  value : (s.get .X17).toNat = z
  lo : -56 ≤ power
  hi : power ≤ 50
  digits : 10^(prec.digits - 1) ≤ z ∧ z ≤ 10^prec.digits

open Entry.Scan.Extended (segment internal segment_exec) in
theorem scale (regs : Entry.Packed.Number prec x s) (h : Entry.Packed.Normal prec x.m)
    (pos : 0 < x.e) (bound : x.e ≤ 255) (mode : s.get .X7 = 2) :
    ∃ t, Path 2031 textpc%L.format_16 s textpc%L.usingRounded t ∧ Frame s t scaleRegs ∧
      Rounded t prec (decimalDigits prec x).1 (decimalDigits prec x).2 := by
  obtain ⟨i,a,fi,init,fa,num,val,ok,lo,hi,stop⟩ := scaling regs h pos bound 111
  let y := (scaled prec x).1
  have final : Entry.Scan.Extended.Format.Ready prec (y.rounded prec false) := ready ok stop
  obtain ⟨i',rfl⟩ := splitGas i 29
  obtain ⟨j,b,fj,rounded,fb,num'⟩ := roundCall num ok.1 textpc%L.lowerDone_4 i'
  have cut : segment (i'+29) textpc%L.lowerDone a = segment j textpc%L.lowerDone_4 b := by
    rw [internal (textstep%L.lowerDone _)];exact rounded
  let q := shifts prec (y.rounded prec false)
  have shifts : q ≤ 13 := final.count.2
  obtain ⟨k,rfl⟩ : ∃ k, j = k+5*q+10+1 := ⟨j-(5*q+11),by omega⟩
  have link : Frame b (b.put .X30 textpc%L.lowerDone_8) [.X30] := Frame.refl.put (by decide)
  have limits := limits prec
  have range := final.range
  obtain ⟨l,c,fl,near,fc,value⟩ := nearest (x:=y.rounded prec false) (num'.frame link)
    (by omega) (by omega) k
  rw [show CPU.returnPC (b.put .X30 textpc%L.lowerDone_8) .X30 = textpc%L.lowerDone_8 by
    rw [CPU.returnPC,get_put,ite_eq_left rfl];rfl] at near
  have fr : Frame a c scaleRegs := (fb.weaken (by decide)).trans
    ((link.weaken (by decide)).trans (fc.weaken (by decide)))
  have live := fa.trans fr
  have check : c.get .X7 = 2 := (live.reg _ (by decide)).trans mode
  obtain ⟨g,rfl⟩ := splitGas l 2
  let t := compared c .X7 2
  have run : segment 2031 textpc%L.format_16 s = segment g textpc%L.usingRounded t := by
    change segment (111+1920) textpc%L.format_16 s = _
    rw [init,cut,internal (textstep%L.lowerDone_4 _),near,internal (textstep%L.lowerDone_8 _),
      internal (textstep%L.lowerDone_12 _),ite_eq_left (by rw [compared_eq,check];rfl)]
  have keep : Frame s t scaleRegs := live.cmp
  refine ⟨t,Path.segment (segment_exec run) (by omega),keep,(keep.reg _ (by decide)).trans regs.code,
    ?_,?_,lo,hi,final.digits⟩
  · have same := (fc.reg .X16 (by decide)).trans ((link.reg _ (by decide)).trans (fb.reg _ (by decide)))
    exact same.trans val
  · exact value

end GWBasic.Proofs.Text.Print.Using
