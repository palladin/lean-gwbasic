import GWBasic.Proofs.Text.Expression.Builtin.Val.Check

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame get_put splitGas)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (digit)

variable {s t r : CPU.State} {gas need n j k p : Nat} {m u : MachineState} {rs : List XReg}
  {e : MachineData} {i : Word} {x : String} {bs out : List UInt8} {b : UInt8} {base acc a : Nat}

/-! Interpreting the high bit of a radix result agrees with signed Int16, including 8000 hex. -/

theorem signTest (fit : acc < 65536) :
    ((BitVec.ofNat 64 acc &&& 32768) == 0) = true ↔ acc < 32768 := by
  rw [beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  change acc &&& 2^15 = 0 ↔ _
  constructor
  · intro eq
    have := congrArg (fun x : Nat => x.testBit 15) eq
    change (acc &&& 2^15).testBit 15 = Nat.testBit 0 15 at this
    rw [Nat.testBit_and,Nat.testBit_two_pow_self,Bool.and_true,Nat.zero_testBit,
      Nat.testBit_eq_decide_div_mod_eq] at this
    simp at this
    omega
  · intro hi
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
    by_cases h : 15 = i
    · subst i;rw [Nat.testBit_lt_two_pow hi];rfl
    · simp [h]

theorem word (h : At n textpc%L.basedValueDone s m) (data : Acc s base acc)
    (fuel : need+5 ≤ gas) : Parsed n need gas s m false (pure (.integer acc.toInt16)) := by
  have fit := data.fit
  have conv : acc.toInt16.toInt = if acc < 32768 then (acc:Int) else (acc:Int)-65536 := by
    have eq : acc.toInt16.toUInt16.toNat = acc := Nat.mod_eq_of_lt fit
    rw [Entry.Packed.int16,eq]
  obtain ⟨k,rfl⟩ := splitGas gas 5
  have path := steps% L.basedValueDone .. L.basedValueDone_4 from s
  simp only [Entry.tested_eq,data.num,signTest fit] at path
  have ret : pure (f:=Spec.Action) (Value.integer acc.toInt16) = reply false false (.integer acc.toInt16) := rfl
  rw [ret]
  by_cases low : acc < 32768
  · rw [ite_eq_left low] at path conv
    obtain ⟨g,u,le,last,upper,eq⟩ := h.walk path (k+3)
    have val : Holds s (.integer acc.toInt16) := by
      refine ⟨?_,data.tag,?_⟩
      · rw [data.sign]
        simp [Value.negative,signWord,Int16.lt_iff_toInt_lt,conv]
      rw [data.num,conv,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)];rfl
    refine .ok (g:=g) (u:=u) (by omega) (.frame (Frame.refl.test (rs:=[]))) last upper
      (val.frame (Frame.refl.test (rs:=[]))) (fun e => nomatch e) ?_
    rw [show message false = [] from rfl,output,List.foldr_nil];exact eq
  rw [ite_eq_right low] at path conv
  have full := extendStep (extendStep (extendStep path (textstep%L.basedValueDone_8 _))
    (textstep%L.basedValueDone_12 _)) (textstep%L.basedValueDone_16 _)
  obtain ⟨g,u,le,last,upper,eq⟩ := h.walk full k
  refine .ok (g:=g) (u:=u) (by omega) (.frame (rs:=[.X0,.X17,.X23]) (by keep_registers)) last upper
    ⟨?_,?_,?_⟩ (fun e => nomatch e) ?_
  · have sign : (Value.integer acc.toInt16).negative = true := decide_eq_true (Int16.lt_iff_toInt_lt.mpr (show acc.toInt16.toInt < 0 by omega))
    rw [sign];simp [get_put,signWord]
  · simp [get_put,Entry.get_tested,data.tag]
  · simp only [get_put,Entry.get_tested,reduceCtorEq,ite_true,ite_false,BitVec.shiftLeft_zero,
      data.num,BitVec.toNat_sub,BitVec.toNat_ofNat,conv]
    change (2^64 - acc % 2^64 + 65536) % 2^64 = _
    omega
  · rw [show message false = [] from rfl,output,List.foldr_nil];exact eq

/-! The high bits of the multiply-add detect overflow as soon as the numeric prefix reaches 65536. -/

theorem advance (h : At n textpc%L.valueSkip s m) (src : Remaining s j (b::bs)) (gas : Nat) :
    ∃ t u, Frame s t [.X2] ∧ At n textpc%L.valueBased t u ∧ Remaining t (j+1) bs ∧
      CPU.PreservesUpper m.data u.data ∧ cycle (gas+1) m = cycle gas u := by
  obtain ⟨u,last,k,eq⟩ := h.step (textstep%L.valueSkip s) gas
  have fit := src.bound
  rw [List.length_cons] at fit
  refine ⟨_,u,Frame.refl.put (by decide),last,⟨by omega,(bytesAt.cons.mp src.data).2,?_,
    fun mem => src.noSpace (List.mem_cons_of_mem _ mem)⟩,k,eq⟩
  rw [get_put,ite_eq_left rfl,src.index,BitVec.ofNat_add];rfl

theorem overflowCheck (num : s.get .X17 = BitVec.ofNat 64 acc)
    (bound : acc < 2^64) :
    ∃ t, Frame s t [.X0] ∧ Path 3 textpc%L.valueAccumulate_12 s
      (if acc < 65536 then textpc%L.valueSkip else textpc%L.overflow) t := by
  let t := s.put .X0 (s.get .X17 >>> 16)
  have size : (t.get .X0).toNat = acc / 65536 := by
    rw [get_put,ite_eq_left rfl,num,BitVec.toNat_ushiftRight,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bound,Nat.shiftRight_eq_div_pow]
  have zero : t.get .X0 = 0 ↔ acc < 65536 := by
    rw [← BitVec.toNat_inj,size];change acc / 65536 = 0 ↔ _;omega
  have path := steps% L.valueAccumulate_12 .. L.valueAccumulate_16 from s
  change Path 2 _ s (if _ then _ else _) t at path
  by_cases small : acc < 65536
  · rw [ite_eq_left small]
    rw [ite_eq_right (by simp;exact zero.mpr small)] at path
    exact ⟨t,Frame.refl.put (by decide),extendStep path (textstep%L.valueAccumulate_20 _)⟩
  · rw [ite_eq_right small]
    rw [ite_eq_left (by simp;exact mt zero.mp small)] at path
    exact ⟨t,Frame.refl.put (by decide),path.extend (by decide)⟩

theorem accumulate (h : At n textpc%L.valueAccumulate_8 s m) (data : Acc s base acc)
    (src : Remaining s j (b::bs)) (digit : s.get .X19 = BitVec.ofNat 64 a) (lt : a < base)
    (fuel : need+16*bs.length+21 ≤ gas)
    (cont : ∀ {s m g}, At n textpc%L.valueBased s m → Acc s base (acc*base+a) →
      Remaining s (j+1) bs → need+16*bs.length+16 ≤ g →
      Parsed n need g s m false (fromBase base (acc*base+a) bs)) :
    Parsed n need gas s m false (fromBase base (acc*base+a) bs) := by
  have bound : acc*base+a < 2^64 := by
    have := data.fit;rcases data.valid with rfl|rfl <;> omega
  obtain ⟨k,rfl⟩ := splitGas gas 4
  let q := s.put .X17 (s.get .X17 * s.get .X8 + s.get .X19)
  have fq : Frame s q [.X17] := Frame.refl.put (by decide)
  have eq : q.get .X17 = .ofNat 64 (acc*base+a) := by
    simp [q,get_put,data.num,data.radix,digit,BitVec.ofNat_add,BitVec.ofNat_mul]
  obtain ⟨r,fr,p⟩ := overflowCheck eq bound
  have path := (Path.step (textstep%L.valueAccumulate_8 s)).add p
  obtain ⟨g,u,le,last,upper,run⟩ := h.walk path k
  have ft : Frame s r [.X0,.X17] := (fq.weaken (by decide)).trans (fr.weaken (by decide))
  by_cases small : acc*base+a < 65536
  · rw [ite_eq_left small] at last
    obtain ⟨l,rfl⟩ := splitGas g 1
    obtain ⟨t,w,fw,after,next,kw,ew⟩ := advance last (src.keep ft) l
    have result : Acc r base (acc*base+a) :=
      ⟨data.valid,(ft.reg _ (by decide)).trans data.radix,small,(fr.reg _ (by decide)).trans eq,
        (ft.reg _ (by decide)).trans data.tag,(ft.reg _ (by decide)).trans data.sign⟩
    exact (cont after (result.keep fw) next (g:=l) (by omega)).pre
      ((Memory.frame ft).trans (.frame fw)) (upper.trans kw) (run.trans ew)
  · rw [ite_eq_right small] at last
    have enough := monotone (base:=base) (by have := data.valid;omega) bs (acc*base+a)
      (fun mem => src.noSpace (List.mem_cons_of_mem _ mem))
    rw [fromBase,ite_eq_left (by omega)]
    exact .error (g:=g) (by omega) (.frame ft) last upper (ft.reg _ (by decide)) run

/-! Read the longest acceptable prefix. The terminating zero and an out-of-base digit both stop the scan. -/

theorem fetch (bs : List UInt8) (h : At n textpc%L.valueBased s m)
    (data : Acc s base acc) (src : Remaining s j bs) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t testRegs ∧ At n (digitPC base (bs.headD 0)) t u ∧
      (∀ a, decode base (bs.headD 0) = some a → t.get .X19 = BitVec.ofNat 64 a ∧ a < base) ∧
      CPU.PreservesUpper m.data u.data ∧ cycle (gas+11) m = cycle g u := by
  have fit := src.bound
  obtain ⟨a,ha,ka,ea⟩ := Binary.lowLoad (reg:=.X0) h src.index (by omega) src.first (gas+10)
  let q := s.put .X0 (CPU.widen (bs.headD 0))
  have fq : Frame s q testRegs := Frame.refl.put (by decide)
  obtain ⟨t,path,ft,next⟩ := check (s:=q) (b:=bs.headD 0)
    (by rw [get_put,ite_eq_left rfl]) ((fq.reg _ (by decide)).trans data.radix) data.valid
  obtain ⟨g,u,le,last,ku,eu⟩ := ha.walk path gas
  exact ⟨g,t,u,le,fq.trans ft,last,next,ka.trans ku,ea.trans eu⟩

theorem based (bs : List UInt8) (h : At n textpc%L.valueBased s m)
    (data : Acc s base acc) (src : Remaining s j bs)
    (fuel : need+16*bs.length+16 ≤ gas) : Parsed n need gas s m false (fromBase base acc bs) := by
  induction bs generalizing j acc gas s m
  all_goals
    obtain ⟨k,rfl⟩ := splitGas gas 11
    obtain ⟨g,t,u,le,fr,last,next,ku,eu⟩ := fetch _ h data src k
    refine Parsed.pre (j:=g) ?_ (.frame fr) ku eu
    have regs := data.keep fr
    have bound := data.fit
    unfold digitPC at last
  case nil =>
    have zero : decode base 0 = none := by rcases data.valid with rfl|rfl <;> decide +kernel
    change At n (if (decode base 0).isSome then _ else _) t u at last
    rw [zero,ite_eq_right (by decide)] at last
    have empty : fromBase base acc [] = pure (.integer acc.toInt16) := by
      unfold fromBase
      rw [show magnitude base acc [] = acc from rfl,ite_eq_right (by omega)]
    rw [empty]
    exact word last regs (by simp at fuel;omega)
  case cons b bs ih =>
    rw [List.length_cons] at fuel
    have clean : b ≠ 32 := fun eq => src.noSpace (by simp [eq])
    change At n (if (decode base b).isSome then _ else _) t u at last
    cases digit : decode base b with
    | none =>
      rw [digit,ite_eq_right (by decide)] at last
      unfold fromBase
      rw [expand clean,digit]
      simp only [ite_eq_right (by omega : ¬acc ≥ 65536)]
      exact word last regs (by omega)
    | some a =>
      rw [digit,ite_eq_left (by rfl)] at last
      have result : fromBase base acc (b::bs) = fromBase base (acc*base+a) bs := by
        unfold fromBase
        rw [expand clean,digit]
      rw [result]
      obtain ⟨value,small⟩ := next a digit
      apply accumulate last regs (src.keep fr) value small (by omega)
      intro s m g h data src fuel
      exact ih h data src fuel

end GWBasic.Proofs.Text.Expression.Builtin.Val
