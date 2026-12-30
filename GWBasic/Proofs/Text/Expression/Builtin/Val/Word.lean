import GWBasic.Proofs.Text.Expression.Builtin.Val.Check

/-! Interpreting the high bit of a radix result agrees with signed Int16, including 8000 hex. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code digit)
open Spec.Expression (valBlank)

variable {s t r : CPU.State} {pc dst : Int64} {gas cost need n j k p : Nat}
  {m u : MachineState} {rs : List XReg} {d e : MachineData} {i : Word}
  {v : Value} {x : String} {bs out tail : List UInt8} {b : UInt8} {neg : Bool}

open Spec.Parser (unsigned)
variable {base acc a : Nat}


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

end GWBasic.Proofs.Text.Expression.Builtin.Val
