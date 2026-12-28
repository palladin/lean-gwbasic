import GWBasic.Proofs.Interactive.Addition.Operands

/-! Two's-complement arithmetic for integer operands. Adding a bias of 32768 gives an unsigned range test. -/

namespace GWBasic.Proofs.Interactive.Entry.Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (AddOp NumericType Value)
open Spec.MBF Spec.MBF.Add Packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

variable {a b : Int16} {op : AddOp}

verify_pc L.sumInt .. L.sumIntFit_12

private theorem signed {v : Word} (z : Int16) (mag : v.toNat = z.toInt.natAbs) :
    (if signWord (Value.integer z).negative = 0#64 then v else 0#64-v) = BitVec.ofInt 64 z.toInt := by
  have lower := z.le_toInt
  have upper := z.toInt_lt
  by_cases neg : z.toInt < 0
  · rw [ite_eq_right (by simp [Value.negative,signWord,Int16.lt_iff_toInt_lt,neg]),
      BitVec.zero_sub,← BitVec.toNat_inj,BitVec.toNat_neg,mag,BitVec.toNat_ofInt]
    omega
  · rw [ite_eq_left (by simp [Value.negative,signWord,Int16.lt_iff_toInt_lt,neg]),
      ← BitVec.toNat_inj,mag,BitVec.toNat_ofInt]
    omega

private theorem first (h : Holds s (.integer a)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.sumInt s = exec g pc%L.sumIntRight t ∧
      Frame s t [.X20] ∧ t.get .X20 = .ofInt 64 a.toInt := by
  execute_pc L.sumInt .. L.sumInt_8
  have val := signed _ h.2.2
  rw [← h.1] at val
  by_cases test : s.get .X23 = 0#64
  · rw [ite_eq_left (by simp [compared_eq,get_put,test])]
    rw [ite_eq_left test] at val
    exact ⟨_,_,by omega,rfl,(Frame.refl.put (by decide)).cmp,by simp [get_put,get_compared,val]⟩
  rw [ite_eq_right (by simp [compared_eq,get_put,test])]
  rw [ite_eq_right test] at val
  execute_pc L.sumInt_12 .. L.sumInt_16
  refine ⟨_,_,by omega,rfl,?_,?_⟩
  · keep_registers
  · simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero]; exact val

private theorem second (h : Other s (.integer b)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+5) pc%L.sumIntRight s = exec g pc%L.sumIntOp t ∧
      Frame s t [.X21] ∧ t.get .X21 = .ofInt 64 b.toInt := by
  execute_pc L.sumIntRight .. L.sumIntRight_8
  have val := signed b h.man
  rw [← h.sign] at val
  by_cases test : s.get .X3 = 0#64
  · rw [ite_eq_left (by simp [compared_eq,get_put,test])]
    rw [ite_eq_left test] at val
    exact ⟨_,_,by omega,rfl,(Frame.refl.put (by decide)).cmp,by simp [get_put,get_compared,val]⟩
  rw [ite_eq_right (by simp [compared_eq,get_put,test])]
  rw [ite_eq_right test] at val
  execute_pc L.sumIntRight_12 .. L.sumIntRight_16
  refine ⟨_,_,by omega,rfl,?_,?_⟩
  · keep_registers
  · simp only [get_put,get_compared,ite_true,reduceCtorEq,ite_false,BitVec.shiftLeft_zero]; exact val

def result (op : AddOp) (a b : Int16) : Int :=
  if op == .minus then a.toInt - b.toInt else a.toInt + b.toInt

private theorem calculate (opCode : s.get .X8 = opWord op)
    (l : s.get .X20 = .ofInt 64 a.toInt) (r : s.get .X21 = .ofInt 64 b.toInt) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.sumIntOp s = exec g pc%L.sumIntFit t ∧
      Frame s t [.X20] ∧ t.get .X20 = .ofInt 64 (result op a b) := by
  execute_pc L.sumIntOp .. L.sumIntOp_4
  cases op with
  | plus =>
    rw [ite_eq_right (by simp [compared_eq,opCode,isMinus])]
    execute_pc L.sumIntOp_8 .. L.sumIntOp_12
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put,get_compared,l,r,result,BitVec.ofInt_add]
  | minus =>
    rw [ite_eq_left (by simp [compared_eq,opCode,isMinus]),more (step%L.sumIntSub _)]
    refine ⟨_,_,by omega,rfl,?_,?_⟩
    · keep_registers
    · simp [get_put,get_compared,l,r,result,Int.sub_eq_add_neg,BitVec.ofInt_add,
        BitVec.ofInt_neg,BitVec.sub_eq_add_neg]

def inRange (z : Int) := -32768 ≤ z ∧ z ≤ 32767

instance (z : Int) : Decidable (inRange z) := by unfold inRange; infer_instance

abbrev intRegs : List XReg := [.X20,.X21,.X22]

private theorem test {z : Int} (sum : s.get .X20 = .ofInt 64 z) (bias : s.get .X0 = 32768)
    (lo : -65536 ≤ z) (hi : z ≤ 65535) (gas : Nat) :
    ∃ t, exec (gas+4) pc%L.sumIntFit s =
      exec gas (if inRange z then pc%L.sumIntFit_16 else pc%L.sumFloat) t ∧ Frame s t [.X21,.X22] := by
  execute_pc L.sumIntFit .. L.sumIntFit_12
  have ok : (BitVec.ofInt 64 z + 32768 < 65536) ↔ inRange z := by
    rw [BitVec.lt_def,BitVec.toNat_add,BitVec.toNat_ofInt]
    change (_ + 32768)%2^64 < 65536 ↔ _
    unfold inRange; omega
  by_cases fit : inRange z
  · rw [ite_eq_left fit,ite_eq_right (by simp [compared_ge,get_put,sum,bias]; exact ok.mpr fit)]
    refine ⟨_,rfl,?_⟩; keep_registers
  · rw [ite_eq_right fit,ite_eq_left (by
      simp [compared_ge,get_put,sum,bias]; have h := mt ok.mp fit
      rw [BitVec.lt_def] at h; exact Nat.le_of_not_gt h)]
    refine ⟨_,rfl,?_⟩; keep_registers

theorem intRun (l : Holds s (.integer a)) (r : Other s (.integer b))
    (oper : s.get .X8 = opWord op) (bias : s.get .X0 = 32768) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+18) pc%L.sumInt s =
      exec g (if inRange (result op a b) then pc%L.sumIntFit_16 else pc%L.sumFloat) t ∧
      Frame s t intRegs ∧ t.get .X20 = .ofInt 64 (result op a b) := by
  obtain ⟨g,u,fuel,run,fr,left⟩ := first l (gas+13)
  obtain ⟨k,rfl⟩ := splitGas g 5
  obtain ⟨g,v,fuel',run',fv,right⟩ := second (r.frame fr) k
  have prior : Frame s v intRegs := (fr.weaken (by decide)).trans (fv.weaken (by decide))
  obtain ⟨j,rfl⟩ := splitGas g 4
  obtain ⟨g,w,fuel'',run'',fw,z⟩ := calculate ((prior.reg _ (by decide)).trans oper)
    ((fv.reg _ (by decide)).trans left) right j
  have frame := prior.trans (fw.weaken (by decide))
  have range : -65536 ≤ result op a b ∧ result op a b ≤ 65535 := by
    have := a.le_toInt; have := a.toInt_lt; have := b.le_toInt; have := b.toInt_lt
    unfold result; split <;> omega
  obtain ⟨i,rfl⟩ := splitGas g 4
  obtain ⟨t,check,ft⟩ := test z ((frame.reg _ (by decide)).trans bias) range.1 range.2 i
  exact ⟨i,t,by omega,run.trans (run'.trans (run''.trans check)),frame.trans (ft.weaken (by decide)),
    (ft.reg _ (by decide)).trans z⟩

end GWBasic.Proofs.Interactive.Entry.Arithmetic
