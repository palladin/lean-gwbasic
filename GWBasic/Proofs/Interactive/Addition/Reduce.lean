import GWBasic.Proofs.Interactive.Addition.Integer
import GWBasic.Proofs.Interactive.Addition.Float

/-! Select the integer fast path or promote both operands. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Arithmetic

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (BinaryOp NumericType Value)
open Spec.MBF Spec.MBF.Add
open_packed

variable {s t : CPU.State} {p : Precision} {gas n : Nat} {neg : Bool} {x : Magnitude}

variable {a b : Int16} {op : BinaryOp} {l r : Value}

verify_pc L.sumTypes .. L.sumTypes_16
verify_pc L.sumIntFit_16 .. L.sumIntNegative_12

private theorem returnInt {z : Int} (fmt : s.get .X15 = 2)
    (value : s.get .X20 = .ofInt 64 z) (bias : s.get .X0 = 32768)
    (fit : inRange z) (lo : n+6 ≤ gas) :
    Done s (exec gas pc%L.sumIntFit_16 s) n (.integer z.toInt16,false) := by
  unfold inRange at fit
  have rep : z.toInt16.toInt = z := Int16.toInt_ofInt_of_le (by omega) (by omega)
  have sign : s.get .X0 ≤ s.get .X20 ↔ z < 0 := by
    rw [bias,value,BitVec.le_def,BitVec.toNat_ofInt]
    change 32768 ≤ _ ↔ _
    omega
  obtain ⟨j,rfl⟩ := splitGas gas 6
  scan_pc L.sumIntFit_16 .. L.sumIntFit_20
  rw [BitVec.shiftLeft_zero]
  by_cases neg : z < 0
  · rw [ite_eq_left (by simp [compared_ge,sign,neg])]
    scan_pc L.sumIntNegative .. L.sumIntNegative_12
    refine .ok (g := j) (by omega) ?_ ⟨?_,?_,?_⟩ rfl
    · keep_registers
    · simp [get_put,signWord,Value.negative,Int16.lt_iff_toInt_lt,rep,neg]
    · simp [get_put,get_compared,fmt]
    · simp [get_put,get_compared,rep,value,BitVec.toNat_neg,BitVec.toNat_ofInt]; omega
  rw [ite_eq_right (by simp [compared_ge,sign,neg])]
  scan_pc L.sumIntFit_24 .. L.sumIntFit_32
  refine .ok (g := j+1) (by omega) ?_ ⟨?_,?_,?_⟩ rfl
  · keep_registers
  · simp [get_put,signWord,Value.negative,Int16.lt_iff_toInt_lt,rep,neg]
  · simp [get_put,get_compared,fmt]
  · simp [get_put,get_compared,rep,value,BitVec.toNat_ofInt]; omega

private theorem useInt (left : Holds s (.integer a)) (right : Other s (.integer b))
    (oper : s.get .X8 = opWord op) (bias : s.get .X0 = 32768)
    (lo : n+1773 ≤ gas) :
    Done s (exec gas pc%L.sumInt s) n (Value.binary op (.integer a) (.integer b)) := by
  obtain ⟨j,rfl⟩ := splitGas gas 20
  obtain ⟨g,t,fuel,run,fr,z⟩ := intRun left right oper bias j
  rw [run,Value.binary]
  by_cases fit : inRange (op.integer a b)
  · rw [ite_eq_left fit,ite_eq_left (by simpa only [inRange] using fit)]
    exact (returnInt (gas := g) (n := n) ((fr.reg _ (by decide)).trans left.2.1) z
      ((fr.reg _ (by decide)).trans bias) fit (by omega)).before fr
  rw [ite_eq_right fit,ite_eq_right (by simpa only [inRange] using fit)]
  exact (floatRun (gas := g) (n := n) (left.frame fr) (right.frame fr)
    ((fr.reg _ (by decide)).trans oper) (by omega)).before fr

private theorem bothInt (left : Holds s (.integer a)) (right : Other s (.integer b))
    (oper : s.get .X8 = opWord op) (lo : n+1774 ≤ gas) :
    Done s (exec gas pc%L.sumTypes_16 s) n (Value.binary op (.integer a) (.integer b)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 1
  rw [more (step%L.sumTypes_16 _)]
  have fr : Frame s (s.put .X0 32768) [.X0] := Frame.refl.put (by decide)
  exact (useInt (n := n) (gas := k) (left.frame fr) (right.frame fr)
    ((fr.reg _ (by decide)).trans oper) (by simp [get_put]) (by omega)).before fr

private theorem integer (k : NumericType) : width k = 2#64 ↔ k = .integer := by cases k <;> decide

theorem reduce (left : Holds s l) (right : Other s r) (oper : s.get .X8 = opWord op)
    (lo : n+1778 ≤ gas) :
    Done s (exec gas pc%L.sumTypes s) n (Value.binary op l r) := by
  have fallback {g t} (fr : Frame s t []) (different : l.kind ≠ .integer ∨ r.kind ≠ .integer)
      (enough : n+1753 ≤ g) : Done s (exec g pc%L.sumFloat t) n (Value.binary op l r) := by
    have answer : Value.binary op l r = floating op (precision l.kind r.kind) l r := by
      cases l <;> cases r <;> first | rfl | simp [Value.kind] at different
    rw [answer]
    exact (floatRun (left.frame fr) (right.frame fr) ((fr.reg _ (by decide)).trans oper) enough).before fr
  obtain ⟨k,rfl⟩ := splitGas gas 4
  scan_pc L.sumTypes .. L.sumTypes_4
  by_cases a : l.kind = .integer
  · rw [ite_eq_right (by simp [compared_eq,left.width_eq,integer,a])]
    scan_pc L.sumTypes_8 .. L.sumTypes_12
    by_cases b : r.kind = .integer
    · rw [ite_eq_right (by simp [compared_eq,get_compared,right.code,integer,b])]
      have fr : Frame s (compared (compared s .X15 2) .X5 2) [] := Frame.refl.cmp.cmp
      cases l <;> cases r <;> try contradiction
      exact (bothInt (n := n) (gas := k) (left.frame fr) (right.frame fr) oper (by omega)).before fr
    rw [ite_eq_left (by simp [compared_eq,get_compared,right.code,integer,b])]
    exact fallback Frame.refl.cmp.cmp (.inr b) (by omega)
  rw [ite_eq_left (by simp [compared_eq,left.width_eq,integer,a])]
  exact fallback Frame.refl.cmp (.inl a) (by omega)

end Arithmetic
end_images

end GWBasic.Proofs.Interactive.Entry
