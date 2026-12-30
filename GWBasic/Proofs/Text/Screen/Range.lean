import GWBasic.Proofs.Text.Control.Path
import GWBasic.Proofs.Interactive.Packed.Scalar

/-! The integer returned by checkValue uses a sign and a magnitude.
The next four instructions check that the mode is in 0 through 2. -/

namespace GWBasic.Proofs.Text.Screen.Cls

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

namespace Range

open Interactive.Entry (compared compared_ge compared_eq get_compared)
open Interactive.Entry.Packed (Holds signWord)
open Control.Path

verify_text L.clsMode_12 .. L.clsMode_24

def destination (z : Int16) : Int64 :=
  if 0 ≤ z.toInt ∧ z.toInt ≤ 2 then textpc%L.clsMode_28 else textpc%L.illegal

theorem steps {z : Int16} (val : Holds s (.integer z)) :
    ∃ n t, n ≤ 4 ∧ Frame s t [] ∧
      exec n textpc%L.clsMode_12 s = exec 0 (destination z) t := by
  have sg : (s.get .X23 == 0) = true ↔ ¬z < 0 := by
    rw [val.1]
    by_cases neg : z < 0 <;> simp [signWord, Spec.Value.negative, neg]
  let a := compared s .X23 0
  have eq : a.equal = true ↔ 0 ≤ z.toInt := by
    rw [show a = compared s .X23 0 from rfl,compared_eq,sg,Int16.lt_iff_toInt_lt]
    simp
  by_cases neg : 0 ≤ z.toInt
  · have hi : (compared a .X17 3).ge = true ↔ 2 < z.toInt := by
      rw [compared_ge,decide_eq_true_eq,get_compared,BitVec.le_def,val.2.2]
      change 3 ≤ z.toInt.natAbs ↔ 2 < z.toInt
      omega
    refine ⟨4,compared a .X17 3,by decide,Frame.refl.cmp.cmp,?_⟩
    rw [more (textstep%L.clsMode_12 _),more (textstep%L.clsMode_16 _),
      ite_eq_right (show ¬(!a.equal) = true by rw [eq.mpr neg];decide),
      more (textstep%L.clsMode_20 _),more (textstep%L.clsMode_24 _)]
    by_cases large : 2 < z.toInt
    · rw [ite_eq_left (hi.mpr large),destination,ite_eq_right (by omega)]
    · rw [ite_eq_right (mt hi.mp large),destination,ite_eq_left (by omega)]
  · refine ⟨2,a,by decide,Frame.refl.cmp,?_⟩
    rw [more (textstep%L.clsMode_12 _),more (textstep%L.clsMode_16 _),
      ite_eq_left (show (!a.equal) = true by simpa using mt eq.mp neg)]
    rw [destination,ite_eq_right (by simp [neg])]

end Range

end GWBasic.Proofs.Text.Screen.Cls
