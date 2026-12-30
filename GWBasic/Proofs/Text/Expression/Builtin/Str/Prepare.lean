import GWBasic.Proofs.Text.Expression.Builtin.Str.Convert

/-! Dispatch by argument width, calling convert only for signed integer operands. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Str

open Spec (Value)
open Spec.MBF
open Interactive.Entry.Packed (Normal)
open Interactive.Entry.Display (Width digits16)

variable {n k j : Nat} {x : Magnitude} {z : Int16}

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq Scratch encoded)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At Kept)
variable {s t : CPU.State} {pc dst : Int64} {gas cost : Nat} {m u : MachineState} {rs : List XReg}
  {d e : MachineData} {v : Value} {bs : List UInt8} {b : UInt8}


theorem prepare (h : At n textpc%L.numberString s m) (val : Holds s v) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Frame s t changes ∧ At n textpc%L.stringDigits t u ∧
      Prepared t v ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+357) (.running none m) = Console.cycle .terminal g (.running none u) := by
  have path := steps% L.numberString .. L.numberString_4 from s
  have ok : s.get .X15 ≠ 1#64 := by rw [val.width_eq];cases v <;> simp only [Value.kind] <;> decide
  rw [ite_eq_right (by rw [compared_eq,beq_iff_eq];exact ok)] at path
  have part := extendStep (extendStep (extendStep path (textstep%L.numberString_8 _))
    (textstep%L.numberString_12 _)) (textstep%L.numberString_16 _)
  let a := compared ((compared s .X15 1).put .X8 4) .X15 2
  have fa : Frame s a [.X8] := (Frame.refl.cmp.put (by decide)).cmp
  by_cases int : v.kind = .integer
  · have eq : s.get .X15 = 2 := by rw [val.width_eq,int];rfl
    rw [ite_eq_right (by simp [compared_eq,get_put,get_compared,eq])] at part
    have enter := extendStep part (textstep%L.numberString_20 _)
    let q := a.put .X30 (textpc%L.stringDigits).toUInt64.toBitVec
    have fq : Frame s q [.X30,.X8] := (fa.weaken (by decide)).put (by decide)
    obtain ⟨l,u,bound,start,old,run⟩ := h.walk enter (gas+351)
    obtain ⟨j,rfl⟩ := splitGas l 351
    cases v with
    | single | double => cases int
    | integer z =>
      obtain ⟨g,t,w,le,fr,last,result,k,x⟩ := convert start (val.frame fq)
        (by simp [get_put,get_compared]) (by unfold CPU.returnPC;simp [get_put];rfl) j
      exact ⟨g,t,w,by omega,(fq.weaken (by decide)).trans fr,last,result,old.trans k,run.trans x⟩
  · have eq : s.get .X15 ≠ 2#64 := by rw [val.width_eq];cases v <;> first | cases (int rfl) | (simp only [Value.kind];decide)
    rw [ite_eq_left (by simp [compared_eq,get_put,get_compared,eq])] at part
    obtain ⟨g,u,le,last,k,x⟩ := h.walk part (gas+352)
    exact ⟨g,a,u,by omega,fa.weaken (by decide),last,⟨v,val.frame fa,int,rfl,rfl⟩,k,x⟩

end GWBasic.Proofs.Text.Expression.Builtin.Str
