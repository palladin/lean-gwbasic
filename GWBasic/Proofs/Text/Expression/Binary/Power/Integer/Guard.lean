import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Rounded

/-! The guard nibble 9 is treated as an exact half before ties-to-even rounding. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Active Correction)
open Interactive.Entry (Frame located get_put splitGas compared compared_eq compared_ge get_compared)
open Kraken.AArch64 (MachineData MachineState XReg)
open Control.Path (exec)
open Control.Path renaming more → silent
open Temps (At Count Kept)
open Spec (Datum Op Relation Code Value)
open Spec.Expression (Infix)
open Spec.Session (perform)

variable {s t : CPU.State} {m u : MachineState} {d e : MachineData} {pc dst : Int64}
  {a n i j gas need : Nat} {b : UInt8} {x y : Value} {op : Infix} {left right : Datum}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {rel : Relation}


open Spec (Evaluation)
open Spec.MBF (magnitude)
open Calls (Slot Space)
open Spec.Power
open Interactive.Entry.Packed (Number Holds signWord Storable)
open Interactive.Entry (widthCode)
open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic (Outcome regs)
variable {p count bits : Nat} {base acc : Spec.Power.Binary} {rs : List XReg}
variable {ans : Evaluation Value} {neg : Bool} {cost : Nat}
open Spec.MBF (Magnitude)
variable {v : Magnitude}
open Interactive.Entry.Scan.Extended.Conversion (Site)
open Interactive.Entry.Scan.Extended.Conversion renaming callRegs → convScratch
open Interactive.Entry.Arithmetic (Other)

namespace Integer

open Spec.MBF.Product (guardBits normalize multiply)
open Entry.Arithmetic.Multiply (guardNormal)
open Entry (compared_lt get_tested tested_eq)

variable {ep : Int64} {z : Value} {pair : Value × Bool} {num e : Nat} {power : Int}


theorem guard (h : At n textpc%L.roundedGuard s m) (num : Number .single v s)
    (norm : Entry.Packed.Normal .single v.m) (pos : 0 < v.e) (hi : v.e ≤ 382)
    (sign : s.get .X23 = signWord neg) (link : CPU.returnPC s .X30 = dst)
    (valid : addressOK ImageIndex.codeSize dst) (enough : need+39 ≤ gas) :
    Times n need gas textpc%L.roundedGuard dst s m neg
      (Spec.MBF.finish .single neg ⟨guardBits v.m,v.e⟩) := by
  have p := steps% L.roundedGuard .. L.roundedGuard_12 from s
  have cond : ((s.get .X17 >>> (4:Nat) &&& 15) == 9) = true ↔ v.m/16%16 = 9 := by
    rw [beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_and,BitVec.toNat_ushiftRight,
      num.mantissa,Nat.shiftRight_eq_div_pow]
    change v.m/16 &&& (2^4-1) = 9 ↔ _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  simp only [compared_eq,get_put,ite_true,reduceCtorEq,ite_false,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,cond] at p
  have range := (s.get .X17).isLt
  rw [num.mantissa] at range
  suffices ∃ t, Frame s t [.X0,.X17] ∧ (t.get .X17).toNat = guardBits v.m ∧
      Path 6 textpc%L.roundedGuard s textpc%L.roundedFinish_4 t by
    obtain ⟨t,fr,man,path⟩ := this
    obtain ⟨i,rfl⟩ := splitGas gas 6
    obtain ⟨g,u,le,hu,k,eq⟩ := h.walk path i
    have val : Number .single ⟨guardBits v.m,v.e⟩ t :=
      ⟨(fr.reg _ (by decide)).trans num.code,(fr.reg _ (by decide)).trans num.exponent,man⟩
    exact (rounded hu val ((fr.reg _ (by decide)).trans sign) (guardNormal norm) pos hi
      (by rw [CPU.returnPC,fr.reg _ (by decide)];exact link) valid (need := need) (gas := g) (by omega)).before
        h fr k eq
  by_cases nine : v.m / 16 % 16 = 9
  · rw [ite_eq_right (fun k => k nine)] at p
    have q := extendStep (extendStep p (textstep%L.roundedGuard_16 _)) (textstep%L.roundedFinish _)
    refine ⟨_,?_,?_,q⟩
    · keep_registers
    simp [get_put,get_compared,guardBits,BitVec.toNat_shiftLeft,BitVec.toNat_sub,
      BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow,num.mantissa,nine]
    omega
  rw [ite_eq_left nine] at p
  have q := extendStep p (textstep%L.roundedFinish _)
  refine ⟨_,?_,?_,q.extend (by decide)⟩
  · keep_registers
  simp [get_put,get_compared,guardBits,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow,num.mantissa,nine]
  omega

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
