import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Guard

/-! Relate the significand test and possible extra left shift to MBF normalization, including the exponent-129 underflow case. -/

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


theorem bit31 {x : Word} (hi : x.toNat < 2^32) :
    (x &&& 2147483648 == 0) = true ↔ x.toNat < 2^31 := by
  rw [beq_iff_eq,←BitVec.toNat_inj,BitVec.toNat_and]
  change x.toNat &&& 2^31 = 0 ↔ _
  rw [Nat.eq_iff_testBit_eq]
  simp only [Nat.testBit_and,Nat.testBit_two_pow,Nat.zero_testBit]
  simp
  have flag : (x.toNat.testBit 31 = true) ↔ 2^31 ≤ x.toNat := by
    rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq];omega
  constructor
  · intro no
    have := mt flag.mpr (fun p => no 31 p rfl)
    omega
  · rintro low i test rfl
    have := flag.mp test
    omega

inductive Prepared : Int64 → CPU.State → Magnitude → Prop where
  | empty {cpu} : Prepared textpc%L.emptyProduct cpu ⟨0,0⟩
  | ready {cpu : CPU.State} {k delta : Nat} (norm : Entry.Packed.Normal .single k) (lo : 0 < delta)
      (hi : delta ≤ 382) (mag : (cpu.get .X17).toNat = k) (expo : (cpu.get .X14).toNat = delta) :
      Prepared textpc%L.roundedGuard cpu ⟨guardBits k,delta⟩

abbrev temp : List XReg := [.X14,.X17]

theorem normalizeHigh (expo : (s.get .X14).toNat = e) (man : (s.get .X17).toNat = num)
    (lo : 129 ≤ e) (hi : e ≤ 510) (low : 2^30 ≤ num) (upper : num < 2^32) :
    ∃ ep t, Frame s t temp ∧ Path 6 textpc%L.roundedProduct_16 s ep t ∧
      Prepared ep t (Spec.MBF.Product.normalize .single e num) := by
  have p := steps% L.roundedProduct_16 .. L.roundedProduct_24 from s
  have test := bit31 (x := s.get .X17) (by rw [man];exact upper)
  simp only [tested_eq,get_put,reduceCtorEq,ite_false,Bool.not_eq_true',Bool.eq_false_iff,
    ne_eq,test,man] at p
  unfold Spec.MBF.Product.normalize
  rw [ite_eq_right (by change ¬ (num = 0 ∨ e < 129);omega)]
  rw [show Spec.MBF.Precision.single.width+7 = 31 by rfl]
  by_cases small : num < 2^31
  · rw [ite_eq_left small]
    rw [ite_eq_right (fun k => k small)] at p
    have q := extendStep (extendStep (extendStep p (textstep%L.roundedProduct_28 _)) (textstep%L.roundedProduct_32 _)) (textstep%L.roundedProduct_36 _)
    have diff : ((s.get .X14-128)-1).toNat = e-129 := by
      simp only [BitVec.toNat_sub,expo,show (1:Word).toNat = 1 from rfl,show (128:Word).toNat = 128 from rfl];omega
    have z : ((s.get .X14 - 128 - 1 == 0) = true) ↔ e<130 := by
      rw [beq_iff_eq,←BitVec.toNat_inj,diff,show (0:Word).toNat = 0 from rfl];omega
    simp only [get_put,get_tested,reduceCtorEq,ite_false,ite_true,z] at q
    split
    · rename_i under
      rw [ite_eq_left under] at q
      refine ⟨_,_,?_,q,.empty⟩
      keep_registers
    · rename_i normal
      rw [ite_eq_right normal] at q
      rw [show (e:Int) - 129 = ((e-129:Nat):Int) by omega]
      refine ⟨_,_,?_,q,.ready ?_ (by omega) (by omega) ?_ ?_⟩
      · keep_registers
      · change 2^31 ≤ num*2 ∧ num*2 < 2^32;omega
      · simp only [get_put,get_tested,reduceCtorEq,ite_false,ite_true,BitVec.toNat_shiftLeft,man,Nat.shiftLeft_eq]
        omega
      · simp only [get_put,ite_true,diff]
  rw [ite_eq_right small]
  rw [ite_eq_left small] at p
  rw [show (e:Int) - 128 = ((e-128:Nat):Int) by omega]
  refine ⟨_,_,?_,p.extend (by decide),.ready ?_ (by omega) (by omega) ?_ ?_⟩
  · keep_registers
  · exact ⟨by change 2^31 ≤ num;omega,upper⟩
  · simp [get_tested,get_put,man]
  · simp [get_tested,get_put,BitVec.toNat_sub,expo];omega

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
