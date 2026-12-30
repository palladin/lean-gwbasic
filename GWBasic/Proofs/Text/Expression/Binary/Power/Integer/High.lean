import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Normalize

/-! Extract the upper half of the 64-bit product and check the cutoff before normalization. -/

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


theorem prepare (expo : (s.get .X14).toNat = e) (man : (s.get .X17).toNat / 2^32 = num)
    (hi : e ≤ 510) (bounds : num = 0 ∨ 2^30 ≤ num ∧ num < 2^32) :
    ∃ ep t, Frame s t temp ∧ Path 10 textpc%L.roundedProduct s ep t ∧
      Prepared ep t (Spec.MBF.Product.normalize .single e num) := by
  have p := steps% L.roundedProduct .. L.roundedProduct_4 from s
  have value : (s.get .X17 >>> (32:Nat)).toNat = num := by
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,man]
  have z : ((s.get .X17 >>> (32:Nat)) == 0) = true ↔ num = 0 := by
    rw [beq_iff_eq,←BitVec.toNat_inj,value];rfl
  simp only [get_put,ite_true,z] at p
  rcases bounds with zero | ⟨low,upper⟩
  · rw [ite_eq_left zero] at p
    rw [Spec.MBF.Product.normalize,ite_eq_left (.inl zero)]
    refine ⟨_,_,?_,p.extend (by decide),.empty⟩
    keep_registers
  rw [ite_eq_right (by omega : num ≠ 0)] at p
  have q := extendStep (extendStep p (textstep%L.roundedProduct_8 _)) (textstep%L.roundedProduct_12 _)
  have cond : ¬ (129:Word) ≤ s.get .X14 ↔ e<129 := by
    rw [BitVec.le_def,expo,show (129:Word).toNat = 129 from rfl];omega
  simp only [compared_ge,get_put,reduceCtorEq,ite_false,Bool.not_eq_true',decide_eq_false_iff_not,cond] at q
  by_cases small : e < 129
  · rw [ite_eq_left small] at q
    rw [Spec.MBF.Product.normalize,ite_eq_left (.inr small)]
    refine ⟨_,_,?_,q.extend (by decide),.empty⟩
    keep_registers
  rw [ite_eq_right small] at q
  let t := compared (s.put .X17 (s.get .X17 >>> (32:Nat))) .X14 129
  have f : Frame s t temp := by unfold t;keep_registers
  obtain ⟨ep,u,fr,last,out⟩ := normalizeHigh (s := t) (e := e) (num := num)
    (by simp [t,get_put,get_compared,expo]) (by simp [t,get_put,get_compared,value]) (by omega) hi low upper
  have path := q.add last
  exact ⟨_,_,f.trans fr,path,out⟩

theorem prepared (h : At n pc s m) (entry : Prepared pc s v) (tag : s.get .X15 = 4)
    (sign : s.get .X23 = signWord neg) (link : CPU.returnPC s .X30 = dst)
    (valid : addressOK ImageIndex.codeSize dst) (enough : need+39 ≤ gas) :
    Times n need gas pc dst s m neg (Spec.MBF.finish .single neg v) := by
  cases entry with
  | empty => exact empty h tag link (by omega)
  | @ready z k d norm lo hi mant expo =>
    have number : Number .single ⟨k,d⟩ s := by
      refine ⟨tag,?_,mant⟩
      rw [←BitVec.toNat_inj,expo]
      change d = (BitVec.ofInt 64 d).toNat
      rw [BitVec.ofInt_natCast,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have ok := guard (v := ⟨k,d⟩) (need := need) (gas := gas) h number norm
      (by change 0 < (d:Int);omega) (by change (d:Int) ≤ 382;omega) sign link valid enough
    dsimp only at ok
    exact ok

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
