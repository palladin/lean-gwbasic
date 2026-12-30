import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Square

/-! A negative integer power uses the ordinary MBF digit-division routine with numerator one. -/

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


open Entry.Scan.Extended.Arithmetic (result)
open Spec.MBF (divideDigits)

def inverse (y : Value) :=
  if (magnitude y).m = 0 then Spec.divZero .single false else
  result (Spec.MBF.finish .single y.negative (Spec.MBF.divide .single ⟨2^31,129⟩ (magnitude y)))

theorem inverseSpec (single : y.kind = .single) :
    Spec.applyOp .divide (.integer 1) y = inverse y := by
  cases y with
  | integer | double => contradiction
  | single f =>
    let v := Value.single f
    change (if (magnitude v).m == 0 then Spec.divZero .single false else
      let (z,w) := Spec.MBF.finish .single (false != v.negative)
        (Spec.MBF.divide .single ⟨2^31,129⟩ (magnitude v))
      if w then .overflow (.ok z) else .ok z) = inverse v
    simp only [inverse,beq_iff_eq,Bool.false_bne]
    split
    · rfl
    unfold result
    generalize Spec.MBF.finish _ _ _ = p
    cases p;rfl

theorem quotient (tag : s.get .X15 = 4) (sign : s.get .X23 = signWord y.negative)
    (expo : s.get .X14 = 258 - BitVec.ofInt 64 (magnitude y).e)
    (num : (s.get .X16).toNat = 2^31) (den : (s.get .X17).toNat = (magnitude y).m)
    (single : y.kind = .single) (nz : (magnitude y).m ≠ 0) (enough : need+599 ≤ gas) :
    Outcome s (scanRun gas textpc%L.divideStart s) need (inverse y) := by
  obtain ⟨a,b,c,d⟩ := bounds (singleValid single) nz
  have pos : 0 < 129 - (magnitude y).e + 129 := by omega
  have e : s.get .X14 = BitVec.ofInt 64 (129 - (magnitude y).e + 129) := by
    rw [expo,show 129 - (magnitude y).e + 129 = 258 - (magnitude y).e by omega,
      Int.sub_eq_add_neg,BitVec.ofInt_add,BitVec.ofInt_neg,BitVec.sub_eq_add_neg]
    rfl
  have done := Entry.Scan.Extended.Arithmetic.Divide.quotient (p := .single)
    (x := ⟨2^31,129⟩) (y := magnitude y) tag sign e num den ⟨by decide,by decide⟩ ⟨a,b⟩ pos (by omega) enough
  rw [inverse,ite_eq_right nz,Spec.MBF.divide]
  dsimp only
  rw [ite_eq_right (by simp;omega)]
  exact done.outcome

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
