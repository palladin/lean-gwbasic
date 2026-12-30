import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Bits

/-! Registers that survive every square, including the original single and the signs of both operands. -/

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


def signs (power : Int) (neg : Bool) : Word :=
  signWord (decide (power < 0)) ||| (signWord neg <<< (1:Nat))

theorem baseSign (power : Int) (neg : Bool) :
    signs power neg >>> (1:Nat) = signWord neg := by
  unfold signs
  cases decide (power < 0) <;> cases neg <;> rfl

theorem exponentSign (power : Int) (neg : Bool) :
    signs power neg &&& 1 = signWord (decide (power < 0)) := by
  unfold signs
  cases decide (power < 0) <;> cases neg <;> rfl

structure State (s : CPU.State) (x : Value) (power : Int) (i : Nat) : Prop where
  single : x.kind = .single
  mant : (s.get .X7).toNat = (magnitude x).m
  expo : s.get .X5 = BitVec.ofInt 64 (magnitude x).e
  both : s.get .X3 = signs power x.negative
  bits : s.get .X16 = bitsOf power i
  width : s.get .X15 = 4

theorem State.keep (h : State s x power i) (fr : Frame s t rs) (sub : rs ⊆ changed := by decide) :
    State t x power i := by
  have f := fr.weaken sub
  exact ⟨h.single,by rw [f.reg _ (by decide),h.mant],(f.reg _ (by decide)).trans h.expo,
    (f.reg _ (by decide)).trans h.both,(f.reg _ (by decide)).trans h.bits,(f.reg _ (by decide)).trans h.width⟩

theorem enter (single : x.kind = .single) (val : Holds s x) {l : Int16} (exp : Other s (.integer l)) :
    ∃ t, Frame s t regs ∧ State t x l.toInt 16 ∧ Number .single (magnitude seed) t ∧
      Path 8 textpc%L.integerPower s textpc%L.integerBit t := by
  have p := steps% L.integerPower .. L.integerPower_28 from s
  obtain ⟨num,_⟩ := Entry.Scan.Extended.Arithmetic.number (p := .single) val single
  have sg : s.get .X3 = signWord (decide (l.toInt < 0)) := by
    simp [exp.sign,Value.negative,Int16.lt_iff_toInt_lt]
  have mag : s.get .X16 = .ofNat 64 l.toInt.natAbs := by
    rw [show l.toInt.natAbs = (s.get .X16).toNat from exp.man.symm,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨_,?_,⟨single,?_,?_,?_,?_,?_⟩,?_,p⟩
  · keep_registers
  · simp [get_put,num.mantissa]
  · simp [get_put,num.exponent]
  · simp [get_put,sg,val.1,signs]
  · simp [get_put,mag,bitsOf,Fraction.word]
  · simp [get_put];exact num.code
  exact ⟨by simp [get_put];exact num.code,by simp [get_put];rfl,by simp [get_put];rfl⟩

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
