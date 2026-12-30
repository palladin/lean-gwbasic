import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Multiply

/-! The fixed-width loop starts with 16 exponent bits followed by one stop bit. Leading zero squares leave the seed unchanged. -/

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


def seed := Value.fromInteger .single 1

def bitsOf (power : Int) (i : Nat) : Word :=
  Fraction.word power.natAbs i ||| ((1:Word) <<< (63-i))

theorem nextBits (power : Int) (le : i < 16) :
    bitsOf power (i+1) <<< (1:Nat) = bitsOf power i := by
  rw [bitsOf,bitsOf,Fraction.word,Fraction.word,BitVec.shiftLeft_or_distrib,
    ← BitVec.shiftLeft_add,← BitVec.shiftLeft_add,show 64-(i+1)+1 = 64-i by omega,
    show 63-(i+1)+1 = 63-i by omega]

theorem continues (power : Int) (le : i ≤ 16) : bitsOf power i ≠ 0 := by
  intro eq
  have bit := congrArg (fun x : Word => x.getLsbD (63-i)) eq
  simp [bitsOf,show 63-i < 64 by omega] at bit

theorem done (power : Int) : bitsOf power 0 <<< (1:Nat) = 0 := by
  rw [bitsOf,Fraction.final];rfl

theorem highBit (power : Int) (le : i < 16) :
    (bitsOf power (i+1)).toInt < (0:Word).toInt ↔ power.natAbs.testBit i = true := by
  rw [←Fraction.sign power.natAbs i (by omega),show (0:Word).toInt = 0 from rfl,
    ←decide_eq_true_eq (p := (bitsOf power (i+1)).toInt < 0),
    ←decide_eq_true_eq (p := (Fraction.word power.natAbs (i+1)).toInt < 0),
    ←BitVec.msb_eq_toInt,←BitVec.msb_eq_toInt,bitsOf,BitVec.msb_or]
  have z : ((1:Word) <<< (63-(i+1))).msb = false := by
    rw [BitVec.msb_shiftLeft]
    simp [BitVec.getMsbD];omega
  rw [z,Bool.or_false]

theorem seedProduct : Value.binary .times seed seed = (seed,false) := by decide +kernel

theorem padded (x : Value) (power : Int) (le : power.natAbs.log2+1 ≤ i) :
    integer.go x power i seed = integer x power := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases small : i < power.natAbs.log2+1
    · rw [show i+1 = power.natAbs.log2+1 by omega];rfl
    have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := power.natAbs))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show power.natAbs.log2+1 ≤ i by omega)))
    rw [integer.go,seedProduct,z]
    exact ih (by omega)

theorem width16 (l : Int16) : l.toInt.natAbs.log2+1 ≤ 16 := by
  by_cases z : l.toInt.natAbs = 0
  · rw [z];decide
  have lo := l.le_toInt
  have hi := l.toInt_lt
  exact Nat.succ_le_of_lt ((Nat.log2_lt z).mpr (by omega))

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
