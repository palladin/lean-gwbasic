import GWBasic.Proofs.Text.Expression.Binary.Logic.Bits

/-! Recover the sign and magnitude representation at logicalSign, including the endpoint −32768. -/

namespace GWBasic.Proofs.Text.Expression

namespace Binary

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

namespace Logic

open Interactive.Entry.Packed (Holds signWord width)
open Interactive.Entry.Scan.Extended.Arithmetic.IntDivision (negative)
variable {l r' : Int16} {isAnd : Bool} {v z : Word}


open Interactive.Entry.Packed (signWord)

theorem signedBounds (l : Int16) :
    (bits l < 32768 ∧ (bits l).toNat = l.toInt.natAbs ∧ negative l = false) ∨
    (32768 ≤ bits l ∧ (0-bits l).toNat = l.toInt.natAbs ∧ negative l = true) := by
  have hi := l.toInt_lt
  have lo : -32768 ≤ l.toInt := l.le_toInt
  by_cases neg : l.toInt < 0
  · right
    have mag : l.toInt.natAbs ≤ 32768 := by omega
    have eq : bits l = 0 - BitVec.ofNat 64 l.toInt.natAbs := by
      unfold bits
      conv => lhs;rw [show l.toInt = -(l.toInt.natAbs : Int) by omega]
      simp [BitVec.ofInt_neg]
    refine ⟨?_,?_,(sign _).mpr neg⟩
    · rw [eq,BitVec.le_def,BitVec.toNat_sub,BitVec.toNat_ofNat]
      change 32768 ≤ (2^64- (l.toInt.natAbs % 2^64) + 0) % 2^64
      omega
    · rw [eq];simp;omega
  · left
    have eq : bits l = BitVec.ofNat 64 l.toInt.natAbs := by
      unfold bits
      conv => lhs;rw [show l.toInt = (l.toInt.natAbs : Int) by omega]
      simp
    rw [eq,BitVec.lt_def,BitVec.toNat_ofNat]
    have sg := mt (sign l).mp neg
    exact ⟨by change _ < 32768;omega,by omega,Bool.eq_false_iff.mpr sg⟩

end Logic

end Binary

end GWBasic.Proofs.Text.Expression
