import GWBasic.Proofs.Text.Expression.Binary.Power.Sites

/-! For shifts below 64 use the two variable shifts and the 32-bit move. Larger shifts give two zero fields. -/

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


theorem shifted (ok : Storable .single v) (nz : v.m ≠ 0) (hi : v.e < 161)
    (mant : (s.get .X17).toNat = v.m) (expo : (s.get .X14).toNat = v.e.toNat)
    (shift : (s.get .X20).toNat = (160-v.e).toNat) (lt : (160-v.e).toNat < 64) :
    ∃ t, Frame s t partRegs ∧ Parts t v ∧ Path 5 textpc%L.powerSplit_36 s textpc%L.powerSignCheck t := by
  obtain ⟨cnt,bits,_⟩ := ordinaryParts ok nz hi
  have bound := (bounds ok nz).2.1
  have wide : v.m <<< 32 < 2^64 := by rw [Nat.shiftLeft_eq];omega
  have path := steps% L.powerSplit_36 .. L.powerSplit_52 from s
  refine ⟨_,?_,⟨?_,?_,?_⟩,path⟩
  · keep_registers
  · simp only [get_put,ite_true,reduceCtorEq,ite_false,BitVec.toNat_ushiftRight,
      mant,shift,Nat.mod_eq_of_lt lt,cnt]
  · simp only [get_put,ite_true,reduceCtorEq,ite_false,BitVec.take,BitVec.zeroExtend,
      BitVec.toNat_ushiftRight,BitVec.toNat_shiftLeft,BitVec.toNat_setWidth,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,
      mant,shift,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt wide,bits]
    omega
  · simp [get_put,expo]

theorem tiny (ok : Storable .single v) (nz : v.m ≠ 0) (hi : v.e < 161)
    (big : 64 ≤ (160-v.e).toNat) : clipped v = 0 ∧ lowBits v = 0 := by
  obtain ⟨cnt,bits,_⟩ := ordinaryParts ok nz hi
  have bound := (bounds ok nz).2.1
  have wide : v.m <<< 32 < 2^64 := by rw [Nat.shiftLeft_eq];omega
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) big
  rw [cnt,bits,Nat.shiftRight_eq_zero _ _ (by omega),Nat.shiftRight_eq_zero _ _ (by omega)]
  exact ⟨rfl,rfl⟩

end GWBasic.Proofs.Text.Expression.Binary.Power
