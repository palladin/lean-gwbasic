import GWBasic.Proofs.Text.Expression.Binary.Power.Loops

/-! Describe the exponent split and prove why clipping at 2^32 preserves the low bit used for the sign. -/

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


def natural (v : Magnitude) := (v.m <<< (v.e-160).toNat) >>> (160-v.e).toNat
def clipped (v : Magnitude) := min (natural v) (2^32)
def lowBits (v : Magnitude) :=
  if v.e ≥ 160 then 0 else ((v.m <<< 32) >>> (160-v.e).toNat) % 2^32
def factorOf (v : Magnitude) : Spec.Power.Binary := ⟨v.m <<< 32,v.e-129⟩

theorem clip_le (v : Magnitude) : clipped v ≤ 2^32 := Nat.min_le_right ..

theorem bits_lt (v : Magnitude) : lowBits v < 2^32 := by
  unfold lowBits;split
  · decide
  exact Nat.mod_lt _ (by decide)

theorem bounds (ok : Storable .single v) (nz : v.m ≠ 0) :
    2^31 ≤ v.m ∧ v.m < 2^32 ∧ 0 < v.e ∧ v.e ≤ 255 := by
  rcases ok with rfl | ⟨norm,lo,hi⟩
  · exact False.elim (nz rfl)
  exact ⟨norm.1,norm.2,lo,hi⟩

theorem factorFit (ok : Storable .single v) (nz : v.m ≠ 0) : Fits 128 (factorOf v) := by
  obtain ⟨a,b,c,d⟩ := bounds ok nz
  have ml : 2^63 ≤ v.m <<< 32 := by rw [Nat.shiftLeft_eq];omega
  have mh : v.m <<< 32 < 2^64 := by rw [Nat.shiftLeft_eq];omega
  exact ⟨⟨ml,mh⟩,show -(128:Int) ≤ v.e-129 by omega,show v.e-129 < 128 by omega⟩

theorem large (ok : Storable .single v) (nz : v.m ≠ 0) (hi : 161 ≤ v.e) :
    clipped v = 2^32 ∧ lowBits v = 0 ∧ natural v % 2 = 0 := by
  obtain ⟨a,b,c,d⟩ := bounds ok nz
  have eq : natural v = 2 * (v.m <<< (v.e-161).toNat) := by
    rw [natural,show (160-v.e).toNat = 0 by omega, Nat.shiftRight_zero,
        show (v.e-160).toNat = (v.e-161).toNat + 1 by omega,Nat.shiftLeft_succ]
  have lt : 2^31 ≤ v.m <<< (v.e-161).toNat := by
    rw [Nat.shiftLeft_eq]
    exact Nat.le_trans a (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
  exact ⟨Nat.min_eq_right (by rw [eq];omega),ite_eq_left (by omega),by rw [eq];omega⟩

theorem ordinaryParts (ok : Storable .single v) (nz : v.m ≠ 0) (hi : v.e < 161) :
    clipped v = v.m >>> (160-v.e).toNat ∧
    lowBits v = ((v.m <<< 32) >>> (160-v.e).toNat) % 2^32 ∧ clipped v = natural v := by
  have b := (bounds ok nz).2.1
  have eq : natural v = v.m >>> (160-v.e).toNat := by
    rw [natural,show (v.e-160).toNat = 0 by omega,Nat.shiftLeft_zero]
  have lt : natural v ≤ 2^32 := by
    rw [eq,Nat.shiftRight_eq_div_pow]
    exact Nat.le_trans (Nat.div_le_self ..) (Nat.le_of_lt b)
  rw [clipped,Nat.min_eq_left lt,eq]
  refine ⟨rfl,?_,rfl⟩
  unfold lowBits
  split
  · rw [show (160-v.e).toNat = 0 by omega,Nat.shiftRight_zero,Nat.shiftLeft_eq];omega
  rfl

theorem parity (ok : Storable .single v) (nz : v.m ≠ 0) : clipped v % 2 = natural v % 2 := by
  by_cases hi : 161 ≤ v.e
  · obtain ⟨a,_,b⟩ := large ok nz hi
    rw [a,b]
  rw [(ordinaryParts ok nz (by omega)).2.2]

end GWBasic.Proofs.Text.Expression.Binary.Power
