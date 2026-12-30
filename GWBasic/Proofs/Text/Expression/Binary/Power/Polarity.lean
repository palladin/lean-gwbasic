import GWBasic.Proofs.Text.Expression.Binary.Power.SitesConvert
import GWBasic.Proofs.Text.Expression.Binary.Power.Real

/-! The saved sign of a floating exponent agrees with the sign after narrowing, including zero and saturation. -/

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


open Interactive.Entry.Packed (storable_unpack)
open Interactive.Entry.Conversion (cut cut_valid single_pack sign_zero)

theorem polarity (flt : y.kind ≠ .integer) (coerced : outcome (y.coerceTo .single) = some x) :
    x.negative = y.negative := by
  cases y with
  | integer => exact False.elim (flt rfl)
  | single f =>
    change some (Value.single f) = some x at coerced
    cases coerced
    rfl
  | double f =>
    let z := cut (Spec.MBF.unpack .double f.bits.toNat)
    let w := z.rounded .single true
    let neg := (Value.double f).negative
    have eq : (Value.double f).convert .single =
        if w.e > 255 then none else some (Spec.MBF.pack .single neg w) := rfl
    rw [Value.coerceTo,eq] at coerced
    by_cases bound : w.e > 255
    · rw [ite_eq_left bound] at coerced
      change some (Spec.MBF.largest .single neg) = some x at coerced
      cases coerced
      change (Spec.MBF.largest .single neg).negative = neg
      cases neg <;> rfl
    rw [ite_eq_right bound] at coerced
    change some (Spec.MBF.pack .single neg w) = some x at coerced
    cases coerced
    change (Spec.MBF.pack .single neg w).negative = neg
    rcases storable_unpack .double f.bits.toNat f.bits.toNat_lt with zero | ⟨norm,lo,hi⟩
    · have off : neg = false := sign_zero (by rw [zero])
      have zz : w = ⟨0,0⟩ := by unfold w z;rw [zero];rfl
      rw [zz,off];rfl
    have ok : Entry.Packed.Normal .single z.m := by
      change Entry.Packed.Normal .single ((Spec.MBF.unpack .double f.bits.toNat).m / 2^32)
      simp [Entry.Packed.Normal,Spec.MBF.Precision.width] at norm ⊢
      omega
    obtain ⟨good,pos,_⟩ := Entry.Packed.Rounding.rounded_normal (x := z) ok true
    have up : w.e ≤ 255 := by omega
    have positive : 0 < w.e := Int.lt_of_lt_of_le lo pos
    have align : w.m % 256 = 0 := by
      unfold w
      rw [Entry.Packed.Rounding.rounded_spec]
      cases Entry.Packed.Rounding.up true z.m <;> simp [Entry.Packed.Normal,Spec.MBF.Precision.width] at ok ⊢ <;> split <;> simp <;> omega
    exact (single_pack (x := w) good positive up align neg).1

end GWBasic.Proofs.Text.Expression.Binary.Power
