import GWBasic.Proofs.Text.Expression.Binary.Power.Parts

/-! Verify every non-memory instruction surrounding the save, split and reload of a real exponent. -/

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


verify_text L.powerSave_12 .. L.powerSave_28
verify_text L.powerSplit .. L.largePower
verify_text L.powerSignCheck_4 .. L.powerSignCheck_16
verify_text L.powerIllegal_4 .. L.powerIllegal_4
verify_text L.powerBase_4 .. L.powerBase_4
verify_text L.powerBase_16 .. L.powerBase_28
verify_text L.powerOne_4 .. L.zeroPowerNegative_4
verify_text L.nonzeroBase .. L.nonzeroBase_20

abbrev partRegs : List XReg := [.X3,.X7,.X20]

structure Parts (s : CPU.State) (v : Magnitude) : Prop where
  count : (s.get .X7).toNat = clipped v
  bits : (s.get .X3).toNat = lowBits v
  exponent : (s.get .X14).toNat = v.e.toNat

theorem Parts.frame (h : Parts s v) (fr : Frame s t rs) (c : XReg.X7 ∉ rs := by decide)
    (b : XReg.X3 ∉ rs := by decide) (e : XReg.X14 ∉ rs := by decide) : Parts t v := by
  constructor
  · rw [fr.reg _ c,h.count]
  · rw [fr.reg _ b,h.bits]
  · rw [fr.reg _ e,h.exponent]

end GWBasic.Proofs.Text.Expression.Binary.Power
