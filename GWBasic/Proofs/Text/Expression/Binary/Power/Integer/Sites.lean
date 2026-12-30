import GWBasic.Proofs.Text.Expression.Binary.Power.Floating
import GWBasic.Proofs.Interactive.Division.Float

/-! Verify the integer-power code and its return through the temporary link in X8. -/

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


verify_text L.exponentiate .. L.exponentiate_24
verify_text L.integerPower .. L.roundedFinish_16
verify_text L.emptyProduct .. L.integerReady_24

theorem returnLink (h : At n textpc%L.roundedFinish_20 s m) (ret : CPU.returnPC s .X8 = dst)
    (gas : Nat) (valid : addressOK ImageIndex.codeSize dst) :
    ∃ u, At n dst s u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have act : Machine.cpu ImageIndex.code.labels ⟨m.data,textpc%L.roundedFinish_20⟩
      (ImageIndex.opcode textpc%L.roundedFinish_20) = .ok ⟨m.data,dst⟩ := by
    change @Except.ok String MachineState ⟨m.data,Int64.ofInt ((CPU.val m.data .X8).take 64).signed⟩ = _
    have vars : CPU.val m.data = s.get := h.rep.state.data.values
    rw [vars,←ret]
    simp [BitVec.take, BitVec.signed, CPU.returnPC]
    rfl
  exact ⟨_,⟨Zero.represents h.rep (h.rep.state.data.pc s.pc) rfl valid,h.area⟩,.refl _,
    Zero.internal gas h.rep act⟩

end Integer

end GWBasic.Proofs.Text.Expression.Binary.Power
