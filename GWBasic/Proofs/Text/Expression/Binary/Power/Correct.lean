import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Convert
import GWBasic.Proofs.Text.Expression.Binary.Operation

/-! All numeric powers, dispatched by the original exponent type, implement the high-level operation including its warning trace. -/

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


open Integer

def site (y : Value) : Int64 :=
  if y.kind = .integer then textpc%L.exponentiate_12 else textpc%L.realPower

theorem dispatch (rhs : Other s y) :
    ∃ t, Frame s t [.X8] ∧ t.get .X8 = 4 ∧ Path 3 textpc%L.exponentiate s (site y) t := by
  have p := steps% L.exponentiate .. L.exponentiate_8 from s
  simp only [compared_eq,get_put,reduceCtorEq,ite_false,rhs.code] at p
  cases y <;> refine ⟨_,?_,?_,p⟩
  all_goals first | exact (Frame.refl.put (by decide)).cmp | simp [get_put,get_compared]

theorem correct (repair : Correction P) : GWBasic.Proofs.Text.Expression.Binary.Power P := by
  intro x y w shadow env r loc lines last dst st a n xs s m gas pending k h lhs rhs _ _ enough cont
  cases lhs.result with
  | num val =>
    cases rhs with
    | num other =>
      obtain ⟨i,rfl⟩ := splitGas gas 3
      obtain ⟨t,fr,width,path⟩ := dispatch other
      obtain ⟨g,u,le,last,upper,eq⟩ := h.machine.walk path i
      rw [eq]
      have top := h.move fr last upper
      have l := val.frame fr
      have r := other.frame fr
      cases y with
      | integer => exact Integer.run repair pending k top l r width (by omega) cont
      | single | double => exact floating repair pending k top l r (by intro h;cases h) width (by omega) cont

end GWBasic.Proofs.Text.Expression.Binary.Power
