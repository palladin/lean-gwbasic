import GWBasic.Proofs.Text.Expression.Binary.Power.Integer.Convert
import GWBasic.Proofs.Text.Expression.Binary.Operation

/-! All numeric powers, dispatched by the original exponent type, implement the high-level operation including its warning trace. -/

namespace GWBasic.Proofs.Text.Expression.Binary.Power

open Core AArch64 Interactive
open Control (Correction)
open Interactive.Entry (Frame get_put splitGas compared_eq get_compared)
open Kraken.AArch64 (MachineState)
open Spec (Datum Code Value)
open Spec.Power
open Interactive.Entry.Arithmetic (Other)
open Integer

variable {s t : CPU.State} {m u : MachineState} {dst : Int64} {a n i gas : Nat} {x y : Value}
  {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {last : Nat} {st : Stack} {r : Statement.Fragment} {xs : Code} {pending : Spec.Pending}
  {P : Invariant} {k : Action.Done Datum} {p : Nat}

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
