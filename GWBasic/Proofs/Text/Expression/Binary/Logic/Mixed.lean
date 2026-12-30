import GWBasic.Proofs.Text.Expression.Binary.Logic.Branches
import GWBasic.Proofs.Text.Expression.Scanned

/-! With a number and a string, either the numeric conversion overflows or the following branch signals a type mismatch. -/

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

open Interactive.Entry.Scan.Extended (region)
open Interactive.Entry.Scan.Extended renaming more → scanStep, exec → scanRun
open Interactive.Entry.Scan.Extended.Arithmetic.IntDivision (convertInt convertBoth)



theorem mixed (repair : Correction P) (isAnd : Bool) (x : Value) (str : String) :
    Operation P textpc%L.logical_16 31874 (operation isAnd) (.num x) (.str str) := by
  intro w shadow env r loc lines last dst st a n xs s m gas pending k h lhs _ _ _ enough _
  obtain ⟨i,rfl⟩ := splitGas gas 366
  obtain ⟨u,hu,ku,same⟩ := h.machine.step (textstep%L.logical_16 s) (i+365)
  have fr : Frame s (s.put .X8 2) [.X8] := Frame.refl.put (by decide)
  have before := h.move fr hu ku
  cases lhs.result with
  | num val =>
    obtain ⟨g,t,le,ft,out⟩ := convertInt site (val.frame fr) (by simp [get_put]) (i+1)
    rw [same]
    unfold budget at enough
    rcases out with ⟨bad,path⟩ | ⟨l,ok,_,path⟩
    · obtain ⟨b,hb,kb,eq⟩ := scanned hu path
      rw [eq,leftError bad]
      exact (before.move ft hb kb).active.fail repair .overflow pending (by omega)
    · obtain ⟨j,rfl⟩ := splitGas g 1
      rw [scanStep (textstep%L.logical_28 _)] at path
      obtain ⟨b,hb,kb,eq⟩ := scanned hu path
      rw [eq,rightString ok]
      exact (before.move ft hb kb).active.fail repair .typeMismatch pending (by omega)

end Logic

end Binary

end GWBasic.Proofs.Text.Expression
