import GWBasic.Proofs.Text.Expression.Binary.Logic.Correct
import GWBasic.Proofs.Text.Expression.Binary.Power.Correct

/-! Prove the two ordinary typed paths and the two errors for mixed operands. -/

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


theorem numberCase (repair : Correction P) (regular : logic op = false) :
    Operation P textpc%L.reduceTyped_32 31874 op (.num x) (.num y) := by
  intro w shadow env r loc lines last dst st a n xs s m gas pending k h lhs rhs tag limit enough cont
  obtain ⟨i,rfl⟩ := splitGas gas 3
  obtain ⟨t,fr,path⟩ := numericPath tag
  obtain ⟨g,u,le,last,kept,eq⟩ := h.machine.walk path i
  have top := h.move fr last kept
  have code := (fr.reg .X8 (by decide)).trans tag
  rw [eq]
  cases op with
  | andBits | orBits => cases regular
  | power => exact Power.correct repair x y pending k top (lhs.keep fr kept) (rhs.keep fr kept) code limit (by omega) cont
  | arithmetic ar =>
    exact arithmetic repair ar x y pending k top (lhs.keep fr kept) (rhs.keep fr kept)
      code limit (by omega) cont

theorem typed (repair : Correction P) (regular : logic op = false) :
    Operation P (typePC left right) 31874 op left right := by
  intro w shadow env r loc lines last dst st a n xs s m gas pending k h lhs rhs tag limit enough cont
  have room : 2000000 ≤ gas := by unfold budget at enough;omega
  cases left <;> cases right
  · exact numberCase repair regular pending k h lhs rhs tag limit enough cont
  · have err := h.active.fail (P := P) repair .typeMismatch pending room
    cases op with
    | andBits | orBits => cases regular
    | power => exact err
    | arithmetic ar => cases ar <;> exact err
  · have err := h.active.fail (P := P) repair .typeMismatch pending room
    cases op with
    | andBits | orBits => cases regular
    | power => exact err
    | arithmetic ar => cases ar <;> exact err
  · exact Strings.correct repair pending k h lhs rhs tag (by rintro rfl;cases regular)
      (by rintro rfl;cases regular) (by omega) cont

theorem ordinary (repair : Correction P) (regular : logic op = false) :
    Operation P textpc%L.reduceTyped_16 31878 op left right := by
  intro w shadow env r loc lines last dst st a n xs s m gas pending k h lhs rhs tag limit enough cont
  obtain ⟨i,rfl⟩ := splitGas gas 4
  obtain ⟨t,fr,path⟩ := types lhs.result rhs
  obtain ⟨g,u,le,last,kept,eq⟩ := h.machine.walk path i
  rw [eq]
  exact typed repair regular pending k (h.move fr last kept) (lhs.keep fr kept)
    (rhs.keep fr kept) ((fr.reg _ (by decide)).trans tag) limit (by omega) cont

theorem applyOp (repair : Correction P) : Apply P := by
  intro w shadow env r loc lines last dst st a n xs s m left right op gas pending k h lhs rhs tag limit enough cont
  obtain ⟨i,rfl⟩ := splitGas gas 4
  obtain ⟨t,fr,path⟩ := logicalPath tag
  obtain ⟨g,u,le,last,kept,eq⟩ := h.machine.walk path i
  rw [eq]
  have next : Operation P (if logic op then textpc%L.logical else textpc%L.reduceTyped_16) 31878 op left right := by
    cases q : logic op with
    | true =>
      apply Logic.correct repair
      cases op <;> first | exact .inl rfl | exact .inr rfl | cases q
    | false => exact ordinary repair q
  exact next pending k (h.move fr last kept) (lhs.keep fr kept) (rhs.keep fr kept)
    ((fr.reg _ (by decide)).trans tag) limit (by omega) cont

end Binary

end GWBasic.Proofs.Text.Expression
