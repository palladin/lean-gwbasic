import GWBasic.Proofs.Text.Print.Item
import GWBasic.Proofs.Text.Print.End

/-! Both item boundaries test for end of line, apostrophe or colon. Only a list ending with a value, or PRINT with no arguments, takes the newline path. -/

namespace GWBasic.Proofs.Text.Print

open Core AArch64 Interactive
open Entry (Frame get_put compared compared_eq compared_ge located splitGas encoded)
open Control.Path (exec more)
open Kraken.AArch64 (MachineState MachineData XReg)

variable {m u : MachineState} {s t : CPU.State} {gas n i j : Nat} {pc dst : Int64}
  {bs : List UInt8} {b : UInt8} {rs : List XReg}
open Expression.Temps (At)
open High (HasByte)

variable {d e : MachineData} {p q : Word} {cs ds : List Char} {c : Char} {x : String}
open Spec.Session (perform)
open Terminal (Width)
variable {cols col len : Nat} {loc : Option Nat} {k : Action.Done Unit}
open Expression (StringAt address)
open Evaluation (Focus)
open Spec (Code Datum Value)
open Statement (Fragment)
variable {w shadow : Spec.Workspace} {env : Runtime} {lines : List Spec.Line}
  {stop : Nat} {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
open Entry.Flow (head packed size)
open Expression (args rest budget Input Success Top Consumed)
open Expression.Temps (skipCost)
open Spec (spaces)
open Spec.Session (lift)
variable {steps : List Nat} {raw tail : Code} {trailing : Bool} {v : Datum}


open Entry.Test (Case Checks)
open Statement (delimiter)
open Expression (Path)

verify_text L.printFirst .. L.printFirst_20
verify_text L.nextItem .. L.nextItem_24

private def tests (dst : Int64) : List Case := [⟨.eq,0,dst⟩,⟨.eq,39,dst⟩,⟨.eq,58,dst⟩]

private theorem checks : Checks exec .X1 textpc%L.item textpc%L.printFirst (tests textpc%L.printEol) := by
  text_chain L.printFirst to L.item

private theorem nextChecks : Checks exec .X1 textpc%L.nextItem_24 textpc%L.nextItem (tests textpc%L.afterStatement) := by
  text_chain L.nextItem to L.nextItem_24

private theorem decision (pc dst : Int64) (b : UInt8) :
    Entry.Test.select pc (CPU.widen b) (tests dst) = if delimiter b then dst else pc := by
  simp only [tests,Entry.Test.select,delimiter]
  by_cases z : b = 0
  · subst b;rfl
  by_cases q : b = 39
  · subst b;rfl
  by_cases c : b = 58
  · subst b;rfl
  have nz : CPU.widen b ≠ 0#64 := mt (Entry.Scan.byte_eq (v:=0)).mp z
  have nq : CPU.widen b ≠ 39#64 := mt (Entry.Scan.byte_eq (v:=39)).mp q
  have nc : CPU.widen b ≠ 58#64 := mt (Entry.Scan.byte_eq (v:=58)).mp c
  simp [Entry.Test.Case.holds,nz,nq,nc,z,q,c]

def route (trailing : Bool) (xs : Code) : Int64 :=
  if args xs = [] then (if trailing then textpc%L.afterStatement else textpc%L.printEol)
  else textpc%L.item

theorem boundary (h : Focus w env shadow r loc lines stop n xs (itemPC trailing) s m) :
    ∃ t, Frame s t [] ∧ Path 7 (itemPC trailing) s (route trailing xs) t := by
  have done : args xs = [] ↔ delimiter (head xs) := Control.Path.empty h.input.toTail.toTokens
  cases trailing with
  | false =>
    obtain ⟨t,fr,path⟩ := Path.test checks s
    rw [h.cursor.head,decision] at path
    simp only [route,done]
    exact ⟨t,fr,path.extend (by decide)⟩
  | true =>
    obtain ⟨t,fr,path⟩ := Path.test nextChecks s
    rw [h.cursor.head,decision] at path
    simp only [route,done]
    refine ⟨t,fr,?_⟩
    change Path 6 _ _ (if delimiter (head xs) then textpc%L.afterStatement else textpc%L.nextItem_24) _ at path
    by_cases test : delimiter (head xs)
    · rw [ite_eq_left test] at path ⊢
      exact path.extend (by decide)
    rw [ite_eq_right test] at path ⊢
    exact path.add (.step (textstep%L.nextItem_24 t))


theorem listOK (numbers : Numbers) (fmt : Formatted P) (steps : List Nat) : ListOK P steps := by
  induction steps with
  | _ =>
    intro w env shadow r loc lines stop n xs s m gas trailing h fit pending enough
    have := base (xs:=xs)
    obtain ⟨j,rfl⟩ := splitGas gas 7
    obtain ⟨t,fr,path⟩ := boundary h
    obtain ⟨g,u,low,last,k,eq⟩ := h.machine.walk path j
    have ready := h.move fr last k
    rw [eq]
    by_cases done : args xs = []
    · rw [route,ite_eq_left done] at ready
      rw [done,empty]
      cases trailing with
      | true => exact after ready done (by omega)
      | false =>
        apply printed ready (by omega)
        intro t u i final gas
        exact after final done gas
    rw [route,ite_eq_right done] at ready
    first
    | exact False.elim (done (List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero fit)))
    | exact dispatch numbers fmt (by assumption) ready done fit (by omega)

end GWBasic.Proofs.Text.Print
