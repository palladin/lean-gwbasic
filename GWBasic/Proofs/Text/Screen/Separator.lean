import GWBasic.Proofs.Text.Control.Branch
import GWBasic.Proofs.Text.Control.Completion
import GWBasic.Proofs.Text.Statement.Command

/-! Inspect a separator after a typed argument. The packed token
stream and the source statement observe the same comma. -/

namespace GWBasic.Proofs.Text.Screen.Cls

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Command Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Flow (split_cons head_cons)

theorem splitFirst {x : Token} (h : (splitArgs xs).1 = x :: ys) : ∃ rest, xs = x :: rest := by
  cases xs with
  | nil => contradiction
  | cons y rest =>
    rw [splitArgs,Spec.Parser.splitStatement.split] at h
    split at h
    · contradiction
    split at h
    · contradiction
    exact ⟨rest,by rw [(List.cons.inj h).1]⟩

theorem comma_eq (a : Tokens xs) (hit : (splitArgs (unpack xs)).1 = .char ',' :: ys) :
    head xs = 44 := by
  obtain ⟨rest,eq⟩ := splitFirst hit
  rw [←a.symbol 44,eq]
  rfl

theorem comma_tail (a : Tail r (.char ',' :: xs)) : Tail r (spaces xs) := by
  have shape : Shape .code (.char ',' :: unpack xs) := a.shape
  exact (a.drop shape.step).spaced

namespace Separator

open Control.Path

verify_text L.clsMode_32 .. L.clsMode_56

def checks : List Interactive.Entry.Test.Case :=
  [⟨.eq,39,textpc%L.clsApply⟩,⟨.eq,58,textpc%L.clsApply⟩,⟨.ne,44,textpc%L.illegal⟩]

theorem chain : Interactive.Entry.Test.Checks Control.Path.exec .X1
    textpc%L.clsMode_56 textpc%L.clsMode_32 checks := by
  text_chain L.clsMode_32 to L.clsMode_56

def dest (b : UInt8) : Int64 :=
  if delimiter b then textpc%L.clsApply else
  if b = 44 then textpc%L.clsMode_56 else textpc%L.illegal

theorem cases_byte : ∀ b : UInt8,
    (if CPU.widen b == 0 then (textpc%L.clsApply : Int64)
     else Interactive.Entry.Test.select textpc%L.clsMode_56 (CPU.widen b) checks) = dest b := by
  decide +kernel

theorem path {need : Nat} (a : Active w env shadow loc lines textpc%L.clsMode_28 s m)
    (cur : Cursor last (packed xs) s) (enough : need + 7 ≤ gas) :
    ∃ g t u, need ≤ g ∧ Frame s t [] ∧ Active w env shadow loc lines (dest (head xs)) t u ∧
      Console.cycle .terminal gas (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨j,rfl⟩ := splitGas gas 1
  obtain ⟨v,h,path⟩ := a.branch false .X1 "clsApply" textpc%L.clsApply j
  rw [cur.head] at h
  rw [←cases_byte,path]
  change Active w env shadow loc lines
    (if CPU.widen (head xs) == 0 then textpc%L.clsApply else textpc%L.clsMode_32) s v at h
  split at h <;> rename_i zero
  · rw [ite_eq_left zero]
    exact ⟨j,s,v,by omega,.refl,h,rfl⟩
  · rw [ite_eq_right zero]
    obtain ⟨k,t,u,le,fr,_,last,same⟩ := Control.Path.test chain h cur
      (gas := j) (need := need) (by change need + 6 ≤ j;omega)
    exact ⟨k,t,u,le,fr,last,same⟩

end Separator

end GWBasic.Proofs.Text.Screen.Cls
