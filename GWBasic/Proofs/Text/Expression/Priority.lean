import GWBasic.Proofs.Text.Expression.Incoming

/-! Compare the pending and incoming operator priorities. The only
three outcomes are reduction, pushing a new operator and returning
to the enclosing unary expression. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

open Temps (At)
open Control.Path (exec more exactSteps)
open Interactive.Entry hiding exec more


variable {b : UInt8}

namespace Incoming

def next (b : UInt8) (top : Word) : Int64 :=
  if priority b = 39 then
    if 39 ≤ top then textpc%L.popOperator else textpc%L.sumReduce
  else if top ≤ priority b then textpc%L.sumReduce else textpc%L.priority_8

private theorem delimiterPath {top : Word} (tag : s.get .X8 = top) :
    ∃ t, Frame s t [] ∧ Path 3 textpc%L.incoming_116 s
      (if 39 ≤ top then textpc%L.popOperator else textpc%L.sumReduce) t := by
  let c := compared s .X8 39
  have two := (Path.step (textstep%L.incoming_116 s)).add
    (Path.step (textstep%L.incoming_120 c))
  have eq : (!c.ge) = true ↔ ¬ 39 ≤ top := by
    simp only [c,compared_ge,tag,Bool.not_eq_true',decide_eq_false_iff_not]
  by_cases yes : 39 ≤ top
  · rw [ite_eq_right (not_not_intro yes ∘ eq.mp)] at two
    rw [ite_eq_left yes]
    exact ⟨c,Frame.refl.cmp,two.add (Path.step (textstep%L.incoming_124 c))⟩
  · rw [ite_eq_left (eq.mpr yes)] at two
    rw [ite_eq_right yes]
    exact ⟨c,Frame.refl.cmp,two.extend (by decide)⟩

private theorem comparePath {top : Word} (tag : s.get .X8 = top)
    (value : s.get .X5 = priority b) :
    ∃ t, Frame s t [] ∧ Path 3 textpc%L.priority s
      (if top ≤ priority b then textpc%L.sumReduce else textpc%L.priority_8) t := by
  let c := compared s .X5 (s.get .X8 <<< 0)
  have two := (Path.step (textstep%L.priority s)).add (Path.step (textstep%L.priority_4 c))
  simp only [c,compared_ge,BitVec.shiftLeft_zero,tag,value,decide_eq_true_eq] at two
  exact ⟨_,Frame.refl.cmp,two.extend (by decide)⟩

theorem decideNext {top : Word} (ch : s.get .X1 = CPU.widen b) (saved : s.get .X8 = top) :
    ∃ t, Frame s t [.X0,.X5] ∧ (priority b ≠ 39 → t.get .X5 = priority b) ∧
      Path 32 textpc%L.incoming s (next b top) t := by
  obtain ⟨a,fr,val,path⟩ := classify b s ch
  have tag := (fr.reg .X8 (by decide)).trans saved
  unfold entry at path
  unfold next
  by_cases delim : priority b = 39
  · rw [ite_eq_left delim] at path ⊢
    obtain ⟨t,keep,last⟩ := delimiterPath tag
    exact ⟨t,fr.trans (keep.weaken (by decide)),fun no => False.elim (no delim),path.add last⟩
  · rw [ite_eq_right delim] at path ⊢
    obtain ⟨t,keep,last⟩ := comparePath tag (val delim)
    exact ⟨t,fr.trans (keep.weaken (by decide)),fun _ =>
      (keep.reg _ (by decide)).trans (val delim),path.add last⟩

end Incoming


end GWBasic.Proofs.Text.Expression
