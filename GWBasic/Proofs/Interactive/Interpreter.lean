import GWBasic.Proofs.Interactive.Input.Pass
import GWBasic.Proofs.Interactive.Control
import GWBasic.Proofs.Interactive.Execution

/-! A command and an INPUT reply use the same keyboard. Their submitted
lines resume at different assembly labels. A running program instead
resumes at the last break poll. -/

namespace GWBasic.Proofs

open Interactive Interactive.Entry Interactive.Entry.Flow
open GWBasic.Core GWBasic.AArch64

private theorem cycle_matches (s t) (related : Related Paused s t) :
    Matches (Related Paused) (Spec.Session.cycle s) (Model.cycle t) := by
  cases related with
  | input work ok =>
    rw [Spec.Session.cycle, Spec.Session.cycleWith, Model.cycle, Model.cycleWith]
    split
    · exact submit_matches (dispatch handler) work ok
    · exact keyboard (fun _ line => .input work line) ok
  | answer wait ok =>
    rw [Spec.Session.cycle, Spec.Session.cycleWith, Model.cycle, Model.cycleWith]
    split
    · have fixLine : Correction := correction Listing.renderLine
      exact Input.receive fixLine (Input.pass fixLine) wait ok
    · exact keyboard (fun _ line => .answer wait line) ok
  | running paused =>
    exact resumePaused (dispatch handler) (writeRow Listing.renderLine) paused

/-- Equal fuel gives identical effect trees. For an observation depth `n`,
both prefixes are complete and equal whenever `n ≤ f` and `n ≤ g`. -/
theorem interpreter_correspond (f g : Nat) :
    Correspond f g ((Spec.Session.run Spec.Session.boot).run f)
      ((AArch64.runKraken AArch64.initial).run g) := by
  rw [AArch64.runKraken_eq_model]
  exact loop_correspond cycle_matches
    (.input ⟨Store.Valid.initial, Stored.initial⟩ LineOK.empty) f g

/-- Agreement from boot for every sequence of key and break replies. -/
theorem interpreter_correct :
    Agree
      (Spec.Session.run Spec.Session.boot).run
      (AArch64.runKraken AArch64.initial).run :=
  agree_of_correspond interpreter_correspond

end GWBasic.Proofs
