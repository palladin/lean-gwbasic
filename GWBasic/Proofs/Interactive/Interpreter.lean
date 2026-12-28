import GWBasic.Proofs.Interactive.Control
import GWBasic.Proofs.Interactive.Execution

/-! The interactive proof has three cases at a cycle boundary. The editor
can read another key or submit a line. A running program can resume after
a break poll. Each case must match every possible reply. -/

namespace GWBasic.Proofs

open Interactive Interactive.Entry Interactive.Entry.Flow

private theorem cycle_matches (s t) (related : Related Paused s t) :
    Matches (Related Paused) (Spec.Session.cycle s) (AArch64.Model.cycle t) := by
  cases related with
  | input work ok =>
    rw [Spec.Session.cycle, AArch64.Model.cycle]
    split
    · exact submit_matches (dispatch handler) work ok
    · exact keyboard work ok
  | running paused => exact resumePaused (dispatch handler) (writeRow Listing.renderLine) paused

/-- At equal fuel the entire trees coincide. At independent budgets
the first n effects coincide and are complete whenever n ≤ f and n ≤ g. -/
theorem interpreter_correspond (f g : Nat) :
    Correspond f g ((Spec.Session.run Spec.Session.boot).run f)
      ((AArch64.runKraken AArch64.initial).run g) := by
  rw [AArch64.runKraken_eq_model]
  exact loop_correspond cycle_matches
    (.input ⟨Store.Valid.initial, Stored.initial⟩ LineOK.empty) f g

/-- Starting at boot, the independent interactive specification and the
Kraken interpreter produce the same complete finite observations for
every sequence of keyboard and break replies, given sufficient fuel. -/
theorem interpreter_correct :
    Agree
      (Spec.Session.run Spec.Session.boot).run
      (AArch64.runKraken AArch64.initial).run :=
  agree_of_correspond interpreter_correspond

end GWBasic.Proofs
