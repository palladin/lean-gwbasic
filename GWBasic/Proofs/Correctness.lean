import GWBasic.Proofs.Replay

/-! A successful validation compares the independent spec with the actual
Kraken runner for the supplied listing or keyboard script. -/

namespace GWBasic.Proofs

open GWBasic.Core GWBasic.Proofs.Validation

theorem kraken_productive (s : AArch64.State) :
    Productive (AArch64.runKraken s).run :=
  fun n => ⟨n, fun f h => loop_complete AArch64.cycle s f n h⟩

/-- The bound limits the search for a proof. The result quantifies over
*all* observation depths and independent execution fuel budgets. -/
theorem file_correct {rows : Batch.Rows} {limit : Nat} (pass : checkFile rows limit = true) :
    Agree (Batch.run Spec.batch rows).run (Batch.run AArch64.batch rows).run := by
  rw [funext (AArch64.File.runKraken_eq_model rows)]
  exact agree_of_correspond (file_correspond pass)

/-- For these keys, every possible sequence of break replies yields
matching observations, even if a branch runs forever. -/
theorem session_correct {keys : List Key} {limit : Nat} (pass : checkSession keys limit = true) :
    Agree (fun f => replay keys ((Spec.Session.run Spec.Session.boot).run f))
      (fun g => replay keys ((AArch64.runKraken AArch64.initial).run g)) := by
  apply agree_of_correspond
  intro f g
  rw [AArch64.runKraken_eq_model]
  exact session_correspond pass f g

end GWBasic.Proofs
