import GWBasic.Proofs.Text.Session
import GWBasic.Proofs.Text.Simulation

namespace GWBasic.Proofs.Text

open Core AArch64

/-- The independently specified reserved words match the words used by
the quoted scanner, keyword dispatcher and listing code. -/
theorem textKeywords_eq :
    Spec.textKeywords = Interpreter.textKeywords.map (·.word) := by decide +kernel

theorem reserved (word : String) :
    Spec.textKeywords.contains word = true ↔
      ∃ k ∈ Interpreter.textKeywords, k.word = word := by
  rw [textKeywords_eq, List.contains_iff_mem, List.mem_map]

/-- A fixed keyboard script leaves break, poll, and file replies unrestricted. -/
theorem replay_correct (keys : List Key) : SessionAgreement keys :=
  correct_iff_all_sessions.mp interpreter_correct keys

theorem no_counterexample (keys : List Key) (stops : List Bool) (polls : List Poll)
    (n : Nat) (reads : List FileRead) (writes : List Bool) :
    differs keys stops polls n reads writes = false :=
  Bool.eq_false_iff.mpr fun found => counterexample found interpreter_correct

end GWBasic.Proofs.Text
