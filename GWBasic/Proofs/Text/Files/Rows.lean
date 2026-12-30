import GWBasic.Proofs.Text.Files.ASCII

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

private def Valid (rows : Batch.Rows) := ∀ line ∈ rows, Row line

private theorem insert {rows line} (valid : Valid rows) (h : Row line) : Valid (line :: rows) := by
  intro b mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact h
  · exact valid _ tail

private theorem validate {items : List (String × Nat)}
    {step : String × Nat → Batch.Rows → Except String (ForInStep Batch.Rows)}
    {lines : Batch.Rows}
    (read : (do
      let rows ← forIn items [] step
      pure rows.reverse) = (Except.ok lines : Except String Batch.Rows))
    (ok : ∀ item rows, Valid rows → ∀ result, step item rows = .ok result → Valid result.value) :
    Valid lines := by
  suffices keep : ∀ rows, Valid rows → ∀ result, forIn items rows step = .ok result → Valid result by
    cases run : forIn items [] step with
    | error e => rw [run] at read; contradiction
    | ok rows =>
      rw [run] at read
      have eq : rows.reverse = lines := Except.ok.inj read
      rw [← eq]
      exact fun _ mem => keep [] (by simp [Valid]) _ run _ (List.mem_reverse.mp mem)
  clear read
  induction items with
  | nil =>
    intro rows valid result h
    exact (Except.ok.inj h : rows = result) ▸ valid
  | cons item rest ih =>
    intro rows valid result h
    rw [List.forIn_cons] at h
    cases eq : step item rows with
    | error e => rw [eq] at h; contradiction
    | ok next =>
      rw [eq] at h
      have good := ok _ _ valid _ eq
      cases next with
      | done rows' => exact (Except.ok.inj h : rows' = result) ▸ good
      | yield rows' => exact ih rows' good _ h

private theorem batch {src lines} (read : Batch.read src = .ok lines) : Valid lines := by
  apply validate read
  rintro ⟨raw,i⟩ rows valid result eq
  dsimp only at eq
  split at eq
  · contradiction
  · rename_i size
    split at eq
    · rename_i c first
      split at eq
      · rename_i digit
        split at eq
        · rename_i test
          have row := record size test first digit
          cases Except.ok.inj eq
          exact insert valid row
        · contradiction
      · contradiction
    · cases Except.ok.inj eq
      exact valid

theorem rows {src lines} (read : Core.ProgramFile.rows src = .ok lines) :
    ∀ line ∈ lines, Row line := by
  unfold Core.ProgramFile.rows at read
  dsimp only at read
  split at read
  · split at read
    · rename_i checked
      cases Except.ok.inj read
      exact batch checked
    · split at read
      · contradiction
      · split at read <;> contradiction
  · contradiction

end GWBasic.Proofs.Text.Files
