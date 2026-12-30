import GWBasic.Proofs.Text.Files.Syntax

namespace GWBasic.Proofs.Text.Files.Parser

open Core Interactive AArch64
open Kraken.AArch64 (MachineData MachineState StatusFlags)
open Core.ProgramFile (Command)

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {line : List UInt8} {gas i j k : Nat} {verb b : UInt8} {f : StatusFlags}

theorem operand_eq (op : Valid verb) (xs : List UInt8) :
    argumentText (verbString verb) (xs.map char) = operand verb xs := by
  unfold argumentText operand
  rw [map_blanks]
  cases skip xs with
  | nil => rfl
  | cons a ys =>
    simp only [List.map_cons]
    split
    · contradiction
    · next cs h =>
      have e := List.cons.inj h
      rw [ite_eq_left ((quote_byte _).mp e.1),← e.2]
      exact request_eq op ys
    · next h =>
      have no : a ≠ 34 := by
        intro eq
        subst a
        exact h _ rfl
      rw [ite_eq_right no]

theorem suffix_eq (op : Valid verb) (xs : List UInt8) :
    remainder (verbString verb) (xs.map char) = suffix verb xs := by
  cases xs with
  | nil => rfl
  | cons a ys =>
    by_cases blank : a = 32
    · subst a
      change argumentText (verbString verb) ((32 :: ys).map char) = operand verb ys
      rw [operand_eq op,operand,skip_blank]
      rfl
    by_cases q : a = 34
    · subst a
      change argumentText (verbString verb) ((34 :: ys).map char) = quoted verb ys
      rw [operand_eq op,operand,keep_first (by decide : (34 : UInt8) ≠ 32)]
      rfl
    rw [suffix,ite_eq_right blank,ite_eq_right q]
    unfold remainder
    rw [List.map_cons]
    split
    · contradiction
    · next _ h => exact False.elim (blank ((blank_byte _).mp (List.cons.inj h).1))
    · next _ h => exact False.elim (q ((quote_byte _).mp (List.cons.inj h).1))
    · rfl

theorem dispatch_eq (xs : List UInt8) : dispatch xs = keyword xs := by
  unfold dispatch keyword
  rw [← List.map_drop]
  by_cases load : wordAt xs = "LOAD"
  · simp only [load, bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      (load_eq xs).mp load]
    exact suffix_eq (verb := 1) (.inl rfl) _
  by_cases save : wordAt xs = "SAVE"
  · simp only [save, bne_self_eq_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      (save_eq xs).mp save, ite_eq_right (mt (load_eq xs).mpr load)]
    exact suffix_eq (verb := 2) (.inr rfl) _
  simp [load,save,← load_eq,← save_eq]

/-- Every input accepted by the prompt editor, including unterminated
quotes, partial keywords, missing names and option errors. -/
theorem correct (line : List UInt8) (ok : LineOK line) :
    AArch64.ProgramFile.parse line = .ok (Spec.Files.parse line) := by
  rw [read ok,parser_eq,dispatch_eq]

end GWBasic.Proofs.Text.Files.Parser
