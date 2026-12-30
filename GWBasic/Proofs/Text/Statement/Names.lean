import GWBasic.Proofs.Text.Statement.Decode

/-! No packed word can be extended by a letter, dot or digit when
the source interpreter reads it back as an identifier. This property
is inherited by every suffix, including a statement after a colon. -/

namespace GWBasic.Proofs.Text.Statement

open Interactive.Entry.Store (Text CodeOK)
open Record
open Spec (Code Token wordChar)
open Spec.Tokenizer
open Measure (matchesChar)

def separated (xs : Code) := xs.takeWhile (matchesChar wordChar) = []

def Names (xs : Code) : Prop :=
  ∀ pre c ys, xs = pre ++ Token.char c :: ys → 126 < c.toNat → separated (unpack ys)

variable {xs ys : Code} {cs : List Char}

theorem Names.suffix (h : Names xs) (le : List.IsSuffix ys xs) : Names ys := by
  obtain ⟨ds,rfl⟩ := le
  intro pre c tail eq
  apply h (ds ++ pre)
  rw [List.append_assoc,← eq]

private theorem plain (ok : CodeOK xs) (h : Names ys) : Names (xs ++ ys) := by
  induction xs with
  | nil => exact h
  | cons t xs ih =>
    intro pre c tail eq large
    cases pre with
    | nil =>
      have tag : t = .char c := (List.cons.inj eq).1
      exact False.elim (Nat.not_lt_of_ge (ok c (by simp [tag])).2 large)
    | cons a pre => exact ih ok.tail pre c tail (List.cons.inj eq).2 large

private theorem marked {c : Char} (edge : separated (unpack xs)) (h : Names xs) :
    Names (.char c :: xs) := by
  intro pre d tail eq large
  cases pre with
  | nil =>
    have same := (List.cons.inj eq).2
    rw [← same]
    exact edge
  | cons a pre => exact h pre d tail (List.cons.inj eq).2 large

theorem packed_names (fuel : Nat) (target : Bool) (legal : Text cs) :
    Names (Record.pack fuel target cs) := by
  have empty : Names [] := by intro pre c ys eq; cases pre <;> contradiction
  induction fuel generalizing cs target with
  | zero => exact empty
  | succ k ih =>
    cases cs with
    | nil => exact empty
    | cons c cs =>
      obtain ⟨ok,tail⟩ := Interactive.Entry.Store.chunk_ok legal target
      rw [Record.pack]
      dsimp only [unit]
      split
      · exact plain ok (ih _ tail)
      · rename_i b m
        apply marked _ (ih _ tail)
        rw [pack_inverse k _ tail]
        split at m
        · rename_i alpha
          have last := (chunk_mark (legal c (by simp)) alpha m).2
          generalize nextMode _ _ _ _ _ = mode
          rw [last]
          exact Measure.take_chars (ds := []) wordChar rfl rfl (fun a => (Measure.upper a).2.1)
            (by simp) (Measure.boundary k mode _)
        · contradiction

theorem names (r : Row) : Names r.encoded.body := by
  apply packed_names
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  rw [Interactive.Entry.Store.Printable, Interactive.Entry.Reader.char_code]
  exact r.legal.printable b hb

theorem identifier_edge {r : Fragment} {c : Char} (start : normalized r = .char c :: xs)
    (large : 126 < c.toNat) : separated (unpack xs) :=
  (((names r.origin).suffix r.suffix).suffix (show List.IsSuffix (normalized r) r.encoded.body from List.dropWhile_suffix _))
    [] c xs start large

end GWBasic.Proofs.Text.Statement
