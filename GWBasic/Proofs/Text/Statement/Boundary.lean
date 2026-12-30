import GWBasic.Proofs.Text.Statement.Chunk

/-! Skipping separators preserves scanner boundaries. A synthesized colon leaves
the single ELSE token at the front of the next statement. -/

namespace GWBasic.Proofs.Text.Screen

open Interactive
open Interactive.Entry.Store (Text)
open Spec (Token Code Keyword)
open Spec.Tokenizer
open Spec.Parser (skipSeparators)

variable {xs ys : Code} {cs : List Char} {c : Char} {target : Bool} {k : Nat}

theorem Aligned.skip (h : Aligned xs) : Begins (skipSeparators xs) := by
  obtain ⟨k,target,cs,ok,rfl⟩ := h
  induction k generalizing target cs with
  | zero => exact .inl ⟨0,target,cs,ok,rfl⟩
  | succ k ih =>
    cases cs with
    | nil => exact .inl ⟨0,target,[],ok,rfl⟩
    | cons c cs =>
      have whole : Aligned (Record.pack (k+1) target (c::cs)) := ⟨_,_,_,ok,rfl⟩
      have tail := (Interactive.Entry.Store.chunk_ok ok target).2
      rw [Record.pack] at whole ⊢
      have shape := Piece.scan target c cs
      generalize chunk target c cs = z at shape tail whole ⊢
      obtain ⟨ts,ds,flag⟩ := z
      dsimp only at shape tail whole ⊢
      generalize nextMode target c ts ds Spec.textKeywords = mode at whole ⊢
      generalize Record.unit c ts = piece at whole shape ⊢
      have after := ih mode ds tail
      cases shape with
      | plain a b =>
        rw [List.cons_append,skipSeparators,List.dropWhile_cons,ite_eq_right
          (by simp [a,b])]
        exact .inl whole
      | one =>
        rw [List.singleton_append,skipSeparators,List.dropWhile_cons]
        split
        · exact after
        · exact .inl whole
      | otherwise => exact .inr ⟨_,rfl⟩
      | fields => exact .inl whole

theorem Begins.skip (h : Begins xs) : Begins (skipSeparators xs) := by
  rcases h with a|⟨ys,rfl⟩
  · exact a.skip
  · exact .inr ⟨ys,rfl⟩

theorem Begins.character (h : Begins (.char c :: xs)) : Aligned (.char c :: xs) := by
  rcases h with a|⟨ys,eq⟩
  · exact a
  · cases eq

end GWBasic.Proofs.Text.Screen
