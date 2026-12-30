import GWBasic.Proofs.Interactive.Store.Edit

/-! The source invariant at an editor prompt. Strict ordering makes
the first record returned by findLine the unique candidate. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

open Spec (Line Workspace)

both_images

def Ordered (ls : List Line) : Prop := ls.Pairwise (fun a b => a.number < b.number)

structure Valid (w : Workspace) : Prop extends Listing w.lines where
  size : ∀ l ∈ w.lines, (body l).length ≤ 2295
  order : Ordered w.lines
  current : w.current ≤ 65529
  plain : ∀ l ∈ w.lines, l.listing = none

theorem Valid.initial : Valid {} :=
  ⟨⟨by simp, by simp⟩, by simp, .nil, by decide, by simp⟩

variable {w v : Workspace} {ls : List Line} {l : Line} {n : Nat}

theorem before_lt (h : l ∈ before ls n) : l.number < n := by
  induction ls with
  | nil => contradiction
  | cons a xs ih =>
    rw [before, List.takeWhile_cons] at h
    split at h
    · rename_i test
      rcases List.mem_cons.mp h with rfl | rest
      · exact of_decide_eq_true test
      · exact ih rest
    · contradiction

theorem after_ge (h : Ordered ls) (mem : l ∈ after ls n) : n ≤ l.number := by
  induction ls with
  | nil => contradiction
  | cons a xs ih =>
    rw [after, List.dropWhile_cons] at mem
    split at mem
    · exact ih h.tail mem
    · rename_i test
      have le : n ≤ a.number := Nat.le_of_not_gt (fun lt => test (decide_eq_true lt))
      rcases List.mem_cons.mp mem with rfl | rest
      · exact le
      · exact Nat.le_trans le (Nat.le_of_lt ((List.pairwise_cons.mp h).1 _ rest))

private theorem update_valid (valid : Valid w) (small : l.number ≤ 65529) (src : Source l.body)
    (len : (body l).length ≤ 2295) (plain : l.listing = none) {post : List Line}
    (sub : post.Sublist (right w l)) (gt : ∀ a ∈ post, l.number < a.number) :
    Valid {lines := updated (left w l) post l, current := l.number} := by
  have split : left w l ++ right w l = w.lines := split_lines _ _
  have orig : Ordered (left w l ++ right w l) := split.symm ▸ valid.order
  obtain ⟨front, back, both⟩ := List.pairwise_append.mp orig
  have prev : ∀ a ∈ updated (left w l) post l, a = l ∨ a ∈ w.lines := by
    intro a ha
    rw [updated, List.mem_append, List.mem_append] at ha
    rw [← split, List.mem_append]
    rcases ha with (ha | ha) | ha
    · exact .inr (.inl ha)
    · left; unfold addition at ha; split at ha <;> simp_all only [List.mem_singleton, List.not_mem_nil]
    · exact .inr (.inr (sub.subset ha))
  refine ⟨⟨?_, ?_⟩, ?_, ?_, small, ?_⟩
  · intro a ha; rcases prev a ha with rfl | h
    · exact small
    · exact valid.number _ h
  · intro a ha; rcases prev a ha with rfl | h
    · exact src
    · exact valid.source _ h
  · intro a ha; rcases prev a ha with rfl | h
    · exact len
    · exact valid.size _ h
  · change Ordered (updated (left w l) post l)
    rw [updated, List.append_assoc]
    have tail := back.sublist sub
    apply List.pairwise_append.mpr
    refine ⟨front, ?_, ?_⟩
    · unfold addition
      split
      · exact tail
      · exact List.pairwise_cons.mpr ⟨gt, tail⟩
    · intro a ha b hb
      rcases List.mem_append.mp hb with fresh | rest
      · have : b = l := by
          unfold addition at fresh
          split at fresh
          · contradiction
          · exact List.mem_singleton.mp fresh
        subst b
        exact before_lt ha
      · exact both a ha b (sub.subset rest)

  · intro a ha; rcases prev a ha with rfl | h
    · exact plain
    · exact valid.plain _ h

theorem Valid.edit (valid : Valid w) (small : l.number ≤ 65529) (src : Source l.body)
    (len : (body l).length ≤ 2295) (saved : w.edit l = .ok v) (plain : l.listing = none) : Valid v ∧ v.vars = [] := by
  have sorted : Ordered (right w l) := valid.order.sublist (List.dropWhile_suffix _).sublist
  rw [edit_spec small] at saved
  split at saved
  · rename_i hit
    unfold resized at saved
    split at saved <;> cases saved
    refine ⟨update_valid valid small src len plain (List.tail_sublist _) ?_, rfl⟩
    generalize right w l = post at *
    cases post with
    | nil => simp
    | cons hd post =>
      change l.number = hd.number at hit
      rw [hit]
      exact (List.pairwise_cons.mp sorted).1
  · rename_i miss
    split at saved <;> try contradiction
    unfold resized at saved
    split at saved <;> cases saved
    refine ⟨update_valid valid small src len plain (.refl _) ?_, rfl⟩
    intro a ha
    have h : ∀ b ∈ right w l, l.number ≤ b.number := fun _ hb => after_ge valid.order hb
    generalize right w l = post at *
    cases post with
    | nil => contradiction
    | cons hd post =>
      have first_le := h hd (by simp)
      change l.number ≠ hd.number at miss
      rcases List.mem_cons.mp ha with rfl | rest
      · omega
      · exact Nat.lt_of_le_of_lt first_le ((List.pairwise_cons.mp sorted).1 a rest)

end_images

end GWBasic.Proofs.Interactive.Entry.Store
