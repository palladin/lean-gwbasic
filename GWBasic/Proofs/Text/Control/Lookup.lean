import GWBasic.Proofs.Text.Table

/-! A record address and a source cursor refer to the same suffix of
the program. The reserved value 65535 cannot be a GOTO target. -/

namespace GWBasic.Proofs.Text.Control

open Interactive
open Interactive.Entry.Store.Extended
open Spec (Line Workspace)

structure Position (w packed : Workspace) (pre post : List Row) : Prop where
  source : w.lines = (pre ++ post).map Row.source
  storage : packed.lines = (pre ++ post).map Row.encoded

variable {w packed : Workspace} {pre post : List Row} {r : Row}

def address (pre : List Row) := start (pre.map Row.encoded)

theorem Position.split (p : Position w packed pre post) :
    packed.lines = pre.map Row.encoded ++ post.map Row.encoded := by
  rw [p.storage,List.map_append]

theorem Position.shift (p : Position w packed pre (r::post)) :
    Position w packed (pre ++ [r]) post := by
  exact ⟨by simpa using p.source, by simpa using p.storage⟩

theorem first_row (h : Table w packed) :
    ∃ rows, Position w packed [] rows ∧ w.lines = rows.map Row.source := by
  obtain ⟨rows,high,low⟩ := h.rows
  exact ⟨rows,⟨high,low⟩,high⟩

theorem lookup (h : Table w packed) (n : Nat) (small : n ≤ 65529) :
    ∃ pre post, Position w packed pre post ∧
      before packed.lines n = pre.map Row.encoded ∧ after packed.lines n = post.map Row.encoded ∧
      w.target n = (if first (post.map Row.encoded) = n then some (post.map Row.source) else none) ∧
      first (post.map Row.encoded) ≤ 65535 := by
  obtain ⟨rows,high,low⟩ := h.rows
  let pre := rows.takeWhile (·.number < n)
  let post := rows.dropWhile (·.number < n)
  have joined : pre ++ post = rows := List.takeWhile_append_dropWhile
  have pos : Position w packed pre post := ⟨by rw [joined,high],by rw [joined,low]⟩
  have front : before packed.lines n = pre.map Row.encoded := by rw [before,low,List.takeWhile_map]; rfl
  have back : after packed.lines n = post.map Row.encoded := by rw [after,low,List.dropWhile_map]; rfl
  refine ⟨pre,post,pos,front,back,?_⟩
  have src : after w.lines n = post.map Row.source := by rw [after,high,List.dropWhile_map]; rfl
  rw [Spec.Workspace.target,show w.lines.dropWhile (·.number < n) = _ from src]
  have ok := h.valid.toListing.sub (show after packed.lines n ⊆ packed.lines from List.dropWhile_subset _)
  rw [back] at ok
  cases eq : post with
  | nil =>
    have ne : first [] ≠ n := by change 65535 ≠ n; omega
    exact ⟨(ite_eq_right ne).symm,Nat.le_refl _⟩
  | cons r rs =>
    rw [eq] at ok
    have le : r.number ≤ 65529 := ok.number r.encoded (by simp)
    exact ⟨by simp [first,Row.source,Row.encoded],Nat.le_trans le (by decide)⟩

end GWBasic.Proofs.Text.Control
