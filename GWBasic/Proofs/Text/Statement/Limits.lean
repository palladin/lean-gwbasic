import GWBasic.Proofs.Text.Statement.Fragment

/-! A statement is a suffix of a packed line. Even after expanding
every token to bytes, at most five bytes per input character remain. -/

namespace GWBasic.Proofs.Text.Statement

open Interactive
open Interactive.Entry.Reader (chars)

theorem code_bound (l : Row) : (code l).length ≤ 1275 := by
  have wt := Interactive.Entry.Flow.Lexical.loop_size l.text.length false (chars l.text) Spec.textKeywords
  rw [show (chars l.text).length = l.text.length by simp [chars]] at wt
  rw [code,Row.encoded,Record.pack_bytes]
  exact Nat.le_trans (stream_size ..) (Nat.le_trans (Interactive.Entry.Flow.packedWeight _)
    (Nat.mul_le_mul_left 5 (Nat.le_trans wt l.legal.bound)))

theorem body_bound (r : Fragment) : (body r).length ≤ 1275 := by
  unfold body skip
  refine Nat.le_trans (List.dropWhile_sublist _).length_le (Nat.le_trans ?_ (code_bound r.origin))
  obtain ⟨pre,eq⟩ := r.suffix
  rw [code,←eq,List.flatMap_append,List.length_append]
  exact Nat.le_add_left _ _

end GWBasic.Proofs.Text.Statement
