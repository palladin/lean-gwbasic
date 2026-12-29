import GWBasic.Proofs.Interactive.Print.Render

namespace GWBasic.Proofs.Interactive.Entry.Flow.Printing

open GWBasic.Core GWBasic.AArch64
open Spec (Code Token spaces)

variable {xs ys tail : Code} {cs : List Char}

abbrev chars (cs : List Char) : Code := cs.map Token.char

def Closing (ys tail : Code) := (ys = [] ∧ tail = []) ∨ ys = .char '"' :: tail

theorem literal (shape : Shape .quoted xs) :
    ∃ cs ys tail, xs = chars cs ++ ys ∧ '"' ∉ cs ∧ Closing ys tail ∧ Shape .code tail := by
  induction xs with
  | nil => exact ⟨[], [], [], rfl, List.not_mem_nil, .inl ⟨rfl,rfl⟩, trivial⟩
  | cons x xs ih =>
    obtain ⟨c,rfl⟩ := shape.literal (by decide)
    by_cases q : c = '"'
    · subst c; exact ⟨[], _, xs, rfl, List.not_mem_nil, .inr rfl, shape.step⟩
    have next : Shape .quoted xs := by simpa [Lexical.stepMode, q] using shape.step
    obtain ⟨cs,ys,tail,eq,no,close,rest⟩ := ih next
    exact ⟨c::cs,ys,tail,by rw [eq]; rfl,by simp [Ne.symm q, no],close,rest⟩

theorem Closing.suffix (h : Closing ys tail) : tail <:+ ys := by
  rcases h with ⟨rfl,rfl⟩ | rfl
  · exact List.suffix_refl _
  · exact List.suffix_cons _ _

def quoted := Spec.Parser.splitStatement.split false true

private theorem quoted_cons {c : Char} (q : c ≠ '"') (xs : Code) :
    quoted (.char c :: xs) = (.char c :: (quoted xs).1, (quoted xs).2) := by
  simp [quoted, Spec.Parser.splitStatement.split, q]

theorem split_quote (xs : Code) :
    splitArgs (.char '"' :: xs) = (.char '"' :: (quoted xs).1, (quoted xs).2) := by
  rw [splitArgs, Spec.Parser.splitStatement.split]
  rfl

theorem quoted_parts (q : '"' ∉ cs) (close : Closing ys tail) :
    let part := quoted (chars cs ++ ys)
    part.1.takeWhile (· != .char '"') = chars cs ∧
    part.1.drop (cs.length+1) = (splitArgs tail).1 ∧
    (splitArgs tail).1.length ≤ part.1.length ∧ (splitArgs tail).2 = part.2 := by
  induction cs with
  | nil =>
    rcases close with ⟨rfl,rfl⟩ | rfl
    · exact ⟨rfl,rfl,Nat.le_refl _,rfl⟩
    · have eq : quoted (.char '"' :: tail) = (.char '"' :: (splitArgs tail).1, (splitArgs tail).2) := by
        rw [quoted, Spec.Parser.splitStatement.split]
        rfl
      simp [chars, eq]
  | cons c cs ih =>
    have ne : c ≠ '"' := by intro e; exact q (by simp [e])
    obtain ⟨take,drop,len,rest⟩ := ih (fun h => q (List.mem_cons_of_mem _ h))
    simp only [chars, List.map_cons, List.cons_append, quoted_cons ne, List.length_cons,
      List.drop_succ_cons, List.takeWhile_cons]
    rw [ite_eq_left (by simp [ne]), take, drop, rest]
    exact ⟨rfl,rfl,Nat.le.step len,rfl⟩

private theorem extent (q : '"' ∉ cs) (close : Closing ys tail) :
    (chars cs ++ ys).length + (splitArgs tail).1.length =
      tail.length + (quoted (chars cs ++ ys)).1.length := by
  induction cs with
  | nil =>
    rcases close with ⟨rfl,rfl⟩ | rfl
    · rfl
    · have eq : quoted (.char '"' :: tail) = (.char '"' :: (splitArgs tail).1,(splitArgs tail).2) := by
        rw [quoted,Spec.Parser.splitStatement.split]; rfl
      simp [chars,eq]; omega
  | cons c cs ih =>
    have ne : c ≠ '"' := by intro e; exact q (by simp [e])
    have step := ih (fun h => q (List.mem_cons_of_mem _ h))
    simp only [chars,List.map_cons,List.cons_append,quoted_cons ne,List.length_cons] at step ⊢
    omega

theorem consumed (q : '"' ∉ cs) (close : Closing ys tail) :
    Expression.Consumed (.char '"' :: (chars cs ++ ys)) tail := by
  obtain ⟨_,_,len,rest⟩ := quoted_parts q close
  have sub := close.suffix.trans (List.suffix_append (chars cs) ys)
  have := weight_le sub
  refine ⟨sub.trans (List.suffix_cons _ _), ?_, ?_, ?_, ?_⟩
  · rw [weight_cons, show tokenWeight (.char '"') = 1 from rfl]; omega
  · rw [split_quote]; exact Nat.lt_succ_of_le len
  · rw [split_quote]; exact rest
  · have := extent q close
    rw [split_quote]; simp only [List.length_cons]; omega

theorem quoted_render (s : Spec.State) (p : Spec.Cursor) (n : Nat) (suppress : Bool)
    (q : '"' ∉ cs) (close : Closing ys tail) :
    let part := Spec.place s.column (Spec.expand (chars cs))
    render s p (.char '"' :: (chars cs ++ ys)) (n+1) suppress =
      Spec.emit part.1 (render {s with column := part.2} p (spaces tail) n false) := by
  obtain ⟨take,drop,_,rest⟩ := quoted_parts q close
  dsimp only [render]
  rw [split_quote, split_spaces]
  dsimp only
  rw [Spec.Parser.printItems.loop]
  dsimp only
  rw [take, show (chars cs).length = cs.length from List.length_map Token.char, drop, rest,
    items, Spec.printItems.render]
  rfl

theorem literal_bytes (ok : Store.CodeOK (chars cs)) :
    encoded (Spec.expand (chars cs)) = packed (chars cs) ∧
    (Spec.expand (chars cs)).length = cs.length ∧ size (chars cs) = cs.length := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨text,len,count⟩ := ih ok.tail
    have pr := ok c (by simp [chars])
    have hd := Display.singleton pr.2
    change encoded (Spec.expand (.char c :: chars cs)) = _ ∧
      (Spec.expand (.char c :: chars cs)).length = _ ∧ size (.char c :: chars cs) = _
    rw [show Spec.expand (.char c :: chars cs) = String.singleton c ++ Spec.expand (chars cs)
      by
        rw [Listing.expand, Listing.text]
        have ne : ((chars cs).head? == some (Token.keyword .otherwise)) = false := by cases cs <;> rfl
        rw [ne, Bool.and_false, ite_eq_right (by decide)], encoded_append, hd, text, String.length_append,
      String.length_singleton, len, size_cons, count, List.length_cons]
    exact ⟨rfl, Nat.add_comm _ _, Nat.add_comm 1 _⟩

end GWBasic.Proofs.Interactive.Entry.Flow.Printing
