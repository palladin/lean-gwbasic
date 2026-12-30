import GWBasic.Proofs.Text.Boundary

/-! Literal text does not receive keyword compression. The field and
string modes in textSize end at exactly the delimiters the scanner uses. -/

namespace GWBasic.Proofs.Text.Measure

open Spec (Code Token Keyword)
open Spec.Tokenizer
open Interactive (tokenBytes)
open Interactive.Entry.Flow.Lexical (taken)

structure Counted (cs : List Char) (xs : Code) (cost : Nat) : Prop extends Boundary cs xs where
  counts : Counts false false xs cost

variable {cs : List Char} {xs : Code} {cost : Nat} {c : Char} {q d : Bool}

theorem Counted.end_of_line (cont : Counted cs xs cost) (done : cs = []) :
    xs = [] ∧ cost = 0 := by
  have eq := cont.empty done
  have size := cont.counts.size.symm
  rw [eq] at size
  exact ⟨eq,size.trans (nil false false).size⟩

theorem regular (quote : c ≠ '"') (apost : c ≠ '\'') (alpha : c.isAlpha = false)
    (h : Counts false false xs cost) :
    Counts false false (.char c :: xs) (1 + cost) := by
  apply next h (by simp)
  intro i n
  by_cases colon : c = ':'
  · subst c; rfl
  simp [step, quote, alpha, colon, Token.size]

theorem keyword {k : Keyword} (r : k ≠ .rem) (d : k ≠ .data)
    (h : Counts false false xs cost) :
    Counts false false (.keyword k :: xs) (1 + cost) := by
  apply next h (by simp)
  intro i n
  cases k <;> first | contradiction | rfl

theorem numeric (v : Spec.Value) (h : Counts false false xs cost) :
    Counts false false (.numeric v :: xs) ((Token.numeric v).size + cost) :=
  next h (by simp) (fun _ _ => rfl)

theorem chars_length (cs : List Char) :
    ((cs.map Token.char).flatMap tokenBytes).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.flatMap_cons, List.length_append, ih, List.length_cons]
    exact Nat.add_comm 1 _

theorem remark (cs : List Char) :
    Counts false false (.keyword .rem :: cs.map Token.char) (1 + cs.length) := by
  apply last (by simp)
  intro i n
  refine ⟨_,rfl,?_⟩
  change n + 1 + (cs.map Token.char).length = _
  rw [List.length_map, Nat.add_assoc]

theorem apostrophe (cs : List Char) :
    Counts false false (.char '\'' :: cs.map Token.char) (1 + cs.length) := by
  apply last (by simp)
  intro i n
  refine ⟨_,rfl,?_⟩
  change n + 1 + (cs.map Token.char).length = _
  rw [List.length_map, Nat.add_assoc]

private theorem inside (notQuote : ∀ c ∈ cs, c ≠ '"') (h : Counts true false xs cost) :
    Counts true false (cs.map Token.char ++ xs) (cs.length + cost) := by
  induction cs with
  | nil => simpa
  | cons c cs ih =>
    have ne := notQuote c (by simp)
    rw [List.map_cons, List.cons_append, List.length_cons, Nat.add_comm cs.length 1, Nat.add_assoc]
    apply next (ih (fun d hd => notQuote d (by simp [hd]))) (by simp)
    intro i n
    simp [step, ne, Token.size]

private theorem opening (h : Counts true false xs cost) :
    Counts false false (.char '"' :: xs) (1 + cost) :=
  next h (by simp) (fun _ _ => rfl)

theorem string (cont : Counted (quoted cs).2 xs cost) :
    Counts false false ((quoted cs).1 ++ xs) (((quoted cs).1.flatMap tokenBytes).length + cost) := by
  dsimp only [quoted] at cont ⊢
  rw [chars_length]
  simp only [List.map_append, List.map_cons, List.cons_append, List.append_assoc, List.length_append,
    List.length_cons, Nat.add_assoc]
  rw [Nat.add_left_comm _ 1, Nat.add_left_comm _ 1]
  apply opening
  apply inside (fun _ h => bne_iff_ne.mp (taken (p := (· != '"')) h))
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := cont.end_of_line (by simp [List.isEmpty_iff.mp h])
    exact nil true false
  · exact next cont.counts (by simp) (fun _ _ => rfl)

theorem fields (q : Bool) (cont : Counted (dataFields q cs).2 xs cost) :
    Counts q true ((dataFields q cs).1.map Token.char ++ xs) ((dataFields q cs).1.length + cost) := by
  induction cs generalizing q with
  | nil =>
    obtain ⟨rfl,rfl⟩ := cont.end_of_line rfl
    exact nil q true
  | cons c cs ih =>
    rw [dataFields] at cont ⊢
    split
    · rename_i test
      rw [ite_eq_left test] at cont
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at test
      obtain ⟨rfl,rfl⟩ := test
      rcases cont.colon cs rfl with rfl | ⟨ys,rfl⟩
      · have zero := cont.counts.size.symm.trans (nil false false).size
        subst cost
        exact nil false true
      · simp only [List.map_nil, List.nil_append, List.length_nil, Nat.zero_add]
        intro n is bound
        have h := cont.counts n is bound
        cases is with
        | nil => contradiction
        | cons i is =>
          rw [run, List.forIn_cons] at h ⊢
          exact h
    · rename_i no
      rw [ite_eq_right no] at cont
      simp only [List.map_cons, List.cons_append, List.length_cons]
      rw [Nat.add_comm _ 1, Nat.add_assoc]
      apply next (ih _ cont) (by simp)
      intro i n
      by_cases qt : c = '"'
      · subst c; rfl
      cases q <;> simp [step, Token.size, qt] at no ⊢
      all_goals simp_all

end GWBasic.Proofs.Text.Measure
