import GWBasic.Proofs.Text.NameSize
import GWBasic.Proofs.Text.Record

/-! The capacity and allocation tests use the byte size of the stored
record, even when the source-level code keeps words as characters. -/

namespace GWBasic.Proofs.Text.Measure

open Spec (Code Token)
open Spec.Tokenizer
open Interactive (tokenBytes token_size)
open Interactive.Entry.Flow.Lexical (taken drop_taken)

variable {cs : List Char} {xs : Code} {cost : Nat} {c : Char} {target : Bool}

private theorem base {t : Token} (tag : t = .hex ∨ t = .octal)
    (cont : Counted (cs.dropWhile (radixDigit t)) xs cost) :
    let ds := ((cs.takeWhile (radixDigit t)).map Char.toUpper).map Token.char
    Counts false false (t :: (ds ++ xs)) ((tokenBytes t ++ ds.flatMap tokenBytes).length + cost) := by
  let ds := ((cs.takeWhile (radixDigit t)).map Char.toUpper).map Token.char
  have up : ∀ a : Char, radixDigit t a.toUpper = radixDigit t a := by
    intro a
    rcases tag with rfl | rfl
    · exact (upper a).2.2.1
    · exact (upper a).2.2.2
  have take : (ds ++ xs).takeWhile (digit t) = ds :=
    take_chars (radixDigit t) (by rcases tag with rfl | rfl <;> rfl)
      (by rcases tag with rfl | rfl <;> rfl) up (fun _ m => taken m) cont.toBoundary
  have one : (tokenBytes t).length = 1 := by rcases tag with rfl | rfl <;> rfl
  have len : (ds.flatMap tokenBytes).length = ds.length := by
    unfold ds; rw [chars_length, List.length_map, List.length_map, List.length_map]
  change Counts false false (t :: (ds ++ xs)) ((tokenBytes t ++ ds.flatMap tokenBytes).length + cost)
  rw [List.length_append, one, len]
  apply next cont.counts (by simp; omega)
  intro i n
  rcases tag with rfl | rfl <;>
    simp [step, take, Token.size, Nat.add_assoc]

private theorem radix_size (cont : Counted (Spec.Tokenizer.read '&' cs).2 xs cost) :
    Counts false false ((Spec.Tokenizer.read '&' cs).1 ++ xs)
      (((Spec.Tokenizer.read '&' cs).1.flatMap tokenBytes).length + cost) := by
  have tag : (radix cs).1 = .hex ∨ (radix cs).1 = .octal := by
    dsimp only [radix]
    split <;> repeat' first | exact .inl rfl | exact .inr rfl | split
  simp only [Spec.Tokenizer.read, drop_taken, List.cons_append, List.flatMap_cons] at cont ⊢
  simpa only [List.map_map, Function.comp_def] using base tag (cs := (radix cs).2) cont

private theorem read_size (cont : Counted (Spec.Tokenizer.read c cs).2 xs cost) :
    Counts false false ((Spec.Tokenizer.read c cs).1 ++ xs)
      ((chunkBytes c (Spec.Tokenizer.read c cs).1).length + cost) := by
  by_cases ap : c = '\''
  · subst c
    obtain ⟨rfl,rfl⟩ := cont.end_of_line rfl
    rw [chunkBytes_literal rfl]
    simp only [Spec.Tokenizer.read, chars_length, List.append_nil, List.length_cons, Nat.add_zero]
    rw [Nat.add_comm _ 1]
    exact apostrophe _
  by_cases qt : c = '"'
  · subst c; rw [chunkBytes_literal rfl]; exact string cont
  by_cases short : c = '?'
  · subst c; rw [chunkBytes_literal rfl]
    exact keyword (k := .print) (by decide) (by decide) cont.counts
  by_cases amp : c = '&'
  · subst c; rw [chunkBytes_literal rfl]; exact radix_size cont
  simp only [Spec.Tokenizer.read] at cont ⊢
  split
  · rename_i alpha
    rw [ite_eq_left alpha] at cont
    exact words alpha cont
  · rename_i no
    have alpha := Bool.eq_false_iff.mpr no
    rw [ite_eq_right no] at cont
    rw [chunkBytes_literal alpha]
    exact regular qt ap alpha cont.counts

private theorem digits_size (n : Nat) (h : Counts false false xs cost) :
    Counts false false ((toString n).toList.map Token.char ++ xs) ((toString n).toList.length + cost) := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits]
  suffices ∀ fuel n cs, Counts false false (List.map Token.char cs ++ xs) (cs.length + cost) →
      Counts false false ((Nat.toDigitsCore 10 fuel n cs).map Token.char ++ xs)
        ((Nat.toDigitsCore 10 fuel n cs).length + cost) from this _ _ [] (by simpa)
  intro fuel
  induction fuel with
  | zero => intro n cs h; exact h
  | succ k ih =>
    intro n cs rest
    have d : ∀ b : Fin 10, b.val.digitChar.isAlpha = false ∧ b.val.digitChar ≠ '"' ∧
        b.val.digitChar ≠ '\'' := by decide +kernel
    obtain ⟨low,q,a⟩ := d ⟨n % 10, Nat.mod_lt _ (by decide)⟩
    have ok : Counts false false (List.map Token.char ((n%10).digitChar :: cs) ++ xs)
        (((n%10).digitChar :: cs).length + cost) := by
      rw [List.length_cons, Nat.add_comm _ 1, Nat.add_assoc]
      exact regular q a low rest
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    split
    · exact ok
    · exact ih _ _ ok

private theorem number (cont : Counted (decimal target cs).2.1 xs cost) :
    Counts false false ((decimal target cs).1 ++ xs)
      (((decimal target cs).1.flatMap tokenBytes).length + cost) := by
  have rest := cont.counts
  simp only [decimal, Id.run, pure, Pure.pure]
  generalize digits cs = z
  obtain ⟨ds, ys⟩ := z
  dsimp only
  split
  · rw [chars_length]
    exact digits_size _ rest
  split <;> simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
    List.nil_append, token_size] <;> exact numeric _ rest

theorem chunk_size (cont : Counted (chunk target c cs).2.1 xs cost) :
    Counts false false ((chunk target c cs).1 ++ xs)
      ((chunkBytes c (chunk target c cs).1).length + cost) := by
  unfold chunk at cont ⊢
  split
  · rename_i test
    rw [ite_eq_left test] at cont
    have plain : c.isAlpha = false := by
      rcases Bool.or_eq_true_iff.mp test with dig | dot
      · have d : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := Char.isDigit_iff_toNat.mp dig
        have all : ∀ b : UInt8, (Char.ofNat b.toNat).isDigit →
            (Char.ofNat b.toNat).isAlpha = false := by decide +kernel
        have eq : Char.ofNat c.toNat.toUInt8.toNat = c := by
          change Char.ofNat (c.toNat % 256) = c
          rw [Nat.mod_eq_of_lt (by omega), Char.ofNat_toNat]
        exact (eq ▸ all c.toNat.toUInt8) dig
      · obtain rfl := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp dot).1).2
        rfl
    rw [chunkBytes_literal plain]
    exact number cont
  · rename_i no
    rw [ite_eq_right no] at cont
    exact read_size cont

theorem loop (fuel : Nat) (target : Bool) (cs : List Char) :
    Counts false false (scanLine.loop Spec.textKeywords fuel target cs).1
      (stream fuel target cs).length := by
  induction fuel generalizing target cs with
  | zero => exact nil false false
  | succ k ih =>
    cases cs with
    | nil => exact nil false false
    | cons c cs =>
      rw [scanLine.loop, stream]
      dsimp only
      rw [List.length_append]
      exact chunk_size ⟨boundary .., ih _ _⟩

end GWBasic.Proofs.Text.Measure

namespace GWBasic.Proofs.Text.Record

open Interactive

theorem size {packed s m line} (c : AtCommand packed s m line) :
    Spec.textSize (tokens c.scanner).1 = ((body c).map Spec.Token.size).sum := by
  have eq : ((body c).flatMap tokenBytes).length = ((body c).map Spec.Token.size).sum := by
    simp [List.length_flatMap, token_size]
  rw [← eq, encoded, token_source c.source]
  exact (Measure.loop _ _ _).size

end GWBasic.Proofs.Text.Record
