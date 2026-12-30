import GWBasic.Proofs.Text.LiteralSize

/-! The second pass sees tokens, while the first pass sees source
characters. They select the same identifiers and the same radix digits. -/

namespace GWBasic.Proofs.Text.Measure

open Spec (Code Token Keyword identifier wordChar textKeywords)
open Spec.Tokenizer
open Interactive (tokenBytes)
open Interactive.Entry.Flow.Lexical (taken drop_taken)

variable {cs ds : List Char} {xs : Code} {cost : Nat} {c : Char}

def matchesChar (p : Char → Bool) : Token → Bool
  | .char c => p c
  | _ => false

private theorem stops {p : Char → Bool} (zero : p '0') (sep : p ':' = false)
    (up : ∀ a : Char, p a.toUpper = p a) (edge : Boundary (cs.dropWhile p) xs) :
    xs.takeWhile (matchesChar p) = [] := by
  cases h : cs.dropWhile p with
  | nil => rw [edge.empty h]; rfl
  | cons a rest =>
    have stop := List.head?_dropWhile_not p cs
    rw [h] at stop
    change p a = false at stop
    have head := edge.head a rest h
    cases xs with
    | nil => rfl
    | cons t xs =>
      cases t with
      | char y =>
        have no : p y = false := by
          rcases head y xs rfl with rfl | rfl | rfl | rfl
          · simp [zero] at stop
          · exact sep
          · exact stop
          · rw [up, stop]
        simp [matchesChar, no]
      | _ => rfl

theorem take_chars (p : Char → Bool) (zero : p '0') (sep : p ':' = false)
    (up : ∀ a : Char, p a.toUpper = p a) (all : ∀ d ∈ ds, p d)
    (edge : Boundary (cs.dropWhile p) xs) :
    ((ds.map Char.toUpper).map Token.char ++ xs).takeWhile (matchesChar p) =
      (ds.map Char.toUpper).map Token.char := by
  induction ds with
  | nil => exact stops zero sep up edge
  | cons d ds ih =>
    have ok := all d (by simp)
    simp [matchesChar, up, ok]
    simpa [matchesChar] using ih (fun a h => all a (by simp [h]))

private theorem expand_chars (cs : List Char) :
    Spec.expand (cs.map Token.char) = String.ofList cs := by
  apply String.toList_inj.mp
  rw [String.toList_ofList]
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.map_cons, Spec.expand]; simp [String.toList_append, ih]

theorem reserved (c : Char) (cs : List Char) :
    (wordByte ((c :: cs).map Token.char)).isSome =
      textKeywords.contains (String.ofList (c :: cs)) := by
  have words : textKeywords = AArch64.Interpreter.textKeywords.map (·.word) := by decide +kernel
  change ((AArch64.Interpreter.textKeywords.find? fun k =>
    k.word == Spec.expand ((c :: cs).map Token.char)).map (·.token.toUInt8)).isSome = _
  rw [expand_chars, words, List.contains_map, Option.isSome_map, List.isSome_find?]
  congr 1
  funext k
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, eq_comm]

private theorem name (alpha : c.isAlpha) (cont : Counted (cs.dropWhile wordChar) xs cost) :
    let ds := (c :: cs.takeWhile wordChar).map Char.toUpper
    Counts false false (ds.map Token.char ++ xs)
      ((chunkBytes c (ds.map Token.char)).length + cost) := by
  let tail := (cs.takeWhile wordChar).map Char.toUpper
  let ds := c.toUpper :: tail
  have all : ∀ a ∈ c :: cs.takeWhile wordChar, wordChar a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | m
    · simp [wordChar, alpha]
    · exact taken m
  have chars := take_chars wordChar rfl rfl (fun a => (upper a).2.1) all cont.toBoundary
  have id : identifier (ds.map Token.char ++ xs) = (String.ofList ds, xs) := by
    change (Spec.expand ((ds.map Token.char ++ xs).takeWhile (matchesChar wordChar)),
      (ds.map Token.char ++ xs).drop ((ds.map Token.char ++ xs).takeWhile (matchesChar wordChar)).length) = _
    change (ds.map Token.char ++ xs).takeWhile (matchesChar wordChar) = ds.map Token.char at chars
    rw [chars, expand_chars, List.drop_left]
  have yes := (upper c).1.trans alpha
  have ne : c.toUpper ≠ '\'' := fun eq => by rw [eq] at yes; contradiction
  have qt : c.toUpper ≠ '"' := fun eq => by rw [eq] at yes; contradiction
  have col : c.toUpper ≠ ':' := fun eq => by rw [eq] at yes; contradiction
  change Counts false false (ds.map Token.char ++ xs)
    ((chunkBytes c (ds.map Token.char)).length + cost)
  have length : xs.length < (ds.map Token.char ++ xs).length := by simp [ds]; omega
  have packed := reserved c.toUpper tail
  change (wordByte (ds.map Token.char)).isSome = textKeywords.contains (String.ofList ds) at packed
  apply next cont.counts length
  intro i n
  change identifier (.char c.toUpper :: (tail.map Token.char ++ xs)) = _ at id
  simp only [chunkBytes, alpha, ↓reduceIte]
  cases found : wordByte (ds.map Token.char) with
  | some b =>
    rw [found] at packed
    have ok : textKeywords.contains (String.ofList ds) = true := packed.symm
    simp [ds] at ok
    simp [ds, step, qt, col, yes, id, Token.size, ok]
  | none =>
    rw [found] at packed
    have no : textKeywords.contains (String.ofList ds) = false := packed.symm
    rw [chars_length]
    simp [ds] at no
    simp [ds, step, qt, col, yes, id, Token.size, no]
    rw [Nat.add_comm 1]

private theorem tagged {k : Keyword} (r : k ≠ .rem) (d : k ≠ .data)
    (alpha : c.isAlpha) (h : Counts false false xs cost) :
    Counts false false (.keyword k :: xs) ((chunkBytes c [.keyword k]).length + cost) := by
  simp only [chunkBytes, alpha, ↓reduceIte, wordByte]
  exact keyword r d h

theorem words (alpha : c.isAlpha) (cont : Counted (word c cs).2 xs cost) :
    Counts false false ((word c cs).1 ++ xs) ((chunkBytes c (word c cs).1).length + cost) := by
  dsimp only [word] at cont ⊢
  simp only [List.length_cons, List.drop_succ_cons, drop_taken] at cont ⊢
  generalize Keyword.read (String.ofList (List.map Char.toUpper (c :: List.takeWhile wordChar cs))) = kw at cont ⊢
  cases kw with
  | some k =>
    cases k <;> try exact tagged (by decide) (by decide) alpha cont.counts
    · obtain ⟨rfl,rfl⟩ := cont.end_of_line rfl
      simp only [chunkBytes, alpha, ↓reduceIte, wordByte, List.flatMap_cons, List.append_nil,
        List.length_append, chars_length, Nat.add_zero]
      exact remark _
    · simp only [chunkBytes, alpha, ↓reduceIte, wordByte, List.flatMap_cons, List.cons_append,
        List.length_append, chars_length, Nat.add_assoc]
      exact next (fields false cont) (by simp) (fun _ _ => rfl)
    · have skip : wordByte [.char ':', .keyword .otherwise] = none := by decide +kernel
      simp only [chunkBytes, alpha, ↓reduceIte, skip, List.cons_append, List.nil_append]
      change Counts false false _ (2 + cost)
      rw [show 2 + cost = 1 + (1 + cost) by omega]
      exact regular (by decide) (by decide) rfl (keyword (by decide) (by decide) cont.counts)
  | none =>
    dsimp only at cont ⊢
    generalize (if String.ofList (List.map Char.toUpper (c :: List.takeWhile wordChar cs)) == "GO" then
      spacedGoto (cs.dropWhile wordChar) else none) = go at cont ⊢
    cases go with
    | some => exact tagged (by decide) (by decide) alpha cont.counts
    | none =>
      simp only [String.toList_ofList]
      exact name alpha cont

end GWBasic.Proofs.Text.Measure
