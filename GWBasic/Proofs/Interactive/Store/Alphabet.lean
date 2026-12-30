import GWBasic.Spec.Tokenizer

/-! Ordinary source text starts at ASCII 32. Normalized INPUT replies start
at ASCII 33. Both bounds survive scanning, including the characters emitted
when a number is formatted as a line reference. -/

namespace GWBasic.Proofs.Interactive.Entry.Store.Alphabet

open Spec Spec.Tokenizer

def lower (tight : Bool) : Nat := if tight then 33 else 32

def Printable (tight : Bool) (c : Char) := lower tight ≤ c.toNat ∧ c.toNat ≤ 126
def Text (tight : Bool) (xs : List Char) := ∀ c ∈ xs, Printable tight c
def CodeOK (tight : Bool) (ts : Code) := ∀ c, Token.char c ∈ ts → Printable tight c

variable {tight : Bool}
variable {xs ys : List Char} {c : Char} {ts us : Code}

theorem Text.sub (h : Text tight xs) (sub : ys ⊆ xs) : Text tight ys :=
  fun c hc => h c (sub hc)

theorem Text.tail (h : Text tight xs) : Text tight xs.tail :=
  h.sub (fun _ hc => List.mem_of_mem_tail hc)

theorem Text.take (h : Text tight xs) (p : Char → Bool) : Text tight (xs.takeWhile p) :=
  h.sub (List.takeWhile_subset _)

theorem Text.skip (h : Text tight xs) (p : Char → Bool) : Text tight (xs.dropWhile p) :=
  h.sub (List.dropWhile_subset _)

theorem Text.drop (h : Text tight xs) (n) : Text tight (xs.drop n) := h.sub (List.drop_subset _ _)

theorem Text.cons (h : Text tight xs) (hc : Printable tight c) : Text tight (c :: xs) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hc
  · exact h d hd

theorem Text.upper (h : Text tight xs) : Text tight (xs.map Char.toUpper) := by
  intro d hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  have check : ∀ b : UInt8, lower tight ≤ b.toNat → b.toNat ≤ 126 →
      lower tight ≤ (Char.ofNat b.toNat).toUpper.toNat ∧ (Char.ofNat b.toNat).toUpper.toNat ≤ 126 := by
    cases tight <;> decide +kernel
  obtain ⟨lo, hi⟩ := h c hc
  have eq : c.toNat.toUInt8.toNat = c.toNat := by change c.toNat % 256 = _; omega
  specialize check c.toNat.toUInt8
  rw [eq, Char.ofNat_toNat] at check
  exact check lo hi

theorem Text.tokens (h : Text tight xs) : CodeOK tight (xs.map Token.char) := by
  simpa [CodeOK, Text] using h

@[simp] theorem text_nil : Text tight [] := by simp [Text]
@[simp] theorem code_nil : CodeOK tight [] := by simp [CodeOK]
@[simp] theorem code_keyword (k : Keyword) : CodeOK tight (.keyword k :: ts) ↔ CodeOK tight ts := by
  simp [CodeOK]
@[simp] theorem code_numeric (v : Value) : CodeOK tight [.numeric v] := by simp [CodeOK]

theorem CodeOK.sub (h : CodeOK tight ts) (sub : us ⊆ ts) : CodeOK tight us :=
  fun c hc => h c (sub hc)

theorem CodeOK.append (h : CodeOK tight ts) (g : CodeOK tight us) : CodeOK tight (ts ++ us) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (h c) (g c)

private theorem formatted (n : Nat) : Text tight (toString n).toList := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits]
  suffices ∀ fuel n xs, Text tight xs → Text tight (Nat.toDigitsCore 10 fuel n xs) from
    this _ _ _ text_nil
  intro fuel
  induction fuel with
  | zero => intro n xs h; exact h
  | succ k ih =>
    intro n xs h
    have d : Printable tight (n % 10).digitChar := by
      have check : ∀ b : Fin 10, lower tight ≤ b.val.digitChar.toNat ∧ b.val.digitChar.toNat ≤ 126 := by
        cases tight <;> decide +kernel
      exact check ⟨_, Nat.mod_lt n (by decide : 0 < 10)⟩
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    split
    · exact h.cons d
    · exact ih _ _ (h.cons d)

private theorem digits_ok (h : Text tight xs) : Text tight (digits xs).2 := by
  induction xs with
  | nil => exact h
  | cons c xs ih =>
    specialize ih h.tail
    rw [digits]
    generalize digits xs = z at *
    obtain ⟨ds, rest⟩ := z
    dsimp only
    split
    · exact ih
    split
    · split
      · exact h
      · exact ih
    · exact h

private theorem exponent_ok (h : Text tight xs) : Text tight (exponent xs).2 := by
  have dropPercent {ys : List Char} (ok : Text tight ys) :
      Text tight (match ys.dropWhile (· == ' ') with
        | '%' :: more => more
        | _ => ys) := by
    have after := ok.skip (· == ' ')
    split
    · rename_i _ eq
      rw [eq] at after
      exact after.tail
    · exact ok
  dsimp only [exponent]
  apply dropPercent
  apply digits_ok
  split <;> first | exact h | exact h.tail

private theorem suffix_ok (h : Text tight xs) : Text tight (suffix xs).2 := by
  have after := h.skip (· == ' ')
  unfold suffix
  split
  all_goals try exact h
  all_goals
    rename_i eq
    rw [eq] at after
    first
    | exact after.tail
    | dsimp only; split
      · exact h
      · split
        · exact exponent_ok after.tail
        · exact h

private theorem decimal_ok (h : Text tight xs) (target : Bool) :
    CodeOK tight (decimal target xs).1 ∧ Text tight (decimal target xs).2.1 := by
  have rest := digits_ok h
  simp only [decimal, Id.run, pure, Pure.pure]
  generalize digits xs = z at *
  obtain ⟨ds, ys⟩ := z
  dsimp only at rest ⊢
  split
  · exact ⟨(formatted _).tokens, rest⟩
  have after := rest.skip (· == ' ')
  generalize eq : ys.dropWhile (· == ' ') = zs at *
  split
  · have tail := suffix_ok (digits_ok after.tail)
    dsimp only at tail ⊢
    split <;> exact ⟨code_numeric _, tail⟩
  · dsimp only
    split <;> exact ⟨code_numeric _, suffix_ok rest⟩

private theorem data_ok (h : Text tight xs) (q : Bool) :
    Text tight (dataFields q xs).1 ∧ Text tight (dataFields q xs).2 := by
  induction xs generalizing q with
  | nil => exact ⟨h, h⟩
  | cons c xs ih =>
    rw [dataFields]
    split
    · exact ⟨text_nil, h⟩
    · obtain ⟨a, b⟩ := ih h.tail (if c == '"' then !q else q)
      exact ⟨a.cons (h c (by simp)), b⟩

private theorem spaced_ok (h : Text tight xs) (eq : spacedGoto xs = some ys) : Text tight ys := by
  unfold spacedGoto at eq
  split at eq <;> try contradiction
  rename_i more
  have rest := Text.skip (xs := more) h.tail (· == ' ')
  split at eq <;> try contradiction
  rename_i hx
  rw [hx] at rest
  simp [guard] at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  cases eq
  exact rest.tail.tail

private theorem word_ok (h : Text tight (c :: xs)) :
    CodeOK tight (word c xs).1 ∧ Text tight (word c xs).2 := by
  have name : Text tight (c :: xs.takeWhile wordChar) :=
    (Text.take (xs := xs) h.tail _).cons (h _ (by simp))
  have rest := h.drop (c :: xs.takeWhile wordChar).length
  dsimp only [word]
  split
  · exact ⟨(code_keyword _).mpr rest.tokens, text_nil⟩
  · have ⟨fields, tail⟩ := data_ok rest false
    exact ⟨(code_keyword _).mpr fields.tokens, tail⟩
  · exact ⟨by cases tight <;> simp [CodeOK, Printable, lower], rest⟩
  · exact ⟨by simp, rest⟩
  · split
    · rename_i eq
      refine ⟨by simp, ?_⟩
      split at eq
      · exact spaced_ok rest eq
      · contradiction
    · rw [String.toList_ofList]
      exact ⟨name.upper.tokens, rest⟩

private theorem radix_ok (h : Text tight xs) :
    ((radix xs).1 = .hex ∨ (radix xs).1 = .octal) ∧ Text tight (radix xs).2 := by
  have ok (base : Token) {ys : List Char} (k : Text tight ys) (hb : base = .hex ∨ base = .octal) :
      let rest := ys.dropWhile (· == '0')
      (base = .hex ∨ base = .octal) ∧
        Text tight (if ys != rest && !rest.head?.any (radixDigit base) then '0' :: rest else rest) := by
    refine ⟨hb, ?_⟩
    split
    · exact (k.skip _).cons (by unfold Printable; cases tight <;> decide)
    · exact k.skip _
  dsimp only [radix]
  split
  · split
    · exact ok .hex h.tail (.inl rfl)
    · split
      · exact ok .octal h.tail (.inr rfl)
      · exact ok .octal h (.inr rfl)
  · exact ok .octal h (.inr rfl)

private theorem read_ok (h : Text tight (c :: xs)) :
    CodeOK tight (Tokenizer.read c xs).1 ∧ Text tight (Tokenizer.read c xs).2 := by
  have rest : Text tight xs := h.tail
  have quote : Printable tight '"' := by unfold Printable; cases tight <;> decide
  unfold Tokenizer.read
  split
  · exact ⟨h.tokens, text_nil⟩
  · have first := (rest.take (· != '"')).cons quote
    dsimp only [quoted]
    refine ⟨Text.tokens ?_, (rest.drop _).tail⟩
    split
    · simpa using first
    · intro ch hc
      rcases List.mem_append.mp hc with left | right
      · exact first ch left
      · obtain rfl := List.mem_singleton.mp right
        exact quote
  · exact ⟨by simp, rest⟩
  · have ⟨tag, tail⟩ := radix_ok rest
    dsimp only
    refine ⟨?_, tail.drop _⟩
    have digits := (tail.take (radixDigit (radix xs).1)).upper.tokens
    rw [List.map_map] at digits
    rcases tag with tag | tag <;> simp only [tag, CodeOK, List.mem_cons,
      reduceCtorEq, false_or] at digits ⊢ <;> exact digits
  · split
    · exact word_ok h
    · exact ⟨by simpa [CodeOK] using h c (by simp), rest⟩

theorem chunk_ok (h : Text tight (c :: xs)) (target : Bool) :
    CodeOK tight (chunk target c xs).1 ∧ Text tight (chunk target c xs).2.1 := by
  dsimp only [chunk]
  split
  · exact decimal_ok h target
  · exact read_ok h

end GWBasic.Proofs.Interactive.Entry.Store.Alphabet
