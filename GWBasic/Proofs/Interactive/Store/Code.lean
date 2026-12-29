import GWBasic.Proofs.Interactive.FinishScan

/-! Printable source characters occupy a disjoint range from all the
token tags. Numeric payloads may contain any byte, including zero. -/

namespace GWBasic.Proofs.Interactive.Entry.Store

open Spec Spec.Tokenizer

def Printable (c : Char) := 32 ≤ c.toNat ∧ c.toNat ≤ 126
def Text (xs : List Char) := ∀ c ∈ xs, Printable c
def CodeOK (ts : Code) := ∀ c, Token.char c ∈ ts → Printable c

variable {xs ys : List Char} {c : Char} {ts us : Code}

theorem Text.sub (h : Text xs) (sub : ys ⊆ xs) : Text ys :=
  fun c hc => h c (sub hc)

theorem Text.tail (h : Text xs) : Text xs.tail :=
  h.sub (fun _ hc => List.mem_of_mem_tail hc)

theorem Text.take (h : Text xs) (p : Char → Bool) : Text (xs.takeWhile p) :=
  h.sub (List.takeWhile_subset _)

theorem Text.skip (h : Text xs) (p : Char → Bool) : Text (xs.dropWhile p) :=
  h.sub (List.dropWhile_subset _)

theorem Text.drop (h : Text xs) (n) : Text (xs.drop n) := h.sub (List.drop_subset _ _)

theorem Text.cons (h : Text xs) (hc : Printable c) : Text (c :: xs) := by
  intro d hd
  rcases List.mem_cons.mp hd with rfl | hd
  · exact hc
  · exact h d hd

theorem Text.upper (h : Text xs) : Text (xs.map Char.toUpper) := by
  intro d hd
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hd
  have check : ∀ b : UInt8, 32 ≤ b.toNat → b.toNat ≤ 126 →
      32 ≤ (Char.ofNat b.toNat).toUpper.toNat ∧ (Char.ofNat b.toNat).toUpper.toNat ≤ 126 := by
    decide +kernel
  obtain ⟨lo, hi⟩ := h c hc
  have eq : c.toNat.toUInt8.toNat = c.toNat := by change c.toNat % 256 = _; omega
  specialize check c.toNat.toUInt8
  rw [eq, Char.ofNat_toNat] at check
  exact check lo hi

theorem Text.tokens (h : Text xs) : CodeOK (xs.map Token.char) := by
  simpa [CodeOK, Text] using h

@[simp] theorem text_nil : Text [] := by simp [Text]
@[simp] theorem code_nil : CodeOK [] := by simp [CodeOK]
@[simp] theorem code_keyword (k : Keyword) : CodeOK (.keyword k :: ts) ↔ CodeOK ts := by
  simp [CodeOK]
@[simp] theorem code_numeric (v : Value) : CodeOK [.numeric v] := by simp [CodeOK]

theorem CodeOK.sub (h : CodeOK ts) (sub : us ⊆ ts) : CodeOK us :=
  fun c hc => h c (sub hc)

theorem CodeOK.append (h : CodeOK ts) (g : CodeOK us) : CodeOK (ts ++ us) := by
  intro c hc
  exact (List.mem_append.mp hc).elim (h c) (g c)

private theorem formatted (n : Nat) : Text (toString n).toList := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, Nat.toDigits]
  suffices ∀ fuel n xs, Text xs → Text (Nat.toDigitsCore 10 fuel n xs) from
    this _ _ _ text_nil
  intro fuel
  induction fuel with
  | zero => intro n xs h; exact h
  | succ k ih =>
    intro n xs h
    have d : Printable (n % 10).digitChar := by
      have check : ∀ b : Fin 10, 32 ≤ b.val.digitChar.toNat ∧ b.val.digitChar.toNat ≤ 126 := by
        decide +kernel
      exact check ⟨_, Nat.mod_lt n (by decide : 0 < 10)⟩
    rw [Nat.toDigitsCore.eq_2]
    dsimp only
    split
    · exact h.cons d
    · exact ih _ _ (h.cons d)

private theorem digits_ok (h : Text xs) : Text (digits xs).2 := by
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

private theorem exponent_ok (h : Text xs) : Text (exponent xs).2 := by
  have dropPercent {ys : List Char} (ok : Text ys) :
      Text (match ys.dropWhile (· == ' ') with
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

private theorem suffix_ok (h : Text xs) : Text (suffix xs).2 := by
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

private theorem decimal_ok (h : Text xs) (target : Bool) :
    CodeOK (decimal target xs).1 ∧ Text (decimal target xs).2.1 := by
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

private theorem data_ok (h : Text xs) (q : Bool) :
    Text (dataFields q xs).1 ∧ Text (dataFields q xs).2 := by
  induction xs generalizing q with
  | nil => exact ⟨h, h⟩
  | cons c xs ih =>
    rw [dataFields]
    split
    · exact ⟨text_nil, h⟩
    · obtain ⟨a, b⟩ := ih h.tail (if c == '"' then !q else q)
      exact ⟨a.cons (h c (by simp)), b⟩

private theorem spaced_ok (h : Text xs) (eq : spacedGoto xs = some ys) : Text ys := by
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

private theorem word_ok (h : Text (c :: xs)) :
    CodeOK (word c xs).1 ∧ Text (word c xs).2 := by
  have name : Text (c :: xs.takeWhile wordChar) :=
    (Text.take (xs := xs) h.tail _).cons (h _ (by simp))
  have rest := h.drop (c :: xs.takeWhile wordChar).length
  dsimp only [word]
  split
  · exact ⟨(code_keyword _).mpr rest.tokens, text_nil⟩
  · have ⟨fields, tail⟩ := data_ok rest false
    exact ⟨(code_keyword _).mpr fields.tokens, tail⟩
  · exact ⟨by simp [CodeOK, Printable], rest⟩
  · exact ⟨by simp, rest⟩
  · split
    · rename_i eq
      refine ⟨by simp, ?_⟩
      split at eq
      · exact spaced_ok rest eq
      · contradiction
    · rw [String.toList_ofList]
      exact ⟨name.upper.tokens, rest⟩

private theorem radix_ok (h : Text xs) :
    ((radix xs).1 = .hex ∨ (radix xs).1 = .octal) ∧ Text (radix xs).2 := by
  have ok (base : Token) {ys : List Char} (k : Text ys) (hb : base = .hex ∨ base = .octal) :
      let rest := ys.dropWhile (· == '0')
      (base = .hex ∨ base = .octal) ∧
        Text (if ys != rest && !rest.head?.any (radixDigit base) then '0' :: rest else rest) := by
    refine ⟨hb, ?_⟩
    split
    · exact (k.skip _).cons (by unfold Printable; decide)
    · exact k.skip _
  dsimp only [radix]
  split
  · split
    · exact ok .hex h.tail (.inl rfl)
    · split
      · exact ok .octal h.tail (.inr rfl)
      · exact ok .octal h (.inr rfl)
  · exact ok .octal h (.inr rfl)

private theorem read_ok (h : Text (c :: xs)) :
    CodeOK (Tokenizer.read c xs).1 ∧ Text (Tokenizer.read c xs).2 := by
  have rest : Text xs := h.tail
  have quote : Printable '"' := by unfold Printable; decide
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

private theorem chunk_ok (h : Text (c :: xs)) (target : Bool) :
    CodeOK (chunk target c xs).1 ∧ Text (chunk target c xs).2.1 := by
  dsimp only [chunk]
  split
  · exact decimal_ok h target
  · exact read_ok h

theorem scan_ok (h : Text xs) : CodeOK (Tokenizer.scan xs) := by
  have loop (fuel : Nat) (target : Bool) {ys} (ok : Text ys) :
      CodeOK (scanLine.loop fuel target ys).1 := by
    induction fuel generalizing target ys with
    | zero => exact code_nil
    | succ k ih =>
      cases ys with
      | nil => exact code_nil
      | cons c ys =>
        have ⟨ts, tail⟩ := chunk_ok ok target
        rw [scanLine.loop]
        exact ts.append (ih _ tail)
  apply loop
  intro c hc
  exact h _ (List.mem_reverse.mp ((List.dropWhile_subset _) (List.mem_reverse.mp hc)))

theorem source_ok {body} (source : Source body) : CodeOK body := by
  obtain ⟨xs, ok, rfl⟩ := source
  apply scan_ok
  intro c hc
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hc
  rw [Printable, Reader.char_code]
  exact ok.printable b hb

end GWBasic.Proofs.Interactive.Entry.Store
