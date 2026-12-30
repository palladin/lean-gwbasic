import GWBasic.Proofs.Text.Table

/-! Recover the exact source token list from its packed shadow.
Reserved-word markers cannot be confused with source characters. -/

namespace GWBasic.Proofs.Text.Record

open AArch64 Interactive
open Spec (Token Code Keyword)
open Spec.Tokenizer

def expandByte (c : Char) : Code :=
  if c.toNat ≤ 126 then [.char c] else
  match Interpreter.textKeywords.find? (·.token.toUInt8 == c.toNat.toUInt8) with
  | none => [.char c]
  | some k => k.word.toList.map Token.char

def unpackToken : Token → Code
  | .char c => expandByte c
  | t => [t]

def unpack (xs : Code) := xs.flatMap unpackToken

variable {xs : Code} {cs : List Char} {c : Char} {b : UInt8} {target : Bool}

private theorem printable (h : Interactive.Entry.Store.CodeOK xs) : unpack xs = xs := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    have tail := ih (fun a m => h a (List.mem_cons_of_mem _ m))
    rw [unpack, List.flatMap_cons, ← unpack, tail]
    cases t with
    | char d => simp [unpackToken, expandByte, (h d (by simp)).2]
    | _ => rfl

theorem marker_expands (matched : wordByte xs = some b) :
    expandByte (Char.ofNat b.toNat) = (Spec.expand xs).toList.map Token.char := by
  have large := (marker matched).1
  have table : ∀ k ∈ Interpreter.textKeywords,
      (Interpreter.textKeywords.find? (·.token.toUInt8 == k.token.toUInt8)).map (·.word) = some k.word := by decide +kernel
  rw [expandByte, Interactive.Entry.Reader.char_code, ite_eq_right (by omega)]
  rw [show b.toNat.toUInt8 = b by simp]
  unfold wordByte at matched
  split at matched
  · generalize eq : Interpreter.textKeywords.find? _ = kw at matched
    cases kw with
    | none => contradiction
    | some k =>
      have word := List.find?_some eq
      rw [beq_iff_eq] at word
      obtain rfl := Option.some.inj matched
      have same := table _ (List.mem_of_find?_eq_some eq)
      cases back : Interpreter.textKeywords.find? (·.token.toUInt8 == k.token.toUInt8) with
      | none => rw [back] at same; contradiction
      | some found =>
        rw [back] at same
        have spell : found.word = k.word := Option.some.inj same
        dsimp only
        rw [spell,word]
  · contradiction

private theorem letters (cs : List Char) :
    (Spec.expand (cs.map Token.char)).toList.map Token.char = cs.map Token.char := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, Spec.expand]
    simp [String.toList_append, ih]

private theorem word_mark (matched : wordByte (word c cs).1 = some b) :
    (Spec.expand (word c cs).1).toList.map Token.char = (word c cs).1 ∧
      (word c cs).2 = cs.dropWhile Spec.wordChar := by
  dsimp only [word] at matched ⊢
  generalize Keyword.read _ = kw at matched ⊢
  cases kw with
  | some k => cases k <;> contradiction
  | none =>
    dsimp only at matched ⊢
    generalize (if String.ofList (List.map Char.toUpper (c :: List.takeWhile Spec.wordChar cs)) == "GO" then
      spacedGoto ((c :: cs).drop (c :: cs.takeWhile Spec.wordChar).length) else none) = go at matched ⊢
    cases go with
    | some => contradiction
    | none => exact ⟨letters _, by simp [Interactive.Entry.Flow.Lexical.drop_taken]⟩

theorem chunk_mark (legal : Interactive.Entry.Store.Printable c) (alpha : c.isAlpha)
    (matched : wordByte (chunk target c cs).1 = some b) :
    (Spec.expand (chunk target c cs).1).toList.map Token.char = (chunk target c cs).1 ∧
      (chunk target c cs).2.1 = cs.dropWhile Spec.wordChar := by
  have ok : ∀ d : UInt8, (Char.ofNat d.toNat).isAlpha →
      (Char.ofNat d.toNat).isDigit = false ∧ Char.ofNat d.toNat ≠ '.' ∧ Char.ofNat d.toNat ≠ '\'' ∧
        Char.ofNat d.toNat ≠ '"' ∧ Char.ofNat d.toNat ≠ '?' ∧ Char.ofNat d.toNat ≠ '&' := by decide +kernel
  have code := Interactive.Entry.Store.printable_byte legal
  specialize ok c.toNat.toUInt8
  rw [code, Char.ofNat_toNat] at ok
  obtain ⟨digit,point,ap,qt,short,amp⟩ := ok alpha
  simp [chunk, digit, point, Spec.Tokenizer.read, alpha] at matched ⊢
  exact word_mark matched

private theorem unit_unpack (legal : Interactive.Entry.Store.Text (c :: cs)) (target : Bool) :
    unpack (unit c (chunk target c cs).1) = (chunk target c cs).1 := by
  unfold unit
  split
  · exact printable (Interactive.Entry.Store.chunk_ok legal target).1
  · rename_i b m
    split at m
    · rename_i alpha
      change expandByte (Char.ofNat b.toNat) ++ [] = _
      rw [List.append_nil, marker_expands m, (chunk_mark (legal c (by simp)) alpha m).1]
    · contradiction

theorem pack_inverse (fuel : Nat) (target : Bool) (ok : Interactive.Entry.Store.Text cs) :
    unpack (pack fuel target cs) = (scanLine.loop Spec.textKeywords fuel target cs).1 := by
  induction fuel generalizing cs target with
  | zero => rfl
  | succ k ih =>
    cases cs with
    | nil => rfl
    | cons c cs =>
      rw [pack, scanLine.loop]
      dsimp only
      rw [unpack, List.flatMap_append, ← unpack, ← unpack, unit_unpack ok,
        ih _ (Interactive.Entry.Store.chunk_ok ok target).2]

theorem row (r : Row) : unpack r.encoded.body = r.source.body := by
  apply pack_inverse
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  rw [Interactive.Entry.Store.Printable, Interactive.Entry.Reader.char_code]
  exact r.legal.printable b hb

end GWBasic.Proofs.Text.Record
