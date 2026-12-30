import GWBasic.Proofs.Interactive.FinishScan
import GWBasic.Proofs.Interactive.Store.Alphabet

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

theorem Text.upper (h : Text xs) : Text (xs.map Char.toUpper) :=
  Alphabet.Text.upper (tight := false) h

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

theorem chunk_ok (h : Text (c :: xs)) (target : Bool) :
    CodeOK (chunk target c xs).1 ∧ Text (chunk target c xs).2.1 :=
  Alphabet.chunk_ok (tight := false) h target

theorem scan_ok (h : Text xs) : CodeOK (Tokenizer.scan xs) := by
  have loop (fuel : Nat) (target : Bool) {ys} (ok : Text ys) :
      CodeOK (scanLine.loop [] fuel target ys).1 := by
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
