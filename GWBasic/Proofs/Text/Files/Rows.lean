import GWBasic.Spec.Files
import GWBasic.Proofs.Interactive.Storage
import GWBasic.Proofs.Text.Files.Tabs
import GWBasic.Proofs.Interactive.Display.Check

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64

/-- A file row passes the editor's size and byte checks and begins
with a decimal line number after removing leading blanks. -/
structure Row (line : List UInt8) : Prop extends LineOK line where
  digit : ∃ c cs, (line.map (Char.ofNat ·.toNat)).dropWhile (· == ' ') = c::cs ∧ c.isDigit = true

/-- Literal warnings precede an edit. A malformed line number can
only be rejected. Neither branch can start a direct statement. -/
inductive Edit : Spec.Input → Prop where
  | edit (line : Spec.Line) : Edit (.edit line)
  | invalid : Edit .invalid
  | warning {rest} (h : Edit rest) : Edit (.overflow rest)

private theorem repeated {x : Spec.Input} (h : Edit x) (n : Nat) :
    Edit (Nat.repeat Spec.Input.overflow n x) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact .warning ih

theorem Row.parse {line : List UInt8} (h : Row line) :
    Edit (Spec.parseInput line Spec.textKeywords) := by
  have taken : line.takeWhile (· != 0) = line := by
    suffices all : ∀ b ∈ line, (b != 0) = true by
      simpa using List.takeWhile_append_of_pos (l₂ := []) (p := fun b : UInt8 => b != 0) all
    intro b mem
    have := (h.printable b mem).1
    simp only [bne_iff_ne]
    intro eq
    subst b
    exact absurd this (by decide)
  obtain ⟨c,cs,shape,starts⟩ := h.digit
  have number : ∃ n rest, Spec.lineNumber ((c::cs).map Spec.Token.char) = some (n,rest) := by
    rw [List.map_cons]
    simp [Spec.lineNumber,Spec.Token.digit?,starts]
    exact ⟨_,_,rfl⟩
  obtain ⟨n,rest,found⟩ := number
  rw [Spec.parseInput,taken,shape]
  simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,found]
  split
  · exact .invalid
  · unfold Spec.Tokenizer.input
    split
    exact repeated (.edit _) _

section
open Interactive.Entry (encoded encoded_append)

private theorem ascii (cs : List Char)
    (test : cs.all (fun c => ' ' ≤ c && c ≤ '~') = true) :
    let bytes := encoded (String.ofList cs)
    (bytes.map (Char.ofNat ·.toNat) = cs) ∧ Interactive.Entry.Display.Printable bytes := by
  induction cs with
  | nil => exact ⟨rfl, by change Interactive.Entry.Display.Printable []; simp [Interactive.Entry.Display.Printable]⟩
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at test
    have low : 32 ≤ c.toNat := test.1.1
    have high : c.toNat ≤ 126 := test.1.2
    have eq : c.toNat.toUInt8.toNat = c.toNat := by change c.toNat % 256 = _; omega
    obtain ⟨read, rest⟩ := ih test.2
    dsimp only
    rw [String.ofList_cons, encoded_append, Interactive.Entry.Display.singleton high, List.singleton_append]
    refine ⟨by rw [List.map_cons, read, eq, Char.ofNat_toNat], ?_⟩
    intro b mem
    rcases List.mem_cons.mp mem with rfl | tail
    · rw [eq]; exact ⟨low, high⟩
    · exact rest b tail

def normalize (raw : String) := (raw.takeWhile (· != '\x00')).copy.replace "\t" " "

theorem record {raw : String} {c : Char} (size : ¬ raw.utf8ByteSize > capacity)
    (test : (normalize raw).toList.all (fun c => ' ' ≤ c && c ≤ '~') = true)
    (first : ((normalize raw).toList.dropWhile (· == ' ')).head? = some c)
    (digit : c.isDigit = true) :
    Row (normalize raw).toUTF8.data.toList := by
  have chars := ascii _ test
  rw [String.ofList_toList] at chars
  refine ⟨⟨?_, chars.2⟩, ?_⟩
  · rw [Array.length_toList]
    change (normalize raw).utf8ByteSize ≤ capacity
    rw [normalize, tabs_size]
    have eq := congrArg String.utf8ByteSize
      (String.takeWhile_append_dropWhile (s := raw) (pat := fun c => c != '\x00'))
    rw [String.utf8ByteSize_append] at eq
    omega
  · unfold encoded at chars
    rw [chars.1]
    exact ⟨c, _, List.head?_eq_some_iff.mp first |>.choose_spec, digit⟩

end

private def Valid (rows : Batch.Rows) := ∀ line ∈ rows, Row line

private theorem insert {rows line} (valid : Valid rows) (h : Row line) : Valid (line :: rows) := by
  intro b mem
  rcases List.mem_cons.mp mem with rfl | tail
  · exact h
  · exact valid _ tail

private theorem validate {items : List (String × Nat)}
    {step : String × Nat → Batch.Rows → Except String (ForInStep Batch.Rows)}
    {lines : Batch.Rows}
    (read : (do
      let rows ← forIn items [] step
      pure rows.reverse) = (Except.ok lines : Except String Batch.Rows))
    (ok : ∀ item rows, Valid rows → ∀ result, step item rows = .ok result → Valid result.value) :
    Valid lines := by
  suffices keep : ∀ rows, Valid rows → ∀ result, forIn items rows step = .ok result → Valid result by
    cases run : forIn items [] step with
    | error e => rw [run] at read; contradiction
    | ok rows =>
      rw [run] at read
      have eq : rows.reverse = lines := Except.ok.inj read
      rw [← eq]
      exact fun _ mem => keep [] (by simp [Valid]) _ run _ (List.mem_reverse.mp mem)
  clear read
  induction items with
  | nil =>
    intro rows valid result h
    exact (Except.ok.inj h : rows = result) ▸ valid
  | cons item rest ih =>
    intro rows valid result h
    rw [List.forIn_cons] at h
    cases eq : step item rows with
    | error e => rw [eq] at h; contradiction
    | ok next =>
      rw [eq] at h
      have good := ok _ _ valid _ eq
      cases next with
      | done rows' => exact (Except.ok.inj h : rows' = result) ▸ good
      | yield rows' => exact ih rows' good _ h

private theorem batch {src lines} (read : Batch.read src = .ok lines) : Valid lines := by
  apply validate read
  rintro ⟨raw,i⟩ rows valid result eq
  dsimp only at eq
  split at eq
  · contradiction
  · rename_i size
    split at eq
    · rename_i c first
      split at eq
      · rename_i digit
        split at eq
        · rename_i test
          have row := record size test first digit
          cases Except.ok.inj eq
          exact insert valid row
        · contradiction
      · contradiction
    · cases Except.ok.inj eq
      exact valid

theorem rows {src lines} (read : Core.ProgramFile.rows src = .ok lines) :
    ∀ line ∈ lines, Row line := by
  unfold Core.ProgramFile.rows at read
  dsimp only at read
  split at read
  · split at read
    · rename_i checked
      cases Except.ok.inj read
      exact batch checked
    · split at read
      · contradiction
      · split at read <;> contradiction
  · contradiction

end GWBasic.Proofs.Text.Files
