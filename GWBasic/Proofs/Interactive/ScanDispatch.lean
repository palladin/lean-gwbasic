import GWBasic.Proofs.Interactive.DataFields
import GWBasic.Proofs.Text.Tests

/-! Relate the tests in the quotation to the source predicates for
punctuation, case folding, names and decimal starts. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Reader (chars)

variable {w : Environment} {n i : Nat} {xs out : List UInt8}
  {target : Bool} {s : CPU.State} {b : UInt8}

both_images
private def specials : List Test.Case :=
  [⟨.eq, 39, pc%L.literalTail⟩, ⟨.eq, 34, pc%L.quoted⟩, ⟨.eq, 38, pc%L.basedPrefix⟩, ⟨.eq, 46, pc%L.decimal⟩, ⟨.ne, 63, pc%L.foldCase⟩]

private def lower : List Test.Case := [⟨.lt, 97, pc%L.tryWord⟩, ⟨.ge, 123, pc%L.tryWord⟩]
private def names : List Test.Case := [⟨.lt, 65, pc%L.tryDecimal⟩, ⟨.lt, 91, pc%L.word⟩]
private def digits : List Test.Case := [⟨.lt, 48, pc%L.copyChar⟩, ⟨.lt, 58, pc%L.decimal⟩]

private theorem punctuation : Test.Chain .X1 pc%L.scan_56 pc%L.scan_16 specials := by
  scan_chain L.scan_16 to L.scan_56

private theorem lowercase : Test.Chain .X1 pc%L.foldCase_16 pc%L.foldCase lower := by
  scan_chain L.foldCase to L.foldCase_16

private theorem tryWord : Test.Chain .X1 pc%L.tryDecimal pc%L.tryWord names := by
  scan_chain L.tryWord to L.tryDecimal

private theorem tryDecimal : Test.Chain .X1 pc%L.copyChar pc%L.tryDecimal digits := by
  scan_chain L.tryDecimal to L.copyChar

theorem tests {pc next : Int64} {cases : List Test.Case} (chain : Test.Chain .X1 next pc cases)
    (h : Tape w n i xs out target s) (head : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ (g : Nat) (t : CPU.State), gas ≤ g ∧ Tape w n i xs out target t ∧
      t.get .X1 = CPU.widen b ∧
      exec (gas + cases.length * 2) pc s = exec g (Test.select next (CPU.widen b) cases) t := by
  obtain ⟨g, t, enough, fr, run⟩ := chain.run s gas
  rw [head] at run
  exact ⟨g, t, enough, h.keep fr.mem (fun r _ => fr.reg r (by simp)),
    (fr.reg .X1 (by decide)).trans head, run⟩

def char (b : UInt8) := Char.ofNat b.toNat
def upper (b : UInt8) := (char b).toUpper.toNat.toUInt8

set_option maxHeartbeats 3000000 in
private theorem fold_spec : ∀ b : UInt8,
    (Test.select pc%L.foldCase_16 (CPU.widen b) lower = pc%L.foldCase_16 ∧ CPU.widen (upper b) = CPU.widen b - 32) ∨
    (Test.select pc%L.foldCase_16 (CPU.widen b) lower = pc%L.tryWord ∧ upper b = b) := by
  decide +kernel

theorem foldCase (h : Tape w n i xs out target s) (head : s.get .X1 = CPU.widen b)
    (gas : Nat) :
    ∃ (g : Nat) (t : CPU.State), gas ≤ g ∧ Tape w n i xs out target t ∧
      t.get .X1 = CPU.widen (upper b) ∧ exec (gas + 5) pc%L.foldCase s = exec g pc%L.tryWord t := by
  obtain ⟨g, t, enough, ready, byte, run⟩ := tests lowercase h head (gas + 1)
  rcases fold_spec b with ⟨yes, value⟩ | ⟨no, value⟩
  · rw [yes] at run
    obtain ⟨k, rfl⟩ := splitGas g 1
    rw [more (step%L.foldCase_16 _)] at run
    exact ⟨k, _, by omega, ready.put .X1 _, by rw [get_put, ite_eq_left rfl, byte, value], run⟩
  · rw [no] at run
    exact ⟨g, t, by omega, ready, value.symm ▸ byte, run⟩

/-- Where the next token starts. At the question-mark label X1 is
still '?'. The next instruction replaces it with the PRINT opcode. -/
def tokenPC (b : UInt8) : Int64 :=
  match char b with
  | '\'' => pc%L.literalTail
  | '"' => pc%L.quoted
  | '&' => pc%L.basedPrefix
  | '.' => pc%L.decimal
  | '?' => pc%L.scan_56
  | c => if c.isAlpha then pc%L.word else if c.isDigit then pc%L.decimal else pc%L.copyChar

set_option maxHeartbeats 5000000 in
private theorem char_spec : ∀ b : UInt8,
    (Test.select pc%L.scan_56 (CPU.widen b) specials = tokenPC b ∧ upper b = b) ∨
    (Test.select pc%L.scan_56 (CPU.widen b) specials = pc%L.foldCase ∧
     ((Test.select pc%L.tryDecimal (CPU.widen (upper b)) names = tokenPC b) ∨
      (Test.select pc%L.tryDecimal (CPU.widen (upper b)) names = pc%L.tryDecimal ∧
       Test.select pc%L.copyChar (CPU.widen (upper b)) digits = tokenPC b))) := by
  decide +kernel

theorem dispatch (h : Tape w n i (b :: xs) out target s) (gas : Nat) :
    ∃ (g : Nat) (t : CPU.State), gas ≤ g ∧ Tape w n i (b :: xs) out target t ∧
      t.get .X1 = CPU.widen (upper b) ∧ exec (gas + 27) pc%L.scan s = exec g (tokenPC b) t := by
  rw [scan.nextByte h]
  obtain ⟨g, t, enough, ready, byte, run⟩ := tests punctuation (peek h).1 (b := b) (peek h).2 (gas + 13)
  rcases char_spec b with ⟨special, value⟩ | ⟨ordinary, kind⟩
  · rw [special] at run
    exact ⟨g, t, by omega, ready, by rw [value, byte], run⟩
  rw [ordinary] at run
  obtain ⟨k, rfl⟩ := splitGas g 5
  obtain ⟨g, u, spare, folded, val, fold⟩ := foldCase ready byte k
  obtain ⟨a, rfl⟩ := splitGas g 4
  obtain ⟨g, v, room, word, first, test⟩ := tests tryWord folded val a
  rcases kind with alpha | ⟨nonalpha, other⟩
  · rw [alpha] at test
    exact ⟨g, v, by omega, word, first, run.trans (fold.trans test)⟩
  · rw [nonalpha] at test
    obtain ⟨c, rfl⟩ := splitGas g 4
    obtain ⟨g, z, left, done, reg, last⟩ := tests tryDecimal word first c
    rw [other] at last
    exact ⟨g, z, by omega, done, reg, run.trans (fold.trans (test.trans last))⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
