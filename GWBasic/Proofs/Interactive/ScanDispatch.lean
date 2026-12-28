import GWBasic.Proofs.Interactive.DataFields
import GWBasic.Proofs.Interactive.Tests

/-! Relate the tests in the quotation to the source predicates for
punctuation, case folding, names and decimal starts. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Reader (chars)

variable {w : Spec.Workspace} {n i : Nat} {xs out : List UInt8}
  {target : Bool} {s : CPU.State} {b : UInt8}

private def specials : List Test.Case :=
  [⟨.eq, 39, 504⟩, ⟨.eq, 34, 444⟩, ⟨.eq, 38, 2728⟩, ⟨.eq, 46, 3012⟩, ⟨.ne, 63, 360⟩]

private def lower : List Test.Case := [⟨.lt, 97, 380⟩, ⟨.ge, 123, 380⟩]
private def names : List Test.Case := [⟨.lt, 65, 396⟩, ⟨.lt, 91, 632⟩]
private def digits : List Test.Case := [⟨.lt, 48, 412⟩, ⟨.lt, 58, 3012⟩]

private theorem punctuation : Test.Chain .X1 352 312 specials := by
  test_chain 312 to 352

private theorem lowercase : Test.Chain .X1 376 360 lower := by
  test_chain 360 to 376

private theorem tryWord : Test.Chain .X1 396 380 names := by
  test_chain 380 to 396

private theorem tryDecimal : Test.Chain .X1 412 396 digits := by
  test_chain 396 to 412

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
    (Test.select 376 (CPU.widen b) lower = 376 ∧ CPU.widen (upper b) = CPU.widen b - 32) ∨
    (Test.select 376 (CPU.widen b) lower = 380 ∧ upper b = b) := by
  decide +kernel

theorem foldCase (h : Tape w n i xs out target s) (head : s.get .X1 = CPU.widen b)
    (gas : Nat) :
    ∃ (g : Nat) (t : CPU.State), gas ≤ g ∧ Tape w n i xs out target t ∧
      t.get .X1 = CPU.widen (upper b) ∧ exec (gas + 5) 360 s = exec g 380 t := by
  obtain ⟨g, t, enough, ready, byte, run⟩ := tests lowercase h head (gas + 1)
  rcases fold_spec b with ⟨yes, value⟩ | ⟨no, value⟩
  · rw [yes] at run
    obtain ⟨k, rfl⟩ := splitGas g 1
    rw [more (at376 _)] at run
    exact ⟨k, _, by omega, ready.put .X1 _, by rw [get_put, ite_eq_left rfl, byte, value], run⟩
  · rw [no] at run
    exact ⟨g, t, by omega, ready, value.symm ▸ byte, run⟩

/-- Where the next token starts. At the question-mark label X1 is
still '?'. The next instruction replaces it with the PRINT opcode. -/
def tokenPC (b : UInt8) : Int64 :=
  match char b with
  | '\'' => 504
  | '"' => 444
  | '&' => 2728
  | '.' => 3012
  | '?' => 352
  | c => if c.isAlpha then 632 else if c.isDigit then 3012 else 412

set_option maxHeartbeats 5000000 in
private theorem char_spec : ∀ b : UInt8,
    (Test.select 352 (CPU.widen b) specials = tokenPC b ∧ upper b = b) ∨
    (Test.select 352 (CPU.widen b) specials = 360 ∧
     ((Test.select 396 (CPU.widen (upper b)) names = tokenPC b) ∨
      (Test.select 396 (CPU.widen (upper b)) names = 396 ∧
       Test.select 412 (CPU.widen (upper b)) digits = tokenPC b))) := by
  decide +kernel

theorem dispatch (h : Tape w n i (b :: xs) out target s) (gas : Nat) :
    ∃ (g : Nat) (t : CPU.State), gas ≤ g ∧ Tape w n i (b :: xs) out target t ∧
      t.get .X1 = CPU.widen (upper b) ∧ exec (gas + 27) 296 s = exec g (tokenPC b) t := by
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

end GWBasic.Proofs.Interactive.Entry.Scan
