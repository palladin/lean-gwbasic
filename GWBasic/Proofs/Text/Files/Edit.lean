import GWBasic.Spec.Files
import GWBasic.Proofs.Interactive.Storage

namespace GWBasic.Proofs.Text.Files

open Core Interactive AArch64
open Kraken.AArch64 (MachineState)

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

end GWBasic.Proofs.Text.Files
