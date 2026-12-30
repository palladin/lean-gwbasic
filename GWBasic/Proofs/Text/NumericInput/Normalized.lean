import GWBasic.Proofs.Text.Expression.PointSource
import GWBasic.Proofs.Text.Expression.Punctuation
import GWBasic.Proofs.Interactive.Store.Alphabet
import GWBasic.Proofs.Text.Edit
import GWBasic.Proofs.Text.Statement.Limits

/-! Scanning an INPUT answer cannot introduce a blank token. At each field boundary we retain the scanner alignment needed to distinguish a radix digit from a packed word. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}

open Entry.Store.Alphabet (Text chunk_ok)
open Entry.Reader (chars)

structure Normalized (xs : Code) : Prop where
  tokens : Tokens xs
  aligned : Aligned xs
  compact : Token.char ' ' ∉ xs
  bound : size xs ≤ 1275

private theorem compactPack (n : Nat) (target : Bool) {cs : List Char} (ok : Text true cs) :
    Token.char ' ' ∉ Record.pack n target cs := by
  induction n generalizing cs target with
  | zero => simp [Record.pack]
  | succ n ih =>
    cases cs with
    | nil => simp [Record.pack]
    | cons c cs =>
      obtain ⟨front,tail⟩ := chunk_ok ok target
      rw [Record.pack,List.mem_append]
      rintro (mem|mem)
      · unfold Record.unit at mem
        split at mem
        · exact absurd (front ' ' mem).1 (by decide)
        · rename_i b eq
          have e := congrArg Char.toNat (Token.char.inj (List.mem_singleton.mp mem))
          rw [Entry.Reader.char_code] at e
          split at eq
          · have := (Record.marker eq).1
            change 32 = _ at e
            omega
          · contradiction
      · exact ih _ tail mem

theorem normalizedRow (row : Row) (no : 32 ∉ row.text) (tokens : Tokens row.encoded.body) :
    Normalized row.encoded.body := by
  have tight : Text true (chars row.text) := by
    intro c member
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp member
    have := row.legal.printable b hb
    have ne : b.toNat ≠ 32 := fun eq => no ((show b = 32 from UInt8.toNat_inj.mp eq) ▸ hb)
    rw [Entry.Store.Alphabet.Printable,Entry.Reader.char_code]
    exact ⟨by change 33 ≤ _; omega,this.2⟩
  refine ⟨tokens,⟨row.text.length,false,chars row.text,?_,rfl⟩,compactPack _ _ tight,Statement.code_bound row⟩
  intro c hc
  have := tight c hc
  exact ⟨Nat.le_trans (by decide) this.1,this.2⟩

theorem Normalized.tail (h : Normalized (x::xs)) (a : Aligned xs) : Normalized xs :=
  ⟨h.tokens.tail,a,(fun mem => h.compact (.tail _ mem)),
    Nat.le_trans (Entry.Flow.size_le (List.suffix_cons _ _)) h.bound⟩

theorem Normalized.punct (h : Normalized (.char c::xs)) (p : Screen.punctuation c) :
    Normalized xs := h.tail (h.aligned.punct p)

theorem Normalized.skip (h : Normalized xs) : spaces xs = xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    have ne : x ≠ .char ' ' := fun e => h.compact (by simp [e])
    simp [spaces,ne]

theorem Normalized.source (h : Normalized xs) : spaces (unpack xs) = unpack xs := by
  rw [h.tokens.source,h.skip]

end GWBasic.Proofs.Text.NumericInput
