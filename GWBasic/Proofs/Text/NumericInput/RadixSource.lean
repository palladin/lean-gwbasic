import GWBasic.Proofs.Text.NumericInput.Reading
import GWBasic.Proofs.Text.Expression.Radix.Based
import GWBasic.Proofs.Text.Expression.Radix.Boundary

/-! A scanned radix prefix fixes the extent of its digit run. The next token can be a compressed word, so the proof checks the expanded source at the same boundary. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Entry.Flow.Expression.Radix (Base Acc decode)
open Entry.Flow.Input (literal separator literal_over)
open Expression.Radix (seq Span prefixed)
variable {cs : List Char} {base : Base} {digit : Nat}

theorem delimiter (tokens : Tokens xs) :
    head xs = 0 ∨ head xs = 44 ↔ separator (unpack xs) := by
  rw [←tokens.symbol 0,←tokens.symbol 44,Entry.Flow.head_zero tokens.ascii,
    Entry.Flow.head_char (b:=44) tokens.ascii (by decide) (by decide)]
  rfl

theorem stopped (h : Normalized xs) (span : Span base cs xs)
    (radix : base ≠ .decimal) (fit : n < 65536) :
    literal base n (unpack xs) = some (.integer n.toInt16,unpack xs) := by
  have final := span.last
  rw [Expression.Radix.final,ite_eq_right radix] at final
  have done : Spec.Parser.unsigned base.radix n (unpack xs) = (n,unpack xs) := by
    cases eq : unpack xs with
    | nil => rfl
    | cons x ys =>
      have free : x ≠ .char ' ' := by
        intro e
        subst x
        have clean := h.source
        rw [eq] at clean
        exact Entry.Flow.space_free _ _ clean
      have empty : Spec.Parser.digit base.radix x = none := by
        cases x with
        | char c => exact final c ys eq
        | _ => rfl
      rw [Spec.Parser.unsigned,empty] <;> first | rfl | exact free
  simp [literal,done,Nat.not_le.mpr fit]

theorem oneDigit (span : Span base (c::cs) xs)
    (yes : Spec.Parser.digit base.radix (.char c) = some digit) :
    literal base n (unpack (seq (c::cs) xs)) =
      literal base (n*base.radix+digit) (unpack (seq cs xs)) := by
  simp only [literal,span.seq_eq]
  rw [Spec.Parser.unsigned,yes] <;> first | rfl | simpa using span.properties.2.1

theorem Normalized.afterDigits (h : Normalized (x::seq cs xs)) (span : Span base cs xs) :
    Normalized xs :=
  ⟨span.tokens h.tokens.tail,span.aligned,
    (fun m => h.compact (.tail _ (List.mem_append.mpr (.inr m)))),
    Nat.le_trans (Entry.Flow.size_le ((List.suffix_append _ _).trans (List.suffix_cons _ _))) h.bound⟩

end GWBasic.Proofs.Text.NumericInput
