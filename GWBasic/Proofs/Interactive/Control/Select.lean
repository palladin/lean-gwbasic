import GWBasic.Proofs.Interactive.Control.Advance

/-! Exhaustive statement dispatch, checked against the tests in the
linked quotation. The fallback treats A to Z as implicit LET. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Spec (Keyword Token Code)
open Store (CodeOK tag)

verify_pc 4148 .. 4292

def keywordPC : Keyword → Int64
  | .print => 7416
  | .goTo => 4636
  | .run => 4520
  | .list => 5740
  | .new => 7124
  | .edit => 5556
  | .cls => 4848
  | .finish => 5048
  | .rem => 4372
  | .stop => 5104
  | .data => 4980
  | .letVar => 10628
  | .cint => 10872
  | .csng => 10872
  | .cdbl => 10872
  | .system => 5160

def tokenPC : Token → Int64
  | .keyword k => keywordPC k
  | .char c => if 65 ≤ c.toNat ∧ c.toNat < 91 then 10632 else 10872
  | _ => 10872

private def choices : List Test.Case :=
  [⟨.eq, 145, 7416⟩,
   ⟨.eq, 137, 4636⟩,
   ⟨.eq, 138, 4520⟩,
   ⟨.eq, 147, 5740⟩,
   ⟨.eq, 148, 7124⟩,
   ⟨.eq, 166, 5556⟩,
   ⟨.eq, 192, 4848⟩,
   ⟨.eq, 129, 5048⟩,
   ⟨.eq, 143, 4372⟩,
   ⟨.eq, 144, 5104⟩,
   ⟨.eq, 132, 4980⟩,
   ⟨.eq, 136, 10628⟩,
   ⟨.eq, 216, 10872⟩,
   ⟨.eq, 217, 10872⟩,
   ⟨.eq, 218, 10872⟩,
   ⟨.eq, 254, 5160⟩,
   ⟨.lt, 65, 10872⟩, ⟨.lt, 91, 10632⟩]

private theorem branches : Test.Chain .X1 4292 4148 choices := by
  test_chain 4148 to 4292

private def selectByte (b : UInt8) := Test.select 4292 (CPU.widen b) choices

set_option maxHeartbeats 4000000 in
private theorem ordinary : ∀ b : UInt8, b.toNat ≤ 126 →
    selectByte b = if b.toNat < 65 then 10872 else if b.toNat < 91 then 10632 else 4292 := by
  decide +kernel

theorem selectTag {x : Token} {xs : Code} (ok : CodeOK (x :: xs)) :
    selectByte (tag x) = tokenPC x ∨ selectByte (tag x) = 4292 ∧ tokenPC x = 10872 := by
  cases x with
  | keyword k => left; cases k <;> decide +kernel
  | char c =>
    have h := ok c (by simp)
    have val : (tag (.char c)).toNat = c.toNat := Store.printable_byte h
    rw [ordinary _ (by rw [val]; exact h.2), val, tokenPC]
    by_cases lo : c.toNat < 65
    · exact .inl (by rw [ite_eq_left lo, ite_eq_right (by omega)])
    rw [ite_eq_right lo]
    by_cases hi : c.toNat < 91
    · exact .inl (by rw [ite_eq_left hi, ite_eq_left (by omega)])
    · exact .inr ⟨ite_eq_right hi, ite_eq_right (by omega)⟩
  | numeric v =>
    cases v <;> left <;> first | exact (show selectByte 28 = 10872 by decide +kernel)
                                | exact (show selectByte 29 = 10872 by decide +kernel)
                                | exact (show selectByte 31 = 10872 by decide +kernel)
  | octal | hex => left; decide +kernel

theorem select {x : Token} {xs : Code} {stop : Nat} {m : CPU.State}
    (h : Cursor stop (x :: xs) m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+37) 4148 m = exec g (tokenPC x) t ∧
      Frame m t [] ∧ Cursor stop (x :: xs) t := by
  obtain ⟨g, t, lo, run, fr, cur⟩ := h.tests branches (gas+1)
  rw [head_cons] at run
  change exec (gas+37) 4148 m = exec g (selectByte (tag x)) t at run
  rcases selectTag h.ok with same | ⟨last, err⟩
  · rw [same] at run
    exact ⟨g, t, by omega, run, fr, cur⟩
  · obtain ⟨u, rfl⟩ := splitGas g 1
    rw [last, more (at4292 _), ← err] at run
    exact ⟨u, t, by omega, run, fr, cur⟩

end GWBasic.Proofs.Interactive.Entry.Flow
