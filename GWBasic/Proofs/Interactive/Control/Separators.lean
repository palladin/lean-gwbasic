import GWBasic.Proofs.Interactive.Control.Tag

/-! The two colon loops are almost identical. Before a statement,
an apostrophe ends the line. After a statement, it starts a separate
comment step with its own poll. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code spaces)
open Spec.Parser (skipSeparators)

verify_pc L.statement .. L.statementSpace_20
verify_pc L.afterStatement .. L.afterSeparator_12

def donePC (first : Bool) (b : UInt8) : Int64 :=
  if b = 0 ∨ first = true ∧ b = 39 then pc%L.endLine else if first then pc%L.dispatchToken else pc%L.nextStatement

def top (first : Bool) : Int64 := if first then pc%L.statement else pc%L.afterSeparator
def consume (first : Bool) : Int64 := if first then pc%L.statement_24 else pc%L.skipSeparator

private def entryTests : List Test.Case := [⟨.eq, 0, pc%L.endLine⟩, ⟨.eq, 39, pc%L.endLine⟩, ⟨.ne, 58, pc%L.dispatchToken⟩]
private def afterTests : List Test.Case := [⟨.eq, 58, pc%L.skipSeparator⟩, ⟨.eq, 0, pc%L.endLine⟩]

private theorem atEntry : Test.Chain .X1 pc%L.statement_24 pc%L.statement entryTests := by
  test_chain L.statement to L.statement_24

private theorem afterColon : Test.Chain .X1 pc%L.nextStatement pc%L.afterSeparator afterTests := by
  test_chain L.afterSeparator to L.nextStatement

theorem skipOne (first : Bool) : DropOne (consume first) (top first) := by
  cases first
  · change DropOne pc%L.skipSeparator pc%L.afterSeparator
    drop_one L.skipSeparator to L.afterSeparator
  · change DropOne pc%L.statement_24 pc%L.statement
    drop_one L.statement_24 to L.statement

variable {xs : Code} {stop gas reserve : Nat} {m : CPU.State}

private theorem check (first : Bool) (h : Cursor stop xs m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+6) (top first) m =
      exec g (if head xs = 58 then consume first else donePC first (head xs)) t ∧
      Frame m t [] ∧ Cursor stop xs t := by
  cases first with
  | false =>
    have spec : ∀ b : UInt8, Test.select pc%L.nextStatement (CPU.widen b) afterTests =
        if b = 58 then consume false else donePC false b := by decide +kernel
    obtain ⟨g, t, lo, run, fr, cur⟩ := h.tests afterColon (gas+2)
    rw [spec] at run
    exact ⟨g, t, by omega, run, fr, cur⟩
  | true =>
    have spec : ∀ b : UInt8, Test.select pc%L.statement_24 (CPU.widen b) entryTests =
        if b = 58 then consume true else donePC true b := by decide +kernel
    obtain ⟨g, t, lo, run, fr, cur⟩ := h.tests atEntry gas
    rw [spec] at run
    exact ⟨g, t, lo, run, fr, cur⟩

theorem separators (first : Bool) (h : Cursor stop xs m) (noSpace : ∀ tail, xs ≠ .char ' ' :: tail)
    (budget : reserve + 6 + 11*size xs ≤ gas) :
    ∃ g t, reserve ≤ g ∧ exec gas (top first) m =
      exec g (donePC first (head (skipSeparators xs))) t ∧
      Frame m t scanRegs ∧ Cursor stop (skipSeparators xs) t := by
  induction xs using (measure size).wf.induction generalizing gas m with
  | h xs ih =>
    obtain ⟨k, rfl⟩ := splitGas gas 6
    obtain ⟨g, a, lo, start, fr, cur⟩ := check first h k
    rw [start]
    by_cases sep : head xs = 58
    · rw [ite_eq_left sep]
      obtain ⟨tail, rfl⟩ := (head_colon h.ok).mp sep
      have size' : size (.char ':' :: tail) = 1 + size tail := size_cons _ _
      have len := leading_size h.ok.tail
      obtain ⟨u, rfl⟩ : ∃ u, g = u+4+leading (packed tail)*6+1 :=
        ⟨g-(5+leading (packed tail)*6), by omega⟩
      obtain ⟨b, next, fr', cur'⟩ := (skipOne first).run cur rfl u
      obtain ⟨v, t, spare, run, keep, out⟩ := ih (spaces tail)
        (show size (spaces tail) < size (.char ':' :: tail) by omega)
        cur' (space_free _) (gas := u) (by omega)
      rw [space_skip] at run out
      rw [show skipSeparators (.char ':' :: tail) = skipSeparators tail by simp [skipSeparators]]
      exact ⟨v, t, spare, next.trans run, ((fr.weaken (by decide)).trans fr').trans keep, out⟩
    · have eq : skipSeparators xs = xs := by
        cases xs with
        | nil => rfl
        | cons x xs =>
          have ns : x ≠ .char ' ' := fun e => noSpace xs (by rw [e])
          have nc : x ≠ .char ':' := fun e => sep (by rw [e]; rfl)
          simp [skipSeparators, ns, nc]
      rw [ite_eq_right sep, eq]
      exact ⟨g, a, by omega, rfl, fr.weaken (by decide), cur⟩

end GWBasic.Proofs.Interactive.Entry.Flow
