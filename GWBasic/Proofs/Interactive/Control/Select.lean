import GWBasic.Proofs.Interactive.Control.Advance

/-! Exhaustive statement dispatch, checked against the tests in the
linked quotation. The fallback treats A to Z as implicit LET. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Spec (Keyword Token Code)
open Store (CodeOK tag)

verify_pc L.dispatchToken .. L.dispatchToken_232

def keywordPC : Keyword → Int64
  | .print => pc%L.print
  | .goTo => pc%L.goto
  | .run => pc%L.run
  | .list => pc%L.list
  | .new => pc%L.new
  | .edit => pc%L.editCmd
  | .cls => pc%L.cls
  | .finish => pc%L.end
  | .rem => pc%L.endLine
  | .stop => pc%L.stop
  | .data => pc%L.data
  | .letVar => pc%L.let
  | .cint => pc%L.syntax
  | .csng => pc%L.syntax
  | .cdbl => pc%L.syntax
  | .system => pc%L.system
  | .forLoop => pc%L.forLoop
  | .nextLoop => pc%L.nextLoop
  | .input => pc%L.inputCmd
  | .branch => pc%L.ifCmd
  | .goSub => pc%L.goSub
  | .returnSub => pc%L.returnSub
  | .otherwise => pc%L.endLine
  | .to => pc%L.syntax
  | .thenDo => pc%L.syntax
  | .stride => pc%L.syntax
  | .modulo => pc%L.syntax

def tokenPC : Token → Int64
  | .keyword k => keywordPC k
  | .char c => if 65 ≤ c.toNat ∧ c.toNat < 91 then pc%L.assign else pc%L.syntax
  | _ => pc%L.syntax

private def choices : List Test.Case :=
  [⟨.eq, 145, pc%L.print⟩,
   ⟨.eq, 137, pc%L.goto⟩,
   ⟨.eq, 138, pc%L.run⟩,
   ⟨.eq, 147, pc%L.list⟩,
   ⟨.eq, 148, pc%L.new⟩,
   ⟨.eq, 166, pc%L.editCmd⟩,
   ⟨.eq, 192, pc%L.cls⟩,
   ⟨.eq, 129, pc%L.end⟩,
   ⟨.eq, 143, pc%L.endLine⟩,
   ⟨.eq, 144, pc%L.stop⟩,
   ⟨.eq, 132, pc%L.data⟩,
   ⟨.eq, 136, pc%L.let⟩,
   ⟨.eq, 216, pc%L.syntax⟩,
   ⟨.eq, 217, pc%L.syntax⟩,
   ⟨.eq, 218, pc%L.syntax⟩,
   ⟨.eq, 254, pc%L.system⟩,
   ⟨.eq, 130, pc%L.forLoop⟩,
   ⟨.eq, 131, pc%L.nextLoop⟩,
   ⟨.eq, 133, pc%L.inputCmd⟩,
   ⟨.eq, 139, pc%L.ifCmd⟩,
   ⟨.eq, 141, pc%L.goSub⟩,
   ⟨.eq, 142, pc%L.returnSub⟩,
   ⟨.eq, 161, pc%L.endLine⟩,
   ⟨.eq, 204, pc%L.syntax⟩,
   ⟨.eq, 205, pc%L.syntax⟩,
   ⟨.eq, 207, pc%L.syntax⟩,
   ⟨.eq, 243, pc%L.syntax⟩,
   ⟨.lt, 65, pc%L.syntax⟩, ⟨.lt, 91, pc%L.assign⟩]

private theorem branches : Test.Chain .X1 pc%L.dispatchToken_232 pc%L.dispatchToken choices := by
  test_chain L.dispatchToken to L.dispatchToken_232

private def selectByte (b : UInt8) := Test.select pc%L.dispatchToken_232 (CPU.widen b) choices

set_option maxHeartbeats 4000000 in
private theorem ordinary : ∀ b : UInt8, b.toNat ≤ 126 →
    selectByte b = if b.toNat < 65 then pc%L.syntax else if b.toNat < 91 then pc%L.assign else pc%L.dispatchToken_232 := by
  decide +kernel

theorem selectTag {x : Token} {xs : Code} (ok : CodeOK (x :: xs)) :
    selectByte (tag x) = tokenPC x ∨ selectByte (tag x) = pc%L.dispatchToken_232 ∧ tokenPC x = pc%L.syntax := by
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
    cases v <;> left <;> first | exact (show selectByte 28 = pc%L.syntax by decide +kernel)
                                | exact (show selectByte 29 = pc%L.syntax by decide +kernel)
                                | exact (show selectByte 31 = pc%L.syntax by decide +kernel)
  | octal | hex => left; decide +kernel

theorem select {x : Token} {xs : Code} {stop : Nat} {m : CPU.State}
    (h : Cursor stop (x :: xs) m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+59) pc%L.dispatchToken m = exec g (tokenPC x) t ∧
      Frame m t [] ∧ Cursor stop (x :: xs) t := by
  obtain ⟨g, t, lo, run, fr, cur⟩ := h.tests branches (gas+1)
  rw [head_cons] at run
  change exec (gas+59) pc%L.dispatchToken m = exec g (selectByte (tag x)) t at run
  rcases selectTag h.ok with same | ⟨last, err⟩
  · rw [same] at run
    exact ⟨g, t, by omega, run, fr, cur⟩
  · obtain ⟨u, rfl⟩ := splitGas g 1
    rw [last, more (step%L.dispatchToken_232 _), ← err] at run
    exact ⟨u, t, by omega, run, fr, cur⟩

end GWBasic.Proofs.Interactive.Entry.Flow
