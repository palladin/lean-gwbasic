import GWBasic.Proofs.Interactive.Expression.Resume

/-! The first six comparisons separate boundaries and punctuation.
The next three select a conversion width or fall through to primary. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter trailingError)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {budget : Nat} {kind : Option NumericType} {finish : Finish}

verify_pc L.unary .. L.unary_80

private def tests : List Test.Case :=
  boundaryTests pc%L.missing ++ [⟨.eq,43,pc%L.unaryNext⟩,⟨.eq,45,pc%L.pushOperator⟩,⟨.eq,40,pc%L.pushOperator⟩]

private theorem branches : Test.Chain .X1 pc%L.unary_48 pc%L.unary tests := by
  test_chain L.unary to L.unary_48

private theorem target : ∀ b : UInt8, Test.select pc%L.unary_48 (CPU.widen b) tests =
    if b = 0 ∨ b = 39 ∨ b = 58 then pc%L.missing else if b = 43 then pc%L.unaryNext
    else if b = 45 ∨ b = 40 then pc%L.pushOperator else pc%L.unary_48 := by decide +kernel

theorem unaryTest (cur : Cursor stop xs m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+12) pc%L.unary m =
      exec g (if (splitArgs xs).1 = [] then pc%L.missing else if head xs = 43 then pc%L.unaryNext
        else if head xs = 45 ∨ head xs = 40 then pc%L.pushOperator else pc%L.unary_48) t ∧ Frame m t [] := by
  obtain ⟨g, t, lo, run, fr, _⟩ := cur.tests branches gas
  rw [target] at run
  simp only [split_empty cur.ok]
  exact ⟨g, t, lo, run, fr⟩

def conversion (x : Token) : Option NumericType :=
  match x with
  | .keyword .cint => some .integer
  | .keyword .csng => some .single
  | .keyword .cdbl => some .double
  | _ => none

theorem converted {k : NumericType} (h : conversion x = some k) :
    x = .keyword (function k) := by
  cases x with
  | keyword a => cases a <;> cases h <;> rfl
  | _ => cases h

private def decode (b : UInt8) : Option NumericType :=
  if b = 216 then some .integer else if b = 217 then some .single
  else if b = 218 then some .double else none

private theorem decode_tag (ok : Store.CodeOK (x :: xs)) : decode (Store.tag x) = conversion x := by
  cases x with
  | char c =>
    have inside : (Store.tag (.char c)).toNat ≤ 126 := by
      have pr := ok c (by simp)
      rw [show (Store.tag (.char c)).toNat = c.toNat from Store.printable_byte pr]
      exact pr.2
    exact (by decide +kernel : ∀ b : UInt8, b.toNat ≤ 126 → decode b = none) _ inside
  | keyword k => cases k <;> rfl
  | numeric v => cases v <;> rfl
  | _ => rfl

theorem selectCall (cur : Cursor stop (x :: xs) m) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+9) pc%L.unary_48 m =
      exec g (if (conversion x).isSome then pc%L.conversionCall else pc%L.primary) t ∧ Frame m t [.X8] ∧
      ∀ k, conversion x = some k → t.get .X8 = width k := by
  rw [← decode_tag cur.ok]
  have first := cur.val
  rw [head_cons] at first
  generalize Store.tag x = b at *
  have eq (w : UInt8) : (CPU.widen b == CPU.widen w) = true ↔ b = w :=
    beq_iff_eq.trans Scan.byte_eq
  execute_pc L.unary_48 .. L.unary_56
  have int : (m.get .X1 == 216) = true ↔ b = 216 := by rw [first]; exact eq 216
  have single : (m.get .X1 == 217) = true ↔ b = 217 := by rw [first]; exact eq 217
  have double : (m.get .X1 == 218) = true ↔ b = 218 := by rw [first]; exact eq 218
  unfold decode
  simp only [compared_eq, get_put, ite_false, reduceCtorEq, int]
  by_cases a : b = 216
  · rw [ite_eq_left a, ite_eq_left a]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · intro k e; cases e; simp [get_compared, get_put]; rfl
  rw [ite_eq_right a, ite_eq_right a]
  execute_pc L.unary_60 .. L.unary_68
  simp only [compared_eq, get_put, get_compared, ite_false, reduceCtorEq, single]
  by_cases c : b = 217
  · rw [ite_eq_left c, ite_eq_left c]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · intro k e; cases e; simp [get_compared, get_put]; rfl
  rw [ite_eq_right c, ite_eq_right c]
  execute_pc L.unary_72 .. L.unary_80
  simp only [compared_eq, get_put, get_compared, ite_false, reduceCtorEq]
  by_cases d : b = 218
  · rw [ite_eq_right (by rw [double.mpr d]; decide), ite_eq_left d]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · intro k e; cases e; simp [get_compared, get_put]; rfl
  · rw [ite_eq_left (by simpa using mt double.mp d), ite_eq_right d]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · intro k e; cases e

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
