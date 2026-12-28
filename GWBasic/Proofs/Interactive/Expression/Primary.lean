import GWBasic.Proofs.Interactive.Expression.Loop

/-! Exhaustive dispatch on the primary token, including invalid
keywords and characters in an operand position. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter trailingError)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {budget : Nat} {kind : Option NumericType} {finish : Finish}

verify_pc L.primary .. L.primary_68

private def tests : List Test.Case :=
  [⟨.eq,11,pc%L.based⟩,⟨.eq,12,pc%L.based⟩,⟨.eq,28,pc%L.loadNumber⟩,⟨.eq,29,pc%L.singleToken⟩,⟨.eq,31,pc%L.doubleToken⟩,
   ⟨.eq,34,pc%L.typeMismatch⟩,⟨.eq,46,pc%L.barePoint⟩,⟨.lt,48,pc%L.variable⟩,⟨.lt,58,pc%L.integerDigit⟩]

private theorem branches : Test.Chain .X1 pc%L.variable pc%L.primary tests := by
  test_chain L.primary to L.variable

private theorem target : ∀ b : UInt8, 32 ≤ b.toNat → Test.select pc%L.variable (CPU.widen b) tests =
    if b = 34 then pc%L.typeMismatch else if b = 46 then pc%L.barePoint
    else if Reader.digit b then pc%L.integerDigit else pc%L.variable := by decide +kernel

private theorem keywordError (vars : Values) (k : Keyword) (xs : Code)
    (other : conversion (.keyword k) = none) :
    evaluate vars (splitArgs (.keyword k :: xs)).1 = .error .syntaxError := by
  rw [split_cons _ (by simp) (by simp) (by simp)]
  apply failed
  cases k <;> first | (simp only [operand]; rfl) | cases other

private theorem character {c : Char} (h : Context s p stop st (.char c :: xs) m)
    (init : Init m) (args : (splitArgs (.char c :: xs)).1 ≠ [])
    (plus : Token.char c ≠ .char '+') (minus : Token.char c ≠ .char '-')
    (par : Token.char c ≠ .char '(')
    (base : reserve p + 240 ≤ budget) (lo : budget + cost (.char c :: xs) ≤ gas+39) :
    Step s p stop st (.char c :: xs) budget (evaluate s.work.vars (splitArgs (.char c :: xs)).1)
      (exec gas (Test.select pc%L.variable (CPU.widen (head (.char c :: xs))) tests) m) := by
  have printable := h.cur.ok c (by simp)
  have code : (head (.char c :: xs)).toNat = c.toNat := Store.printable_byte printable
  rw [target _ (by rw [code]; exact printable.1)]
  have quote : head (.char c :: xs) = 34 ↔ c = '"' := by
    rw [head_cons, tag_char (b := 34) h.cur.ok (by decide) (by decide), Token.char.injEq]; rfl
  have point : head (.char c :: xs) = 46 ↔ c = '.' := by
    rw [head_cons, tag_char (b := 46) h.cur.ok (by decide) (by decide), Token.char.injEq]; rfl
  simp only [quote, point]
  by_cases q : c = '"'
  · subst c
    rw [ite_eq_left rfl]
    have first : ∃ rest, (splitArgs (.char '"' :: xs)).1 = .char '"' :: rest := by
      simp [splitArgs, Spec.Parser.splitStatement.split]
    obtain ⟨rest, eq⟩ := first
    rw [eq, failed _ (xs := .char '"' :: rest) (d := .typeMismatch) (by rw [operand] <;> first | rfl | simp)]
    intro finish _
    exact diagnostic .typeMismatch h.status (by omega)
  rw [ite_eq_right q]
  by_cases dot : c = '.'
  · subst c
    rw [ite_eq_left rfl]
    exact barePoint h init base lo
  rw [ite_eq_right dot]
  by_cases dig : Reader.digit (head (.char c :: xs))
  · rw [ite_eq_left dig]
    exact Radix.decimalInput h init dig base lo
  rw [ite_eq_right dig]
  by_cases name : 65 ≤ c.toNat ∧ c.toNat < 91
  · exact readVariable h name base lo
  apply badName h (mt (Scalar.nameTest h.cur).mp name) base lo
  have alpha : c.isAlpha = false := Bool.eq_false_iff.mpr (mt (upperChar (h.shape.shape.char rfl)).mp name)
  have num : c.isDigit = false := by
    have d := Reader.is_digit (head (.char c :: xs))
    rw [decide_eq_false dig, code, Char.ofNat_toNat] at d
    exact d
  have space : c ≠ ' ' := by
    intro eq
    exact space_free _ xs (by rw [h.free, eq])
  have colon : c ≠ ':' := by intro e; subst c; exact args rfl
  have comment : c ≠ '\'' := by intro e; subst c; exact args rfl
  simp only [ne_eq, Token.char.injEq] at plus minus par
  apply failed
  rw [split_cons _ (by simp [colon]) (by simp [comment]) (by simp [q])]
  simp [operand, primary, space, plus, minus, par, alpha, num, dot]

theorem primaryCorrect : BaseCase := by
  intro s p stop st x xs m gas budget h init args plus minus par other base lo
  obtain ⟨j, rfl⟩ := splitGas gas 18
  obtain ⟨g, t, fuel, branch, fr, _⟩ := h.cur.tests branches j
  have step : exec (j+18) pc%L.primary m = _ := branch
  have ctx := h.keep fr
  have start := init.keep fr
  have left : budget + cost (x :: xs) ≤ g+39 := by omega
  rw [step]
  cases x with
  | char c => exact character ctx start args plus minus par base left
  | numeric v =>
    have eq : Test.select pc%L.variable (CPU.widen (head (.numeric v :: xs))) tests = numericPC v.kind := by
      cases v <;> rfl
    rw [eq]; exact numeric ctx start base left
  | hex => exact Radix.basedInput (r := .hex) ctx start (.inl ⟨rfl,rfl⟩) base left
  | octal => exact Radix.basedInput (r := .octal) ctx start (.inr ⟨rfl,rfl⟩) base left
  | keyword k =>
    have high : 128 ≤ (head (.keyword k :: xs)).toNat := by rw [head_cons]; exact high_keyword k
    have targetPC : ∀ b : UInt8, 128 ≤ b.toNat → Test.select pc%L.variable (CPU.widen b) tests = pc%L.variable := by
      decide +kernel
    rw [targetPC _ high]
    exact badName ctx (by unfold Scalar.letter; omega) base left (keywordError _ _ _ other)

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
