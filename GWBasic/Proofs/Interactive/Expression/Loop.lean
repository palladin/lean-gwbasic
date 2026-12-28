import GWBasic.Proofs.Interactive.Expression.Finish

/-! All three integer scans share a loop invariant. Early overflow is
sound since later digits cannot decrease the unsigned accumulator. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter trailingError)
open Packed

namespace Radix

open Spec.Parser (unsigned digit)

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {budget : Nat} {kind : Option NumericType} {finish : Finish}
variable {r : Base} {b : UInt8} {d : Nat} {original : Code}

def Loop (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (st : Stack)
    (original : Code) (r : Base) (xs : Code) : Prop :=
  ∀ {m n gas budget}, Context s p stop st xs m → Acc r n m → n < r.limit →
    Consumed original xs → reserve p ≤ budget → budget + cost xs + 350 ≤ gas →
    Step s p stop st original budget (result r n xs) (exec gas r.test m)

private theorem takeDigit
    (ih : ∀ {ys}, Consumed xs ys → Loop s p stop st original r ys)
    (prior : ∀ {ys}, Consumed xs ys → Consumed original ys)
    (h : Context s p stop st xs m) (a : Acc r n m) (fit : n < r.limit)
    (valid : decode r (head xs) = some d) (dval : Decoded r m d)
    (base : reserve p ≤ budget) (lo : budget + cost xs ≤ gas+39) :
    Step s p stop st original budget (result r n xs) (exec gas r.acc m) := by
  obtain ⟨c, ys, rfl, ordinary, ate, eq⟩ := consume h.cur.ok valid
  have diff := ate.skip h.cur.ok.tail
  obtain ⟨j, rfl⟩ := splitGas gas 8
  obtain ⟨g, t, fuel, run, fr, acc⟩ := accumulate a fit dval (small valid) j
  have ctx := h.keep fr
  rw [run, eq]
  by_cases more : n*r.radix+d < r.limit
  · rw [ite_eq_left more]
    obtain ⟨u, rfl⟩ : ∃ u, g = u+7+leading (packed ys)*6 := ⟨g-(7+leading (packed ys)*6), by omega⟩
    obtain ⟨l, b, low, step, ft, cur⟩ := advance r ctx.cur rfl u
    rw [step]
    have after := ctx.move ft cur (h.shape.tail ordinary).spaces (spaces_twice ys) ate.spaces.suffix
    exact ih ate.spaces after (acc.keep ft) more (prior ate.spaces) base (by omega)
  · rw [ite_eq_right more, overflow _ (Nat.le_of_not_gt more)]
    intro finish _
    exact diagnostic .overflow ctx.status (by omega)

theorem loop (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (st : Stack)
    (original : Code) (r : Base) (xs : Code) : Loop s p stop st original r xs := by
  induction xs using (measure weight).wf.induction with
  | h xs ih =>
    intro m n gas budget ctx acc fit used base lo
    obtain ⟨j, rfl⟩ := splitGas gas 16
    obtain ⟨g, t, fuel, run, fr, val⟩ := choose ctx.cur acc.ready j
    rw [run]
    cases eq : decode r (head xs) with
    | none => exact finishDigits (ctx.keep fr) (acc.keep fr) fit eq used base (by omega)
    | some d =>
      exact takeDigit (fun {_} ate => ih _ ate.weight) (fun {_} ate => used.trans ate)
        (ctx.keep fr) (acc.keep fr) fit eq (val _ eq) base (by omega)

theorem decimalInput {c : Char} (h : Context s p stop st (.char c :: xs) m)
    (init : Init m) (digit : Reader.digit (head (.char c :: xs)))
    (base : reserve p + 240 ≤ budget) (lo : budget + cost (.char c :: xs) ≤ gas+39) :
    Step s p stop st (.char c :: xs) budget (evaluate s.work.vars (splitArgs (.char c :: xs)).1)
      (exec gas pc%L.integerDigit m) := by
  have code : (head (.char c :: xs)).toNat = c.toNat := Store.printable_byte (h.cur.ok c (by simp))
  have digits : 48 ≤ c.toNat ∧ c.toNat < 58 := by rw [← code]; exact digit
  have no : c ≠ ' ' ∧ c ≠ '+' ∧ c ≠ '-' ∧ c ≠ '(' ∧ c ≠ '"' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst c <;> contradiction
  have number : c.isDigit = true := by
    have d := Reader.is_digit (head (.char c :: xs))
    rw [decide_eq_true digit, code, Char.ofNat_toNat] at d
    exact d
  have alpha : c.isAlpha = false := by
    rw [Bool.eq_false_iff, ne_eq, upperChar (h.shape.shape.char rfl)]; omega
  have eq := digit_token h.cur.ok digit
  obtain ⟨_, _, he, _, split, _⟩ := eq
  cases he
  have eval : evaluate s.work.vars (splitArgs (.char c :: xs)).1 = result .decimal 0 (.char c :: xs) := by
    rw [result, split, Base.radix, Base.limit]
    generalize val : unsigned 10 0 (.char c :: (splitArgs xs).1) = pair
    obtain ⟨n, rest⟩ := pair
    have eq : operand (.char c :: (splitArgs xs).1) =
        if n < 32768 then .ok (.literal (.integer n.toInt16),rest) else .error .overflow := by
      simp [operand, primary, no.1, no.2.1, no.2.2.1, no.2.2.2.1, no.2.2.2.2, alpha, number, val]
    by_cases small : n < 32768
    · rw [ite_eq_left small] at eq
      rw [parsed _ eq]
      exact (ite_eq_left small).symm
    · rw [ite_eq_right small] at eq
      rw [failed _ eq]
      exact (ite_eq_right small).symm
  rw [eval]
  have ready : Acc .decimal 0 m := ⟨fun ne => False.elim (ne rfl), init.kind, init.sign, init.value⟩
  have dec : decode .decimal (head (.char c :: xs)) = some (digitValue (.char c :: xs)) := by
    rw [decimalDigit, ite_eq_left digit]; rfl
  have out : Decoded .decimal m (digitValue (.char c :: xs)) := by
    rw [Decoded, ite_eq_left rfl, h.cur.val, widen_nat, digitValue, Nat.add_sub_of_le digit.1]
  exact takeDigit (fun {_} _ => loop _ _ _ _ _ _ _) (fun {_} ate => ate) h ready (by decide)
    dec out (by omega) lo

verify_pc L.based .. L.prefixSpace_20

theorem skipBase : DropOne pc%L.skipBase pc%L.firstBasedDigit := by drop_one L.skipBase to L.firstBasedDigit

private theorem selectBase (cur : Cursor stop (x :: xs) m)
    (tag : x = .hex ∧ r = .hex ∨ x = .octal ∧ r = .octal) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+4) pc%L.based m = exec g pc%L.skipBase t ∧
      Frame m t [.X8] ∧ r.ready t := by
  execute_pc L.based .. L.based_8
  rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [ite_eq_right (by simp [compared_eq, get_put, cur.val]; rfl), more (step%L.based_12 _)]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · intro _; simp [get_put]; rfl
  · rw [ite_eq_left (by simp [compared_eq, get_put, cur.val]; change ¬CPU.widen 11 = 12#64; decide)]
    refine ⟨_, _, by omega, rfl, ?_, ?_⟩
    · keep_registers
    · intro _; simp [get_compared, get_put]; rfl

private theorem basedResult (vars : Values) (xs : Code)
    (tag : x = .hex ∧ r = .hex ∨ x = .octal ∧ r = .octal) :
    evaluate vars (splitArgs (x :: xs)).1 = result r 0 (spaces xs) := by
  have limit : r.limit = 65536 := by rcases tag with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  rw [result, split_spaces, limit]
  dsimp only
  rw [skipSpaces]
  have parse : operand (splitArgs (x :: xs)).1 = Spec.Parser.based r.radix (splitArgs xs).1 := by
    rcases tag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rw [split_cons _ (by decide) (by decide) (by decide)] <;> dsimp only <;>
      rw [operand] <;> first | rfl | simp
  rw [Spec.Parser.based] at parse
  generalize unsigned r.radix 0 (splitArgs xs).1 = pair at parse ⊢
  obtain ⟨n, rest⟩ := pair
  dsimp only at parse ⊢
  by_cases fit : n < 65536
  · rw [ite_eq_right (by omega)] at parse
    rw [parsed vars (e := .literal (.integer n.toInt16)) (rest := rest) parse, ite_eq_left fit]; rfl
  · rw [ite_eq_left (by omega)] at parse
    rw [failed vars (d := .overflow) parse, ite_eq_right fit]

theorem basedInput (h : Context s p stop st (x :: xs) m) (init : Init m)
    (tag : x = .hex ∧ r = .hex ∨ x = .octal ∧ r = .octal)
    (base : reserve p + 240 ≤ budget) (lo : budget + cost (x :: xs) ≤ gas+39) :
    Step s p stop st (x :: xs) budget (evaluate s.work.vars (splitArgs (x :: xs)).1) (exec gas pc%L.based m) := by
  have ate : Consumed (x :: xs) xs := by
    rcases tag with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact Consumed.one _ _
  have one : (tokenBytes x).length = 1 := by rcases tag with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
  have tail : Reach xs := by rcases tag with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> exact h.shape.tail
  have diff := ate.skip h.cur.ok.tail
  obtain ⟨j, rfl⟩ := splitGas gas 4
  obtain ⟨g, a, fuel, step, fr, ready⟩ := selectBase h.cur tag j
  obtain ⟨u, rfl⟩ : ∃ u, g = u+4+leading (packed xs)*6+1 :=
    ⟨g-(5+leading (packed xs)*6), by omega⟩
  obtain ⟨t, read, ft, cur⟩ := skipBase.run (h.cur.keep fr) one u
  have after := (h.keep fr).move ft cur tail.spaces (spaces_twice _) ate.spaces.suffix
  have clear := (init.keep fr).keep ft
  have acc : Acc r 0 t := ⟨Base.ready_keep ready ft, clear.kind, clear.sign, clear.value⟩
  have pc : r.test = pc%L.firstBasedDigit := by rcases tag with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl
  rw [basedResult _ _ tag, step, read, ← pc]
  exact loop _ _ _ _ _ _ _ after acc (by cases r <;> decide) ate.spaces (by omega) (by omega)

end Radix

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
