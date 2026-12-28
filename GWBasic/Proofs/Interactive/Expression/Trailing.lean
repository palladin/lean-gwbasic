import GWBasic.Proofs.Interactive.Expression.Stack

/-! A binary operator is currently rejected before the next unary
operator is popped. A final operator reports a missing operand. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter trailingError)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {b : UInt8}

verify_pc 10336 .. 10364
verify_pc 10596 .. 10624

abbrev Finish := Nat → Value → Code → Spec.Response

def present (s : Spec.State) (p : Spec.Cursor) (r : Result) (finish : Finish) : Spec.Response :=
  r.deliver s.column fun col out => match out with
    | .error d => Spec.report .terminal {s with column := col} p.line d
    | .ok (v, rest) => finish col v rest

theorem present_bind (s : Spec.State) (p : Spec.Cursor) (r : Result)
    (f : Value × Code → Result) (finish : Finish) :
    present s p (r.bind f) finish =
      present s p r (fun col v rest => present {s with column := col} p (f (v, rest)) finish) := by
  unfold present
  rw [deliver_bind]
  congr 1
  funext col out
  cases out <;> rfl

abbrev Success (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (st : Stack)
    (xs : Code) (budget : Nat) (finish : Finish) :=
  ∀ {col g ys v t}, Consumed xs ys → Context {s with column := col} p stop st ys t →
    Holds t v → operator (splitArgs ys).1 = false → budget + cost ys + 300 ≤ g →
    Sim (finish col v (splitArgs ys).1) (exec g 10368 t)

abbrev Step (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (st : Stack)
    (xs : Code) (budget : Nat) (r : Result) (run : Cycle Model.State) : Prop :=
  ∀ finish, Success s p stop st xs budget finish → Sim (present s p r finish) run

private def tests : List Test.Case :=
  [⟨.eq,43,10596⟩,⟨.eq,45,10596⟩,⟨.eq,42,10596⟩,⟨.eq,47,10596⟩]

private theorem branches : Test.Chain .X1 10368 10336 tests := by
  test_chain 10336 to 10368

private theorem target : ∀ b : UInt8, Test.select 10368 (CPU.widen b) tests =
    if b = 43 ∨ b = 45 ∨ b = 42 ∨ b = 47 then 10596 else 10368 := by decide +kernel

theorem opTest (ok : Store.CodeOK xs) :
    head xs = 43 ∨ head xs = 45 ∨ head xs = 42 ∨ head xs = 47 ↔
      operator (splitArgs xs).1 = true := by
  have eq (b : UInt8) (lo : 32 ≤ b.toNat) (hi : b.toNat ≤ 126)
      (n : b ≠ 58) (a : b ≠ 39) := split_begins ok lo hi n a
  rw [eq 43 (by decide) (by decide) (by decide) (by decide),
      eq 45 (by decide) (by decide) (by decide) (by decide),
      eq 42 (by decide) (by decide) (by decide) (by decide),
      eq 47 (by decide) (by decide) (by decide) (by decide)]
  cases (splitArgs xs).1 with
  | nil => simp [begins, operator]
  | cons x tail => cases x <;> simp [begins, operator] <;> rfl

private theorem boundary : Test.Chain .X1 10624 10600 (boundaryTests 10992) := by
  test_chain 10600 to 10624

private theorem trailing (h : Context s p stop st xs m)
    (op : operator (splitArgs xs).1 = true) (enough : reserve p + 14 + 6*size xs ≤ gas) :
    Sim (Spec.report .terminal s p.line (trailingError (splitArgs xs).1)) (exec gas 10596 m) := by
  have raw := (opTest h.cur.ok).mpr op
  have char : ∃ c ys, xs = .char c :: ys ∧ ['+', '-', '*', '/'].contains c = true := by
    rcases raw with eq | eq | eq | eq
    · obtain ⟨ys, e⟩ := (head_char (b := 43) h.cur.ok (by decide) (by decide)).mp eq
      exact ⟨_, ys, e, by decide⟩
    · obtain ⟨ys, e⟩ := (head_char (b := 45) h.cur.ok (by decide) (by decide)).mp eq
      exact ⟨_, ys, e, by decide⟩
    · obtain ⟨ys, e⟩ := (head_char (b := 42) h.cur.ok (by decide) (by decide)).mp eq
      exact ⟨_, ys, e, by decide⟩
    · obtain ⟨ys, e⟩ := (head_char (b := 47) h.cur.ok (by decide) (by decide)).mp eq
      exact ⟨_, ys, e, by decide⟩
  obtain ⟨c, ys, rfl, allowed⟩ := char
  have plain : c ≠ ':' ∧ c ≠ '\'' ∧ c ≠ '"' := by
    simp at allowed
    rcases allowed with rfl | rfl | rfl | rfl <;> decide
  have used : leading (packed ys) ≤ size ys := leading_le _
  rw [size_cons] at enough
  obtain ⟨k, rfl⟩ : ∃ k, gas = k+5+leading (packed ys)*5+2 :=
    ⟨gas-(7+leading (packed ys)*5), by omega⟩
  obtain ⟨a, read, fr, cur⟩ := nextCall h.cur.toBuffer h.cur.ptr rfl 10600 k
  change exec (k+5+leading (packed ys)*5+1) 9624 (m.put .X30 10600) = _ at read
  obtain ⟨g, t, lo, run, ft, _⟩ := cur.testEnd boundary (by omega : reserve p + 1 + 6 ≤ k)
  have active := (h.status.keep fr).keep ft
  rw [more (at10596 _), read, run, split_cons _ (by simp [plain.1]) (by simp [plain.2.1])
    (by simp [plain.2.2])]
  dsimp only
  rw [trailingError, allowed, Bool.true_and, split_spaces]
  dsimp only
  by_cases empty : spaces (splitArgs ys).1 = []
  · rw [ite_eq_left empty, empty]
    exact diagnostic .missing active (by omega)
  · rw [ite_eq_right empty, ite_eq_right (by simpa using empty)]
    obtain ⟨u, rfl⟩ := splitGas g 1
    rw [more (at10624 _)]
    exact diagnostic .syntaxError active (by omega)

theorem checkEnd (h : Context s p stop st xs m) (val : Holds m v)
    (enough : reserve p + 22 + 6*size xs ≤ gas) (finish : Finish)
    (k : ∀ {g t}, gas ≤ g+8 → Context s p stop st xs t → Holds t v →
      operator (splitArgs xs).1 = false → Sim (finish s.column v (splitArgs xs).1) (exec g 10368 t)) :
    Sim (present s p (check (splitArgs xs).1 v) finish) (exec gas 10336 m) := by
  obtain ⟨j, rfl⟩ := splitGas gas 8
  obtain ⟨g, t, fuel, branch, fr, _⟩ := h.cur.tests branches j
  rw [target] at branch
  simp only [opTest h.cur.ok] at branch
  have step : exec (j+8) 10336 m = _ := branch
  rw [step, check]
  by_cases op : operator (splitArgs xs).1 = true
  · rw [ite_eq_left op, ite_eq_left op]
    exact trailing (h.keep fr) op (by omega)
  · rw [ite_eq_right op, ite_eq_right op]
    exact k (by omega) (h.keep fr) (val.frame fr) (by simpa using op)

theorem resolved {budget : Nat} (h : Context s p stop st ys m) (val : Holds m v)
    (used : Consumed xs ys) (base : reserve p ≤ budget) (lo : budget + cost ys + 308 ≤ gas) :
    Step s p stop st xs budget (check (splitArgs ys).1 v) (exec gas 10336 m) := by
  intro finish k
  apply checkEnd h val (by unfold cost at lo; omega)
  intro g t fuel after out op
  exact k used after out op (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
