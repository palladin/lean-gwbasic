import GWBasic.Proofs.Interactive.Expression.Chain

/-! Enter a subexpression with an explicit continuation for the
operator just pushed. Negation consumes no closing token, so the
entry budget pays for both the push and the later promotion. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}
variable {st : Stack} {budget : Nat} {kind : Option NumericType} {finish : Finish}

verify_pc L.conversionCall .. L.conversionCall_12

def BaseCase : Prop :=
  ∀ {s p stop st x xs m gas budget}, Context s p stop st (x :: xs) m → Init m →
    (splitArgs (x :: xs)).1 ≠ [] → x ≠ .char '+' → x ≠ .char '-' → x ≠ .char '(' →
    conversion x = none → reserve p + 240 ≤ budget → budget + cost (x :: xs) ≤ gas + 21 →
    Step s p stop st (x :: xs) budget (evaluate s.work.vars (splitArgs (x :: xs)).1)
      (exec gas pc%L.primary m)

private theorem positive (ih : Recur p stop (.char '+' :: xs))
    (h : Context s p stop st (.char '+' :: xs) m) (init : Init m)
    (base : reserve p + 240 ≤ budget) (lo : budget + cost (.char '+' :: xs) ≤ gas+12) :
    Step s p stop st (.char '+' :: xs) budget (evaluate s.work.vars (splitArgs (.char '+' :: xs)).1)
      (exec gas pc%L.unaryNext m) := by
  have ate := Consumed.one (.char '+') xs
  have diff := ate.skip h.cur.ok.tail
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+1+5+leading (packed xs)*5+2 :=
    ⟨gas-(8+leading (packed xs)*5), by omega⟩
  obtain ⟨t, run, fr, cur⟩ := unaryNext h.cur.toBuffer h.cur.ptr rfl j
  have ctx := h.move fr cur h.shape.tail.spaces (spaces_twice xs) ate.spaces.suffix
  have sub := ih ate.spaces ctx (init.keep fr) base (by omega : budget + cost (spaces xs) ≤ j)
  simp only [split_spaces, evaluate_spaces] at sub
  rw [run, split_cons _ (by decide) (by decide) (by decide)]
  dsimp only
  rw [plus]
  intro finish k
  apply sub finish
  intro col g ys v a used after out fuel
  exact k (ate.spaces.trans used) after out fuel

private theorem negative (ih : Recur p stop (.char '-' :: xs))
    (h : Context s p stop st (.char '-' :: xs) m) (init : Init m)
    (base : reserve p + 240 ≤ budget) (lo : budget + cost (.char '-' :: xs) ≤ gas+12) :
    Step s p stop st (.char '-' :: xs) budget (evaluate s.work.vars (splitArgs (.char '-' :: xs)).1)
      (exec gas pc%L.pushOperator m) := by
  have ate := Consumed.one (.char '-') xs
  have diff := ate.skip h.cur.ok.tail
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+1+5+leading (packed xs)*5+5 :=
    ⟨gas-(11+leading (packed xs)*5), by omega⟩
  obtain ⟨t, run, ctx, start⟩ := push (b := 45) h init rfl rfl Frame.refl h.cur.val j
  have sub := ih ate.spaces ctx start (budget := budget+388) (by omega)
    (by omega : budget+388 + cost (spaces xs) ≤ j)
  simp only [split_spaces, evaluate_spaces] at sub
  rw [run, split_cons _ (by decide) (by decide) (by decide)]
  dsimp only
  rw [minus]
  intro finish k
  rw [present_bind]
  apply sub
  intro col g ys v a used after out fuel
  obtain ⟨i,rfl⟩ := splitGas g 9
  obtain ⟨u,peek,ctx',val⟩ := peekMinus after out i
  rw [peek]
  exact resumeMinus ctx' val (ate.spaces.trans used) (by omega : reserve p ≤ budget)
    (by omega) k

private theorem grouped (ops : Operators) (ih : Recur p stop (.char '(' :: xs))
    (h : Context s p stop st (.char '(' :: xs) m) (init : Init m)
    (base : reserve p + 240 ≤ budget) (lo : budget + cost (.char '(' :: xs) ≤ gas+12) :
    Step s p stop st (.char '(' :: xs) budget (evaluate s.work.vars (splitArgs (.char '(' :: xs)).1)
      (exec gas pc%L.pushOperator m) := by
  have ate := Consumed.one (.char '(') xs
  have diff := ate.skip h.cur.ok.tail
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+1+5+leading (packed xs)*5+5 :=
    ⟨gas-(11+leading (packed xs)*5), by omega⟩
  obtain ⟨t, run, ctx, start⟩ := push (b := opcode none) h init rfl rfl Frame.refl h.cur.val j
  have sub := chain ops (ih ate.spaces) (fun u => ih (ate.spaces.trans u)) (.inner st none) ctx start (by omega : reserve p + 240 ≤ budget + 20) (by omega : budget + 20 + cost (spaces xs) ≤ j)
  simp only [split_spaces, full_spaces] at sub
  rw [run, split_cons _ (by decide) (by decide) (by decide)]
  dsimp only
  rw [paren]
  intro finish k
  rw [present_bind]
  apply sub
  intro col g ys v a used after out fuel
  exact resumeClose after out (ate.spaces.trans used) (by omega : reserve p ≤ budget) (by omega) k

private theorem invoke (ops : Operators) {dest : NumericType}
    (ih : Recur p stop (.keyword (function dest) :: xs))
    (h : Context s p stop st (.keyword (function dest) :: xs) m) (init : Init m)
    (code : m.get .X8 = width dest)
    (base : reserve p + 240 ≤ budget) (lo : budget + cost (.keyword (function dest) :: xs) ≤ gas+21) :
    Step s p stop st (.keyword (function dest) :: xs) budget
      (evaluate s.work.vars (splitArgs (.keyword (function dest) :: xs)).1) (exec gas pc%L.conversionCall m) := by
  have ate := Consumed.one (.keyword (function dest)) xs (by simp) (by simp) (by simp)
  have diff := ate.skip h.cur.ok.tail
  obtain ⟨j, rfl⟩ : ∃ j, gas = j+2+5+leading (packed xs)*5+2 :=
    ⟨gas-(9+leading (packed xs)*5), by omega⟩
  obtain ⟨a, read, fr, cur⟩ := nextCall h.cur.toBuffer h.cur.ptr rfl pc%L.conversionCall_4 (j+2)
  change exec (j+2+5+leading (packed xs)*5+1) pc%L.nextChar (m.put .X30 pc%L.conversionCall_4) = _ at read
  have shape := (h.shape.tail (by cases dest <;> rfl)).spaces
  have ctx := h.move fr cur shape (spaces_twice xs) ate.spaces.suffix
  have op := (fr.reg .X8 (by decide)).trans code
  rw [more (step%L.conversionCall _), read, split_cons _ (by simp) (by simp) (by simp)]
  dsimp only
  execute_pc L.conversionCall_4 .. L.conversionCall_8
  let c := compared a .X1 40
  have cmp : Frame a c [] := Frame.refl.cmp
  have test : (!c.equal) = true ↔ head (spaces xs) ≠ 40 := by
    simp only [c, compared_eq, cur.val, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact not_congr (Scan.byte_eq (v := 40))
  have arg : head (spaces xs) = 40 ↔ ∃ ys, spaces (splitArgs xs).1 = .char '(' :: ys := by
    have split := split_begins (b := 40) cur.ok (by decide) (by decide) (by decide) (by decide)
    rw [split_spaces] at split
    exact split
  by_cases eq : head (spaces xs) = 40
  case neg =>
    rw [ite_eq_left (test.mpr eq), missingParen _ _ (fun ys e => eq (arg.mpr ⟨ys,e⟩))]
    intro finish _
    exact diagnostic .syntaxError (ctx.status.keep cmp) (by omega)
  rw [ite_eq_right (mt test.mp (not_not_intro eq))]
  obtain ⟨ys, e⟩ : ∃ ys, spaces xs = .char '(' :: ys :=
    (head_char (b := 40) cur.ok (by decide) (by decide)).mp eq
  have args : spaces (splitArgs xs).1 = .char '(' :: (splitArgs ys).1 := by
    rw [← show (splitArgs (spaces xs)).1 = spaces (splitArgs xs).1 by rw [split_spaces],
      e, split_cons _ (by decide) (by decide) (by decide)]
  have first := ate.spaces
  rw [e] at ctx first diff
  have second := Consumed.one (.char '(') ys
  have total := first.trans second.spaces
  have moreFuel := second.skip ctx.cur.ok.tail
  obtain ⟨u, rfl⟩ : ∃ u, j = u+1+5+leading (packed ys)*5+5+1 :=
    ⟨j-(12+leading (packed ys)*5), by omega⟩
  have staged : Frame c (c.put .X1 (c.get .X8)) [.X1] := Frame.refl.put (by decide)
  have ready : (c.put .X1 (c.get .X8)).get .X1 = CPU.widen (opcode (some dest)) := by
    rw [get_put, ite_eq_left rfl, cmp.reg _ (by decide), op]
    cases dest <;> rfl
  obtain ⟨t, run, next, start⟩ := push (ctx.keep cmp) ((init.keep fr).keep cmp) rfl rfl staged ready u
  have sub := chain ops (ih total) (fun u => ih (total.trans u)) (.inner st (some dest)) next start (by omega : reserve p + 240 ≤ budget + 20) (by omega : budget + 20 + cost (spaces ys) ≤ u)
  simp only [split_spaces, full_spaces] at sub
  rw [call _ _ args, more (step%L.conversionCall_12 _), run]
  intro finish k
  rw [present_bind]
  apply sub
  intro col g rest v a used after out fuel
  exact resumeClose after out (total.trans used) (by omega : reserve p ≤ budget) (by omega) k

private theorem unaryStep (ops : Operators) (impl : BaseCase) (ih : Recur p stop xs) : Unary s p stop xs := by
  intro st m gas budget h init base lo
  obtain ⟨j, rfl⟩ := splitGas gas 12
  obtain ⟨g, t, fuel, run, fr⟩ := unaryTest h.cur j
  have ctx := h.keep fr
  have start := init.keep fr
  rw [run]
  by_cases empty : (splitArgs xs).1 = []
  · rw [ite_eq_left empty, empty, failed _ (xs := []) (d := .missing) (by rw [operand])]
    intro finish _
    exact diagnostic .missing ctx.status (by omega)
  rw [ite_eq_right empty]
  cases xs with
  | nil => exact False.elim (empty rfl)
  | cons x xs =>
    rw [head_cons]
    have test (b : UInt8) (l : 32 ≤ b.toNat) (u : b.toNat ≤ 126) := tag_char h.cur.ok l u
    have pos : Store.tag x = 43 ↔ x = .char '+' := test 43 (by decide) (by decide)
    have neg : Store.tag x = 45 ↔ x = .char '-' := test 45 (by decide) (by decide)
    have par : Store.tag x = 40 ↔ x = .char '(' := test 40 (by decide) (by decide)
    simp only [pos, neg, par]
    by_cases plus : x = .char '+'
    · rw [ite_eq_left plus]
      subst x
      exact positive ih ctx start base (by omega)
    rw [ite_eq_right plus]
    by_cases minus : x = .char '-'
    · rw [ite_eq_left (Or.inl minus)]
      subst x
      exact negative ih ctx start base (by omega)
    by_cases group : x = .char '('
    · rw [ite_eq_left (Or.inr group)]
      subst x
      exact grouped ops ih ctx start base (by omega)
    rw [ite_eq_right (not_or.mpr ⟨minus, group⟩)]
    obtain ⟨u, rfl⟩ := splitGas g 9
    obtain ⟨l, a, remaining, branch, kept, value⟩ := selectCall ctx.cur u
    rw [branch]
    cases c : conversion x with
    | none => exact impl (ctx.keep kept) (start.keep kept) empty plus minus group c base (by omega)
    | some dest =>
      have eq := converted c
      subst x
      exact invoke ops ih (ctx.keep kept) (start.keep kept) (value _ c) base (by omega)

theorem unary (ops : Operators) (impl : BaseCase) (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (xs : Code) :
    Unary s p stop xs := by
  apply unaryStep ops impl
  intro ys used state
  exact unary ops impl state p stop ys
termination_by weight xs
decreasing_by exact used.weight

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
