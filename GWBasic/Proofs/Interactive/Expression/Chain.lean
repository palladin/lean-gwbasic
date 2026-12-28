import GWBasic.Proofs.Interactive.Expression.Restore
import GWBasic.Proofs.Interactive.Expression.Sums

/-! Simulation of left-associated sums. A continuation starts at the next operator or at the boundary of the current group. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces AddOp)
open Spec.Parser (operand factor expression primary rejectAfter trailingError addend?)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg} {st : Stack}
  {op : AddOp}

variable {budget limit col : Nat} {finish : Finish} {left right : Value}

def Unary (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (xs : Code) :=
  ∀ {st m gas budget}, Context s p stop st xs m → Init m → reserve p + 240 ≤ budget →
    budget + cost xs ≤ gas →
    Step s p stop st xs budget (evaluate s.work.vars (splitArgs xs).1) (exec gas pc%L.unary m)

abbrev Recur (p : Spec.Cursor) (stop : Nat) (xs : Code) :=
  ∀ {ys}, Consumed xs ys → ∀ {s}, Unary s p stop ys

abbrev Return (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (st : Stack)
    (xs : Code) (budget : Nat) (finish : Finish) :=
  ∀ {col g ys v t}, Consumed xs ys → Context {s with column := col} p stop st ys t →
    Holds t v → budget + cost ys + 280 ≤ g →
    Sim (finish col v (splitArgs ys).1) (exec g pc%L.popOperator t)

private def infixToken : AddOp → Token
  | .plus => .char '+'
  | .minus => .char '-'

private theorem beginsSum (ok : Store.CodeOK ys) (test : head ys = 43 ∨ head ys = 45) :
    ∃ op tail, ys = infixToken op :: tail := by
  rcases test with test | test
  · exact ⟨.plus,(head_char ok (by decide) (by decide)).mp test⟩
  · exact ⟨.minus,(head_char ok (by decide) (by decide)).mp test⟩

private theorem noSum (ok : Store.CodeOK ys) (test : ¬(head ys = 43 ∨ head ys = 45)) :
    addend? (splitArgs ys).1 = none := by
  have a : ¬ ∃ tail, (splitArgs ys).1 = .char '+' :: tail :=
    mt (split_begins (b := 43) ok (by decide) (by decide) (by decide) (by decide)).mpr
      (not_or.mp test).1
  have b : ¬ ∃ tail, (splitArgs ys).1 = .char '-' :: tail :=
    mt (split_begins (b := 45) ok (by decide) (by decide) (by decide) (by decide)).mpr
      (not_or.mp test).2
  generalize (splitArgs ys).1 = args at a b ⊢
  cases args with
  | nil => rfl
  | cons x tail =>
    cases x with
    | char c =>
      have ap : c ≠ '+' := fun e => a ⟨_,by rw [e]⟩
      have bp : c ≠ '-' := fun e => b ⟨_,by rw [e]⟩
      simp [addend?,ap,bp]
    | _ => rfl

private theorem reduceSum (h : Context s p stop (st.save left op) ys m)
    (val : Holds m right) (fuel : budget+cost ys+2156 ≤ gas) (limit : Nat) (finish : Finish)
    (next : ∀ {g col t v}, Context {s with column := col} p stop st ys t → Holds t v →
      budget+cost ys+300 ≤ g →
      Sim (present {s with column := col} p (extend s.work.vars limit v (splitArgs ys).1) finish)
        (exec g pc%L.atomReady t)) :
    Sim (present s p ((Value.combine op left right).bind fun v =>
      extend s.work.vars limit v (splitArgs ys).1) finish) (exec gas pc%L.atomReady m) := by
  obtain ⟨i,rfl⟩ := splitGas gas 80
  obtain ⟨g,t,lo,run,ctx,l,r,oper⟩ := restore h val i
  have done := Arithmetic.reduce l r oper (by omega : budget+cost ys+300+1776 ≤ g)
  rw [run,Value.combine]
  generalize Value.add op left right = result at done ⊢
  cases done with
  | ok lo fr out step =>
    rw [step]
    exact next (col := s.column) (ctx.keep fr) out lo
  | warning lo fr col out step =>
    rw [step]
    apply Match.output
    exact next (col := 0) (ctx.zero fr col) out lo

private theorem sums (ih : Recur p stop xs) (boundary : OuterStack st)
    (space : st.ops.length + 6*weight xs ≤ 6*capacity) (base : reserve p+240 ≤ budget)
    (k : Return s p stop st xs budget finish)
    (used : Consumed xs ys) (h : Context {s with column := col} p stop st ys m)
    (val : Holds m left) (lo : budget+cost ys+300 ≤ gas) (len : (splitArgs ys).1.length ≤ limit) :
    Sim (present {s with column := col} p (extend s.work.vars limit left (splitArgs ys).1) finish)
      (exec gas pc%L.atomReady m) := by
  induction limit using Nat.strongRecOn generalizing ys col gas m left with
  | ind limit recurse =>
    obtain ⟨j,rfl⟩ := splitGas gas 15
    obtain ⟨g,u,fg,run,ctx,out⟩ := peekBoundary h val boundary (j+5)
    obtain ⟨i,rfl⟩ := splitGas g 5
    obtain ⟨g,t,fuel,step,after,held⟩ := testSum ctx out i
    rw [run,step,extend]
    by_cases test : head ys = 43 ∨ head ys = 45
    case neg =>
      rw [ite_eq_right test,noSum h.cur.ok test]
      exact k used after held (by omega)
    rw [ite_eq_left test]
    obtain ⟨op,tail,rfl⟩ := beginsSum h.cur.ok test
    have split : (splitArgs (infixToken op :: tail)).1 = infixToken op :: (splitArgs tail).1 := by
      cases op <;> rw [split_cons _ (by decide) (by decide) (by decide)]
    have small : (splitArgs tail).1.length < limit := by rw [split,List.length_cons] at len;omega
    have found : addend? (splitArgs (infixToken op :: tail)).1 = some (op,(splitArgs tail).1) := by
      rw [split];cases op <;> rfl
    simp only [found,dite_eq_left small]
    have ate := Consumed.one (infixToken op) tail (by cases op <;> decide)
      (by cases op <;> decide) (by cases op <;> decide)
    have skip := ate.skip h.cur.ok.tail
    have room : st.ops.length+12+6*weight tail ≤ 6*capacity := by
      have := used.weight; have := ate.weight; omega
    obtain ⟨b,rfl⟩ : ∃ b, g = b+105+leading (packed tail)*5 :=
      ⟨g-(105+leading (packed tail)*5),by omega⟩
    have oper : t.get .X1 = Arithmetic.opWord op := by rw [after.cur.val];cases op <;> rfl
    obtain ⟨z,w,fz,push,ready,start⟩ := pushSum after held oper (by cases op <;> rfl)
      (by cases op <;> rfl) room b
    have sub := ih (used.trans ate.spaces) ready start (budget := budget+1856) (by omega)
      (by omega : budget+1856+cost (spaces tail) ≤ z)
    simp only [split_spaces,evaluate_spaces] at sub
    rw [push,present_bind]
    apply sub
    intro col' g' rest right machine eaten state value _ remaining
    have all := (used.trans ate.spaces).trans eaten
    have short := eaten.shorter
    rw [split_spaces] at short
    have le : (splitArgs rest).1.length ≤ (splitArgs tail).1.length :=
      Nat.le_trans (Nat.le_of_lt short) (List.dropWhile_sublist _).length_le
    apply reduceSum (budget := budget) state value (by omega)
    intro g'' col'' t' v' ctx' val' left'
    exact recurse _ small all ctx' val' left' le

theorem chain (start : Unary s p stop xs) (ih : Recur p stop xs) (boundary : OuterStack st)
    (h : Context s p stop st xs m) (init : Init m) (base : reserve p+240 ≤ budget)
    (lo : budget+cost xs ≤ gas) (finish : Finish) (k : Return s p stop st xs budget finish) :
    Sim (present s p (full s.work.vars (splitArgs xs).1) finish) (exec gas pc%L.unary m) := by
  rw [full_bind,present_bind]
  apply start h init base lo
  intro col g ys v t used after val _ fuel
  refine sums ih boundary h.room base k used after val fuel ?_
  have eq : spaces (splitArgs xs).1 = (splitArgs xs).1 := by
    rw [← show (splitArgs (spaces xs)).1 = spaces (splitArgs xs).1 by rw [split_spaces],h.free]
  rw [eq]; exact Nat.le_of_lt used.shorter

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
