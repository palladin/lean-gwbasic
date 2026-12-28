import GWBasic.Proofs.Interactive.Expression.Precedence
import GWBasic.Proofs.Interactive.Expression.Sums

/-! Simulate one left fold at each precedence level. The product fold
hands its result back at atomReady. The sum fold exits the group. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value Values spaces BinaryOp)
open Spec.Parser (Level operator?)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat}
  {xs ys : Code} {st : Stack}
  {op : BinaryOp} {level : Level}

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

private abbrev After (level : Level) (s : Spec.State) (p : Spec.Cursor) (stop : Nat)
    (st : Stack) (xs : Code) (budget : Nat) (finish : Finish) :=
  ∀ {col g ys v t}, Consumed xs ys → Context {s with column := col} p stop st ys t →
    Holds t v → TermReady level ys → budget + cost ys + 300 ≤ g →
    Sim (finish col v (splitArgs ys).1) (exec g pc%L.atomReady t)

private def Reads (level : Level) (s : Spec.State) (p : Spec.Cursor) (stop : Nat)
    (st : Stack) (xs : Code) :=
  ∀ {m gas budget}, Context s p stop st xs m → Init m → reserve p + 240 ≤ budget →
    budget + cost xs ≤ gas → ∀ finish, After level s p stop st xs budget finish →
    Sim (present s p (item level s.work.vars (splitArgs xs).1) finish) (exec gas pc%L.unary m)

private def Exit (level : Level) (s : Spec.State) (p : Spec.Cursor) (stop : Nat)
    (st : Stack) (xs : Code) (budget : Nat) (finish : Finish) : Prop :=
  match level with
  | .product => After .sum s p stop st xs budget finish
  | .sum => Return s p stop st xs budget finish

private theorem reduceOp (level : Level) (h : Context s p stop (st.save left op) ys m)
    (val : Holds m right) (ready : head ys ≠ 42 ∨ op = .times)
    (fuel : budget+cost ys+2163 ≤ gas) (limit : Nat) (finish : Finish)
    (next : ∀ {g col t v}, Context {s with column := col} p stop st ys t → Holds t v →
      budget+cost ys+300 ≤ g →
      Sim (present {s with column := col} p (extend level s.work.vars limit v (splitArgs ys).1) finish)
        (exec g pc%L.atomReady t)) :
    Sim (present s p ((Value.combine op left right).bind fun v =>
      extend level s.work.vars limit v (splitArgs ys).1) finish) (exec gas pc%L.atomReady m) := by
  obtain ⟨i,rfl⟩ := splitGas gas 87
  obtain ⟨g,t,lo,run,ctx,l,r,oper⟩ := restore h val ready i
  have done := Arithmetic.reduce l r oper (by omega : budget+cost ys+300+1776 ≤ g)
  rw [run,Value.combine]
  generalize Value.binary op left right = result at done ⊢
  cases done with
  | ok lo fr out step =>
    rw [step]
    exact next (col := s.column) (ctx.keep fr) out lo
  | warning lo fr col out step =>
    rw [step]
    apply Match.output
    exact next (col := 0) (ctx.zero fr col) out lo

private theorem item_spaces (vars : Values) (xs : Code) :
    item level vars (spaces xs) = item level vars xs := by rw [item,term_spaces,← item]

private theorem fold (boundary : LevelStack level st)
    (rhs : ∀ {ys op left}, Consumed xs ys → (op = .times ↔ level = .product) →
      ∀ {s}, Reads level s p stop (st.save left op) ys)
    (space : st.ops.length + 6*weight xs ≤ 6*capacity) (base : reserve p+240 ≤ budget)
    (k : Exit level s p stop st xs budget finish)
    (used : Consumed xs ys) (h : Context {s with column := col} p stop st ys m)
    (val : Holds m left) (ready : TermReady level ys) (lo : budget+cost ys+300 ≤ gas)
    (len : (splitArgs ys).1.length ≤ limit) :
    Sim (present {s with column := col} p (extend level s.work.vars limit left (splitArgs ys).1) finish)
      (exec gas pc%L.atomReady m) := by
  induction limit using Nat.strongRecOn generalizing ys col gas m left with
  | ind limit recurse =>
    rw [extend]
    by_cases test : accepts level (head ys)
    case neg =>
      rw [noOp h.cur.ok test]
      cases level with
      | product =>
        exact k used h val (fun _ => test) lo
      | sum =>
        obtain ⟨j,rfl⟩ := splitGas gas 17
        obtain ⟨g,t,fuel,run,after,held⟩ := selectSum h val boundary ready j
        rw [ite_eq_right test] at run
        rw [run]
        exact k used after held (by omega)
    obtain ⟨j,rfl⟩ := splitGas gas 17
    obtain ⟨g,t,fuel,run,after,held⟩ := selectInfix h val boundary ready test j
    rw [run]
    obtain ⟨op,tail,rfl,allowed⟩ := beginsOp h.cur.ok test
    have split : (splitArgs (infixToken op :: tail)).1 = infixToken op :: (splitArgs tail).1 := by
      cases op <;> rw [split_cons _ (by decide) (by decide) (by decide)]
    have small : (splitArgs tail).1.length < limit := by rw [split,List.length_cons] at len;omega
    have found : operator? level (splitArgs (infixToken op :: tail)).1 = some (op,(splitArgs tail).1) := by
      rw [split]
      cases level <;> cases op <;> first | rfl | simp at allowed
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
    have sub := rhs (used.trans ate.spaces) allowed ready start (budget := budget+1863) (by omega)
      (by omega : budget+1863+cost (spaces tail) ≤ z)
    simp only [split_spaces,item_spaces] at sub
    rw [push,present_bind]
    apply sub
    intro col' g' rest right machine eaten state value clean remaining
    have all := (used.trans ate.spaces).trans eaten
    have short := eaten.shorter
    rw [split_spaces] at short
    have le : (splitArgs rest).1.length ≤ (splitArgs tail).1.length :=
      Nat.le_trans (Nat.le_of_lt short) (List.dropWhile_sublist _).length_le
    have reduce : head rest ≠ 42 ∨ op = .times := by
      cases level with
      | product => exact .inr (allowed.mpr rfl)
      | sum => exact .inl (clean rfl)
    apply reduceOp level (budget := budget) state value reduce (by omega)
    intro g'' col'' t' v' ctx' val' left'
    exact recurse _ small all ctx' val' clean left' le

private theorem factor (start : Unary s p stop xs) : Reads .product s p stop st xs := by
  intro m gas budget h init base lo finish k
  rw [item,Spec.Parser.term]
  apply start h init base lo finish
  intro col g ys v t used ctx out _ fuel
  exact k used ctx out (fun h => nomatch h) fuel

private theorem lengthBound (h : Context s p stop st xs m) (used : Consumed xs ys) :
    (splitArgs ys).1.length ≤ (spaces (splitArgs xs).1).length := by
  have eq : spaces (splitArgs xs).1 = (splitArgs xs).1 := by
    rw [← show (splitArgs (spaces xs)).1 = spaces (splitArgs xs).1 by rw [split_spaces],h.free]
  rw [eq]; exact Nat.le_of_lt used.shorter

private theorem products (start : Unary s p stop xs) (ih : Recur p stop xs)
    (boundary : LevelStack .product st) : Reads .sum s p stop st xs := by
  intro m gas budget h init base lo finish k
  rw [product_bind,present_bind]
  apply start h init base lo
  intro col g ys v t used ctx out _ fuel
  exact fold boundary (fun u _ => factor (ih u)) h.room base k used ctx out
    (fun h => nomatch h) fuel (lengthBound h used)

theorem chain (start : Unary s p stop xs) (ih : Recur p stop xs) (boundary : OuterStack st)
    (h : Context s p stop st xs m) (init : Init m) (base : reserve p+240 ≤ budget)
    (lo : budget+cost xs ≤ gas) (finish : Finish) (k : Return s p stop st xs budget finish) :
    Sim (present s p (full s.work.vars (splitArgs xs).1) finish) (exec gas pc%L.unary m) := by
  rw [full_bind,present_bind]
  apply products start ih (.group boundary) h init base lo
  intro col g ys v t used ctx out ready fuel
  refine fold (.group boundary) ?_ h.room base k used ctx out ready fuel (lengthBound h used)
  intro tail op left u allowed s'
  have ne : op ≠ .times := fun eq => nomatch allowed.mp eq
  intro m' gas' budget'
  exact products (ih u) (fun sub => ih (u.trans sub)) (.sum ne)
    (m := m') (gas := gas') (budget := budget')

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
