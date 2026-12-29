import GWBasic.Proofs.Interactive.Expression.Precedence

/-! The precedence proof is by induction over the five levels.
A second induction consumes each left-associative chain. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value Values spaces Op)
open Spec.Parser (operator?)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m : CPU.State} {gas stop : Nat}
  {xs ys : Code} {st : Stack}
  {op : Op} {level : Nat}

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
    Holds t v → budget + cost ys + 250 ≤ g →
    Sim (finish col v (splitArgs ys).1) (exec g pc%L.popOperator t)

private abbrev After (level : Nat) (s : Spec.State) (p : Spec.Cursor) (stop : Nat)
    (st : Stack) (xs : Code) (budget : Nat) (finish : Finish) :=
  ∀ {col g ys v t}, Consumed xs ys → Context {s with column := col} p stop st ys t →
    Holds t v → TermReady level ys → budget + cost ys + 300 ≤ g →
    Sim (finish col v (splitArgs ys).1) (exec g pc%L.atomReady t)

private def Reads (level : Nat) (s : Spec.State) (p : Spec.Cursor) (stop : Nat)
    (st : Stack) (xs : Code) :=
  ∀ {m gas budget}, Context s p stop st xs m → Init m → reserve p + 240 ≤ budget →
    budget + cost xs ≤ gas → ∀ finish, After level s p stop st xs budget finish →
    Sim (present s p (item level s.work.vars (splitArgs xs).1) finish) (exec gas pc%L.unary m)

private theorem item_spaces (vars : Values) (xs : Code) :
    item level vars (spaces xs) = item level vars xs := by rw [item,level_spaces,← item]

private theorem fold (ops : Operators) (levelOK : level < 5) (boundary : LevelStack (level+1) st)
    (rhs : ∀ {ys op left}, Consumed xs ys → rank op = level →
      ∀ {s}, Reads level s p stop (st.save left op) ys)
    (space : st.ops.length + 6*weight xs ≤ 6*capacity) (base : reserve p+240 ≤ budget)
    (k : After (level+1) s p stop st xs budget finish)
    (used : Consumed xs ys) (h : Context {s with column := col} p stop st ys m)
    (val : Holds m left) (ready : TermReady level ys) (lo : budget+cost ys+300 ≤ gas)
    (len : (splitArgs ys).1.length ≤ limit) :
    Sim (present {s with column := col} p (extend level s.work.vars limit left (splitArgs ys).1) finish)
      (exec gas pc%L.atomReady m) := by
  induction limit using Nat.strongRecOn generalizing ys col gas m left with
  | ind limit recurse =>
    rw [extend]
    cases found : operator? (level+1) (splitArgs ys).1 with
    | none => exact k used h val (ready.next found) lo
    | some result =>
      obtain ⟨op,tail⟩ := result
      have room : st.ops.length+6+6*weight ys ≤ 6*capacity := by
        have := used.weight; omega
      obtain ⟨prio,shorter,g,t,zs,eaten,eq,run,after,init,le⟩ :=
        ops.push h val ready boundary levelOK found room lo
      have small : tail.length < limit := by omega
      have sub := rhs (used.trans eaten) prio after init (budget := budget+2200) (by omega) le
      simp only [eq,item_spaces] at sub
      simp only [dite_eq_left small]
      rw [run,present_bind]
      apply sub
      intro col' g' rest right machine eaten' state value clean remaining
      have all := (used.trans eaten).trans eaten'
      have short := eaten'.shorter
      rw [eq] at short
      have le' : (splitArgs rest).1.length ≤ tail.length :=
        Nat.le_trans (Nat.le_of_lt short) (List.dropWhile_sublist _).length_le
      apply ops.reduce state value (by rw [prio]; exact clean) base (by omega)
      intro g'' col'' t' v' ctx' val' left'
      exact recurse _ small all ctx' val' clean left' le'

private theorem lengthBound (h : Context s p stop st xs m) (used : Consumed xs ys) :
    (splitArgs ys).1.length ≤ (spaces (splitArgs xs).1).length := by
  have eq : spaces (splitArgs xs).1 = (splitArgs xs).1 := by
    rw [← show (splitArgs (spaces xs)).1 = spaces (splitArgs xs).1 by rw [split_spaces],h.free]
  rw [eq]; exact Nat.le_of_lt used.shorter

private theorem readLevel (ops : Operators) (start : Unary s p stop xs)
    (ih : Recur p stop xs) (boundary : LevelStack level st)
    (bound : level ≤ 5) : Reads level s p stop st xs := by
  induction level generalizing xs s st with
  | zero =>
    intro m gas budget h init base lo finish k
    rw [item, Spec.Parser.level]
    apply start h init base lo finish
    intro col g ys v t used ctx out fuel
    exact k used ctx out (fun _ z => False.elim (Nat.not_lt_zero _ z)) fuel
  | succ n lower =>
    intro m gas budget h init base lo finish k
    rw [level_bind,present_bind]
    apply lower start ih boundary.lower (by omega) h init base lo
    intro col g ys v t used ctx out ready fuel
    refine fold ops (by omega : n < 5) boundary ?_ h.room base k used ctx out ready fuel
      (lengthBound h used)
    intro tail op left u prio s'
    exact lower (ih u) (fun sub => ih (u.trans sub)) (.pending (Nat.le_of_eq prio.symm)) (by omega)

theorem chain (ops : Operators) (start : Unary s p stop xs) (ih : Recur p stop xs)
    (boundary : OuterStack st) (h : Context s p stop st xs m) (init : Init m)
    (base : reserve p+240 ≤ budget) (lo : budget+cost xs ≤ gas)
    (finish : Finish) (k : Return s p stop st xs budget finish) :
    Sim (present s p (full s.work.vars (splitArgs xs).1) finish) (exec gas pc%L.unary m) := by
  rw [full, Spec.Parser.expression]
  apply readLevel (level := 5) ops start ih (.outer boundary) (by decide) h init base lo
  intro col g ys v t used ctx out ready fuel
  obtain ⟨j,rfl⟩ := splitGas g 50
  obtain ⟨g,u,spare,run,after,val⟩ := ops.exit ctx out ready boundary (gas := j)
  rw [run]
  exact k used after val (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
