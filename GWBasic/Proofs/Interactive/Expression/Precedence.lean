import GWBasic.Proofs.Interactive.Expression.Restore
import GWBasic.Proofs.Interactive.Expression.Sums

/-! Local contracts for the operator dispatcher. The stack below the
current term cannot reduce while a tighter operator is still pending. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Spec (Code Value Op spaces)
open Spec.Parser (operator?)
open Packed

inductive LevelStack (n : Nat) : Stack → Prop
  | outer {st} (boundary : OuterStack st) : LevelStack n st
  | pending {st : Stack} {v op} (prio : n ≤ rank op) : LevelStack n (st.save v op)

theorem LevelStack.lower {n st} (h : LevelStack (n+1) st) : LevelStack n st := by
  cases h with
  | outer b => exact .outer b
  | pending prio => exact .pending (by omega)

/-- The operand parser has consumed all operators tighter than level n. -/
def TermReady (n : Nat) (xs : Code) :=
  ∀ i, i < n → operator? (i+1) (splitArgs xs).1 = none

theorem TermReady.next {n xs} (h : TermReady n xs)
    (endLevel : operator? (n+1) (splitArgs xs).1 = none) : TermReady (n+1) xs := by
  intro i hi
  by_cases eq : i = n
  · subst i; exact endLevel
  exact h i (by omega)

/-- A successful push can consume one or two symbols, including any
spaces between comparison signs. It leaves the right operand unread. -/
def Push : Prop := ∀ {s p stop st xs m gas budget v n op tail},
  Context s p stop st xs m → Holds m v → TermReady n xs → LevelStack (n+1) st →
  n < 5 → operator? (n+1) (splitArgs xs).1 = some (op,tail) →
  st.ops.length + 6 + 6*weight xs ≤ 6*capacity → budget + cost xs + 300 ≤ gas →
  rank op = n ∧ tail.length < (splitArgs xs).1.length ∧
  ∃ g t ys, Consumed xs ys ∧ (splitArgs ys).1 = spaces tail ∧
    exec gas pc%L.atomReady m = exec g pc%L.unary t ∧
    Context s p stop (st.save v op) ys t ∧ Init t ∧ budget + 2200 + cost ys ≤ g

def Reduce : Prop := ∀ {s p stop st xs m gas budget left right op},
  Context s p stop (st.save left op) xs m → Holds m right → TermReady (rank op) xs →
  reserve p + 240 ≤ budget → budget + cost xs + 2500 ≤ gas →
  ∀ (rest : Value → Result) (finish : Finish),
    (∀ {g col t v}, Context {s with column := col} p stop st xs t → Holds t v →
      budget + cost xs + 300 ≤ g →
      Sim (present {s with column := col} p (rest v) finish) (exec g pc%L.atomReady t)) →
    Sim (present s p ((Spec.applyOp op left right).bind rest) finish) (exec gas pc%L.atomReady m)

def FinishGroup : Prop := ∀ {s p stop st xs m gas v},
  Context s p stop st xs m → Holds m v → TermReady 5 xs → OuterStack st →
  ∃ g t, gas ≤ g ∧ exec (gas+50) pc%L.atomReady m = exec g pc%L.popOperator t ∧
    Context s p stop st xs t ∧ Holds t v

structure Operators : Prop where
  push : Push
  reduce : Reduce
  exit : FinishGroup

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
