import GWBasic.Proofs.Interactive.Expression.Atom

/-! CLS and assignments require a complete expression. An extra token
is diagnosed after the operand's own warnings or fatal errors. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow.Expression

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword Expr Value Values NumericType Evaluation Diagnostic spaces)
open Spec.Parser (operand expression primary rejectAfter trailingError)
open Packed

variable {s : Spec.State} {p : Spec.Cursor} {m t : CPU.State} {gas stop n : Nat}
  {xs ys tail : Code} {v : Value} {x : Token} {rs : List XReg}

theorem reserve_le (p : Spec.Cursor) : 66000 ≤ reserve p := by
  unfold reserve; split <;> decide

theorem reachAfter (shape : Reach xs) (edge : Boundary xs tail) : Reach tail := by
  cases edge with
  | eol | comment => exact shape
  | colon => exact shape.tail.separators

abbrev Action := Nat → Value → Spec.Response

def deliver (s : Spec.State) (p : Spec.Cursor) (r : Evaluation Value) (action : Action) :=
  r.deliver s.column fun col out => match out with
    | .error d => Spec.report .terminal {s with column := col} p.line d
    | .ok v => action col v

def whole (s : Spec.State) (p : Spec.Cursor) (xs : Code) (action : Action) :=
  present s p (full s.work.vars xs) fun col v rest =>
    if rest.isEmpty then action col v else Spec.report .terminal {s with column := col} p.line .syntaxError

theorem whole_spec (s : Spec.State) (p : Spec.Cursor) (xs : Code) (action : Action) :
    whole s p xs action =
      match Spec.Parser.singleExpression xs with
      | .error d => Spec.report .terminal s p.line d
      | .ok e => deliver s p (e.eval s.work.vars) action := by
  have eq := congrArg (fun r => deliver s p r action) (single s.work.vars xs)
  dsimp only at eq
  generalize Spec.Parser.singleExpression xs = parsed at eq ⊢
  refine Eq.trans ?_ (Eq.trans eq.symm ?_)
  case refine_2 => cases parsed <;> rfl
  unfold whole present deliver
  rw [deliver_bind]
  congr 1
  funext col out
  cases out with
  | error => rfl
  | ok pair =>
    obtain ⟨v, rest⟩ := pair
    cases rest <;> rfl

structure EndTest (pc dst : Int64) : Prop where
  run : ∀ {xs m stop gas}, Cursor stop xs m → ∃ g t, gas ≤ g ∧
    exec (gas+7) pc m = exec g (if (splitArgs xs).1 = [] then dst else pc%L.syntax) t ∧
    Frame m t []

theorem singleCall {pc dst : Int64} (h : Status s p stop m) (cur : Cursor stop xs m)
    (shape : Reach xs) (free : spaces xs = xs) (test : EndTest pc dst)
    (lo : reserve p + 790000 ≤ gas) (action : Action)
    (finish : ∀ {col g ys v t}, Status {s with column := col} p stop t → Cursor stop ys t →
      Reach (splitArgs xs).2 → Boundary ys (splitArgs xs).2 → Holds t v → t.get .X2 = m.get .X2 →
      reserve p + 1000 ≤ g → Sim (action col v) (exec g dst t)) :
    Sim (whole s p (splitArgs xs).1 action) (exec gas pc%L.atom (m.put .X30 pc.toUInt64.toBitVec)) := by
  have limit := bound cur shape
  unfold whole
  apply atom h cur shape free pc (budget := reserve p + 1000) (by omega) (by omega)
  intro col g ys v t used status next source _ held dest fuel
  obtain ⟨j, rfl⟩ := splitGas g 7
  obtain ⟨l, a, low, run, fr⟩ := test.run (gas := j) next
  rw [run]
  dsimp only
  by_cases empty : (splitArgs ys).1 = []
  · rw [ite_eq_left empty, empty]
    have edge : Boundary ys (splitArgs xs).2 := by rw [← used.rest]; exact split_boundary_part empty
    exact finish (status.keep fr) (next.keep fr) (reachAfter source edge) edge (held.frame fr)
      ((fr.reg _ (by decide)).trans dest) (by omega)
  · rw [ite_eq_right empty, ite_eq_right (by simpa using empty)]
    exact diagnostic .syntaxError (status.keep fr) (by omega)

end GWBasic.Proofs.Interactive.Entry.Flow.Expression
