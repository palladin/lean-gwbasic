import GWBasic.Proofs.Interactive.Tests

/-! Finite decision trees in the quotation. The compared value in X1
may be adjusted by subtraction. A second unchanged register supplies
the context, such as the base of an integer literal. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

inductive Decision where
  | stop (pc : Int64)
  | sub (pc : Int64) (rhs : Word) (next : Decision)
  | test (pc : Int64) (other : Bool) (op : Test.Op) (rhs : Word)
      (yes no : Decision)

namespace Decision

def pc : Decision → Int64
  | .stop a | .sub a .. | .test a .. => a

def cost : Decision → Nat
  | .stop _ => 0
  | .sub _ _ next => next.cost + 1
  | .test _ _ _ _ yes no => max yes.cost no.cost + 2

def eval (d : Decision) (x y : Word) : Int64 × Word :=
  match d with
  | .stop a => (a, x)
  | .sub _ k next => next.eval (x - k) y
  | .test _ second op rhs yes no =>
    if (Test.Case.mk op rhs yes.pc).holds (if second then y else x)
    then yes.eval x y else no.eval x y

inductive Valid {α : Type _} (go : Nat → Int64 → CPU.State → α) : Decision → Prop where
  | stop {a} : Valid go (.stop a)
  | sub {a rhs next}
      (step : ∀ gas s, go (gas + 1) a s =
        go gas next.pc (s.put .X1 (s.get .X1 - rhs)))
      (tail : Valid go next) : Valid go (.sub a rhs next)
  | test {a other op rhs yes no}
      (step : ∀ gas s, let r := if other then XReg.X8 else .X1
                       let c := Test.Case.mk op rhs yes.pc
                       go (gas + 2) a s =
                         go gas (if c.holds (s.get r) then yes.pc else no.pc) (compared s r rhs))
      (left : Valid go yes) (right : Valid go no) : Valid go (.test a other op rhs yes no)

def Result {α : Type _} (go : Nat → Int64 → CPU.State → α) (s : CPU.State) (floor : Nat) (run : α) (out : Int64 × Word) : Prop :=
  ∃ (g : Nat) (t : CPU.State), floor ≤ g ∧ t.mem = s.mem ∧
    (∀ r : XReg, r ≠ .X1 → t.get r = s.get r) ∧ t.get .X1 = out.2 ∧ run = go g out.1 t

theorem Valid.run {α : Type _} {go : Nat → Int64 → CPU.State → α} {d : Decision}
    (ok : Valid go d) (s : CPU.State) (gas floor : Nat)
    (room : floor + d.cost ≤ gas) :
    Result go s floor (go gas d.pc s) (d.eval (s.get .X1) (s.get .X8)) := by
  induction ok generalizing gas s with
  | stop => exact ⟨gas, s, room, rfl, fun _ _ => rfl, rfl, rfl⟩
  | @sub a rhs next step _ ih =>
    rw [cost] at room
    obtain ⟨k, rfl⟩ := splitGas gas 1
    rw [pc, step, eval]
    obtain ⟨g, t, enough, mem, kept, value, run⟩ :=
      ih (s.put .X1 (s.get .X1 - rhs)) k (by omega)
    simp only [get_put, ite_true, ite_eq_right (show XReg.X1 ≠ .X8 by decide)] at value run
    exact ⟨g, t, enough, mem, fun r ne => (kept r ne).trans
      (by rw [get_put, ite_eq_right (Ne.symm ne)]), value, run⟩
  | @test a other op rhs yes no step _ _ left right =>
    rw [cost] at room
    obtain ⟨k, rfl⟩ := splitGas gas 2
    dsimp only at step
    rw [pc, step, eval, show s.get (if other then .X8 else .X1) =
      (if other then s.get .X8 else s.get .X1) by cases other <;> rfl]
    let t := compared s (if other then .X8 else .X1) rhs
    by_cases cond : (Test.Case.mk op rhs yes.pc).holds
        (if other then s.get .X8 else s.get .X1) = true
    · rw [ite_eq_left cond, ite_eq_left cond]
      exact left t k (by omega)
    · rw [ite_eq_right cond, ite_eq_right cond]
      exact right t k (by omega)

end Decision
end GWBasic.Proofs.Interactive.Entry
