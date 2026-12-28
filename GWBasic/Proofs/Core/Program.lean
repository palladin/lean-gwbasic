module
public import GWBasic.Core.Program
import all GWBasic.Core.Program

public section

/-! The monad laws and unfolding lemmas use the private fuel representation.
Only this proof module needs access to it. -/

namespace GWBasic

variable {E : Type → Type} {α β ι : Type}

namespace Freer

instance : LawfulMonad (Freer E) := by
  refine LawfulMonad.mk' _ ?_ ?_ ?_
  · intro α x
    induction x with
    | pure => rfl
    | impure op k ih => exact congrArg (Freer.impure op) (funext ih)
  · intros; rfl
  · intro α β γ x f g
    induction x with
    | pure => rfl
    | impure op k ih => exact congrArg (Freer.impure op) (funext ih)

end Freer

namespace Program

private theorem ext {p q : Program E α} (h : ∀ fuel, p.eval fuel = q.eval fuel) : p = q :=
  congrArg Program.mk (funext h)

instance : LawfulMonad (Program E) := by
  refine LawfulMonad.mk' _ ?_ ?_ ?_
  · intro α p
    apply ext
    intro fuel
    refine Eq.trans ?_ (bind_pure (p.eval fuel))
    apply bind_congr
    intro x
    cases x <;> rfl
  · intros; rfl
  · intro α β γ p f g
    apply ext
    intro fuel
    change ((bind (bind p f) g).eval fuel) = (bind p (fun a => bind (f a) g)).eval fuel
    simp only [bind, bind_assoc]
    apply bind_congr
    intro x
    cases x <;> rfl

/-- Unfold a call at a positive budget. The recursive continuation is
interchangeable with `fix body` when run at exactly the remaining budget. -/
theorem run_fix_succ (body : (ι → Program E α) → ι → Program E α) (fuel : Nat) :
    ∃ self : ι → Program E α,
      (∀ i, (fix body i).run (fuel + 1) = (body self i).run fuel) ∧
      (∀ i, (self i).run fuel = (fix body i).run fuel) :=
  ⟨fixAux body fuel, fun _ => rfl, fun _ => rfl⟩

/-- Mapping changes only a successful return, preserving requests and exhaustion. -/
theorem run_map (f : α → β) (p : Program E α) (fuel : Nat) :
    (f <$> p).run fuel = (p.run fuel >>= fun
      | .done a => .pure (.done (f a))
      | .outOfFuel => .pure .outOfFuel) := by
  change (bind p (Program.pure ∘ f)).run _ = _
  simp only [run, bind, bind_assoc]
  apply bind_congr
  intro x
  cases x <;> rfl

/-- Prove a property of a recursive run without exposing the private depth bound.
The body can use the induction hypothesis for calls with the remaining budget. -/
theorem run_fix_induction (body : (ι → Program E α) → ι → Program E α)
    (P : Nat → ι → Freer E (RunResult α) → Prop)
    (zero : ∀ i, P 0 i (.pure .outOfFuel))
    (succ : ∀ (fuel : Nat) (self : ι → Program E α),
      (∀ i, P fuel i ((self i).run fuel)) →
      ∀ i, P (fuel + 1) i ((body self i).run fuel))
    (fuel : Nat) (i : ι) : P fuel i ((fix body i).run fuel) := by
  induction fuel generalizing i with
  | zero => exact zero i
  | succ fuel ih =>
    obtain ⟨self, unroll, recur⟩ := run_fix_succ body fuel
    rw [unroll]
    exact succ fuel self (fun j => by rw [recur]; exact ih j) i

end Program
end GWBasic
