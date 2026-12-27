/-!
An effect tree describes requests and how to continue after each reply.
`Program` adds a shared budget for recursion, visible only when running the program.
-/

namespace GWBasic

variable {E : Type → Type} {α β ι : Type}

inductive Freer (E : Type → Type) (α : Type) : Type 1 where
  | pure (a : α)
  | impure {β : Type} (op : E β) (k : β → Freer E α)

namespace Freer

def bind (x : Freer E α) (f : α → Freer E β) : Freer E β :=
  match x with
  | .pure a => f a
  | .impure op k => .impure op (fun r => bind (k r) f)

instance : Monad (Freer E) where
  pure := .pure
  bind := bind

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

/-- What a completed step passes to `bind`. A successful step can leave zero fuel. -/
private inductive EvalResult (α : Type) where
  | done (value : α) (remainingFuel : Nat)
  | outOfFuel

/-- The outcome visible to callers of `Program.run`. -/
inductive RunResult (α : Type) where
  | done (value : α)
  | outOfFuel
  deriving Repr, DecidableEq

/-- A computation with a private fuel budget shared across function calls. -/
structure Program (E : Type → Type) (α : Type) where
  private mk ::
  private eval : Nat → Freer E (EvalResult α)

namespace Program

def bind (p : Program E α) (f : α → Program E β) : Program E β :=
  ⟨fun fuel => p.eval fuel >>= fun
    | .done value remainingFuel => (f value).eval remainingFuel
    | .outOfFuel => .pure .outOfFuel⟩

instance : Monad (Program E) where
  pure a := ⟨fun fuel => .pure (.done a fuel)⟩
  bind := bind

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

/-- Request one operation. Each reply continues with the same remaining budget. -/
def send (op : E α) : Program E α :=
  ⟨fun fuel => .impure op (fun a => .pure (.done a fuel))⟩

-- The structural bound limits nesting. The separate, threaded fuel also accounts
-- for earlier calls in the same body, so sibling calls cannot reuse their budget.
private def fixAux (body : (ι → Program E α) → ι → Program E α) :
    Nat → ι → Program E α
  | 0, _ => ⟨fun _ => .pure .outOfFuel⟩
  | depth + 1, i => ⟨fun
    | 0 => .pure .outOfFuel
    | fuel + 1 => (body (fixAux body depth) i).eval fuel⟩

/-- Each function entry costs one unit, including the initial call. -/
def fix (body : (ι → Program E α) → ι → Program E α) (i : ι) : Program E α :=
  ⟨fun fuel => (fixAux body fuel i).eval fuel⟩

/-- Supply the budget once, forgetting any unused fuel at the end. -/
def run (p : Program E α) (fuel : Nat) : Freer E (RunResult α) :=
  p.eval fuel >>= fun
    | .done value _ => .pure (.done value)
    | .outOfFuel => .pure .outOfFuel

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
      | .done a => pure (.done (f a))
      | .outOfFuel => pure .outOfFuel) := by
  change (bind p (pure ∘ f)).run _ = _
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
  | succ fuel ih => exact succ fuel (fixAux body fuel) ih i

end Program

end GWBasic
