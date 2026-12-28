module

/-!
An effect tree describes requests and how to continue after each reply.
`Program` adds a shared budget for recursion, visible only when running the program.
-/

public section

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

def pure (a : α) : Program E α :=
  ⟨fun fuel => .pure (.done a fuel)⟩

instance : Monad (Program E) where
  pure := pure
  bind := bind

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

end Program
end GWBasic
