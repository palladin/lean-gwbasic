import GWBasic.Core.Program

/-! Finite observations of effect trees, before a handler chooses any replies. -/

namespace GWBasic

variable {E : Type → Type} {α : Type}

inductive Leaf (α : Type) where
  | cut
  | timeout
  | done (value : α)
  deriving Repr, DecidableEq

/-- At depth zero the boundary hides everything, including an immediate return. -/
def takeEvents : Nat → Freer E (RunResult α) → Freer E (Leaf α)
  | 0, _ => .pure .cut
  | _ + 1, .pure .outOfFuel => .pure .timeout
  | _ + 1, .pure (.done x) => .pure (.done x)
  | n + 1, .impure op k => .impure op (fun r => takeEvents n (k r))

/-- Each path must reach the boundary or return successfully before running out of fuel. -/
def Complete : Freer E (Leaf α) → Prop
  | .pure .cut => True
  | .pure .timeout => False
  | .pure (.done _) => True
  | .impure _ k => ∀ r, Complete (k r)

/-- Each prefix eventually matches across independent budgets. Matching timeouts count. -/
def Equivalent (p q : Nat → Freer E (RunResult α)) : Prop :=
  ∀ n : Nat, ∃ fp fq : Nat,
    ∀ f g : Nat, f ≥ fp ∧ g ≥ fq →
      takeEvents n (p f) = takeEvents n (q g)

/-- For each depth, one fuel threshold suffices for every possible sequence of replies. -/
def Productive (p : Nat → Freer E (RunResult α)) : Prop :=
  ∀ n : Nat, ∃ fp : Nat,
    ∀ f : Nat, f ≥ fp → Complete (takeEvents n (p f))

/-- Matching prefixes are complete on both sides when they are complete on the left. -/
def Agree (p q : Nat → Freer E (RunResult α)) : Prop :=
  Equivalent p q ∧ Productive p

end GWBasic
