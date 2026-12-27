import GWBasic.Semantics.Program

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

variable {p q : Nat → Freer E (RunResult α)}

/-- Combine the two obligations under a common pair of fuel thresholds. -/
theorem agree_iff_prefixes : Agree p q ↔
    ∀ n : Nat, ∃ fp fq : Nat,
      ∀ f g : Nat, f ≥ fp ∧ g ≥ fq →
        Complete (takeEvents n (p f)) ∧
        takeEvents n (p f) = takeEvents n (q g) := by
  constructor
  · rintro ⟨heq, hp⟩ n
    obtain ⟨fp, fq, equal⟩ := heq n
    obtain ⟨fc, complete⟩ := hp n
    refine ⟨max fp fc, fq, ?_⟩
    rintro f g ⟨hf, hg⟩
    obtain ⟨hfp, hfc⟩ := Nat.max_le.mp hf
    exact ⟨complete f hfc, equal f g ⟨hfp, hg⟩⟩
  · intro h
    constructor
    · intro n
      obtain ⟨fp, fq, both⟩ := h n
      exact ⟨fp, fq, fun f g hfg => (both f g hfg).2⟩
    · intro n
      obtain ⟨fp, fq, both⟩ := h n
      exact ⟨fp, fun f hf => (both f fq ⟨hf, Nat.le_refl fq⟩).1⟩

theorem Equivalent.productive_right (heq : Equivalent p q) (hp : Productive p) :
    Productive q := by
  intro n
  obtain ⟨fp, fq, both⟩ := agree_iff_prefixes.mp ⟨heq, hp⟩ n
  refine ⟨fq, ?_⟩
  intro g hg
  obtain ⟨complete, eq⟩ := both fp g ⟨Nat.le_refl fp, hg⟩
  exact eq ▸ complete

theorem sameRequest {β : Type} (op : E β) (k l : β → Freer E (RunResult α))
    (n : Nat) (h : ∀ r, takeEvents n (k r) = takeEvents n (l r)) :
    takeEvents (n + 1) (.impure op k) = takeEvents (n + 1) (.impure op l) :=
  congrArg (Freer.impure op) (funext h)

end GWBasic
