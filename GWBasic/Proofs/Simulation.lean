import GWBasic.Core.Execution
import GWBasic.Proofs.Core.Program
import GWBasic.Proofs.Core.Observation

namespace GWBasic.Proofs

open GWBasic.Core

variable {S T : Type}

/-- A transition must make the same requests, resume in related states
after *every* reply, or close normally. A machine fault cannot match. -/
inductive Matches (R : S → T → Prop) : Cycle S → Cycle T → Prop where
  | next {s t} (rep : R s t) : Matches R (.pure (.next s)) (.pure (.next t))
  | close : Matches R (.pure (.done (.ok ()))) (.pure (.done (.ok ())))
  | request {α : Type} (op : Effect α) {k l} (rest : ∀ a, Matches R (k a) (l a)) :
      Matches R (.impure op k) (.impure op l)

/-- Exact equality at equal fuel, and complete matching observations
for independent fuel budgets. -/
structure Correspond (f g : Nat) (x y : Tree) : Prop where
  same : f = g → x = y
  prefixes : ∀ n, n ≤ f → n ≤ g →
    Complete (takeEvents n x) ∧ takeEvents n x = takeEvents n y

/-- Each observed request costs at most one unit of fuel, so depth n
is a sufficient threshold for both runs. -/
theorem agree_of_correspond {p q : Nat → Tree}
    (h : ∀ f g, Correspond f g (p f) (q g)) : Agree p q := by
  apply agree_iff_prefixes.mpr
  intro n
  exact ⟨n, n, fun f g bounds => (h f g).prefixes n bounds.1 bounds.2⟩

private theorem Correspond.request {f g : Nat} {α : Type} {k l : α → Tree}
    (op : Effect α) (h : ∀ a, Correspond f g (k a) (l a))
    (cost : Nat) (bound : cost ≤ 1) :
    Correspond (f + cost) (g + cost) (.impure op k) (.impure op l) := by
  constructor
  · intro eq
    exact congrArg (Freer.impure op) (funext fun a => (h a).same (by omega))
  · intro n hf hg
    cases n with
    | zero => exact ⟨True.intro, rfl⟩
    | succ n =>
      have branch := fun a => (h a).prefixes n (by omega) (by omega)
      exact ⟨fun a => (branch a).1, sameRequest op k l n (fun a => (branch a).2)⟩

theorem Matches.resume {R : S → T → Prop} {x : Cycle S} {y : Cycle T}
    {f g : Nat} {left : S → Execution} {right : T → Execution}
    (h : Matches R x y)
    (ih : ∀ s t, R s t → Correspond f g ((left s).run f) ((right t).run g)) :
    Correspond f g ((Core.resume left x).run f) ((Core.resume right y).run g) := by
  induction h with
  | next rep => exact ih _ _ rep
  | close =>
    constructor
    · intro; rfl
    · intro n _ _; cases n <;> exact ⟨True.intro, rfl⟩
  | request op _ rest => exact Correspond.request op rest 0 (by decide)

theorem loop_correspond {R : S → T → Prop} {left : S → Cycle S} {right : T → Cycle T}
    (simulation : ∀ s t, R s t → Matches R (left s) (right t))
    {s t} (rep : R s t) (f g : Nat) :
    Correspond f g ((loop left s).run f) ((loop right t).run g) := by
  induction f generalizing s t g with
  | zero =>
    constructor
    · rintro rfl; rfl
    · intro n hf _; cases Nat.eq_zero_of_le_zero hf; exact ⟨True.intro, rfl⟩
  | succ f ih =>
    cases g with
    | zero =>
      constructor
      · intro eq; contradiction
      · intro n _ hg; cases Nat.eq_zero_of_le_zero hg; exact ⟨True.intro, rfl⟩
    | succ g =>
      obtain ⟨a, unroll, recur⟩ := Program.run_fix_succ
        (fun self s => resume self (tick left s)) f
      obtain ⟨b, machine, again⟩ := Program.run_fix_succ
        (fun self t => resume self (tick right t)) g
      unfold loop
      rw [unroll, machine]
      have rest := (simulation s t rep).resume (left := a) (right := b) (f := f) (g := g)
        (fun u v h => by rw [recur, again]; exact ih h g)
      exact Correspond.request .step (fun _ => rest) 1 (by decide)

end GWBasic.Proofs
