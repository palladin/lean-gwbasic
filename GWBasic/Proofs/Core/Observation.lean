import GWBasic.Core.Observation

namespace GWBasic

variable {E : Type → Type} {α : Type}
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
