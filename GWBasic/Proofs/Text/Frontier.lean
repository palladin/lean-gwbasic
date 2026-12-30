import GWBasic.Proofs.Stability
import GWBasic.Proofs.Simulation

/-! A matched cycle may stop at a pair of states where agreement is
already known. Conversely, agreement survives following any common reply. -/

namespace GWBasic.Proofs.Text

open Core

variable {S T : Type}

/-- A successful exit from a cycle along a finite path of device replies. -/
inductive Reaches : Cycle S → S → Prop where
  | next {s} : Reaches (.pure (.next s)) s
  | reply {α : Type} {op : Effect α} {k : α → Cycle S} {s}
      (a : α) (rest : Reaches (k a) s) : Reaches (.impure op k) s

private theorem resume_congr {f : Nat} {a b : S → Execution}
    (eq : ∀ s, (a s).run f = (b s).run f) (x : Cycle S) :
    (resume a x).run f = (resume b x).run f := by
  induction x with
  | pure r => cases r with
    | next => exact eq _
    | done => rfl
  | impure op _ ih => exact congrArg (Freer.impure op) (funext ih)

theorem loop_succ (step : S → Cycle S) (s : S) (f : Nat) :
    (loop step s).run (f+1) =
      .impure .step (fun _ => (resume (loop step) (step s)).run f) := by
  obtain ⟨self, unroll, again⟩ :=
    Program.run_fix_succ (fun self s => resume self (tick step s)) f
  unfold loop
  rw [unroll]
  exact congrArg (Freer.impure Effect.step) (funext fun _ => resume_congr again (step s))

private theorem reply_eq {α : Type} {op : Effect α} {a b : α → Tree} {n}
    (h : takeEvents (n+1) (.impure op a) = takeEvents (n+1) (.impure op b)) (r : α) :
    takeEvents n (a r) = takeEvents n (b r) := by
  rw [takeEvents, takeEvents] at h
  exact congrFun (eq_of_heq (Freer.impure.inj h).2.2) r

variable (left : S → Cycle S) (right : T → Cycle T)

def Same (a b : Execution) : Prop :=
  ∀ n f, n ≤ f → takeEvents n (a.run f) = takeEvents n (b.run f)

theorem agree_iff_same (s t) :
    Agree (loop left s).run (loop right t).run ↔ Same (loop left s) (loop right t) := by
  rw [loop_agree_iff]
  exact ⟨fun h n f hf => (loop_stable left s n f n hf (Nat.le_refl _)).trans
    ((h n).trans (loop_stable right t n n f (Nat.le_refl _) hf)), fun h n => h n n (Nat.le_refl _)⟩

theorem agree_iff_resume (s t) :
    Agree (loop left s).run (loop right t).run ↔
    Same (resume (loop left) (left s)) (resume (loop right) (right t)) := by
  rw [agree_iff_same]
  constructor
  · intro h n f hf
    have eq := h (n+1) (f+1) (Nat.succ_le_succ hf)
    rw [loop_succ, loop_succ] at eq
    exact reply_eq eq ()
  · intro h n f hf
    cases n with
    | zero => rfl
    | succ n =>
      cases f with
      | zero => omega
      | succ f =>
        rw [loop_succ, loop_succ]
        exact sameRequest .step _ _ _ (fun _ => h n f (by omega))

variable {left right} {R : S → T → Prop}

/-- At any reachable pair of boundaries there is still agreement for
all future keys, interrupts and polls. -/
theorem follow_cycle {s t u} (h : Matches R (left s) (right t))
    (same : Agree (loop left s).run (loop right t).run) (path : Reaches (left s) u) :
    ∃ v, R u v ∧ Agree (loop left u).run (loop right v).run := by
  have eq := (agree_iff_resume left right s t).mp same
  generalize left s = x, right t = y at h path eq
  induction h with
  | next rel =>
    cases path
    exact ⟨_, rel, (agree_iff_same ..).mpr eq⟩
  | close => cases path
  | @request α op k l _ ih =>
    cases path with
    | reply a p =>
      apply ih a p
      intro n f hf
      have h := eq (n+1) (f+1) (Nat.succ_le_succ hf)
      exact (resume_stable (fun s d => loop_stable left s d f (f+1)) (k a) n hf (by omega : n ≤ f+1)).trans
        ((reply_eq (n := n) (op := op) h a).trans
          (resume_stable (fun t d => loop_stable right t d (f+1) f) (l a) n (by omega : n ≤ f+1) hf))

theorem resume_prefix {x : Cycle S} {y : Cycle T}
    (m : Matches R x y) (f : Nat)
    (ih : ∀ s t, R s t → ∀ n, n ≤ f →
      takeEvents n ((loop left s).run f) = takeEvents n ((loop right t).run f))
    (n : Nat) (hf : n ≤ f) :
    takeEvents n ((resume (loop left) x).run f) =
    takeEvents n ((resume (loop right) y).run f) := by
  induction m generalizing n with
  | next r => exact ih _ _ r n hf
  | close => rfl
  | request op _ rest =>
    cases n with
    | zero => rfl
    | succ n => exact sameRequest op _ _ n (fun a => rest a n (by omega))

theorem agree_up_to {s t} (start : R s t)
    (progress : ∀ a b, R a b → Agree (loop left a).run (loop right b).run ∨
      Matches R (left a) (right b)) :
    Agree (loop left s).run (loop right t).run := by
  rw [agree_iff_same]
  intro n f
  induction f generalizing s t n with
  | zero =>
    intro h
    cases Nat.eq_zero_of_le_zero h
    rfl
  | succ f ih =>
    intro h
    rcases progress _ _ start with done | matched
    · exact (agree_iff_same ..).mp done n _ h
    cases n with
    | zero => rfl
    | succ n =>
      rw [loop_succ, loop_succ]
      exact sameRequest .step _ _ n (fun _ =>
        resume_prefix matched f (fun _ _ r k => ih r k) n (by omega))

end GWBasic.Proofs.Text
