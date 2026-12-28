import GWBasic
import Tests.Basic
import Tests.Interpreter
import Tests.Kraken
import Tests.Native
import Tests.Parser
import Tests.PCBasic
import Tests.Representation
import Tests.Session
import Tests.Tokenizer
import Tests.Validation

open GWBasic

private inductive Probe : Type → Type where
  | mark : Probe Unit
  | choose : Probe Bool

-- A successful return can use the very last unit of fuel.
private def once : Nat → Program Probe Nat := Program.fix fun _ x => pure x

example (x : Nat) : (once x).run 0 = .pure .outOfFuel := by rfl
example (x : Nat) : (once x).run 1 = .pure (.done x) := by rfl

-- The second child can only spend what remains after the first child.
private def siblings : Bool → Program Probe Unit :=
  Program.fix fun self parent => do
    if parent then
      self false
      self false
    else
      Program.send .mark

example : (siblings true).run 2 = .impure .mark (fun _ => .pure .outOfFuel) := by rfl
example : (siblings true).run 3 =
    .impure .mark (fun _ => .impure .mark (fun _ => .pure (.done ()))) := by rfl

-- The observer retains both replies. Only one branch needs a function entry.
private def branch : Program Probe Nat := do
  if ← Program.send Probe.choose then once 1 else pure 0

example : takeEvents 1 (branch.run 0) = .impure .choose (fun _ => .pure .cut) := by rfl
example : takeEvents 2 (branch.run 0) =
    .impure .choose (fun b => if b then .pure .timeout else .pure (.done 0)) := by
  exact congrArg (Freer.impure Probe.choose) (funext fun b => by cases b <;> rfl)

private theorem branch_incomplete : ¬ Complete (takeEvents 2 (branch.run 0)) := fun h => h true
example : Complete (takeEvents 2 (branch.run 1)) := by
  intro b
  cases b <;> exact True.intro

-- The same replies can be handled without spending fuel on a function call.
private def directBranch : Program Probe Nat := do
  let b ← Program.send Probe.choose
  pure (if b then 1 else 0)

private theorem branch_equivalent : Equivalent branch.run directBranch.run := by
  intro n
  refine ⟨1, 0, ?_⟩
  intro f g h
  cases f with
  | zero => exact (Nat.not_succ_le_zero 0 h.1).elim
  | succ f =>
    cases n with
    | zero => rfl
    | succ n =>
      apply sameRequest
      intro b
      cases b <;> rfl

private theorem branch_productive : Productive branch.run := by
  intro n
  refine ⟨1, ?_⟩
  intro f hf
  cases f with
  | zero => exact (Nat.not_succ_le_zero 0 hf).elim
  | succ f =>
    cases n with
    | zero => exact True.intro
    | succ n =>
      intro b
      cases b <;> cases n <;> exact True.intro

example : Agree branch.run directBranch.run := ⟨branch_equivalent, branch_productive⟩
example : Productive directBranch.run := branch_equivalent.productive_right branch_productive

-- Identical timeouts on one reply still fail the completeness requirement.
example : ¬ Agree (fun _ => branch.run 0) (fun _ => branch.run 0) := by
  intro h
  obtain ⟨fp, complete⟩ := h.2 2
  exact branch_incomplete (complete fp (Nat.le_refl fp))

-- A zero-length prefix hides different return values. Depth one exposes them.
example : ¬ Equivalent (pure 0 : Program Probe Nat).run (pure 1 : Program Probe Nat).run := by
  intro h
  obtain ⟨fp, fq, equal⟩ := h 1
  have eq := equal fp fq ⟨Nat.le_refl _, Nat.le_refl _⟩
  cases eq

-- A silent loop consumes every finite budget before producing its first event.
private def silent : Program Probe Unit := Program.fix (fun self x => self x) ()

private theorem silent_timeout (fuel : Nat) : silent.run fuel = .pure .outOfFuel := by
  induction fuel with
  | zero => rfl
  | succ _ ih => exact ih

example : Equivalent silent.run silent.run := by
  intro n
  refine ⟨0, 0, ?_⟩
  intro f g _
  rw [silent_timeout f, silent_timeout g]

example : ¬ Productive silent.run := by
  intro h
  obtain ⟨fp, complete⟩ := h 1
  have hc := complete fp (Nat.le_refl fp)
  rw [silent_timeout] at hc
  exact hc
