import GWBasic.Proofs.Text.Frontier
import GWBasic.Proofs.Interactive.Storage

namespace GWBasic.Proofs.Text

open Core Interactive Spec.Keyboard
open Kraken.AArch64 (MachineState)
open AArch64.Keyboard (Represents)

variable {S T : Type}

theorem Reaches.map {x : Cycle S} {s : S} (f : S → T) (path : Reaches x s) :
    Reaches (mapNext f x) (f s) := by
  induction path with
  | next => exact .next
  | reply a _ ih => exact .reply a ih

private theorem Reaches.output {x : Cycle S} {s} (bytes : List UInt8) (path : Reaches x s) :
    Reaches (Core.output bytes x) s := by
  induction bytes with
  | nil => exact path
  | cons _ _ ih => exact .reply () ih

private theorem Reaches.drop_output {x : Cycle S} {s} (bytes : List UInt8)
    (path : Reaches (Core.output bytes x) s) : Reaches x s := by
  induction bytes with
  | nil => exact path
  | cons b bs ih =>
    change Reaches (.impure (.writeByte b) (fun _ => Core.output bs x)) s at path
    cases path with
    | reply _ rest => exact ih rest

private theorem preserves {s u : State} (ok : LineOK s.line)
    (path : Reaches (cycle s) u) : LineOK u.line := by
  rcases s with ⟨phase, line⟩
  change LineOK line at ok
  cases phase with
  | startup =>
    rw [cycle, clear] at path
    cases path with
    | reply _ rest =>
      have p := (rest.drop_output banner).drop_output [79, 107, 13, 10]
      cases p
      exact LineOK.empty
  | ready => rw [cycle] at path; cases path
  | editing =>
    rw [cycle] at path
    cases path with
    | reply a rest =>
      cases a with
      | eof => rw [edit] at rest; cases rest
      | enter =>
        rw [edit] at rest
        cases rest.drop_output [13, 10]
        exact ok
      | backspace =>
        rw [edit] at rest
        split at rest
        · cases rest; exact ok
        · cases rest.drop_output [8, 32, 8]; exact ok.erase
      | text b printable =>
        rw [edit] at rest
        split at rest
        · rename_i room
          cases rest.drop_output [b]
          exact ok.append room printable
        · cases rest.drop_output [7]; exact ok

private theorem map_match {A B : Type} {P : A → B → Prop} {R : S → T → Prop}
    (l : A → S) (r : B → T) {x : Cycle A} {y : Cycle B} (m : Matches P x y)
    (post : ∀ a b, Reaches x a → P a b → R (l a) (r b)) :
    Matches R (mapNext l x) (mapNext r y) := by
  induction m with
  | next p => exact .next (post _ _ .next p)
  | close => exact .close
  | request op _ ih =>
    exact .request op fun a => ih a fun _ _ path => post _ _ (.reply a path)

variable (left : S → Cycle S) (right : T → Cycle T)
  (l : State → S) (r : MachineState → T)

structure Editor where
  spec : ∀ s, s.phase ≠ Phase.ready → left (l s) = mapNext l (cycle s)
  machine : ∀ s t, Represents s t → s.phase ≠ Phase.ready →
    right (r t) = mapNext r (AArch64.Keyboard.cycle t)

variable {left right l r}

private inductive Editing (l : State → S) (r : MachineState → T) : S → T → Prop where
  | pair {s t} (ok : LineOK s.line) (rep : Represents s t) : Editing l r (l s) (r t)

variable (editor : Editor left right l r)
include editor

theorem editor_step {R : S → T → Prop} {s t} (ok : LineOK s.line)
    (rep : Represents s t) (active : s.phase ≠ .ready)
    (post : ∀ u v, LineOK u.line → Represents u v → R (l u) (r v)) :
    Matches R (left (l s)) (right (r t)) := by
  rw [editor.spec _ active, editor.machine _ _ rep active]
  exact map_match l r (AArch64.Keyboard.cycle_spec _ _ rep)
    (fun _ _ path h => post _ _ (preserves ok path) h)

private theorem match_editor {s t} (ok : LineOK s.line)
    (rep : Represents s t) (active : s.phase ≠ .ready) :
    Matches (Editing l r) (left (l s)) (right (r t)) :=
  editor_step editor ok rep active (fun _ _ => .pair)

private def AtLine (left : S → Cycle S) (right : T → Cycle T) (l : State → S)
    (r : MachineState → T) (s : State) : Prop :=
  ∃ t, Represents s t ∧ Agree (loop left (l s)).run (loop right (r t)).run

private theorem advance_editor (inj : Function.Injective l)
    {s u} (ok : LineOK s.line) (active : s.phase ≠ .ready)
    (path : Reaches (cycle s) u) (same : AtLine left right l r s) : AtLine left right l r u := by
  obtain ⟨t, rep, agreement⟩ := same
  have p := path.map l
  rw [← editor.spec _ active] at p
  obtain ⟨v, pair, agreed⟩ := follow_cycle (match_editor editor ok rep active) agreement p
  generalize he : l u = w at pair
  cases pair with
  | pair _ h =>
    obtain rfl := inj he
    exact ⟨_, h, agreed⟩

private theorem type_line (inj : Function.Injective l)
    (start : AtLine left right l r ⟨.editing, []⟩) (line : List UInt8) (ok : LineOK line) :
    AtLine left right l r ⟨.editing, line⟩ := by
  obtain ⟨rev, rfl⟩ : ∃ rev : List UInt8, line = rev.reverse :=
    ⟨line.reverse, (List.reverse_reverse _).symm⟩
  induction rev with
  | nil => exact start
  | cons b rev ih =>
    rw [List.reverse_cons] at ok ⊢
    generalize rev.reverse = line at *
    have len := ok.bound
    simp only [List.length_append, List.length_cons, List.length_nil] at len
    have prev : LineOK line := ⟨by omega, fun c hc => ok.printable c (by simp [hc])⟩
    refine advance_editor editor inj (s := ⟨.editing, line⟩) prev (by decide : Phase.editing ≠ Phase.ready) ?_ (ih prev)
    apply Reaches.reply (.text b (ok.printable _ (by simp)))
    rw [edit, ite_eq_left (show line.length < capacity by omega)]
    exact .output _ .next

/-- An unrestricted session from boot agrees exactly when it agrees after
each possible first submission. Every printable line within the editor
limit is reachable. The reverse implication covers arbitrary backspaces,
overflow bells, immediate EOF, and editing forever without pressing Enter. -/
theorem editor_iff (inj : Function.Injective l)
    (P : List UInt8 → Prop)
    (ready : ∀ line t, Represents ⟨.ready, line⟩ t →
      (Agree (loop left (l ⟨.ready, line⟩)).run (loop right (r t)).run ↔ P line)) :
    Agree (loop left (l boot)).run (loop right (r AArch64.Keyboard.initial)).run ↔
      ∀ line, LineOK line → P line := by
  constructor
  · intro h line ok
    have start : AtLine left right l r boot := ⟨_, AArch64.Keyboard.initial_represents, h⟩
    have empty : AtLine left right l r ⟨.editing, []⟩ :=
      advance_editor editor inj (s := boot) LineOK.empty (by decide)
        (.reply () (.output banner (.output [79, 107, 13, 10] .next))) start
    have typed := type_line editor inj empty line ok
    obtain ⟨t, rep, agreement⟩ := advance_editor editor inj
      (s := ⟨.editing, line⟩) (u := ⟨.ready, line⟩) ok (by exact nofun)
      (.reply Key.enter (.output [13,10] .next)) typed
    exact (ready line t rep).mp agreement
  · intro all
    apply agree_up_to (R := Editing l r) (.pair LineOK.empty AArch64.Keyboard.initial_represents)
    rintro _ _ ⟨ok, rep⟩
    rename_i s t
    by_cases h : s.phase = .ready
    · left
      rcases s with ⟨phase, line⟩
      change phase = Phase.ready at h
      subst phase
      exact (ready _ _ rep).mpr (all _ ok)
    · exact .inr (match_editor editor ok rep h)

end GWBasic.Proofs.Text
