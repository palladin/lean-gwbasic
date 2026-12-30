import GWBasic.Core.Display
import GWBasic.Spec.Commands
import GWBasic.AArch64.Console
import GWBasic.Proofs.Simulation

/-! A terminating file run can be certified directly against the Kraken
CPU. Keep every request observable. Fix the keyboard replies and supply
no breaks. A timeout, machine fault or unmatched request fails the test. -/

namespace GWBasic.Proofs.Script

open Core

structure Input where
  bytes : List UInt8
  pending : Bool := false

def Input.key (i : Input) : Key :=
  (i.bytes.head?.bind Terminal.key?).getD .eof

def Input.poll (i : Input) : Poll :=
  if !i.pending then .idle else
    match i.bytes with
    | [] => .closed
    | b :: _ => if b == 3 || b == 4 then .closed else .byte (if b == 10 then 13 else b)

def Input.consume (i : Input) : Input := ⟨i.bytes.tail, false⟩
def Input.afterPoll (i : Input) := if i.pending then i.consume else { i with pending := true }

variable {S T : Type}

/-- Retain the operation, fix its reply and thread the remaining input. -/
def play (i : Input) : Cycle S → Cycle (Input × S)
  | .pure (.next s) => .pure (.next (i, s))
  | .pure (.done r) => .pure (.done r)
  | .impure .readKey k => .impure .readKey fun _ => play i.consume (k i.key)
  | .impure .pollKey k => .impure .pollKey fun _ => play i.afterPoll (k i.poll)
  | .impure .checkBreak k => .impure .checkBreak fun _ => play i (k false)
  | .impure op k => .impure op fun a => play i (k a)

def driver (i : Input) (d : Batch.Driver S) : Batch.Driver (Input × S) where
  initial := (i, d.initial)
  submit p row := (p.1, d.submit p.2 row)
  step p := play p.1 (d.step p.2)

def check (next : Input → S → T → Bool) (i : Input) : Cycle S → Cycle T → Bool
  | .pure (.next s), .pure (.next t) => next i s t
  | .pure (.done (.ok ())), .pure (.done (.ok ())) => true
  | .impure .readKey k, .impure .readKey l => check next i.consume (k i.key) (l i.key)
  | .impure .pollKey k, .impure .pollKey l => check next i.afterPoll (k i.poll) (l i.poll)
  | .impure .checkBreak k, .impure .checkBreak l => check next i (k false) (l false)
  | .impure .step k, .impure .step l => check next i (k ()) (l ())
  | .impure .clearScreen k, .impure .clearScreen l => check next i (k ()) (l ())
  | .impure (.writeByte b) k, .impure (.writeByte c) l =>
    b == c && check next i (k ()) (l ())
  | .impure (.notice b) k, .impure (.notice c) l =>
    b == c && check next i (k ()) (l ())
  | _, _ => false

private def Rel (next : Input → S → T → Bool) (s : Input × S) (t : Input × T) : Prop :=
  s.1 = t.1 ∧ next s.1 s.2 t.2 = true

private theorem check_sound {next : Input → S → T → Bool} {i : Input}
    {x : Cycle S} {y : Cycle T} (h : check next i x y = true) :
    Matches (Rel next) (play i x) (play i y) := by
  induction x generalizing y i with
  | pure a =>
    cases a with
    | next s =>
      cases y with
      | pure b => cases b with
        | next t => exact .next ⟨rfl, h⟩
        | done => contradiction
      | impure => contradiction
    | done a =>
      cases a with
      | error => cases y <;> contradiction
      | ok =>
        cases y with
        | pure b => cases b with
          | done r => cases r with
            | ok => exact .close
            | error => contradiction
          | next => contradiction
        | impure => contradiction
  | impure op k ih =>
    cases y with
    | pure => cases op <;> contradiction
    | impure other l =>
      cases op <;> cases other <;> try contradiction
      all_goals try exact .request _ fun _ => ih _ h
      all_goals
        rename_i b c
        change (b == c && check next i (k ()) (l ())) = true at h
        rw [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨rfl, rest⟩ := h
        exact .request _ fun _ => ih _ rest

section
variable (left : Batch.Driver S) (right : Batch.Driver T)

def checkRun : Nat → Input → S → T → Bool
  | 0, _, _, _ => false
  | n+1, i, s, t => check (checkRun n) i (left.step s) (right.step t)

def checkLoad (n : Nat) : Batch.Rows → Input → S → T → Bool
  | [], i, s, t =>
    let cmd := "RUN".toUTF8.data.toList
    check (checkRun left right n) i (left.step (left.submit s cmd)) (right.step (right.submit t cmd))
  | row :: rest, i, s, t =>
    check (checkLoad n rest) i (left.step (left.submit s row)) (right.step (right.submit t row))

private def Related (s : Input × S) (t : Input × T) : Prop :=
  ∃ n, Rel (checkRun left right n) s t

private theorem simulation (i : Input) (s : Input × S) (t : Input × T)
    (h : Related left right s t) :
    Matches (Related left right) ((driver i left).step s) ((driver i right).step t) := by
  obtain ⟨j, s⟩ := s
  obtain ⟨k, t⟩ := t
  obtain ⟨n, eq, pass⟩ := h
  change j = k at eq
  subst k
  cases n with
  | zero => contradiction
  | succ n =>
    change check (checkRun left right n) j (left.step s) (right.step t) = true at pass
    have m := check_sound pass
    change Matches (Related left right) (play j (left.step s)) (play j (right.step t))
    generalize play j (left.step s) = x, play j (right.step t) = y at *
    induction m with
    | next r => exact .next ⟨n, r⟩
    | close => exact .close
    | request op _ ih => exact .request op ih

theorem load_sound (i : Input) {n : Nat} {rows : Batch.Rows} {j : Input} {s t}
    (pass : checkLoad left right n rows j s t = true) (f g : Nat) :
    Correspond f g ((Batch.load (driver i left) rows (j, s)).run f)
      ((Batch.load (driver i right) rows (j, t)).run g) := by
  induction rows generalizing j s t with
  | nil =>
    rw [checkLoad] at pass
    rw [Batch.load, Batch.load]
    exact Matches.resume (check_sound pass) fun _ _ h =>
      loop_correspond (simulation left right i) ⟨n, h⟩ f g
  | cons row rest ih =>
    rw [checkLoad] at pass
    rw [Batch.load, Batch.load]
    apply Matches.resume (check_sound pass)
    rintro ⟨a, s⟩ ⟨b, t⟩ ⟨eq, h⟩
    change a = b at eq
    subst b
    exact ih h
end

def verify (rows : Batch.Rows) (i : Input) (n : Nat) : Bool :=
  checkLoad Spec.Session.fileDriver AArch64.Console.batch n rows i {} AArch64.Console.initial

/-- All observation depths and independent fuel budgets, for a given
file and input stream. The search bound is absent from the conclusion. -/
theorem file_correct {rows : Batch.Rows} {i : Input} {n : Nat}
    (pass : verify rows i n = true) :
    Agree (Batch.run (driver i Spec.Session.fileDriver) rows).run
          (Batch.run (driver i AArch64.Console.batch) rows).run :=
  agree_of_correspond (load_sound Spec.Session.fileDriver AArch64.Console.batch i pass)

end GWBasic.Proofs.Script
