import GWBasic.Spec.Batch
import GWBasic.Proofs.AArch64.Batch

/-! A successful check certifies a particular BASIC listing. Compare whole
effect trees between statement boundaries, including both answers to each
interrupt poll. Reaching the search bound without closing a cycle fails. -/

namespace GWBasic.Proofs.Validation

open GWBasic.Core

variable {S T : Type}

/-- Complete domain of the keyboard request, including every printable byte. -/
private def allKeys (p : Key → Bool) : Bool :=
  p .eof && p .enter && p .backspace &&
    (List.range 127).all fun n =>
      let b := UInt8.ofNat n
      if h : 32 ≤ b.toNat ∧ b.toNat ≤ 126 then p (.text b h) else true

private theorem allKeys_sound {p : Key → Bool} (h : allKeys p = true) (key : Key) :
    p key = true := by
  simp only [allKeys, Bool.and_eq_true, List.all_eq_true] at h
  cases key with
  | eof => exact h.1.1.1
  | enter => exact h.1.1.2
  | backspace => exact h.1.2
  | text b print =>
    have hb := h.2 b.toNat (List.mem_range.mpr (by omega))
    simpa [print] using hb

/-- A poll has two control replies as well as every possible byte.
In particular, EOF, no key, and a NUL byte are different replies. -/
private def allPolls (p : Poll → Bool) : Bool :=
  p .idle && p .closed && (List.range 256).all fun n => p (.byte n.toUInt8)

private theorem allPolls_sound {p : Poll → Bool} (h : allPolls p = true) (r : Poll) :
    p r = true := by
  simp only [allPolls, Bool.and_eq_true, List.all_eq_true] at h
  cases r with
  | idle => exact h.1.1
  | closed => exact h.1.2
  | byte b => simpa using h.2 b.toNat (List.mem_range.mpr b.toNat_lt)

/-- Compare the operation and every possible reply. A fault cannot match. -/
def checkCycle (next : S → T → Bool) : Cycle S → Cycle T → Bool
  | .pure (.next s), .pure (.next t) => next s t
  | .pure (.done (.ok ())), .pure (.done (.ok ())) => true
  | .impure .readKey k, .impure .readKey l => allKeys fun a => checkCycle next (k a) (l a)
  | .impure .pollKey k, .impure .pollKey l => allPolls fun a => checkCycle next (k a) (l a)
  | .impure .step k, .impure .step l => checkCycle next (k ()) (l ())
  | .impure .clearScreen k, .impure .clearScreen l => checkCycle next (k ()) (l ())
  | .impure (.writeByte b) k, .impure (.writeByte c) l =>
    b == c && checkCycle next (k ()) (l ())
  | .impure (.notice b) k, .impure (.notice c) l =>
    b == c && checkCycle next (k ()) (l ())
  | .impure (.saveText p s) k, .impure (.saveText q t) l =>
    p == q && s == t && checkCycle next (k true) (l true) && checkCycle next (k false) (l false)
  -- A LOAD can return any text. There is no finite enumeration of those replies.
  | .impure .checkBreak k, .impure .checkBreak l =>
    checkCycle next (k true) (l true) && checkCycle next (k false) (l false)
  | _, _ => false

theorem checkCycle_sound {next : S → T → Bool} {R : S → T → Prop}
    (valid : ∀ s t, next s t = true → R s t)
    {x : Cycle S} {y : Cycle T} (pass : checkCycle next x y = true) :
    Matches R x y := by
  induction x generalizing y with
  | pure a =>
    cases a with
    | next s =>
      cases y with
      | pure b => cases b with
        | next t => exact .next (valid _ _ pass)
        | done => contradiction
      | impure => contradiction
    | done a =>
      cases a with
      | error => cases y <;> contradiction
      | ok =>
        cases y with
        | pure b =>
          cases b with
          | done b => cases b with
            | ok => exact .close
            | error => contradiction
          | next => contradiction
        | impure => contradiction
  | impure op k ih =>
    cases y with
    | pure => cases op <;> contradiction
    | impure other l =>
      cases op <;> cases other <;> try contradiction
      · exact .request _ fun _ => ih _ pass
      · apply Matches.request
        exact fun a => ih _ (allKeys_sound (p := fun b => checkCycle next (k b) (l b)) pass a)
      · change (checkCycle next (k true) (l true) && checkCycle next (k false) (l false)) = true at pass
        rw [Bool.and_eq_true] at pass
        exact .request _ fun b => by
          cases b
          · exact ih _ pass.2
          · exact ih _ pass.1
      · rename_i b c
        change (b == c && checkCycle next (k ()) (l ())) = true at pass
        rw [Bool.and_eq_true, beq_iff_eq] at pass
        obtain ⟨rfl, h⟩ := pass
        exact .request _ fun _ => ih _ h
      · exact .request _ fun _ => ih _ pass
      · rename_i b c
        change (b == c && checkCycle next (k ()) (l ())) = true at pass
        rw [Bool.and_eq_true, beq_iff_eq] at pass
        obtain ⟨rfl, h⟩ := pass
        exact .request _ fun _ => ih _ h
      · apply Matches.request
        exact fun a => ih _ (allPolls_sound (p := fun b => checkCycle next (k b) (l b)) pass a)

      · rename_i p s q t
        change (p == q && s == t && checkCycle next (k true) (l true) &&
          checkCycle next (k false) (l false)) = true at pass
        simp only [Bool.and_eq_true, beq_iff_eq] at pass
        obtain ⟨⟨⟨rfl, rfl⟩, yes⟩, no⟩ := pass
        exact .request _ fun b => by
          cases b
          · exact ih _ no
          · exact ih _ yes

/- A repeated pair closes a loop. The comparison uses full states,
including the source workspace and all registers and memory in the model. -/
section
variable [DecidableEq S] [DecidableEq T] (left : S → Cycle S) (right : T → Cycle T)

def checkRun (seen : List (S × T)) : Nat → S → T → Bool
  | 0, s, t => decide ((s, t) ∈ seen)
  | n + 1, s, t =>
    if (s, t) ∈ seen then true
    else checkCycle (checkRun ((s, t) :: seen) n) (left s) (right t)

/-- Every hypothesis on the search path must itself have passed the
one-cycle comparison. No unverified starting pairs are admitted. -/
private inductive Valid : List (S × T) → Prop where
  | nil : Valid []
  | cons {seen s t n} (prev : Valid seen)
      (pass : checkCycle (checkRun left right ((s, t) :: seen) n) (left s) (right t) = true) :
      Valid ((s, t) :: seen)

private def Related (s : S) (t : T) : Prop :=
  ∃ seen, Valid left right seen ∧ (s, t) ∈ seen

private theorem related {seen n} (ok : Valid left right seen) (s t)
    (pass : checkRun left right seen n s t = true) : Related left right s t := by
  by_cases mem : (s, t) ∈ seen
  · exact ⟨_, ok, mem⟩
  cases n with
  | zero => simp [checkRun, mem] at pass
  | succ n =>
    rw [checkRun, ite_eq_right mem] at pass
    exact ⟨_, .cons ok pass, List.mem_cons_self⟩

private theorem simulation (s t) (h : Related left right s t) :
    Matches (Related left right) (left s) (right t) := by
  obtain ⟨seen, ok, mem⟩ := h
  induction ok with
  | nil => contradiction
  | cons prev pass ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · cases eq
      exact checkCycle_sound (related left right (.cons prev pass)) pass
    · exact ih tail

theorem checkRun_sound {n s t} (pass : checkRun left right [] n s t = true) (f g : Nat) :
    Correspond f g ((loop left s).run f) ((loop right t).run g) :=
  loop_correspond (simulation left right) (related left right .nil s t pass) f g
end

deriving instance DecidableEq for Spec.Session.State
deriving instance DecidableEq for AArch64.CPU.State
deriving instance DecidableEq for AArch64.Model.State

open Batch (Rows)

section
variable [DecidableEq S] [DecidableEq T] (left : Batch.Driver S) (right : Batch.Driver T)

/-- Submit edits and RUN using the same driver protocol as Batch.load. -/
def checkLoad (limit : Nat) : Rows → S → T → Bool
  | [], s, t =>
    let cmd := "RUN".toUTF8.data.toList
    checkCycle (checkRun left.step right.step [] limit)
      (left.step (left.submit s cmd)) (right.step (right.submit t cmd))
  | row :: rest, s, t =>
    checkCycle (checkLoad limit rest)
      (left.step (left.submit s row)) (right.step (right.submit t row))

theorem load_sound {limit : Nat} {rows : Rows} {s t}
    (pass : checkLoad left right limit rows s t = true) (f g : Nat) :
    Correspond f g ((Batch.load left rows s).run f) ((Batch.load right rows t).run g) := by
  induction rows generalizing s t with
  | nil =>
    rw [checkLoad] at pass
    rw [Batch.load, Batch.load]
    exact Matches.resume (checkCycle_sound (fun _ _ h => h) pass)
      (fun _ _ h => checkRun_sound _ _ h f g)
  | cons row rest ih =>
    rw [checkLoad] at pass
    rw [Batch.load, Batch.load]
    exact Matches.resume (checkCycle_sound (fun _ _ h => h) pass) (fun _ _ h => ih h)

end

def checkFile (rows : Rows) (limit : Nat) :=
  checkLoad Spec.batch AArch64.Model.batch limit rows Spec.batch.initial AArch64.Model.batch.initial

theorem file_correspond {rows : Rows} {limit : Nat} (pass : checkFile rows limit = true)
    (f g : Nat) :
    Correspond f g ((Batch.run Spec.batch rows).run f) ((Batch.run AArch64.Model.batch rows).run g) :=
  load_sound Spec.batch AArch64.Model.batch pass f g

end GWBasic.Proofs.Validation
