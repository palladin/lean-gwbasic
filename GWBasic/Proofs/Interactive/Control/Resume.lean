import GWBasic.Proofs.Interactive.Lexical.Capacity
import GWBasic.Proofs.Interactive.Control.Cursor
import GWBasic.Proofs.Interactive.Control.Report

/-! The three possible continuations at a terminal poll. Both answers
to each poll are related. A break resumes at byte offset 4 and retains
the origin of the statement or listing that requested the poll. -/

namespace GWBasic.Proofs.Interactive.Entry.Flow

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Line)
open Store (start)

/-- X10 remains the start of the active record. A jump to the same
line reuses it. The direct buffer has no following records. -/
inductive Place (w : Spec.Workspace) (m : CPU.State) (stop : Nat) :
    Option Nat → List Line → Prop where
  | direct (high : 61440 ≤ stop) : Place w m stop none []
  | stored {pre l post} (split : w.lines = pre ++ l :: post)
      (base : m.get .X10 = .ofNat 64 (start pre)) (endPtr : start pre + (record l).length = stop + 1) :
      Place w m stop (some l.number) post

/-- The state shared by all handlers for one statement. -/
structure Status (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (m : CPU.State)
    (reservedSlots : Nat := 0) : Prop where
  active : Active s p.line m reservedSlots
  place : Place s.work m stop p.line p.following
  source : Reach p.body

/-- At entry X4 still points to the first non-space token. -/
structure Point (s : Spec.State) (p : Spec.Cursor) (stop : Nat) (m : CPU.State) : Prop
    extends Status s p stop m where
  cursor : Cursor stop (Spec.spaces p.body) m

/-- LIST has selected a nonempty interval. X8 holds its inclusive upper bound. -/
structure Row (s : Spec.State) (loc : Option Nat) (lines : List Line) (m : CPU.State) : Prop where
  active : Active s loc m
  interval : ∃ pre l post last, s.work.lines = pre ++ l :: post ∧
    l.number ≤ last ∧ last ≤ 65529 ∧ lines = l :: post.takeWhile (·.number ≤ last) ∧
    m.get .X10 = .ofNat 64 (start pre) ∧ m.get .X5 = .ofNat 64 l.number ∧ m.get .X8 = .ofNat 64 last

inductive Suspended : Spec.State → Capture → CPU.State → Prop where
  | statement {s p stop m} (point : Point s p stop m) (pending : s.pending = .statement p)
      (pc : m.pc = pc%L.nextStatement_4) : Suspended s none m
  | listing {s loc lines m} (row : Row s loc lines m) (pending : s.pending = .listing loc lines)
      (pc : m.pc = pc%L.writeLine) : Suspended s none m
  | interrupted {s loc m} (active : Active s loc m) (pending : s.pending = .interrupted loc)
      (pc : m.pc = pc%L.Linterrupt) : Suspended s none m

/-- A pending INPUT preserves the original statement for retries and
the first variable for both passes over the answer. Only the flag at
876 changes between validation and handing control to the editor. -/
def SavedInput (s : Spec.State) (req : Spec.Request) (holds : CPU.State → Prop) : Prop :=
  ∃ (old : Spec.State) (a : CPU.State) (stop row : Nat) (xs ys : Code),
    s = {old with column := 0, pending := .answer req} ∧
    Active old req.resume.line a ∧
    Stack.Origin old.work.lines stop req.resume.line req.resume.following row ∧
    Buffer stop (.keyword .input :: xs) a ∧ Reach (.keyword .input :: xs) ∧
    bytesAt a 890 (Stack.savedBytes (address stop (.keyword .input :: xs)) row
      (req.resume.line.getD 0)) ∧
    Spec.inputRequest (Spec.Parser.splitStatement.split false false (Spec.spaces xs)).1
      req.resume = some req ∧
    (Spec.Parser.splitStatement.split false false (Spec.spaces xs)).2 = req.resume.body ∧
    Buffer stop ys a ∧ Reach ys ∧
    bytesAt a 896 (Stack.word (address stop ys)) ∧
    Spec.targets (Spec.Parser.splitStatement.split false false ys).1 = some req.names ∧
    (Spec.Parser.splitStatement.split false false ys).2 = req.resume.body ∧
    holds a

def Waiting (s : Spec.State) (req : Spec.Request) (m : CPU.State) : Prop :=
  SavedInput s req fun a =>
    m.mem = (a.write 876 1).mem ∧ m.get .X9 = a.get .X9 ∧ m.get .X11 = a.get .X11

abbrev Paused : Running := ⟨Suspended, Waiting⟩
abbrev Sim := Match Paused

variable {s : Spec.State} {loc : Option Nat} {m t : CPU.State} {p : Spec.Cursor} {stop : Nat}
  {w v : Spec.Workspace} {lines : List Line} {rs : List XReg}

theorem Place.keep (h : Place w m stop loc lines) (base : t.get .X10 = m.get .X10)
    (same : v.lines = w.lines) : Place v t stop loc lines := by
  cases h with
  | direct high => exact .direct high
  | stored split pos endPtr => exact .stored (same.trans split) (base.trans pos) endPtr

theorem Status.keep {d} (h : Status s p stop m d) (fr : Frame m t rs)
    (keep : ∀ q ∈ live ++ [.X10], q ∉ rs := by decide) : Status s p stop t d :=
  ⟨h.active.keep fr (fun q hq => keep q (List.mem_append_left _ hq)),
    h.place.keep (fr.reg _ (keep _ (by decide))) rfl, h.source⟩

theorem Status.col {col : Nat} (h : Status s p stop m) (fr : Frame m t rs)
    (bound : col ≤ 80) (value : t.get .X13 = .ofNat 64 col)
    (keep : ∀ q ∈ stateRegs ++ [.X10], q ∉ rs := by decide) :
    Status {s with column := col} p stop t :=
  ⟨h.active.col fr bound value (fun q hq => keep q (List.mem_append_left _ hq)),
    h.place.keep (fr.reg _ (keep _ (by decide))) rfl, h.source⟩

theorem Point.keep (h : Point s p stop m) (fr : Frame m t rs)
    (keep : ∀ q ∈ (live ++ [.X10]) ++ [.X1, .X4], q ∉ rs := by decide) : Point s p stop t :=
  ⟨h.toStatus.keep fr (fun q hq => keep q (List.mem_append_left _ hq)),
    h.cursor.keep fr (keep _ (by decide)) (keep _ (by decide))⟩

theorem Point.pending (h : Point s p stop m) (pending : Spec.Pending) :
    Point {s with pending} p stop m := ⟨⟨h.active.pending _, h.place, h.source⟩, h.cursor⟩

verify_pc L.nextStatement_4

/-- Stored statements start with a fresh slice. Direct statements share
their first slice with the scanner. -/
def extra (p : Spec.Cursor) := if p.line.isSome then 800000 else 0

def Dispatch : Prop := ∀ {s p stop gas m}, Point s p stop m → Scan.remaining + extra p ≤ gas →
  Sim (Spec.execute .terminal s p) (exec gas pc%L.statement m)

def WriteRow : Prop := ∀ {s loc lines m}, Row s loc lines m → s.pending = .listing loc lines →
  Sim (Spec.step .terminal s) (exec slice pc%L.writeLine m)

theorem direct (run : Dispatch) {w line xs gas m} (valid : Store.Valid w) (source : Source xs)
    (enough : Scan.remaining ≤ gas) (ready : Scan.Ready w 65535 (packed xs) m) :
    Matches (Related Paused) (process w line (.direct xs)) (exec gas pc%L.statement m) := by
  let s : Spec.State := { work := w, pending := .submit line }
  have active : Active s none m :=
    ⟨valid, ready.stored, by rw [Store.start, Store.records, program_size]; exact ready.limit,
      by exact Nat.zero_le _, ready.column, ready.direct, .empty ready.empty, by simp⟩
  have size : size xs ≤ 2295 := ready.size
  have short : Flow.size xs ≤ 1275 :=
    Nat.le_trans (packedWeight xs) (Nat.mul_le_mul_left 5 (sourceWeight source))
  have buf := Buffer.atStart (Store.source_ok source) size (by decide : 1024 ≤ 61440) (by omega) ready.buffer (.inr rfl)
  have cursor : Cursor (61440+Flow.size xs) (Spec.spaces xs) m := by
    refine ⟨buf.spaces, ?_, ?_⟩
    · rw [← buf.spaceAddress, address, Nat.add_sub_cancel]
      exact ready.cursor
    · have eq := ready.first
      rw [space_bytes buf.ok] at eq
      exact eq
  have point : Point s ⟨none, xs, []⟩ _ m := ⟨⟨active, .direct (by omega), .first source⟩, cursor⟩
  refine run point ?_
  rw [show extra ⟨none, xs, []⟩ = 0 from rfl, Nat.add_zero]
  exact enough

theorem resumePaused (run : Dispatch) (list : WriteRow) {s c m} (h : Suspended s c m) :
    Matches (Related Paused) (Spec.Session.execute s) (Model.execute c m) := by
  cases h with
  | interrupted active pending pc => exact interrupted active pending pc
  | statement point pending pc =>
    have machine : Model.execute none m = exec slice pc%L.nextStatement_4 m := by
      unfold exec segment Model.execute Model.executeWith
      rw [show located pc%L.nextStatement_4 m = m by unfold located; rw [← pc]]
    rw [Spec.Session.execute, Spec.Session.executeWith, Spec.step, pending, machine, show slice = (slice-1)+1 from rfl, more (step%L.nextStatement_4 _)]
    refine run point ?_
    unfold extra
    split <;> decide
  | listing row pending pc =>
    have machine : Model.execute none m = exec slice pc%L.writeLine m := by
      unfold exec segment Model.execute Model.executeWith
      rw [show located pc%L.writeLine m = m by unfold located; rw [← pc]]
    rw [machine]
    exact list row pending

end GWBasic.Proofs.Interactive.Entry.Flow
