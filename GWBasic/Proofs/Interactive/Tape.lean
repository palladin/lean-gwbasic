import GWBasic.Proofs.Interactive.Trim

/-! The scanner reads from page zero and packs tokens starting at
61440. A command starts at the base. An answer leaves a prefix of
1800 bytes intact. Up to 255 nine-byte tokens and one terminator
fit in the remaining 2296 bytes. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

namespace Scan

def mode (target : Bool) : Word := if target then 1 else 0


/-- The scanner preserves a range of memory below its output.
A submitted command needs the stack's empty flag. While reading an
answer we also protect the suspended statement and live frames. -/
structure Environment where
  work : Spec.Workspace
  direct : Word
  start : Nat
  saved : List UInt8
  low : start + saved.length ≤ 61440

def command (w : Spec.Workspace) : Environment := ⟨w,0,877,[0],by decide⟩

structure Base (w : Environment) (n : Nat) (s : CPU.State) : Prop where
  stored : Stored w.work s
  limit : s.get .X11 = .ofNat 64 (1024 + Spec.used w.work.lines)
  direct : s.get .X24 = w.direct
  column : s.get .X13 = 0
  number : s.get .X7 = .ofNat 64 n
  protectedBytes : bytesAt s w.start w.saved
  /-- 65533 is the return convention for VAL. Keyboard and INPUT
  submissions always store their literals on the token tape. -/
  notVal : BitVec.ofNat 64 n ≠ 65533#64

theorem Base.keep {w n} {s t : CPU.State} (h : Base w n s) (mem : t.mem = s.mem)
    (keep : ∀ r ∈ [XReg.X9,.X11,.X24,.X13,.X7], t.get r = s.get r) : Base w n t := by
  have limit := (keep .X11 (by decide)).trans h.limit
  exact ⟨transfer h.stored mem (keep _ (by decide)) limit,limit,
    (keep _ (by decide)).trans h.direct,(keep _ (by decide)).trans h.column,
    (keep _ (by decide)).trans h.number,h.protectedBytes.same mem, h.notVal⟩

theorem notVal {w line reserved minimum} (sc : Scanner w line reserved minimum) :
    BitVec.ofNat 64 (sc.number.getD 65535) ≠ 65533#64 := by
  cases eq : sc.number with
  | none => decide
  | some n =>
    have bound := sc.bound n eq
    change BitVec.ofNat 64 n ≠ 65533#64
    intro h
    have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat] at this
    change n % 2^64 = 65533 at this
    omega

theorem Base.ofCommand {w n s} (h : Context w n s) (valid : BitVec.ofNat 64 n ≠ 65533#64) :
    Base (command w) n s :=
  ⟨h.stored,h.limit,h.direct,h.column,h.number,h.empty,valid⟩

/-- Only the unread suffix is live. X2 and X3 advance independently. -/
structure Tape (w : Environment) (n i : Nat) (xs out : List UInt8)
    (target : Bool) (s : CPU.State) : Prop extends Base w n s where
  legal : LineOK xs
  bound : i + xs.length ≤ capacity
  space : out.length + 9 * xs.length ≤ 4095
  input : bytesAt s i (xs ++ [0])
  staged : bytesAt s 61440 out
  source : s.get .X2 = .ofNat 64 i
  dest : s.get .X3 = .ofNat 64 (61440 + out.length)
  flag : s.get .X12 = mode target

variable {w : Environment} {n i : Nat} {xs out : List UInt8} {b : UInt8}
  {target : Bool} {s t : CPU.State}

theorem Tape.keep (h : Tape w n i xs out target s) (mem : t.mem = s.mem)
    (keep : ∀ r ∈ [XReg.X9, .X11, .X24, .X13, .X7, .X2, .X3, .X12], t.get r = s.get r) :
    Tape w n i xs out target t := by
  have limit := (keep .X11 (by decide)).trans h.limit
  exact ⟨⟨transfer h.stored mem (keep _ (by decide)) limit, limit,
    (keep _ (by decide)).trans h.direct, (keep _ (by decide)).trans h.column,
    (keep _ (by decide)).trans h.number,h.protectedBytes.same mem, h.notVal⟩,
    h.legal, h.bound, h.space, h.input.same mem, h.staged.same mem,
    (keep _ (by decide)).trans h.source, (keep _ (by decide)).trans h.dest,
    (keep _ (by decide)).trans h.flag⟩

theorem Tape.put (h : Tape w n i xs out target s) (r : XReg) (value : Word)
    (free : r ∉ [XReg.X9, .X11, .X24, .X13, .X7, .X2, .X3, .X12] := by decide) :
    Tape w n i xs out target (s.put r value) := by
  refine h.keep rfl ?_
  intro q hq
  rw [get_put, ite_eq_right (show r ≠ q from fun eq => free (eq.symm ▸ hq))]

theorem Tape.cmp (h : Tape w n i xs out target s) (r : XReg) (v : Word) :
    Tape w n i xs out target (compared s r v) := h.keep rfl (fun _ _ => rfl)

theorem Tape.setMode (h : Tape w n i xs out target s) (new : Bool) :
    Tape w n i xs out new (s.put .X12 (mode new)) := by
  have limit : (s.put .X12 (mode new)).get .X11 = .ofNat 64 (1024 + Spec.used w.work.lines) := by
    simp [get_put, h.limit]
  refine ⟨⟨transfer h.stored rfl ?_ limit, limit, ?_, ?_, ?_, h.protectedBytes.same rfl, h.notVal⟩, h.legal, h.bound,
    h.space, h.input, h.staged, ?_, ?_, ?_⟩
  all_goals simp [get_put, h.source, h.dest, h.direct, h.column, h.number]

theorem Tape.here (h : Tape w n i xs out target s) :
    mask (.ofNat 64 i) = .ofNat 64 i ∧ s.read (.ofNat 64 i) = xs.headD 0 := by
  have bound := h.bound
  unfold capacity at bound
  refine ⟨small_mask (by omega), ?_⟩
  have input := h.input
  cases xs with
  | nil => exact (bytesAt.cons.mp input).1
  | cons _ _ => exact (bytesAt.cons.mp input).1

theorem Tape.room (h : Tape w n i xs out target s) :
    61440 + out.length < 65536 := by
  have := h.space
  omega

def push (s : CPU.State) (i : Nat) (out : List UInt8) (v : UInt8) :=
  let p := BitVec.ofNat 64 (61440 + out.length)
  (((s.put .X27 p).write p v).put .X2 (.ofNat 64 (i + 1))).put .X3
    (.ofNat 64 (61440 + out.length + 1))

theorem Tape.push (h : Tape w n i (b :: xs) out target s) (v : UInt8) :
    Tape w n (i + 1) xs (out ++ [v]) target (Scan.push s i out v) := by
  have len := h.bound
  have space := h.space
  simp only [List.length_cons, capacity] at len space
  have room := h.room
  have input : bytesAt s (i + 1) (xs ++ [0]) := (bytesAt.cons.mp h.input).2
  have stored := h.stored.scratch room (.inr (by omega)) v
  have limit : (Scan.push s i out v).get .X11 = .ofNat 64 (1024 + Spec.used w.work.lines) := by
    simp [Scan.push, get_put, get_write, h.limit]
  refine ⟨⟨transfer stored rfl ?_ limit, limit, ?_, ?_, ?_,
    (h.protectedBytes.write (b := v) (Nat.le_trans w.low (by decide)) room (.inr (by have := w.low; omega))).same rfl, h.notVal⟩,
    ⟨by unfold capacity; omega, fun c hc => h.legal.printable c (List.mem_cons_of_mem _ hc)⟩,
    by unfold capacity; omega, by simp only [List.length_append, List.length_singleton]; omega,
    input.write (by simp; omega) room (.inr (by simp; omega)), h.staged.push room v, ?_, ?_, ?_⟩
  all_goals simp [Scan.push, get_put, get_write, h.direct, h.column, h.number, h.flag, Nat.add_assoc]

/-- Every input accepted by the line reader starts the scanner in plain
mode on exactly the sequence used by the source tokenizer. -/
theorem begin_scan {w : Spec.Workspace} {line} (sc : Scanner w line) (ok : LineOK line) :
    ∃ (xs : List UInt8) (i : Nat) (t : CPU.State) (g : Nat),
      Reader.chars xs = Spec.Tokenizer.trim (Reader.chars sc.text) ∧
      Tape (command w) (sc.number.getD 65535) i xs [] false t ∧ Trim.budget ≤ g ∧
      sc.run = exec g pc%L.scan t := by
  obtain ⟨xs, i, t, g, src, ok', work, bound, input,
    x2, x3, x12, enough, run⟩ := Trim.prepare sc ok
  have := ok'.bound
  exact ⟨xs, i, t, g, src, ⟨Base.ofCommand work (notVal sc), ok', bound,
    by unfold capacity at this; simp; omega, input, bytesAt.nil, x2, x3, x12⟩, enough, run⟩

end Scan
end GWBasic.Proofs.Interactive.Entry
