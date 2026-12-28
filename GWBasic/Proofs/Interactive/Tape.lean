import GWBasic.Proofs.Interactive.Trim

/-! The scanner reads from page zero and packs tokens starting at
61440. Each consumed character can contribute up to nine bytes. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

namespace Scan

def mode (target : Bool) : Word := if target then 1 else 0

/-- Only the unread suffix is live. X2 and X3 advance independently. -/
structure Tape (w : Spec.Workspace) (n i : Nat) (xs out : List UInt8)
    (target : Bool) (s : CPU.State) : Prop extends Context w n s where
  legal : LineOK xs
  bound : i + xs.length ≤ capacity
  space : out.length + 9 * xs.length ≤ 9 * capacity
  input : bytesAt s i (xs ++ [0])
  staged : bytesAt s 61440 out
  source : s.get .X2 = .ofNat 64 i
  dest : s.get .X3 = .ofNat 64 (61440 + out.length)
  flag : s.get .X12 = mode target

variable {w : Spec.Workspace} {n i : Nat} {xs out : List UInt8} {b : UInt8}
  {target : Bool} {s t : CPU.State}

theorem Tape.keep (h : Tape w n i xs out target s) (mem : t.mem = s.mem)
    (keep : ∀ r ∈ [XReg.X9, .X11, .X24, .X13, .X7, .X2, .X3, .X12], t.get r = s.get r) :
    Tape w n i xs out target t := by
  have limit := (keep .X11 (by decide)).trans h.limit
  exact ⟨⟨transfer h.stored mem (keep _ (by decide)) limit, limit,
    (keep _ (by decide)).trans h.direct, (keep _ (by decide)).trans h.column,
    (keep _ (by decide)).trans h.number⟩,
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
  have limit : (s.put .X12 (mode new)).get .X11 = .ofNat 64 (1024 + Spec.used w.lines) := by
    simp [get_put, h.limit]
  refine ⟨⟨transfer h.stored rfl ?_ limit, limit, ?_, ?_, ?_⟩, h.legal, h.bound,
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
  unfold capacity at this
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
  have limit : (Scan.push s i out v).get .X11 = .ofNat 64 (1024 + Spec.used w.lines) := by
    simp [Scan.push, get_put, get_write, h.limit]
  refine ⟨⟨transfer stored rfl ?_ limit, limit, ?_, ?_, ?_⟩,
    ⟨by unfold capacity; omega, fun c hc => h.legal.printable c (List.mem_cons_of_mem _ hc)⟩,
    by unfold capacity; omega, by simp only [List.length_append, List.length_singleton, capacity]; omega,
    input.write (by simp; omega) room (.inr (by simp; omega)), h.staged.push room v, ?_, ?_, ?_⟩
  all_goals simp [Scan.push, get_put, get_write, h.direct, h.column, h.number, h.flag, Nat.add_assoc]

/-- Every input accepted by the line reader starts the scanner in plain
mode on exactly the sequence used by the source tokenizer. -/
theorem begin_scan {line} (sc : Scanner w line) (ok : LineOK line) :
    ∃ (xs : List UInt8) (i : Nat) (t : CPU.State) (g : Nat),
      Reader.chars xs = Spec.Tokenizer.trim (Reader.chars sc.text) ∧
      Tape w (sc.number.getD 65535) i xs [] false t ∧ Trim.budget ≤ g ∧
      sc.run = exec g pc%L.scan t := by
  obtain ⟨xs, i, t, g, src, ok', work, limit, direct, column, num, bound, input,
    x2, x3, x12, enough, run⟩ := Trim.prepare sc ok
  have := ok'.bound
  exact ⟨xs, i, t, g, src, ⟨⟨work, limit, direct, column, num⟩, ok', bound,
    by simp; omega, input, bytesAt.nil, x2, x3, x12⟩, enough, run⟩

end Scan
end GWBasic.Proofs.Interactive.Entry
