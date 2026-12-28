import GWBasic.Proofs.Interactive.Decimal.Stage

/-! Composition for one digit from literalDigit to literalSpaces. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Spec.Workspace} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

def stable : List XReg := [.X9, .X11, .X24, .X13, .X7, .X2, .X3, .X12]

theorem tape_frame {rs : List XReg} (h : Tape w n i xs out target s) (fr : Frame s t rs)
    (keep : ∀ r ∈ stable, r ∉ rs := by decide) : Tape w n i xs out target t :=
  h.keep fr.mem fun r hr => fr.reg r (keep r hr)

theorem advance_frame {rs : List XReg} (h : Tape w n i xs out target (advance s))
    (fr : Frame s t rs) (keep : ∀ r ∈ stable, r ∉ rs := by decide) :
    Tape w n i xs out target (advance t) := by
  refine h.keep fr.mem ?_
  intro r hr
  simp only [advance, get_put, fr.reg _ (keep r hr), fr.reg _ (keep .X2 (by decide))]

theorem Registers.keep (h : Registers i out p ds s) (pos : i ≤ j)
    (same : ∀ r ∈ [.X23, .X5, .X6, .X8, .X17, .X21], t.get r = s.get r) :
    Registers j out p ds t := by
  refine ⟨(same _ (by decide)).trans h.start, (same _ (by decide)).trans h.digits,
    (same _ (by decide)).trans h.zeros, (same _ (by decide)).trans h.point, ?_,
    Nat.le_trans h.size pos⟩
  rw [same _ (by decide), same _ (by decide)]
  exact h.value

theorem Registers.cmp (h : Registers i out p ds s) (r v) :
    Registers i out p ds (compared s r v) := h.keep (Nat.le_refl _) (fun _ _ => rfl)

structure Pending (i : Nat) (out : List UInt8) (p : Part) (ds : List UInt8)
    (b : UInt8) (s : CPU.State) : Prop where
  start : s.get .X23 = .ofNat 64 (61440 + out.length)
  digits : s.get .X5 = .ofNat 64 (count p (ds ++ [b]))
  zeros : s.get .X6 = .ofNat 64 (count p (ds ++ [b]) - significant p (ds ++ [b]))
  point : s.get .X8 = .ofNat 64 (places p (ds ++ [b]))
  value : Coefficient (s.get .X17) (s.get .X21) (coefficient (chars (raw p ds)))
  size : (raw p ds).length ≤ i
  byte : s.get .X1 = CPU.widen b

theorem prepare (h : Tape w n i (b :: xs) (out ++ stage p ds) target s)
    (regs : Registers i out p ds s) (val : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+15) pc%L.literalDigit s = exec g pc%L.accumulateDigit t ∧
      Tape w n (i+1) xs (out ++ stage p (ds ++ [b])) target (advance t) ∧
      Pending i out p ds b t := by
  have bound := h.bound
  unfold capacity at bound
  have small : i ≤ 255 := by omega
  execute_pc L.literalDigit .. L.literalDigit_4
  cases p with
  | none =>
    have zero : s.get .X8 = 0 := regs.point
    rw [ite_eq_right (by simp [compared_eq, zero])]
    obtain ⟨g, t, enough, run, next, kept⟩ :=
      whole_stage (h.cmp .X8 0) (regs.cmp .X8 0) val (gas+5)
    obtain ⟨k, rfl⟩ := splitGas g 5
    have same : ∀ r ∈ tracked, t.get r = s.get r := kept
    obtain ⟨g', u, enough', run', fr, count'⟩ := counter_spec
      ((same _ (by decide)).trans val) ((same _ (by decide)).trans regs.digits)
        (Nat.le_trans regs.size small) k
    have equal (r : XReg) (free : r ≠ .X5) (hr : r ∈ tracked) : u.get r = s.get r :=
      (fr.reg r (by simpa using free)).trans (same r hr)
    refine ⟨g', u, by omega, run.trans run', advance_frame next fr,
      (equal _ (by decide) (by decide)).trans regs.start, count', ?_,
      (equal _ (by decide) (by decide)).trans zero, ?_, regs.size,
      (equal _ (by decide) (by decide)).trans val⟩
    · rw [equal _ (by decide) (by decide), regs.zeros]
      simp [significant]
    · rw [equal _ (by decide) (by decide), equal _ (by decide) (by decide)]
      exact regs.value
  | some whole =>
    have len : ds.length ≤ 255 := by
      have := regs.size
      simp only [raw, List.length_append] at this
      omega
    have ne : s.get .X8 ≠ 0#64 := by
      rw [regs.point]
      change BitVec.ofNat 64 (ds.length+1) ≠ 0
      rw [Ne, word_zero (by omega)]
      omega
    rw [ite_eq_left (by simp [compared_eq, ne])]
    obtain ⟨g, t, enough, run, fr, count', zeros', point'⟩ :=
      fraction_counter (s := compared s .X8 0) val (regs.cmp .X8 0) small (gas+4)
    refine ⟨g, t, by omega, run, (tape_frame (h.cmp .X8 0) fr).advance,
      (fr.reg _ (by decide)).trans regs.start, count', zeros', point', ?_, regs.size,
      (fr.reg _ (by decide)).trans val⟩
    rw [fr.reg _ (by decide), fr.reg _ (by decide)]
    exact regs.value

/-- X4 bookmarks the first unconsumed character until the next
digit or suffix is confirmed. -/
theorem read_digit (h : Tape w n i (b :: xs) (out ++ stage p ds) target s)
    (regs : Registers i out p ds s) (d : digit b) (val : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+37) pc%L.literalDigit s = exec g pc%L.literalSpaces t ∧
      Tape w n (i+1) xs (out ++ stage p (ds ++ [b])) target t ∧
      Registers (i+1) out p (ds ++ [b]) t ∧ t.get .X4 = .ofNat 64 (i+1) := by
  obtain ⟨g, t, enough, run, next, pending⟩ := prepare h regs val (gas+22)
  obtain ⟨k, rfl⟩ := splitGas g 20
  have limit : (t.get .X1 - 48).toNat < 10 := by
    rw [pending.byte, ← Nat.not_le]
    exact fun ge => ((Reader.bySub b).mp ge) d
  obtain ⟨g, u, enough', fr, acc, run'⟩ := accumulate pending.value limit k
  obtain ⟨l, rfl⟩ := splitGas g 2
  have ready := advance_frame next fr
  have fields : Registers (i+1) out p (ds ++ [b]) u := by
    refine ⟨(fr.reg _ (by decide)).trans pending.start,
      (fr.reg _ (by decide)).trans pending.digits, (fr.reg _ (by decide)).trans pending.zeros,
      (fr.reg _ (by decide)).trans pending.point, ?_, ?_⟩
    · rw [plus_digit _ _ d, ← pending.byte]
      exact acc
    · have := pending.size
      simp only [raw, List.length_append, List.length_singleton] at this ⊢
      omega
  rw [run, run']
  execute_pc L.saveHighLimb_4 .. L.saveHighLimb_8
  refine ⟨l, _, by omega, rfl, ready.put .X4 _, fields.keep (Nat.le_refl _) ?_, ?_⟩
  · intro r hr
    have a : XReg.X4 ≠ r := by rintro rfl; revert hr; decide
    have c : XReg.X2 ≠ r := by rintro rfl; revert hr; decide
    simp [get_put, a, c]
  · rw [get_put, ite_eq_left rfl]
    exact ready.source

end GWBasic.Proofs.Interactive.Entry.Scan.Decimal
