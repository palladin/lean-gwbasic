import GWBasic.Proofs.Interactive.Decimal.Reference

/-! Entering the numeric scanner. A standalone point is ordinary
punctuation. In line-reference mode it is always punctuation. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {reserve : Nat}
open Spec.Tokenizer (chunk decimal digits)

theorem classify : ∀ b : UInt8, tokenPC b = pc%L.decimal →
    upper b = b ∧ (b = 46 ∨ digit b) := by decide +kernel

theorem point_char (b : UInt8) : CPU.widen b = 46 ↔ b = 46 := byte_eq (v := 46)

private theorem after_point (h : Tape w n i (46 :: xs) out false s) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [.X20, .X27] ∧
      exec (gas+7) pc%L.decimal_16 s = exec g (if digit (xs.headD 0) then pc%L.decimalStart else pc%L.copyChar) t := by
  let a := BitVec.ofNat 64 (i+1)
  have read : s.read a = xs.headD 0 := h.advance.here.2
  have pos : s.get .X2 + 1 = a := by rw [h.source]; exact (BitVec.ofNat_add i 1).symm
  have small : mask a = a := h.advance.here.1
  scan_pc L.decimal_16 .. L.decimal_24
  let t := ((s.put .X20 a).put .X27 a).put .X20 (CPU.widen (xs.headD 0))
  have fr : Frame s t [.X20, .X27] :=
    ((Frame.refl.put (by decide)).put (by decide)).put (by decide)
  have val : t.get .X20 = CPU.widen (xs.headD 0) := by simp [t, get_put]
  have pc : ∀ b : UInt8, Test.select pc%L.decimalStart (CPU.widen b) [⟨.lt, 48, pc%L.copyChar⟩, ⟨.ge, 58, pc%L.copyChar⟩] =
      if digit b then pc%L.decimalStart else pc%L.copyChar := by decide +kernel
  have tests : Test.Chain .X20 pc%L.decimalStart pc%L.decimal_28 [⟨.lt, 48, pc%L.copyChar⟩, ⟨.ge, 58, pc%L.copyChar⟩] := by
    scan_chain L.decimal_28 to L.decimalStart
  obtain ⟨g, u, enough, kept, run⟩ := tests.run t gas
  rw [val, pc] at run
  refine ⟨g, u, enough, fr.trans (kept.weaken (by decide)), ?_⟩
  rw [pos, get_put, ite_eq_left rfl, small, get_put, ite_eq_left rfl, read_put, read_put, read]
  exact run

def starts (b : UInt8) (target : Bool) (xs : List UInt8) :=
  b ≠ 46 ∨ (target = false ∧ digit (xs.headD 0))
instance : Decidable (starts b target xs) := by unfold starts; infer_instance

theorem try_number (h : Tape w n i (b :: xs) out target s) (pc : tokenPC b = pc%L.decimal)
    (val : s.get .X1 = CPU.widen (upper b)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Tape w n i (b :: xs) out target t ∧ t.get .X1 = CPU.widen b ∧
      exec (gas+11) pc%L.decimal s = exec g (if starts b target xs then pc%L.decimalStart else pc%L.copyChar) t := by
  rw [(classify b pc).1] at val
  scan_pc L.decimal .. L.decimal_4
  by_cases dot : b = 46
  · subst b
    have eq : s.get .X1 = 46 := val
    rw [ite_eq_right (by simp [compared_eq, eq])]
    scan_pc L.decimal_8 .. L.decimal_12
    cases target with
    | true =>
      have flag : s.get .X12 = 1 := h.flag
      rw [ite_eq_left (by simp [compared_eq, get_compared, flag]), ite_eq_right (by simp [starts])]
      exact ⟨gas+7, _, by omega, (h.cmp .X1 46).cmp .X12 0, val, rfl⟩
    | false =>
      have flag : s.get .X12 = 0 := h.flag
      rw [ite_eq_right (by simp [compared_eq, get_compared, flag])]
      have ready := (h.cmp .X1 46).cmp .X12 0
      obtain ⟨g, t, enough, fr, run⟩ := after_point ready gas
      simp only [starts, ne_eq, not_true_eq_false, false_or, true_and]
      exact ⟨g, t, enough, tape_frame ready fr, (fr.reg _ (by decide)).trans val, run⟩
  · have ne : CPU.widen b ≠ 46#64 := mt (point_char b).mp dot
    rw [ite_eq_left (by simp [compared_eq, val, ne]), ite_eq_left (by simp [starts, dot])]
    exact ⟨gas+9, _, by omega, h.cmp .X1 46, val, rfl⟩

private theorem first_digit (xs : List UInt8) :
    (chars xs).head?.any Char.isDigit = decide (digit (xs.headD 0)) := by
  cases xs with
  | nil => rfl
  | cons b => exact Reader.is_digit b

theorem chunk_start (pc : tokenPC b = pc%L.decimal) (yes : starts b target xs) :
    chunk target (char b) (chars xs) = decimal target (chars (b :: xs)) := by
  rw [chunk]
  have ok : ((char b).isDigit || (!target && char b == '.' && (chars xs).head?.any Char.isDigit)) = true := by
    rcases (classify b pc).2 with rfl | d
    · obtain ⟨rfl, digit⟩ := yes.resolve_left (by simp)
      rw [first_digit, decide_eq_true digit]
      rfl
    · rw [char, Reader.is_digit, decide_eq_true d, Bool.true_or]
  rw [ite_eq_left ok]; rfl

theorem point_only (h : Tape w n i (b :: xs) out target s)
    (val : s.get .X1 = CPU.widen b) (no : ¬ starts b target xs)
    (enough : reserve + 4 + allowance xs + 8 ≤ gas) :
    Chunk w n b xs out target reserve (exec gas pc%L.copyChar s) := by
  have eq : b = 46 := Classical.byContradiction fun ne => no (.inl ne)
  subst b
  have plain : chunk target (char 46) (chars xs) =
      ([.char '.'], chars xs, false) := by
    rw [chunk, first_digit]
    cases target with
    | true => rfl
    | false =>
      rw [decide_eq_false (show ¬ digit (xs.headD 0) from fun d => no (.inr ⟨rfl, d⟩))]
      rfl
  obtain ⟨g, rfl⟩ := splitGas gas 8
  obtain ⟨j, k, t, ready, left, run⟩ := ordinary_copy h val g
  exact ⟨_, xs, false, Nat.le_refl _, plain, target, _, Or.inl rfl,
    ⟨j, k, t, ready, by omega, run⟩, rfl⟩

end Decimal
end_images

decimal_images

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {reserve : Nat}
open Spec.Tokenizer (chunk decimal digits)

theorem init (h : Tape w n i xs out target s)
    (val : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ t, Tape w n i xs out target t ∧ Registers i out none [] t ∧
      t.get .X1 = CPU.widen b ∧ exec (gas+8) pc%L.decimalStart s =
        exec gas (if b = 46 then pc%L.literalPoint else pc%L.literalDigit) t := by
  scan_pc L.decimalStart .. L.decimalStart_28
  let t := (((((s.put .X23 (s.get .X3)).put .X5 0).put .X6 0).put .X8 0).put .X17 0).put .X21 0
  have ready := (((((h.put .X23 (s.get .X3)).put .X5 0).put .X6 0).put .X8 0).put .X17 0).put .X21 0
  have fields : Registers i out none [] t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, Nat.zero_le _⟩
    all_goals simp [t, get_put, h.dest]
    all_goals first | rfl | exact Coefficient.zero
  refine ⟨_, ready.cmp .X1 46, fields.cmp .X1 46, ?_, ?_⟩
  · simp [get_put, get_compared, val]
  · simp only [compared_eq, get_put, reduceCtorEq, ite_false, val, beq_iff_eq, point_char]

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
