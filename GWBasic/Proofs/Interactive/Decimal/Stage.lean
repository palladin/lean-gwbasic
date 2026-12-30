import GWBasic.Proofs.Interactive.Decimal.Counters

/-! Whole digits are tentatively copied to the output, in case this
literal is a line reference. A numeric token will rewind X3. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

decimal_images

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

def advance (s : CPU.State) := s.put .X2 (s.get .X2 + 1)

def writeDigit (s : CPU.State) :=
  let addr := mask (s.get .X3)
  ((s.put .X27 addr).write addr (CPU.byte (s.get .X1))).put .X3 (s.get .X3 + 1)

theorem write_digit (s : CPU.State) (gas : Nat) :
    exec (gas+4) pc%L.keepWhole s = exec gas pc%L.significantDigit (writeDigit s) := by
  scan_pc L.keepWhole .. L.keepWhole_12
  simp [get_put, get_write, writeDigit]

theorem stage_digit (h : Tape w n i (b :: xs) out target s)
    (val : s.get .X1 = CPU.widen b) :
    Tape w n (i+1) xs (out ++ [b]) target (advance (writeDigit s)) := by
  refine (h.push b).keep ?_ ?_
  · simp [advance, writeDigit, h.dest, small_mask h.room, val, byte_widen, push]
    rfl
  · intro r hr
    by_cases two : XReg.X2 = r
    · subst r
      simp [advance, writeDigit, push, get_put, get_write, h.source, BitVec.ofNat_add]
    · simp [advance, writeDigit, push, get_put, get_write, two, h.dest, small_mask h.room]
      simp only [BitVec.ofNat_add]

theorem same_cursor (h : Tape w n i xs (out ++ stage none ds) target s)
    (regs : Registers i out none ds s) :
    s.get .X23 = s.get .X3 ↔ (strip ds).length = 0 := by
  have baseBound : stagingBase ≤ 63600 := by decide
  have room : stagingBase + (out ++ stage none ds).length < 65536 := h.room
  simp only [stage, Option.getD_none, List.length_append] at room
  have dest : s.get .X3 = .ofNat 64 (stagingBase + (out ++ stage none ds).length) := h.dest
  rw [regs.start, dest, ← BitVec.toNat_inj]
  simp only [stage, Option.getD_none, List.length_append, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show stagingBase + out.length < 2^64 from by omega),
    Nat.mod_eq_of_lt (show stagingBase + (out.length + (strip ds).length) < 2^64 from by omega)]
  omega

private theorem leading_test (s : CPU.State) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [] ∧ exec (gas+4) pc%L.literalDigit_8 s =
      exec g (if s.get .X23 = s.get .X3 ∧ s.get .X1 = 48 then pc%L.significantDigit else pc%L.keepWhole) t := by
  scan_pc L.literalDigit_8 .. L.literalDigit_12
  by_cases zero : s.get .X1 = 48#64
  · rw [ite_eq_right (by simp [compared_eq, zero])]
    scan_pc L.literalDigit_16 .. L.literalDigit_20
    refine ⟨gas, compared (compared s .X1 48) .X23 (s.get .X3), Nat.le_refl _, Frame.refl.cmp.cmp, ?_⟩
    simp [compared_eq, get_compared, zero]
  · rw [ite_eq_left (by simp [compared_eq, zero])]
    refine ⟨gas+2, compared s .X1 48, by omega, Frame.refl.cmp, ?_⟩
    simp [zero]

def tracked : List XReg := [.X1, .X5, .X6, .X8, .X17, .X21, .X23]

theorem write_keep (s : CPU.State) (r : XReg) (hr : r ∈ tracked) :
    (writeDigit s).get r = s.get r := by
  have a : XReg.X3 ≠ r := by rintro rfl; revert hr; decide
  have c : XReg.X27 ≠ r := by rintro rfl; revert hr; decide
  simp [writeDigit, get_put, get_write, a, c]

theorem whole_stage (h : Tape w n i (b :: xs) (out ++ stage none ds) target s)
    (regs : Registers i out none ds s) (val : s.get .X1 = CPU.widen b) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ exec (gas+8) pc%L.literalDigit_8 s = exec g pc%L.significantDigit t ∧
      Tape w n (i+1) xs (out ++ stage none (ds ++ [b])) target (advance t) ∧
      ∀ r ∈ tracked, t.get r = s.get r := by
  obtain ⟨g, t, enough, fr, run⟩ := leading_test s (gas+4)
  simp only [same_cursor h regs, val, widen_zero] at run
  have ready := h.keep fr.mem (fun r _ => fr.reg r (by simp))
  change ∃ g t, gas ≤ g ∧ exec (gas+4+4) pc%L.literalDigit_8 s = exec g pc%L.significantDigit t ∧ _
  rw [run]
  change ∃ g' t', _ ∧ _ ∧ Tape w n _ xs (out ++ strip (ds ++ [b])) target _ ∧ _
  rw [strip_snoc]
  split
  · rename_i skip
    have old : stage none ds = [] := List.length_eq_zero_iff.mp skip.1
    rw [old] at ready
    exact ⟨g, t, by omega, rfl, ready.advance, fun r _ => fr.reg r (by simp)⟩
  · obtain ⟨k, rfl⟩ := splitGas g 4
    rw [write_digit, ← List.append_assoc]
    exact ⟨k, writeDigit t, by omega, rfl, stage_digit ready ((fr.reg _ (by decide)).trans val),
      fun r hr => (write_keep _ r hr).trans (fr.reg r (by simp))⟩

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
