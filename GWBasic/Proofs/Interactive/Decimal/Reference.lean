import GWBasic.Proofs.Interactive.Decimal.Digits

/-! A line reference is stored as decimal text. The 128-bit accumulator
is irrelevant on this path, even for a reference with 255 digits. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

def reference (ds : List UInt8) : List UInt8 :=
  if (strip ds).length = 0 then [48] else strip ds

private theorem as_char : ∀ b : UInt8, digit b →
    (b.toNat - 48).digitChar = Char.ofNat b.toNat := by decide +kernel

private theorem as_digits (ok : ∀ b ∈ ds, digit b) :
    let n := coefficient (chars ds)
    if (strip ds).length = 0 then n = 0 else
      0 < n ∧ Nat.toDigits 10 n = chars (strip ds) := by
  induction ds using (measure (@List.length UInt8)).wf.induction with
  | h ds ih =>
    cases rev : ds.reverse with
    | nil =>
      have : ds = [] := by simpa using congrArg List.reverse rev
      subst ds
      rfl
    | cons b xs =>
      have eq : ds = xs.reverse ++ [b] := by simpa using congrArg List.reverse rev
      subst ds
      have digit' := ok b (by simp)
      have small : b.toNat - 48 < 10 := by unfold digit at digit'; omega
      have prev := ih xs.reverse (show xs.reverse.length < (xs.reverse ++ [b]).length by simp)
        (fun c hc => ok c (by simp [hc]))
      have next : coefficient (chars (xs.reverse ++ [b])) =
          coefficient (chars xs.reverse) * 10 + (b.toNat - 48) := by
        simp [chars, coefficient, List.foldl_append, Reader.char_code]
      dsimp only at prev ⊢
      rw [next, strip_snoc]
      split at prev
      · rename_i empty
        rw [prev, Nat.zero_mul, Nat.zero_add]
        by_cases zero : b = 48
        · subst b; simp [empty]
        · have nz : 0 < b.toNat - 48 := by
            have : b.toNat ≠ (48 : UInt8).toNat := mt UInt8.toNat_inj.mp zero
            change b.toNat ≠ 48 at this
            unfold digit at digit'
            omega
          simp [List.length_eq_zero_iff.mp empty, zero, nz, Nat.toDigits_of_lt_base small,
            as_char b digit', chars]
      · rename_i ne
        obtain ⟨pos, digits⟩ := prev
        simp only [ne, false_and, ite_false, List.length_append, List.length_singleton,
          Nat.succ_ne_zero]
        refine ⟨by omega, ?_⟩
        rw [Nat.mul_comm, ← Nat.toDigits_append_toDigits (by decide) pos small,
          Nat.toDigits_of_lt_base small, as_char b digit', digits]
        simp [chars]

theorem reference_spec (ok : ∀ b ∈ ds, digit b) :
    (toString (coefficient (chars ds))).toList = chars (reference ds) := by
  have h := as_digits ok
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList, reference]
  dsimp only at h
  split at h
  · rw [ite_eq_left (by assumption), h, Nat.toDigits_zero]; rfl
  · rw [ite_eq_right (by assumption), h.2]

theorem reference_mode (ok : ∀ b ∈ ds, digit b) (c : Char) (tail : List Char) :
    Spec.Tokenizer.nextMode true c (Reader.tokens (reference ds)) tail = true := by
  have all : ∀ b ∈ reference ds, digit b := by
    unfold reference
    split
    · simp; decide
    · exact fun b h => ok b ((List.dropWhile_sublist _).subset h)
  cases eq : reference ds with
  | nil => rfl
  | cons b tail =>
    have d := all b (by simp [eq])
    have ne : Char.ofNat b.toNat ≠ ':' := by
      intro h
      have code := Reader.char_code b
      rw [h] at code
      change 58 = b.toNat at code
      unfold digit at d
      omega
    simp [Spec.Tokenizer.nextMode, Reader.tokens, chars, ne]

private theorem zero_byte (h : Tape w n i xs out target s)
    (room : out.length + 1 + 9 * xs.length ≤ 4095) (gas : Nat) :
    Reached w n xs (out ++ [48]) target pc%L.scan gas (exec (gas+5) pc%L.lineReference_12 s) := by
  let addr := BitVec.ofNat 64 (61440 + out.length)
  let t := (((s.put .X1 48).put .X27 addr).write addr 48).put .X3 (addr + 1)
  have size := h.bound
  unfold capacity at size
  have work := h.stored.scratch h.room (.inr (by omega)) 48
  have input := h.input.write (a := 61440 + out.length) (b := 48)
    (by simp; omega) h.room (.inr (by simp; omega))
  have limit : t.get .X11 = .ofNat 64 (1024 + Spec.used w.work.lines) := by
    simp [t, get_put, get_write, h.limit]
  have next : Tape w n i xs (out ++ [48]) target t := by
    refine ⟨⟨transfer work rfl ?_ limit, limit, ?_, ?_, ?_,
      (h.protectedBytes.write (b := 48) (Nat.le_trans w.low (by decide)) h.room (.inr (by have := w.low; omega))).same rfl, h.notVal⟩, h.legal, h.bound,
      by simpa using room, input, h.staged.push h.room 48, ?_, ?_, ?_⟩
    all_goals simp [t, addr, get_put, get_write, h.direct, h.column, h.number, h.source, h.flag,
      BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨i, gas, t, next, Nat.le_refl _, ?_⟩
  scan_pc L.lineReference_12 .. L.lineReference_28
  simp [get_put, get_write, h.dest, small_mask h.room, t, addr]
  rfl

theorem line_reference (h : Gap w n i xs (out ++ stage none ds) true s)
    (regs : Registers i out none ds s)
    (room : out.length + 1 + 9 * xs.length ≤ 4095) (gas : Nat) :
    Reached w n xs (out ++ reference ds) true pc%L.scan gas (exec (gas+14) pc%L.literalTailCheck s) := by
  have point : s.get .X8 = 0 := regs.point
  have flag : s.get .X12 = 1 := h.look.flag
  scan_pc L.literalTailCheck .. L.literalTailCheck_4
  rw [ite_eq_right (by simp [compared_eq, point])]
  scan_pc L.literalTailCheck_8 .. L.literalTailCheck_12
  rw [ite_eq_left (by simp [compared_eq, get_compared, flag])]
  let t := compared (compared s .X8 0) .X12 0
  have tape : Tape w n i xs (out ++ stage none ds) true (reset t) :=
    h.saved.keep rfl (fun _ _ => rfl)
  have same := same_cursor h.look (regs.keep (Nat.le_add_right _ _) (fun _ _ => rfl))
  scan_pc L.lineReference .. L.lineReference_8
  simp only [BitVec.shiftLeft_zero]
  have ready := tape.cmp .X3 ((reset t).get .X23)
  by_cases zero : (strip ds).length = 0
  · have eq := (same.mpr zero).symm
    rw [ite_eq_right (by simp [compared_eq, get_compared, get_put, eq]), reference, ite_eq_left zero]
    have old : stage none ds = [] := List.length_eq_zero_iff.mp zero
    rw [old, List.append_nil] at ready
    obtain ⟨j, g, u, ok, enough, run⟩ := zero_byte ready room (gas+2)
    exact ⟨j, g, u, ok, by omega, run⟩
  · have ne : s.get .X3 ≠ s.get .X23 := Ne.symm (mt same.mp zero)
    rw [ite_eq_left (by simp [compared_eq, get_compared, get_put, ne]), reference, ite_eq_right zero]
    exact ⟨i, gas+7, _, ready, by omega, rfl⟩

end Decimal
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
