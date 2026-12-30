import GWBasic.Proofs.Interactive.Decimal.Look

/-! A common induction for decimal and exponent digits. Spaces between
digits belong to the number. A final run of spaces is only inspected. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

decimal_images

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

open Spec.Tokenizer (digits)
variable {rest tail more : List UInt8}

private theorem blanks_nil (k : Nat) (first : rest.headD 0 ≠ 32)
    (last : ¬ digit (rest.headD 0)) :
    let xs := chars (List.replicate k 32 ++ rest)
    digits xs = ([], xs) := by
  induction k with
  | zero =>
    cases rest with
    | nil => rfl
    | cons b xs =>
      change b ≠ 32 at first
      change ¬digit b at last
      simp [chars, digits, Reader.is_digit, Reader.space_char, first, last]
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    change digits (' ' :: _) = ([], ' ' :: _)
    rw [digits]
    unfold chars at ih
    simp only [show ' '.isDigit = false from rfl, Bool.false_eq_true, ite_false, beq_self_eq_true,
      ite_true, ih]
    rfl

theorem digits_cons (d : digit b) (source : digits (chars xs) = (chars more, chars tail)) :
    digits (chars (b :: xs)) = (chars (b :: more), chars tail) := by
  change digits (Char.ofNat b.toNat :: chars xs) = _
  rw [digits, Reader.is_digit, decide_eq_true d, ite_eq_left rfl, source]
  rfl

private theorem blanks_digit (k : Nat) (d : digit b)
    (source : digits (chars xs) = (chars more, chars tail)) :
    digits (chars (List.replicate k 32 ++ b :: xs)) = (chars (b :: more), chars tail) := by
  induction k with
  | zero => exact digits_cons d source
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    change digits (' ' :: _) = _
    rw [digits]
    unfold chars at ih
    simp only [show ' '.isDigit = false from rfl, Bool.false_eq_true, ite_false, beq_self_eq_true,
      ite_true, ih]
    rfl

abbrev DigitsInv := Nat → List UInt8 → CPU.State → Prop

structure DigitsLoop (pc scan stop : Int64) (dest : List UInt8 → List UInt8) (inv : DigitsInv) : Prop where
  look : Look pc scan stop
  preserve : ∀ {i j ds s t}, inv i ds s → i ≤ j → Frame s t [.X1, .X2, .X27] → inv j ds t
  step : ∀ {w n i b xs ds target s}, Tape w n i (b :: xs) (dest ds) target s →
    inv i ds s → digit b → s.get .X1 = CPU.widen b → ∀ gas,
    ∃ g t, gas ≤ g ∧ exec (gas+37) scan s = exec g pc t ∧
      Tape w n (i+1) xs (dest (ds ++ [b])) target t ∧
      inv (i+1) (ds ++ [b]) t ∧ t.get .X4 = .ofNat 64 (i+1)

theorem mantissa (out : List UInt8) (p : Part) : DigitsLoop pc%L.literalSpaces pc%L.literalDigit pc%L.literalTailCheck
    (fun ds => out ++ stage p ds) (fun i ds s => Registers i out p ds s) := by
  refine ⟨literal_look, ?_, fun h regs d val gas => read_digit h regs d val gas⟩
  intro i j ds s t fields le fr
  apply fields.keep le
  intro r hr
  exact fr.reg r (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

/-- Each consumed character is charged at most 48 instructions.
The final lookahead costs six more per unconsumed space. -/
theorem DigitsLoop.run {pc scan stop dest inv} (loop : DigitsLoop pc scan stop dest inv)
    (h : Tape w n i xs (dest ds) target s) (fields : inv i ds s)
    (mark : s.get .X4 = .ofNat 64 i) (floor : Nat)
    (enough : floor + 8 + 48*xs.length ≤ gas) :
    ∃ (more tail : List UInt8) (j g : Nat) (t : CPU.State),
      digits (chars xs) = (chars more, chars tail) ∧
      (∀ b ∈ more, digit b) ∧ more.length + tail.length ≤ xs.length ∧
      floor + 48*tail.length ≤ g + 6*leading tail ∧
      Gap w n j tail (dest (ds ++ more)) target t ∧ inv j (ds ++ more) t ∧
      exec gas pc s = exec g stop t := by
  induction xs using (measure (@List.length UInt8)).wf.induction generalizing i ds s gas with
  | h xs ih =>
    obtain ⟨k, rest, parts, first⟩ := split_input xs
    have len : xs.length = k + rest.length := by simp [parts]
    obtain ⟨base, rfl⟩ : ∃ base, gas = base + 8 + 6*k := ⟨gas-8-6*k, by omega⟩
    rw [parts] at h
    obtain ⟨g, t, enough', fr, ready, byte, run⟩ := loop.look.run k h first base
    by_cases d : digit (rest.headD 0)
    · rw [ite_eq_left d] at run
      cases rest with
      | nil => exact False.elim ((by decide : ¬ digit 0) d)
      | cons b tail =>
        rw [List.length_cons] at len
        have mid := loop.preserve fields (Nat.le_add_right i k) fr
        obtain ⟨a, rfl⟩ := splitGas g 37
        obtain ⟨g', u, enough'', step, tape, regs, pos⟩ := loop.step ready mid d byte a
        obtain ⟨more, tail', j, g'', v, src, ok, size, spare, gap, final, go⟩ :=
          ih tail (gas := g') (show tail.length < xs.length from by omega) tape regs pos (by omega)
        refine ⟨b :: more, tail', j, g'', v, ?_, ?_, ?_, spare, ?_, ?_, run.trans (step.trans go)⟩
        · rw [parts]; exact blanks_digit k d src
        · intro c hc
          rcases List.mem_cons.mp hc with rfl | mem
          · exact d
          · exact ok c mem
        · rw [List.length_cons]; omega
        · simpa only [List.append_assoc, List.singleton_append] using gap
        · simpa only [List.append_assoc, List.singleton_append] using final
    · rw [ite_eq_right d] at run
      obtain ⟨lead, after⟩ := spaces_spec k first
      refine ⟨[], xs, i, g, t, ?_, by simp, by simp, ?_, ?_, ?_, run⟩
      · rw [parts]; exact blanks_nil k first d
      · rw [parts, lead, List.length_append, List.length_replicate]; omega
      · rw [parts, List.append_nil]
        refine ⟨reset_frame h fr mark, ?_, ?_⟩
        · rw [lead, after]; exact ready
        · rw [after]; exact byte
      · rw [List.append_nil]; exact loop.preserve fields (Nat.le_refl _) fr

end_images

end GWBasic.Proofs.Interactive.Entry.Scan
