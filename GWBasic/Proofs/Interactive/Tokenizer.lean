import GWBasic.Proofs.Interactive.Lexical.Capacity
import GWBasic.Proofs.Interactive.Decimal
import GWBasic.Proofs.Interactive.WordHandler

/-! Composition for the scanner. Token handlers need only account for
one source chunk. The induction below deals with the suffix, the gas
bound and all overflow messages in their original order. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

open GWBasic.Core GWBasic.AArch64
open Reader (chars)
open Spec.Tokenizer (scanLine)

variable {w : Environment} {n i gas reserve : Nat}
  {xs out : List UInt8} {target : Bool} {s : CPU.State}

def Scanned (w : Environment) (n : Nat) (out : List UInt8) (reserve : Nat)
    (result : Spec.Code × Nat) (run : Cycle Model.State) : Prop :=
  ∃ (j g : Nat) (t : CPU.State) (mode : Bool),
    Tape w n j [] (out ++ result.1.flatMap tokenBytes) mode t ∧ reserve ≤ g ∧
    run = Nat.repeat warning result.2 (exec g pc%L.scanned t)

private theorem done (h : Tape w n i [] out target s) (enough : reserve + 4 ≤ gas) :
    Scanned w n out reserve ([], 0) (exec gas pc%L.scan s) := by
  obtain ⟨g, rfl⟩ := splitGas gas 4
  refine ⟨i, g, peeking s, target, ?_, by omega, scan.endOfText h g⟩
  simpa only [List.flatMap_nil, List.append_nil] using (peek h).1

theorem mode_ok {a b} (h : ModeOK a b xs) (fuel : Nat) :
    scanLine.loop [] fuel a (chars xs) = scanLine.loop [] fuel b (chars xs) := by
  rcases h with rfl | rfl | first
  · rfl
  · cases fuel <;> rfl
  · cases xs with
    | nil => contradiction
    | cons c xs =>
      obtain rfl := Option.some.inj first
      cases fuel <;> cases a <;> cases b <;> rfl

theorem loop (fuel : Nat) (count : xs.length ≤ fuel) (h : Tape w n i xs out target s)
    (enough : reserve + 4 + allowance xs ≤ gas) :
    Scanned w n out reserve (scanLine.loop [] fuel target (chars xs)) (exec gas pc%L.scan s) := by
  induction fuel generalizing i xs out target s gas with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero count)
    subst xs
    exact done h enough
  | succ fuel ih =>
    cases xs with
    | nil => exact done h enough
    | cons b xs =>
      obtain ⟨ts, tail, overflow, length, spec, actual, rest, compatible, ⟨j, g, u, kept, spare, go⟩, run⟩ :=
        one @Names.correct @Radix.correct @Decimal.correct h enough
      rw [List.length_cons] at count
      obtain ⟨idx, left, t, mode, ready, floor, after⟩ :=
        ih (xs := tail) (by omega) kept spare
      change Scanned _ _ _ _ (scanLine.loop [] _ _ (char b :: chars xs)) _
      rw [scanLine.loop, spec]
      dsimp only
      rw [mode_ok compatible]
      generalize result : scanLine.loop [] fuel actual (chars tail) = answer at *
      obtain ⟨code, warnings⟩ := answer
      refine ⟨idx, left, t, mode, ?_, floor, ?_⟩
      · simpa only [List.flatMap_append, List.append_assoc] using ready
      · rw [run, go, after]
        cases overflow <;> rfl

def Packed (w : Spec.Workspace) (number : Option Nat) (result : Spec.Code × Nat)
    (run : Cycle Model.State) : Prop :=
  ∃ (g : Nat) (s : CPU.State), remaining ≤ g ∧
    Ready w (number.getD 65535) (result.1.flatMap tokenBytes) s ∧
    run = Nat.repeat warning result.2 (exec g (entry (number.getD 65535)) s)

/-- For every line classified by the reader, the quotation stages exactly
what the independent tokenizer specifies, including all warning events. -/
theorem tokenize {w : Spec.Workspace} {line} (sc : Scanner w line) (ok : LineOK line) :
    Packed w sc.number (scanLine (chars sc.text)) sc.run := by
  obtain ⟨xs, i, t, g, src, ready, budget, init⟩ := begin_scan sc ok
  let reserve := Trim.budget - (4 + 3072 * capacity)
  have length := ready.legal.bound
  have enough : reserve + 4 + allowance xs ≤ g := by
    unfold reserve allowance
    have minimum : 4 + 3072 * capacity ≤ Trim.budget := by decide
    omega
  obtain ⟨j, k, u, mode, staged, floor, run⟩ :=
    loop xs.length (Nat.le_refl _) ready enough
  rw [List.nil_append] at staged
  have bound : sc.number.getD 65535 ≤ 65535 := by
    cases hn : sc.number with
    | none => exact Nat.le_refl _
    | some n => exact Nat.le_trans (sc.bound n hn) (by decide)
  have ample : ∀ bytes : List UInt8, bytes.length ≤ 9 * capacity →
      remaining + 15 + leading bytes * 6 ≤ k := by
    intro bs len
    have := leading_le bs
    have fixed : remaining + 15 + 6 * (9 * capacity) ≤ reserve := by decide
    omega
  have wt := Flow.Lexical.loop_size xs.length false (chars xs)
  rw [show (chars xs).length = xs.length by simp [chars]] at wt
  have size := Nat.le_trans (Flow.packedWeight _) (Nat.mul_le_mul_left 5 (Nat.le_trans wt length))
  have room := ample _ (Nat.le_trans size (by decide))
  obtain ⟨left, v, used, packed, _, steps⟩ := finish staged size bound (gas := k) (by omega)
  unfold scanLine
  simp only [← src, show (chars xs).length = xs.length by simp [chars]]
  refine ⟨left, v, by omega, packed, ?_⟩
  rw [init, run, steps]

end GWBasic.Proofs.Interactive.Entry.Scan
