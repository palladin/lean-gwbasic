import GWBasic.Proofs.Interactive.Decimal.Value
import GWBasic.Proofs.Interactive.Packed.Scalar

/-! Composition at literalSuffix. The proof charges the final spaces
only once. Each fractional digit also pays for one division by ten. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {reserve : Nat} {whole input rest tail : List UInt8}
open Spec.Tokenizer (chunk decimal digits)

/-- Tokenization begins at the left margin, even when it is answering INPUT. -/
abbrev afterWarning (w : Environment) (_ : Bool) := w

theorem clearColumn (h : Tape w n i xs out target s) :
    Tape (afterWarning w true) n i xs out target (s.put .X13 0) := by
  apply h.keep (t := s.put .X13 0) rfl
  intro r _
  rw [get_put]
  split
  · subst r
    exact h.column.symm
  · rfl

abbrev Delivered (w : Environment) (n : Nat) (tail out : List UInt8)
    (v : Spec.Value) (fuel : Nat) (run : Outcome) :=
  Reached w n tail (out ++ tokenBytes (.numeric v)) false pc%L.scan fuel run

end Decimal
end_images

namespace Extended.Decimal.Val

open AArch64

/-- VAL can start at any column. An overflow warning ends the current row. -/
def afterWarning (w : Environment) (warn : Bool) := if warn then w.put .X13 0 else w

theorem clearColumn {w n i xs out target s} (h : Tape w n i xs out target s) :
    Tape (afterWarning w true) n i xs out target (s.put .X13 0) := by
  refine ⟨⟨fun buf hi => h.kept.low buf hi,fun buf lo hi => h.kept.high buf lo hi,?_⟩,
    ?_,h.bound,h.fit,h.input,?_,?_,?_⟩
  · intro r hr
    simp [afterWarning,get_put,h.kept.reg r hr]
  all_goals simp [get_put,h.mark,h.source,h.dest,h.flag]

/-- At the VAL exit no token is written. Its nonnegative numeric value
is returned in the four expression registers before applying the sign. -/
def Delivered (w : Environment) (_ : Nat) (_ _ : List UInt8)
    (v : Spec.Value) (fuel : Nat) (run : Outcome) :=
  ∃ (g : Nat) (t : CPU.State), fuel ≤ g ∧ Kept w t ∧
    Entry.Packed.Holds t v ∧ t.get .X23 = 0 ∧ run = exec g textpc%L.valDone t

end Extended.Decimal.Val

decimal_images

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {reserve : Nat} {whole input rest tail : List UInt8}
open Spec.Tokenizer (chunk decimal digits)

def Emitted (w : Environment) (n : Nat) (out : List UInt8) (limit reserve : Nat)
    (answer : Spec.Code × List Char × Bool) (run : Outcome) : Prop :=
  ∃ (v : Spec.Value) (tail : List UInt8) (overflow : Bool) (rest : Outcome),
    tail.length ≤ limit ∧ answer = ([.numeric v], chars tail, overflow) ∧
    Delivered (afterWarning w overflow) n tail out v
      (reserve + 4 + allowance tail) rest ∧ run = if overflow then warning rest else rest

end_images

both_images
namespace Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {reserve : Nat} {whole input rest tail : List UInt8}
open Spec.Tokenizer (chunk decimal digits)

theorem Emitted.chunk {run : Outcome} {answer}
    (result : Emitted w n out tail.length reserve answer run)
    (src : chunk false (char b) (chars xs) = answer) (le : tail.length ≤ xs.length) :
    Chunk w n b xs out false reserve run := by
  obtain ⟨v, ys, overflow, rest, len, spec, ready, eq⟩ := result
  refine ⟨[.numeric v], ys, overflow, by omega, src.trans spec, false, rest,
    Or.inl rfl, ?_, eq⟩
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using ready

end Decimal
end_images

decimal_images

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {reserve : Nat} {whole input rest tail : List UInt8}
open Spec.Tokenizer (chunk decimal digits)

def SuffixHandler : Prop :=
  ∀ {w n i xs out p ds s gas reserve},
    Gap w n i xs (out ++ stage p ds) false s → Registers i out p ds s →
    out.length + 9 + 9 * xs.length ≤ 4095 →
    reserve + 4 + allowance xs + 2900 + 64 * fractional p ds ≤ gas + 6 * leading xs →
    Emitted w n out xs.length reserve (literal p ds xs) (exec gas pc%L.literalSuffix s)

theorem at_point (h : Tape w n i (46 :: xs) (out ++ stage none whole) false s)
    (fields : Registers i out none whole s) (gas : Nat) :
    ∃ t, Tape w n (i+1) xs (out ++ stage (some whole) []) false t ∧
      Registers (i+1) out (some whole) [] t ∧ t.get .X4 = .ofNat 64 (i+1) ∧
      exec (gas+4) pc%L.literalPoint s = exec gas pc%L.literalSpaces t := by
  scan_pc L.literalPoint .. L.literalPoint_12
  have ready := (h.put .X8 1).advance
  refine ⟨_, ready.put .X4 _, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, rfl⟩
  · simp [get_put, fields.start]
  · simp [get_put, fields.digits, count, raw]
  · simp [get_put, fields.zeros, significant, count, raw, strip]
  · simp [get_put]; rfl
  · simp only [get_put, reduceCtorEq, ite_false, raw, Option.getD_some, List.append_nil]
    exact fields.value
  · have := fields.size
    simp [raw] at this ⊢
    omega
  · rw [get_put, ite_eq_left rfl]; exact ready.source

theorem Gap.cmp (h : Gap w n i xs out target s) (r v) :
    Gap w n i xs out target (compared s r v) :=
  ⟨h.saved.keep rfl (fun _ _ => rfl), h.look.cmp _ _, h.val⟩

theorem fraction (finish : SuffixHandler)
    (h : Tape w n i (46 :: tail) (out ++ stage none whole) false s)
    (fields : Registers i out none whole s)
    (src : digits (chars (b :: xs)) = (chars whole, chars rest))
    (dot : afterSpaces rest = 46 :: tail) (len : tail.length ≤ xs.length)
    (room : out.length + 9 + 9*tail.length ≤ 4095)
    (enough : reserve + 4 + allowance tail + 2920 ≤ gas) :
    Emitted w n out xs.length reserve (decimal false (chars (b :: xs))) (exec gas pc%L.literalPoint s) := by
  unfold allowance at enough
  obtain ⟨k, rfl⟩ := splitGas gas 4
  obtain ⟨t, ready, regs, mark, run⟩ := at_point h fields k
  obtain ⟨ds, after, j, g, u, digitText, _, bound, spare, gap, final, go⟩ :=
    (mantissa out (some whole)).run ready regs mark (gas := k)
      (reserve+4+3024*tail.length+2902) (by omega)
  rw [List.nil_append] at gap final
  rw [run, go]
  have size := final.size
  have limit := gap.saved.bound
  unfold capacity at limit
  simp only [raw, List.length_append] at size
  have ne : u.get .X8 ≠ 0#64 := by
    rw [final.point]
    change BitVec.ofNat 64 (ds.length+1) ≠ 0
    rw [Ne, word_zero (by omega)]
    omega
  have := leading_le after
  obtain ⟨l, rfl⟩ := splitGas g 2
  scan_pc L.literalTailCheck .. L.literalTailCheck_4
  rw [ite_eq_left (by simp [compared_eq, ne])]
  have result := finish (reserve := reserve) (gas := l) (gap.cmp .X8 0)
    (final.cmp .X8 0) (by omega) (by
    simp [allowance, fractional]; omega)
  rw [point_source src dot digitText]
  obtain ⟨v,ys,over,run,len',spec,reached,eq⟩ := result
  exact ⟨v,ys,over,run,by omega,spec,reached,eq⟩

theorem spaces_length (xs : List UInt8) :
    leading xs + (afterSpaces xs).length = xs.length := by
  unfold leading afterSpaces
  rw [← List.length_append, List.takeWhile_append_dropWhile]

theorem after_whole (finish : SuffixHandler)
    (h : Gap w n i rest (out ++ stage none whole) false s)
    (fields : Registers i out none whole s)
    (src : digits (chars (b :: xs)) = (chars whole, chars rest))
    (len : rest.length ≤ xs.length)
    (room : out.length + 9 + 9*rest.length ≤ 4095)
    (enough : reserve + 4 + allowance rest + 2910 ≤ gas + 6*leading rest) :
    Emitted w n out xs.length reserve (decimal false (chars (b :: xs))) (exec gas pc%L.literalTailCheck s) := by
  have bound := spaces_length rest
  unfold allowance at enough
  obtain ⟨k, rfl⟩ := splitGas gas 6
  have point : s.get .X8 = 0 := fields.point
  have flag : s.get .X12 = 0 := h.look.flag
  scan_pc L.literalTailCheck .. L.literalTailCheck_4
  rw [ite_eq_right (by simp [compared_eq, point])]
  scan_pc L.literalTailCheck_8 .. L.literalTailCheck_12
  rw [ite_eq_right (by simp [compared_eq, get_compared, flag])]
  scan_pc L.literalTailCheck_16 .. L.literalTailCheck_20
  have tape := ((h.cmp .X8 0).cmp .X12 0).cmp .X1 46
  have next := ((fields.cmp .X8 0).cmp .X12 0).cmp .X1 46
  by_cases dot : (afterSpaces rest).headD 0 = 46
  · have eq : s.get .X1 = 46 := h.val.trans ((point_char _).mpr dot)
    rw [ite_eq_right (by simp [compared_eq, get_compared, eq])]
    obtain ⟨tail, start⟩ : ∃ tail, afterSpaces rest = 46 :: tail := by
      cases he : afterSpaces rest with
      | nil => rw [he] at dot; contradiction
      | cons c tail => rw [he] at dot; exact ⟨tail, by rw [show c = 46 from dot]⟩
    rw [start, List.length_cons] at bound
    have ready := tape.look
    rw [start] at ready
    exact fraction (gas := k) @finish ready
      (next.keep (Nat.le_add_right _ _) (fun _ _ => rfl)) src start
      (by omega) (by omega) (by unfold allowance; omega)
  · have ne : s.get .X1 ≠ 46#64 := by rw [h.val]; exact mt (point_char _).mp dot
    rw [ite_eq_left (by simp [compared_eq, get_compared, ne])]
    have result := finish (reserve := reserve) (gas := k) tape next room (by
      simp [allowance, fractional]; omega)
    rw [whole_source src dot]
    obtain ⟨v,ys,over,run,len',spec,reached,eq⟩ := result
    exact ⟨v,ys,over,run,by omega,spec,reached,eq⟩

end_images

both_images
namespace Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {reserve : Nat} {whole input rest tail : List UInt8}
open Spec.Tokenizer (chunk decimal digits)

theorem scan_whole (finish : SuffixHandler) (h : Tape w n i (b :: xs) out target s)
    (fields : Registers i out none [] s) (d : digit b) (val : s.get .X1 = CPU.widen b)
    (source : chunk target (char b) (chars xs) = decimal target (chars (b :: xs)))
    (enough : reserve + 4 + allowance xs + 2960 ≤ gas) :
    Chunk w n b xs out target reserve (exec gas pc%L.literalDigit s) := by
  unfold allowance at enough
  obtain ⟨k, rfl⟩ := splitGas gas 37
  have initial : Tape w n i (b :: xs) (out ++ stage none []) target s := by
    simpa [stage, strip] using h
  obtain ⟨g, t, spare, run, next, regs, mark⟩ := read_digit initial fields d val k
  obtain ⟨more, rest, j, l, u, digitText, ok, bound, left, gap, final, go⟩ :=
    (mantissa out none).run next regs mark (gas := g)
      (reserve+4+3024*xs.length+2910) (by omega)
  have size := h.space
  rw [List.length_cons] at size
  have src := digits_cons d digitText
  rw [run, go]
  cases target with
  | false =>
    exact Emitted.chunk (tail := xs)
      (after_whole (whole := b :: more) @finish gap final src (by omega)
        (by omega) (by unfold allowance; omega)) source (Nat.le_refl _)
  | true =>
    have all : ∀ c ∈ b :: more, digit c := by
      intro c hc
      rcases List.mem_cons.mp hc with rfl | mem
      · exact d
      · exact ok c mem
    have := leading_le rest
    have cap : capacity = 255 := rfl
    obtain ⟨a, rfl⟩ := splitGas l 14
    have spec := source.trans (reference_source src all (by simp))
    have done := line_reference (ds := b :: more) gap final (by omega) a
    refine ⟨_, rest, false, by omega, spec, true, _, Or.inl (reference_mode all _ _).symm, ?_, rfl⟩
    rw [packed_chars]
    obtain ⟨j, g, t, ready, fuel, step⟩ := done
    exact ⟨j, g, t, ready, by unfold allowance; omega, step⟩

private theorem budget {a b k l : Nat} (enough : a + (b + 3072) ≤ k + 11 + 27)
    (left : k ≤ l + 8) : a + b + 2960 ≤ l := by
  apply Nat.le_of_add_le_add_right (b := 46)
  rw [Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left (show 2960 + 46 ≤ 3072 by decide) _)
    (Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.add_assoc a b 3072)) enough)
      (Nat.add_le_add_right (Nat.add_le_add_right left 11) 27))

/-- All incoming paths from the main scanner, including a leading
dot, ordinary digits, and textual line numbers. -/
theorem correct_of_suffix (finish : SuffixHandler) : Handler pc%L.decimal := by
  intro w n i b xs out target s gas reserve h pc val enough
  unfold allowance at enough
  rw [List.length_cons, Nat.mul_succ] at enough
  obtain ⟨k, rfl⟩ := splitGas gas 11
  obtain ⟨g, t, left, tape, byte, run⟩ := try_number h pc val k
  rw [run]
  split
  · rename_i yes
    have start := chunk_start pc yes
    obtain ⟨l, rfl⟩ := splitGas g 8
    obtain ⟨u, ready, fields, head, go⟩ := init tape byte l
    rw [go]
    have fuel := budget enough left
    split
    · rename_i dot
      subst b
      obtain ⟨rfl, _⟩ := yes.resolve_left (by simp)
      have initial : Tape w n i (46 :: xs) (out ++ stage none []) false u := by
        simpa [stage, strip] using ready
      have size := h.space
      rw [List.length_cons] at size
      exact Emitted.chunk (tail := xs)
        (fraction (gas := l) (rest := 46 :: xs) @finish initial fields rfl rfl
        (Nat.le_refl _) (by omega) (Nat.le_trans (Nat.add_le_add_left (by decide) _) fuel))
        start (Nat.le_refl _)
    · rename_i ne
      exact scan_whole @finish ready fields ((classify b pc).2.resolve_left ne) head start fuel
  · rename_i no
    exact point_only tape byte no (by unfold allowance; omega)

end Decimal
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
