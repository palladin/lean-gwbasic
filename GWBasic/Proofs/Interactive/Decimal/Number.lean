import GWBasic.Proofs.Interactive.Decimal.Value

/-! Composition at literalSuffix. The proof charges the final spaces
only once. Each fractional digit also pays for one division by ten. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Spec.Workspace} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {reserve : Nat} {whole input rest tail : List UInt8}
open Spec.Tokenizer (chunk decimal digits)

def Emitted (w : Spec.Workspace) (n : Nat) (out : List UInt8) (limit reserve : Nat)
    (answer : Spec.Code × List Char × Bool) (run : Cycle Model.State) : Prop :=
  ∃ (v : Spec.Value) (tail : List UInt8) (overflow : Bool) (rest : Cycle Model.State),
    tail.length ≤ limit ∧ answer = ([.numeric v], chars tail, overflow) ∧
    Reached w n tail (out ++ tokenBytes (.numeric v)) false pc%L.scan
      (reserve + 4 + allowance tail) rest ∧ run = if overflow then warning rest else rest

theorem Emitted.chunk {run : Cycle Model.State} {answer}
    (result : Emitted w n out tail.length reserve answer run)
    (src : chunk false (char b) (chars xs) = answer) (le : tail.length ≤ xs.length) :
    Chunk w n b xs out false reserve run := by
  obtain ⟨v, ys, overflow, rest, len, spec, ready, eq⟩ := result
  refine ⟨[.numeric v], ys, overflow, by omega, src.trans spec, false, rest,
    Or.inl rfl, ?_, eq⟩
  simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil] using ready

def SuffixHandler : Prop :=
  ∀ {w n i xs out p ds s gas reserve},
    Gap w n i xs (out ++ stage p ds) false s → Registers i out p ds s →
    out.length + 9 + 9 * xs.length ≤ 9 * capacity →
    reserve + 4 + allowance xs + 2900 + 64 * fractional p ds ≤ gas + 6 * leading xs →
    Emitted w n out xs.length reserve (literal p ds xs) (exec gas pc%L.literalSuffix s)

theorem at_point (h : Tape w n i (46 :: xs) (out ++ stage none whole) false s)
    (fields : Registers i out none whole s) (gas : Nat) :
    ∃ t, Tape w n (i+1) xs (out ++ stage (some whole) []) false t ∧
      Registers (i+1) out (some whole) [] t ∧ t.get .X4 = .ofNat 64 (i+1) ∧
      exec (gas+4) pc%L.literalPoint s = exec gas pc%L.literalSpaces t := by
  execute_pc L.literalPoint .. L.literalPoint_12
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
    (source : chunk false (char b) (chars xs) = decimal false (chars (b :: xs)))
    (src : digits (chars (b :: xs)) = (chars whole, chars rest))
    (dot : afterSpaces rest = 46 :: tail) (len : tail.length ≤ xs.length)
    (room : out.length + 9 + 9*tail.length ≤ 9*capacity)
    (enough : reserve + 4 + allowance tail + 2920 ≤ gas) :
    Chunk w n b xs out false reserve (exec gas pc%L.literalPoint s) := by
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
  execute_pc L.literalTailCheck .. L.literalTailCheck_4
  rw [ite_eq_left (by simp [compared_eq, ne])]
  have result := finish (reserve := reserve) (gas := l) (gap.cmp .X8 0)
    (final.cmp .X8 0) (by omega) (by
    simp [allowance, fractional]; omega)
  exact result.chunk (tail := after) (source.trans (point_source src dot digitText)) (by omega)

theorem spaces_length (xs : List UInt8) :
    leading xs + (afterSpaces xs).length = xs.length := by
  unfold leading afterSpaces
  rw [← List.length_append, List.takeWhile_append_dropWhile]

theorem after_whole (finish : SuffixHandler)
    (h : Gap w n i rest (out ++ stage none whole) false s)
    (fields : Registers i out none whole s)
    (source : chunk false (char b) (chars xs) = decimal false (chars (b :: xs)))
    (src : digits (chars (b :: xs)) = (chars whole, chars rest))
    (len : rest.length ≤ xs.length)
    (room : out.length + 9 + 9*rest.length ≤ 9*capacity)
    (enough : reserve + 4 + allowance rest + 2910 ≤ gas + 6*leading rest) :
    Chunk w n b xs out false reserve (exec gas pc%L.literalTailCheck s) := by
  have bound := spaces_length rest
  unfold allowance at enough
  obtain ⟨k, rfl⟩ := splitGas gas 6
  have point : s.get .X8 = 0 := fields.point
  have flag : s.get .X12 = 0 := h.look.flag
  execute_pc L.literalTailCheck .. L.literalTailCheck_4
  rw [ite_eq_right (by simp [compared_eq, point])]
  execute_pc L.literalTailCheck_8 .. L.literalTailCheck_12
  rw [ite_eq_right (by simp [compared_eq, get_compared, flag])]
  execute_pc L.literalTailCheck_16 .. L.literalTailCheck_20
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
      (next.keep (Nat.le_add_right _ _) (fun _ _ => rfl)) source src start
      (by omega) (by omega) (by unfold allowance; omega)
  · have ne : s.get .X1 ≠ 46#64 := by rw [h.val]; exact mt (point_char _).mp dot
    rw [ite_eq_left (by simp [compared_eq, get_compared, ne])]
    have result := finish (reserve := reserve) (gas := k) tape next room (by
      simp [allowance, fractional]; omega)
    exact result.chunk (tail := rest) (source.trans (whole_source src dot)) len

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
    exact after_whole (whole := b :: more) @finish gap final source src (by omega)
      (by omega) (by unfold allowance; omega)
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
    refine ⟨_, rest, false, by omega, spec, true, _, Or.inl (reference_mode all _).symm, ?_, rfl⟩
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
      exact fraction (gas := l) (rest := 46 :: xs) @finish initial fields start rfl rfl
        (Nat.le_refl _) (by omega) (Nat.le_trans (Nat.add_le_add_left (by decide) _) fuel)
    · rename_i ne
      exact scan_whole @finish ready fields ((classify b pc).2.resolve_left ne) head start fuel
  · rename_i no
    exact point_only tape byte no (by unfold allowance; omega)

end GWBasic.Proofs.Interactive.Entry.Scan.Decimal
