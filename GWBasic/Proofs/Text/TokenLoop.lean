import GWBasic.Proofs.Text.Resolve
import GWBasic.Proofs.Interactive.Decimal

/-! Composition of the text scanner. Each quoted handler consumes at
least the first byte. The independent specification determines both
the remaining input and the mode of the next iteration. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended

open Core AArch64
open Text (chunkBytes stream)
open Reader (chars)
open Spec.Tokenizer (chunk nextMode scanLine)

variable {w : Environment} {n i gas reserve : Nat}
  {xs out : List UInt8} {b : UInt8} {target : Bool} {s : CPU.State}

def TokenStep (w : Environment) (n : Nat) (b : UInt8) (xs out : List UInt8)
    (target : Bool) (reserve : Nat) (run : Outcome) : Prop :=
  ∃ (ts : Spec.Code) (tail : List UInt8) (overflow : Bool),
    tail.length ≤ xs.length ∧ chunk target (char b) (chars xs) = (ts, chars tail, overflow) ∧
    ∃ (actual : Bool) (rest : Outcome),
      ModeOK (nextMode target (char b) ts (chars tail) Spec.textKeywords) actual tail ∧
      Reached w n tail (out ++ chunkBytes (char b) ts) actual
        textpc%L.scan (reserve + 4 + allowance tail) rest ∧
      run = if overflow then warning rest else rest

theorem literal_step {run} (ordinary : (char b).isAlpha = false)
    (h : Chunk w n b xs out target reserve run) :
    TokenStep w n b xs out target reserve run := by
  simpa only [TokenStep, Chunk, Text.literal_mode ordinary, Text.chunkBytes_literal ordinary] using h

namespace Names

set_option maxRecDepth 8192 in
theorem correct (h : Tape w n i (b :: xs) out target s) (pc : tokenPC b = textpc%L.word)
    (val : s.get .X1 = CPU.widen (upper b))
    (enough : reserve + 4 + allowance (b :: xs) ≤ gas + 27) :
    TokenStep w n b xs out target reserve (exec gas textpc%L.word s) := by
  let size := (xs.takeWhile nameChar).length
  let tail := xs.drop size
  have count : size ≤ xs.length := (List.takeWhile_prefix _).length_le
  have length : (takeName b xs).length = size + 1 := rfl
  have drop : tail.length = xs.length - size := List.length_drop
  unfold allowance at enough
  rw [List.length_cons] at enough
  obtain ⟨k, rfl⟩ : ∃ k, gas = k + 1 + (takeName b xs).length * 21 + 1 :=
    ⟨gas - ((size+1)*21+2), by omega⟩
  obtain ⟨j, g, t, room, ready, run⟩ := read h val k
  have budget : reserve + 4 + allowance tail + 1597 + 1026 ≤ g := by
    unfold allowance; omega
  have spaced : (takeName b xs).map upper = [71,79] →
      reserve + 4 + allowance tail + 1597 + 1064 + 1026 ≤ g := by
    intro eq
    have len := congrArg List.length eq
    rw [List.length_map, length] at len
    change size + 1 = 2 at len
    unfold allowance; omega
  obtain ⟨ts, rest, actual, bound, spec, mode, go⟩ :=
    resolve_word (name := (xs.takeWhile nameChar).map upper) pc ready budget spaced
  rw [run]
  refine ⟨ts, rest, false, Nat.le_trans bound (by rw [List.length_drop]; omega),
    ?_, actual, exec g textpc%L.matchKeyword_4 t, mode, go, rfl⟩
  have eq := word_spec pc xs target
  dsimp only at eq
  change resolve ((takeName b xs).map upper) (xs.drop (xs.takeWhile nameChar).length) (lookupName ((takeName b xs).map upper)) = _ at spec
  rw [spec] at eq
  exact eq

end Names

private theorem next (h : Tape w n i (b :: xs) out target s)
    (enough : reserve + 4 + allowance (b :: xs) ≤ gas) :
    TokenStep w n b xs out target reserve (exec gas textpc%L.scan s) := by
  have branches : ∀ c : UInt8, tokenPC c = textpc%L.word ∨
      (char c).isAlpha = false ∧ tokenPC c ∈ [textpc%L.literalTail, textpc%L.quoted,
        textpc%L.scan_56, textpc%L.copyChar, textpc%L.basedPrefix, textpc%L.decimal] := by
    decide +kernel
  obtain ⟨g, rfl⟩ := splitGas gas 27 (by
    unfold allowance at enough
    rw [List.length_cons] at enough
    omega)
  obtain ⟨k, t, left, ready, byte, run⟩ := dispatch h g
  rw [run]
  rcases branches b with name | ⟨other, pc⟩
  · rw [name]
    exact Names.correct ready name byte (by omega)
  · have any : Handler (tokenPC b) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at pc
      rcases pc with e | e | e | e | e | e <;> rw [e]
      · exact @comment
      · exact @quoted
      · exact @question
      · exact @punctuation_copy
      · exact @Radix.correct
      · exact @Decimal.correct
    exact literal_step other (any ready rfl byte (by omega))

def Staged (w : Environment) (n : Nat) (out : List UInt8) (reserve : Nat)
    (bytes : List UInt8) (warnings : Nat) (run : Outcome) : Prop :=
  ∃ (j g : Nat) (t : CPU.State) (mode : Bool),
    Tape w n j [] (out ++ bytes) mode t ∧ reserve ≤ g ∧
    run = Nat.repeat warning warnings (exec g textpc%L.scanned t)

private theorem done (h : Tape w n i [] out target s) (enough : reserve + 4 ≤ gas) :
    Staged w n out reserve [] 0 (exec gas textpc%L.scan s) := by
  obtain ⟨g, rfl⟩ := splitGas gas 4
  refine ⟨i, g, peeking s, target, ?_, by omega, scan.endOfText h g⟩
  simpa only [List.append_nil] using (peek h).1

private theorem mode_ok {a b} (h : ModeOK a b xs) (fuel : Nat) :
    scanLine.loop Spec.textKeywords fuel a (chars xs) =
      scanLine.loop Spec.textKeywords fuel b (chars xs) ∧
    stream fuel a (chars xs) = stream fuel b (chars xs) := by
  rcases h with rfl | rfl | first
  · exact ⟨rfl, rfl⟩
  · cases fuel <;> exact ⟨rfl, rfl⟩
  · cases xs with
    | nil => contradiction
    | cons c xs =>
      obtain rfl := Option.some.inj first
      cases fuel <;> cases a <;> cases b <;> exact ⟨rfl, rfl⟩

theorem loop (fuel : Nat) (count : xs.length ≤ fuel)
    (h : Tape w n i xs out target s) (enough : reserve + 4 + allowance xs ≤ gas) :
    Staged w n out reserve (stream fuel target (chars xs))
      (scanLine.loop Spec.textKeywords fuel target (chars xs)).2 (exec gas textpc%L.scan s) := by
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
        next h enough
      rw [List.length_cons] at count
      obtain ⟨idx, left, t, mode, ready, floor, after⟩ := ih (xs := tail) (by omega) kept spare
      change Staged _ _ _ _ (stream _ _ (char b :: chars xs))
        (scanLine.loop Spec.textKeywords _ _ (char b :: chars xs)).2 _
      rw [stream, scanLine.loop, spec]
      dsimp only
      obtain ⟨same, bytes⟩ := mode_ok compatible fuel
      rw [same, bytes]
      refine ⟨idx, left, t, mode, ?_, floor, ?_⟩
      · simpa only [List.append_assoc] using ready
      · rw [run, go, after]
        cases overflow <;> rfl

end GWBasic.Proofs.Interactive.Entry.Scan.Extended
