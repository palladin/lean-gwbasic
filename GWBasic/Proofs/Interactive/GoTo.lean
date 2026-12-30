import GWBasic.Proofs.Interactive.GoBoundary

/-! The wide GOTO spelling accepts GO followed by two or more
spaces and TO even when a name character follows directly. With one
space the final boundary is required. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Names.Go

open GWBasic.Core GWBasic.AArch64
open Reader (chars tokens)
open Spec.Tokenizer (spacedGoto)

variable {w : Environment} {n i k gas reserve : Nat} {xs out rest : List UInt8}
  {target : Bool} {s : CPU.State}

def afterO (k : Nat) (xs : List UInt8) :=
  if upper (xs.headD 0) = 79 then
    if 4 ≤ k + 1 ∨ nameChar (xs.tail.headD 0) = false then some xs.tail else none
  else none

def afterT (k : Nat) (xs : List UInt8) :=
  if upper (xs.headD 0) = 84 then afterO (k+1) xs.tail else none

private theorem readO (h : Probe w n i xs out target k rest s)
    (val : s.get .X1 = CPU.widen (rest.headD 0)) (enough : reserve + allowance xs + 35 ≤ gas) :
    Result w n xs out target reserve (exec gas pc%L.expectT_20 s) (afterO k rest) := by
  obtain ⟨a, rfl⟩ := splitGas gas 7
  obtain ⟨g, t, room, ready, step⟩ := Probe.test expectO_valid h val (toO _) a
  change exec (a + 7) pc%L.expectT_20 s = _ at step
  rw [step, afterO]
  split
  · rename_i yes
    cases rest with
    | nil => exact False.elim ((by decide : upper 0 ≠ 79) yes)
    | cons b tail =>
      obtain ⟨c, rfl⟩ := splitGas g 1
      rw [more (step%L.expectO_8 _)]
      exact checkBoundary ready.advance (by omega)
  · exact ⟨i, g, t, ready.toTape, by omega, rfl⟩

private theorem readT (h : Probe w n i xs out target k rest s)
    (val : s.get .X1 = CPU.widen (rest.headD 0)) (enough : reserve + allowance xs + 45 ≤ gas) :
    Result w n xs out target reserve (exec gas pc%L.foldT s) (afterT k rest) := by
  obtain ⟨a, rfl⟩ := splitGas gas 7
  obtain ⟨g, t, room, ready, step⟩ := Probe.test expectT_valid h val (toT _) a
  change exec (a + 7) pc%L.foldT s = _ at step
  rw [step, afterT]
  split
  · rename_i yes
    cases rest with
    | nil => exact False.elim ((by decide : upper 0 ≠ 84) yes)
    | cons b tail =>
      obtain ⟨c, rfl⟩ := splitGas g 3
      rw [more (step%L.expectT_8 _), more (step%L.expectT_12 _), more (step%L.expectT_16 _), get_put, ite_eq_left rfl, read_put]
      have answer := readO ready.advance.read.1 ready.advance.read.2 (gas := c) (reserve := reserve) (by omega)
      simpa only [read20, get_put, ite_true, read_put, List.tail_cons] using answer
  · exact ⟨i, g, t, ready.toTape, by omega, rfl⟩

theorem suffix {k : Nat} {xs tail} (eq : afterT k xs = some tail) : tail <:+ xs := by
  unfold afterT afterO at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  cases eq
  exact (List.tail_suffix _).trans (List.tail_suffix _)

private theorem drop_spaces (k : Nat) (rest : List UInt8) (first : rest.headD 0 ≠ 32) :
    (chars (List.replicate k 32 ++ rest)).dropWhile (· == ' ') = chars rest := by
  induction k with
  | zero =>
    rw [List.replicate_zero, List.nil_append]
    cases rest with
    | nil => rfl
    | cons b tail =>
      change b ≠ 32 at first
      change (char b :: chars tail).dropWhile (· == ' ') = _
      rw [List.dropWhile_cons, show (char b == ' ') = (b == 32) from char_is b 32,
        ite_eq_right (mt beq_iff_eq.mp first)]
      rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append]
    exact ih

private theorem spelled (k : Nat) (rest : List UInt8) (first : rest.headD 0 ≠ 32) :
    spacedGoto (chars (List.replicate (k+1) 32 ++ rest)) =
      (afterT (k+1) rest).map chars := by
  have two : ((chars (List.replicate k 32 ++ rest)).head? == some ' ') = decide (1 ≤ k) := by
    cases k with
    | zero =>
      rw [List.replicate_zero, List.nil_append]
      cases rest with
      | nil => rfl
      | cons b xs =>
        change b ≠ 32 at first
        change (char b == ' ') = false
        rw [show (char b == ' ') = (b == 32) from char_is b 32, beq_eq_false_iff_ne.mpr first]
    | succ k => rw [List.replicate_succ, List.cons_append]; rfl
  rw [List.replicate_succ, List.cons_append]
  change spacedGoto (' ' :: chars (List.replicate k 32 ++ rest)) = _
  rw [spacedGoto]
  rw [drop_spaces k rest first]
  cases rest with
  | nil => rfl
  | cons t more =>
    have test : ∀ b : UInt8, ((char b).toUpper == 'T') = decide (upper b = 84) ∧
        ((char b).toUpper == 'O') = decide (upper b = 79) := by decide +kernel
    cases more with
    | nil =>
      change none = (afterT (k+1) [t]).map chars
      unfold afterT
      split <;> rfl
    | cons o tail =>
      have word : (chars tail).head?.any Spec.wordChar = nameChar (tail.headD 0) := by
        cases tail <;> rfl
      have wide : 4 ≤ k + 1 + 1 + 1 ↔ 1 ≤ k := by omega
      change (do
        guard ((char t).toUpper == 'T' && (char o).toUpper == 'O')
        guard ((chars (List.replicate k 32 ++ t :: o :: tail)).head? == some ' ' ||
          !(chars tail).head?.any Spec.wordChar)
        return chars tail) = _
      rw [(test t).1, (test o).2, two, word]
      simp only [afterT, afterO, List.headD_cons, List.tail_cons, wide]
      by_cases a : upper t = 84 <;> by_cases b : upper o = 79 <;>
        by_cases c : 1 ≤ k <;> cases d : nameChar (tail.headD 0) <;>
          simp [a, b, c, guard]

theorem check (h : Candidate w n i xs out [71,79] target s)
    (enough : reserve + allowance xs + 1584 ≤ gas) :
    ∃ choice : Option (List UInt8),
      spacedGoto (chars xs) = choice.map chars ∧
      (∀ ys, choice = some ys → ys <:+ xs) ∧
      Result w n xs out target reserve (exec gas goSuffix s) choice := by
  obtain ⟨count, tail, parts, first⟩ := split_input xs
  have bound := h.bound
  unfold capacity at bound
  rw [parts, List.length_append, List.length_replicate] at bound
  obtain ⟨g, rfl⟩ : ∃ g, gas = g + 4 + count * 6 + 1 + 4 :=
    ⟨gas-(count*6+9), by omega⟩
  obtain ⟨t, ready, look, step⟩ := firstByte h (g + 4 + count * 6 + 1)
  rw [step]
  cases count with
  | zero =>
    rw [List.replicate_zero, List.nil_append] at parts
    subst xs
    rw [ite_eq_right first]
    refine ⟨none, ?_, by simp, _, _, _, ready, by omega, rfl⟩
    cases tail with
    | nil => rfl
    | cons b tail =>
      have ne : char b ≠ ' ' := by
        intro eq
        apply first
        exact beq_iff_eq.mp ((char_is b 32).symm.trans (beq_iff_eq.mpr eq))
      change spacedGoto (char b :: chars tail) = none
      rw [spacedGoto]
      exact fun _ eq => ne (List.cons.inj eq).1
  | succ k =>
    have yes : xs.headD 0 = 32 := by rw [parts, List.replicate_succ, List.cons_append]; rfl
    rw [ite_eq_left yes, more (goStep68 _)]
    subst xs
    obtain ⟨v, seen, head, go⟩ := spaces (k+1) look first g
    rw [go]
    rw [Nat.zero_add] at seen
    refine ⟨afterT (k+1) tail, spelled k tail first, fun ys eq =>
      (suffix eq).trans (List.suffix_append _ _), ?_⟩
    exact readT seen head (by omega)

end Names.Go
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
