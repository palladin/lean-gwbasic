import GWBasic.Proofs.Interactive.KeywordTable

/-! Character-by-character keyword comparison. A mismatch can occur at
any byte. In every case the input and both ends of the candidate are
preserved, so the next keyword can start reading at X14 again. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Names

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)

variable {w : Environment} {n i gas : Nat} {xs out name : List UInt8}
  {target : Bool} {s : CPU.State}

theorem Candidate.put (h : Candidate w n i xs out name target s) (r : XReg) (v : Word)
    (allowed : r = .X20 ∨ r = .X27 ∨ r = .X1 := by decide) :
    Candidate w n i xs out name target (s.put r v) := by
  rcases allowed with rfl | rfl | rfl
  all_goals
    refine ⟨h.toTape.put _ _, ?_, ?_⟩ <;> simp [get_put, h.start, h.size]

theorem Candidate.cmp (h : Candidate w n i xs out name target s) (r : XReg) (v : Word) :
    Candidate w n i xs out name target (compared s r v) :=
  ⟨h.toTape.cmp _ _, h.start, h.size⟩

theorem Candidate.room (h : Candidate w n i xs out name target s) :
    61440 + out.length + name.length < 65536 := by
  rw [Nat.add_assoc, ← List.length_append]
  exact h.toTape.room

theorem Candidate.peek (h : Candidate w n i xs out name target s) (b : UInt8) :
    Candidate w n i xs out name target (peek20 s b) :=
  ((h.put .X27 _).put .X1 _).cmp .X1 _

theorem Letters.run {pc stop miss expected a actual}
    (code : Letters miss pc stop expected) (h : Candidate w n i xs out name target s)
    (same : List.length actual = expected.length) (buf : bytesAt s a actual)
    (cursor : s.get .X20 = .ofNat 64 a) (fits : a + actual.length < 65536) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Candidate w n i xs out name target t ∧
      exec (gas + expected.length * 5) pc s = exec g (if actual = expected then stop else miss) t := by
  induction code generalizing a actual s with
  | done =>
    have := List.eq_nil_of_length_eq_zero same
    subst actual
    exact ⟨gas, s, Nat.le_refl _, h, rfl⟩
  | @cons pc advance next stop b bs check inc _ ih =>
    cases actual with
    | nil => simp at same
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at same fits
      obtain ⟨byte, rest⟩ := bytesAt.cons.mp buf
      let t := peek20 s b
      have test : t.equal = true ↔ c = b := by
        change ((peek20 s b).get .X1 == CPU.widen b) = true ↔ _
        simp only [peek20, get_compared, get_put, ite_true, cursor,
          small_mask (show a < 65536 by omega), byte, beq_iff_eq, byte_eq]
      rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc, check]
      by_cases yes : c = b
      · clear byte
        subst c
        rw [test.mpr rfl, ite_eq_right (show ¬(!true) = true by decide), inc]
        let u := t.put .X20 (t.get .X20 + 1)
        have pos : u.get .X20 = .ofNat 64 (a + 1) := by
          have atByte : t.get .X20 = .ofNat 64 a := by
            simp [t, peek20, get_compared, get_put, cursor]
          unfold u; rw [get_put, ite_eq_left rfl, atByte, BitVec.ofNat_add]; rfl
        obtain ⟨g, v, room, ready, run⟩ := ih ((h.peek b).put .X20 _) same
          (rest.same (t := u) rfl) pos (by omega)
        refine ⟨g, v, room, ready, ?_⟩
        simpa only [List.cons.injEq, true_and] using run
      · have off : (!t.equal) = true := by simp [← Bool.not_eq_true, test, yes]
        rw [ite_eq_left off, ite_eq_right (show c :: cs ≠ b :: bs from fun eq => yes (List.cons.inj eq).1)]
        exact ⟨gas + bs.length * 5 + 1, t, by omega, h.peek b, rfl⟩

theorem Compare.run {pc hit miss expected}
    (code : Compare pc hit miss expected) (h : Candidate w n i xs out name target s)
    (small : expected.length < 65536) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Candidate w n i xs out name target t ∧
      exec (gas + expected.length * 5 + 3) pc s = exec g (if name = expected then hit else miss) t := by
  obtain ⟨check, move, letters⟩ := code
  let t := compared s .X6 (.ofNat 64 expected.length)
  have size : t.equal = true ↔ name.length = expected.length := by
    change (s.get .X6 == .ofNat 64 expected.length) = true ↔ _
    rw [beq_iff_eq, h.size, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    have := h.room
    omega
  dsimp only at check
  rw [check]
  by_cases same : name.length = expected.length
  · rw [size.mpr same, ite_eq_right (show ¬(!true) = true by decide), move]
    let u := t.put .X20 (t.get .X14)
    have pos : u.get .X20 = .ofNat 64 (61440 + out.length) := by
      simp [u, t, get_put, get_compared, h.start]
    exact letters.run ((h.cmp _ _).put .X20 _) same
      ((bytesAt.append.mp h.staged).2.same (t := u) rfl) pos h.room gas
  · have off : (!t.equal) = true := by simp [← Bool.not_eq_true, size, same]
    rw [ite_eq_left off, ite_eq_right (show name ≠ expected from fun eq => same (congrArg List.length eq))]
    exact ⟨gas + expected.length * 5 + 1, t, by omega, h.cmp _ _, rfl⟩

end Names
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
