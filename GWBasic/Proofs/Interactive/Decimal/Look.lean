import GWBasic.Proofs.Interactive.Decimal.ReadDigit

/-! Digit and exponent scans have the same lookahead behavior.
X2 scans across spaces. X4 stays at the end of the last digit, so
spaces that are not part of the number can be returned to LIST. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Spec.Workspace} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

variable {pc scan stop : Int64} {rest : List UInt8}

structure Look (pc scan stop : Int64) : Prop where
  blank : ∀ {w n i xs out target s}, Tape w n i (32 :: xs) out target s → ∀ gas,
    ∃ t, Frame s t [.X1, .X2, .X27] ∧ Tape w n (i+1) xs out target t ∧
      exec (gas+6) pc s = exec gas pc t
  test : ∀ {w n i xs out target s}, Tape w n i xs out target s → xs.headD 0 ≠ 32 → ∀ gas,
    ∃ g t, gas ≤ g ∧ Frame s t [.X1, .X2, .X27] ∧ Tape w n i xs out target t ∧
      t.get .X1 = CPU.widen (xs.headD 0) ∧
      exec (gas+8) pc s = exec g (if digit (xs.headD 0) then scan else stop) t

def inspected (s : CPU.State) := compared (loaded s) .X1 32

private theorem inspected_frame (s : CPU.State) : Frame s (inspected s) [.X1, .X2, .X27] :=
  ((Frame.refl.put (by decide)).put (by decide)).cmp

private theorem make_look {blank test last : Int64} (a b : Test.Case)
    (cmp : ∀ s gas, exec (gas+4) pc s =
      exec gas (if (loaded s).get .X1 = 32 then blank else test) (inspected s))
    (next : ∀ s gas, exec (gas+2) blank s = exec gas pc (advance s))
    (chain : Test.Chain .X1 last test [a, b])
    (correct : ∀ c : UInt8, Test.select last (CPU.widen c) [a, b] =
        if digit c then scan else stop) : Look pc scan stop := by
  constructor
  · intro w n i xs out target s h gas
    have eq : (loaded s).get .X1 = 32 := loaded_byte h
    rw [cmp, ite_eq_left eq, next]
    exact ⟨_, (inspected_frame s).put (by decide), (h.load.cmp .X1 32).advance, rfl⟩
  · intro w n i xs out target s h head gas
    have ne : (loaded s).get .X1 ≠ 32 := by
      rw [loaded_byte h]; exact mt (byte_eq (v := 32)).mp head
    rw [cmp, ite_eq_right ne]
    obtain ⟨g, t, enough, fr, run⟩ := chain.run (inspected s) gas
    have val : (inspected s).get .X1 = CPU.widen (xs.headD 0) := loaded_byte h
    rw [val, correct] at run
    exact ⟨g, t, enough, (inspected_frame s).trans (fr.weaken (by decide)),
      tape_frame (h.load.cmp .X1 32) fr, (fr.reg _ (by decide)).trans val, run⟩

theorem literal_look : Look pc%L.literalSpaces pc%L.literalDigit pc%L.literalTailCheck := by
  refine make_look (blank := pc%L.literalSpaces_16) (test := pc%L.literalNext) (last := pc%L.literalTailCheck)
    ⟨.lt, 48, pc%L.literalTailCheck⟩ ⟨.lt, 58, pc%L.literalDigit⟩ ?_ ?_ ?_ ?_
  · intro s gas
    execute_pc L.literalSpaces .. L.literalSpaces_12
    simp [inspected, loaded, get_put, read_put, compared_eq]
  · intro s gas
    execute_pc L.literalSpaces_16 .. L.literalSpaces_20
    rfl
  · test_chain L.literalNext to L.literalTailCheck
  · decide +kernel

theorem exponent_look : Look pc%L.exponentChar pc%L.exponentChar_32 pc%L.exponentEnd := by
  refine make_look (blank := pc%L.exponentBlank) (test := pc%L.exponentChar_16) (last := pc%L.exponentChar_32)
    ⟨.lt, 48, pc%L.exponentEnd⟩ ⟨.ge, 58, pc%L.exponentEnd⟩ ?_ ?_ ?_ ?_
  · intro s gas
    execute_pc L.exponentChar .. L.exponentChar_12
    simp [inspected, loaded, get_put, read_put, compared_eq]
  · intro s gas
    execute_pc L.exponentBlank .. L.exponentBlank_4
    rfl
  · test_chain L.exponentChar_16 to L.exponentChar_32
  · decide +kernel

theorem Look.run (check : Look pc scan stop) (k : Nat)
    (h : Tape w n i (List.replicate k 32 ++ rest) out target s)
    (first : rest.headD 0 ≠ 32) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Frame s t [.X1, .X2, .X27] ∧ Tape w n (i+k) rest out target t ∧
      t.get .X1 = CPU.widen (rest.headD 0) ∧
      exec (gas+8+6*k) pc s = exec g (if digit (rest.headD 0) then scan else stop) t := by
  induction k generalizing i s with
  | zero => simpa using check.test h first gas
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append] at h
    obtain ⟨t, fr, next, run⟩ := check.blank h (gas+8+6*k)
    obtain ⟨g, u, enough, fu, ready, byte, run'⟩ := ih next
    rw [Nat.mul_succ, ← Nat.add_assoc (gas+8), run, run']
    rw [show i + (k+1) = i + 1 + k by omega]
    exact ⟨g, u, enough, fr.trans fu, ready, byte, rfl⟩

/-- Two legal readings of the same memory, selected by X2 and X4. -/
def reset (s : CPU.State) := s.put .X2 (s.get .X4)

structure Gap (w : Spec.Workspace) (n i : Nat) (xs out : List UInt8)
    (target : Bool) (s : CPU.State) : Prop where
  saved : Tape w n i xs out target (reset s)
  look : Tape w n (i + leading xs) (afterSpaces xs) out target s
  val : s.get .X1 = CPU.widen ((afterSpaces xs).headD 0)

theorem Gap.bookmark (h : Gap w n i xs out target s) : s.get .X4 = .ofNat 64 i := by
  simpa [reset, get_put] using h.saved.source

theorem reset_frame (h : Tape w n i xs out target s) (fr : Frame s t [.X1, .X2, .X27])
    (pos : s.get .X4 = .ofNat 64 i) : Tape w n i xs out target (reset t) := by
  refine h.keep fr.mem ?_
  intro r hr
  by_cases two : XReg.X2 = r
  · subst r
    simp [reset, get_put, fr.reg .X4 (by decide), pos, h.source]
  · have one : r ≠ .X1 := by rintro rfl; revert hr; decide
    have temp : r ≠ .X27 := by rintro rfl; revert hr; decide
    rw [reset, get_put, ite_eq_right two, fr.reg _ (by simp [Ne.symm two, one, temp])]

theorem spaces_spec (k : Nat) (first : rest.headD 0 ≠ 32) :
    leading (List.replicate k 32 ++ rest) = k ∧
    afterSpaces (List.replicate k 32 ++ rest) = rest := by
  induction k with
  | zero =>
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | cons b xs =>
      change b ≠ 32 at first
      simp [leading, afterSpaces, first]
  | succ k ih =>
    simp [List.replicate_succ, leading, afterSpaces] at ih ⊢
    exact ih

end GWBasic.Proofs.Interactive.Entry.Scan.Decimal
