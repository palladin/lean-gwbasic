import GWBasic.Proofs.Interactive.RadixDigit
import GWBasic.Proofs.Interactive.Keywords

/-! The name scanner builds an uppercase candidate in the token area.
X14 remains at its beginning, so the recognizer can replace it with a
single token or leave the name unchanged. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Names

open GWBasic.Core GWBasic.AArch64
open Reader (chars tokens)
open Kraken.AArch64 (XReg)

verify_pc L.wordChar_16 .. L.matchKeyword
verify_decision wordPath L.wordChar_24 .. L.wordSuffix_20

def nameChar (b : UInt8) := Spec.wordChar (char b)
def takeName (b : UInt8) (xs : List UInt8) := b :: xs.takeWhile nameChar

private theorem next_spec (b : UInt8) (v : Word) :
    wordPath.eval (CPU.widen b) v =
      (if nameChar b then pc%L.wordChar else pc%L.matchKeyword, CPU.widen (upper b)) := by
  have check : ∀ b : UInt8, wordPath.eval (CPU.widen b) 0 =
      (if nameChar b then pc%L.wordChar else pc%L.matchKeyword, CPU.widen (upper b)) := by decide +kernel
  exact check b

variable {w : Environment} {n i gas : Nat} {xs out : List UInt8}
  {target : Bool} {s : CPU.State} {b : UInt8}

private theorem one (h : Tape w n i (b :: xs) out target s)
    (val : s.get .X1 = CPU.widen (upper b)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Tape w n (i+1) xs (out ++ [upper b]) target t ∧
      t.get .X14 = s.get .X14 ∧ t.get .X1 = CPU.widen (upper (xs.headD 0)) ∧
      exec (gas + 21) pc%L.wordChar s = exec g (if nameChar (xs.headD 0) then pc%L.wordChar else pc%L.matchKeyword) t := by
  have ready := (h.push (upper b)).load
  obtain ⟨g, t, enough, ok, same, byte, run⟩ :=
    branch wordPath_valid ready gas (gas := gas+15)
      (Nat.le_refl _)
  rw [loaded_byte (h.push _), next_spec] at byte run
  have link := (same .X14 (by decide)).trans ((loaded_reg _ .X14).trans (push_reg _ _ _ _ .X14))
  refine ⟨g, t, enough, ok, link, byte, ?_⟩
  rw [wordChar.push h val, more (step%L.wordChar_16 _), more (step%L.wordChar_20 _)]
  simp only [loaded, get_put, ite_true, read_put] at run ⊢
  exact run

theorem candidate (h : Tape w n i (b :: xs) out target s)
    (val : s.get .X1 = CPU.widen (upper b)) (gas : Nat) :
    ∃ j g t, gas ≤ g ∧
      Tape w n j (xs.drop (xs.takeWhile nameChar).length)
        (out ++ (takeName b xs).map upper) target t ∧
      t.get .X14 = s.get .X14 ∧
      exec (gas + (takeName b xs).length * 21) pc%L.wordChar s = exec g pc%L.matchKeyword t := by
  induction xs generalizing s i out gas b with
  | nil =>
    obtain ⟨g, t, enough, kept, link, _, run⟩ := one h val gas
    exact ⟨_, g, t, enough, kept, link, run⟩
  | cons c xs ih =>
    unfold takeName
    rw [List.takeWhile_cons]
    split
    · rename_i yes
      let k := gas + (takeName c xs).length * 21
      obtain ⟨g, t, enough, kept, link, head, run⟩ := one h val k
      rw [List.headD_cons, ite_eq_left yes] at run
      unfold k at enough
      obtain ⟨a, rfl⟩ : ∃ a, g = a + (takeName c xs).length * 21 :=
        ⟨g - (takeName c xs).length * 21, by omega⟩
      obtain ⟨j, g, u, spare, ready, cursor, more⟩ := ih kept head a
      refine ⟨j, g, u, by omega, ?_, cursor.trans link, ?_⟩
      · simpa only [takeName, List.append_assoc, List.singleton_append, List.map_cons,
          List.length_cons, List.drop_succ_cons] using ready
      · rw [List.length_cons, Nat.succ_mul, ← Nat.add_assoc]
        exact run.trans more
    · rename_i no
      obtain ⟨g, t, enough, kept, link, _, run⟩ := one h val gas
      rw [List.headD_cons, ite_eq_right no] at run
      exact ⟨_, g, t, enough, kept, link, run⟩

structure Candidate (w : Environment) (n i : Nat) (xs out name : List UInt8)
    (target : Bool) (s : CPU.State) : Prop extends Tape w n i xs (out ++ name) target s where
  start : s.get .X14 = .ofNat 64 (61440 + out.length)
  size : s.get .X6 = .ofNat 64 name.length

theorem read (h : Tape w n i (b :: xs) out target s)
    (val : s.get .X1 = CPU.widen (upper b)) (gas : Nat) :
    ∃ j g t, gas ≤ g ∧
      Candidate w n j (xs.drop (xs.takeWhile nameChar).length)
        out ((takeName b xs).map upper) target t ∧
      exec (gas + 1 + (takeName b xs).length * 21 + 1) pc%L.word s = exec g pc%L.matchKeyword_4 t := by
  obtain ⟨j, g, t, enough, kept, start, run⟩ :=
    candidate (h.put .X14 (s.get .X3)) (b := b) (by rw [get_put, ite_eq_right (by decide)]; exact val) (gas+1)
  obtain ⟨k, rfl⟩ := splitGas g 1
  rw [get_put, ite_eq_left rfl, h.dest] at start
  rw [more (step%L.word _), run, more (step%L.matchKeyword _), BitVec.shiftLeft_zero]
  let size := t.get .X3 - t.get .X14
  refine ⟨j, k, _, by omega, ⟨kept.put .X6 size, ?_, ?_⟩, rfl⟩
  · rw [get_put, ite_eq_right (by decide), start]
  · rw [get_put, ite_eq_left rfl]
    unfold size
    rw [kept.dest, start, List.length_append, ← Nat.add_assoc, BitVec.ofNat_add (x := 61440 + out.length)]
    rw [BitVec.add_comm, BitVec.add_sub_cancel]

end Names
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
