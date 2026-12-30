import GWBasic.Proofs.Interactive.Memory

/-! The interpreter repeatedly skips spaces at the current X4 cursor.
This lemma is shared by the scanner and the statement routines. -/

namespace GWBasic.Proofs.Interactive.Entry

open GWBasic.AArch64
open Kraken.AArch64 (XReg)

def inspect (s : CPU.State) :=
  let p := mask (s.get .X4)
  compared ((s.put .X27 p).put .X1 (CPU.widen (s.read p))) .X1 32

structure SpaceLoop {α : Type _} (go : Nat → Int64 → CPU.State → α) (pc dst : Int64) : Prop where
  read : ∀ gas s, go (gas + 4) pc s = go gas (if !(inspect s).equal then dst else pc + 16) (inspect s)
  next : ∀ gas s, go (gas + 2) (pc + 16) s = go gas pc (s.put .X4 (s.get .X4 + 1))

abbrev Spaces := SpaceLoop exec

macro "space_steps " step:ident a:term:max b:term:max c:term:max d:term:max e:term:max f:term:max : tactic => `(tactic| (
  constructor
  · intro gas s
    rw [$step:ident ($a _), $step:ident ($b _), get_put, ite_eq_left rfl,
      read_put, $step:ident ($c _), $step:ident ($d _)]
    rfl
  · intro gas s
    exact ($step:ident (gas := gas + 1) ($e s)).trans ($step:ident ($f _))))

macro "space_loop " a:term:max b:term:max c:term:max d:term:max e:term:max f:term:max : tactic =>
  `(tactic| space_steps more $a $b $c $d $e $f)

def leading (xs : List UInt8) := (xs.takeWhile (· == 32)).length
def afterSpaces (xs : List UInt8) := xs.dropWhile (· == 32)

theorem leading_le (xs : List UInt8) : leading xs ≤ xs.length :=
  (List.takeWhile_prefix _).length_le

variable {pc dst : Int64} {xs : List UInt8} {i : Nat} {s : CPU.State}

private theorem read_head (fits : i + xs.length < 65536) (buf : bytesAt s i (xs ++ [0]))
    (pos : s.get .X4 = .ofNat 64 i) : (inspect s).get .X1 = CPU.widen (xs.headD 0) := by
  have b : s.read (.ofNat 64 i) = xs.headD 0 := by
    cases xs with
    | nil => exact (bytesAt.cons.mp buf).1
    | cons => exact (bytesAt.cons.mp buf).1
  unfold inspect
  simp only [pos, small_mask (show i < 65536 by omega), b, get_compared, get_put, ite_true]

theorem SpaceLoop.run {α : Type _} {go : Nat → Int64 → CPU.State → α}
    (loop : SpaceLoop go pc dst) (gas : Nat) (fits : i + xs.length < 65536)
    (buf : bytesAt s i (xs ++ [0])) (pos : s.get .X4 = .ofNat 64 i) :
    ∃ t : CPU.State, t.mem = s.mem ∧
      (∀ r : XReg, r ∉ [.X27, .X1, .X4] → t.get r = s.get r) ∧
      t.get .X4 = .ofNat 64 (i + leading xs) ∧ t.get .X1 = CPU.widen ((afterSpaces xs).headD 0) ∧
      go (gas + 4 + leading xs * 6) pc s = go gas dst t := by
  induction xs generalizing s i with
  | nil =>
    have val := read_head fits buf pos
    have ne : (!(inspect s).equal) = true := by
      change (!((inspect s).get .X1 == 32)) = true
      rw [val]; rfl
    refine ⟨inspect s, rfl, ?_, ?_, val, ?_⟩
    · intro r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [inspect, get_compared, get_put, Ne.symm hr.1, Ne.symm hr.2.1]
    · simp [inspect, get_compared, get_put, pos, leading]
    · change go (gas + 4) _ _ = _
      rw [loop.read, ite_eq_left ne]
  | cons b xs ih =>
    have val : (inspect s).get .X1 = CPU.widen b := read_head fits buf pos
    have unchanged (r : XReg) (hr : r ∉ [.X27, .X1, .X4]) : (inspect s).get r = s.get r := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      simp [inspect, get_compared, get_put, Ne.symm hr.1, Ne.symm hr.2.1]
    have cursor : (inspect s).get .X4 = .ofNat 64 i := by
      simp [inspect, get_compared, get_put, pos]
    by_cases space : b = 32
    · subst b
      have eq : ¬(!(inspect s).equal) = true := by
        change ¬(!((inspect s).get .X1 == 32)) = true
        rw [val]; decide
      let u := (inspect s).put .X4 ((inspect s).get .X4 + 1)
      have next : u.get .X4 = .ofNat 64 (i + 1) := by
        unfold u; rw [get_put, ite_eq_left rfl, cursor, BitVec.ofNat_add]; rfl
      rw [List.length_cons] at fits
      obtain ⟨t, mem, kept, idx, first, go⟩ := ih (s := u) (i := i+1)
        (by omega) (bytesAt.cons.mp buf).2 next
      have lead : leading (32 :: xs) = leading xs + 1 := by simp [leading]
      refine ⟨t, mem, ?_, ?_, ?_, ?_⟩
      · intro r hr
        have ne : XReg.X4 ≠ r := fun eq => by subst r; revert hr; decide
        rw [kept r hr, show u = (inspect s).put .X4 _ from rfl, get_put, ite_eq_right ne, unchanged r hr]
      · rw [lead, show i + (leading xs + 1) = i + 1 + leading xs by omega, idx]
      · simpa [afterSpaces] using first
      · rw [lead, Nat.succ_mul, ← Nat.add_assoc, loop.read, ite_eq_right eq, loop.next]
        exact go
    · have off : (!(inspect s).equal) = true := by
        change (!((inspect s).get .X1 == 32)) = true
        rw [val, Bool.not_eq_true', beq_eq_false_iff_ne, Ne, ← BitVec.toNat_inj]
        simpa [CPU.widen] using (show b.toNat ≠ (32 : UInt8).toNat by rwa [Ne, UInt8.toNat_inj])
      refine ⟨inspect s, rfl, unchanged, ?_, ?_, ?_⟩
      · simpa [leading, space] using cursor
      · simpa [afterSpaces, space] using val
      · rw [show leading (b :: xs) = 0 by simp [leading, space], Nat.zero_mul, Nat.add_zero,
          loop.read, ite_eq_left off]

end GWBasic.Proofs.Interactive.Entry
