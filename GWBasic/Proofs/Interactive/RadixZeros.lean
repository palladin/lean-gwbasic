import GWBasic.Proofs.Interactive.RadixDigit

/-! Discard a zero only when a digit in the selected base follows it.
The final zero must survive in e.g. &O0009 and &H000. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Radix

open GWBasic.Core GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Reader (chars tokens)

variable {w : Environment} {n i gas reserve : Nat} {xs out : List UInt8}
  {target : Bool} {s : CPU.State} {b : UInt8}

def zeros (hex : Bool) (xs : List UInt8) : List UInt8 :=
  let rest := xs.dropWhile (· == 48)
  if xs != rest && !digit hex (rest.headD 0) then 48 :: rest else rest

theorem digit_zero (hex : Bool) : digit hex 48 = true := by cases hex <;> decide

private theorem dropped (xs : List UInt8) : (xs.dropWhile (· == 48)).headD 0 ≠ 48 := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [List.dropWhile_cons]
    split
    · exact ih
    · rename_i h; simpa using h

theorem zeros_first (hex : Bool) (ne : b ≠ 48) :
    zeros hex (b :: xs) = b :: xs := by simp [zeros, ne]

theorem zeros_next (hex : Bool) (xs : List UInt8) :
    zeros hex (48 :: xs) = if digit hex (xs.headD 0) then zeros hex xs else 48 :: xs := by
  have diff : 48 :: xs ≠ xs.dropWhile (· == 48) := fun eq =>
    dropped xs (congrArg (fun l : List UInt8 => l.headD 0) eq.symm)
  unfold zeros
  simp only [List.dropWhile_cons, beq_self_eq_true, ite_true]
  rw [bne_iff_ne.mpr diff, Bool.true_and]
  by_cases same : xs = xs.dropWhile (· == 48)
  · rw [← same]
    cases digit hex (xs.headD 0) <;> simp
  · have starts : xs.headD 0 = 48 := by
      cases xs with
      | nil => exact False.elim (same rfl)
      | cons b tail =>
        by_cases z : b = 48
        · exact z
        · exact False.elim (same (by simp [z]))
    rw [starts, digit_zero, ite_eq_left rfl, bne_iff_ne.mpr same, Bool.true_and]

private theorem beginZero (h : Tape w n i (48 :: xs) out target s) (hex : Bool)
    (reg : s.get .X8 = tag hex) (gas : Nat) :
    ∃ t, Tape w n i (48 :: xs) out target t ∧ t.get .X8 = tag hex ∧
      t.get .X1 = CPU.widen (xs.headD 0) ∧ exec (gas + 7) pc%L.skipZeros s = exec gas pc%L.skipZeros_28 t := by
  let t := compared (loaded s) .X1 48
  have ready := h.load.cmp .X1 48
  have eq : t.equal = true := beq_iff_eq.mpr (loaded_byte h)
  let a := BitVec.ofNat 64 (i + 1)
  have read : t.read a = xs.headD 0 := ready.advance.here.2
  have pos : t.get .X2 + 1 = a := by
    unfold a
    rw [show t.get .X2 = _ from ready.source, BitVec.ofNat_add]; rfl
  have bound := h.bound
  unfold capacity at bound
  rw [List.length_cons] at bound
  rw [more (step%L.skipZeros _), more (step%L.skipZeros_4 _), get_put, ite_eq_left rfl, read_put]
  change ∃ _, _ ∧ _ ∧ _ ∧ exec (gas+5) pc%L.skipZeros_8 (loaded s) = _
  rw [more (step%L.skipZeros_8 _), more (step%L.skipZeros_12 _), eq, ite_eq_right (by decide), more (step%L.skipZeros_16 _)]
  change ∃ _, _ ∧ _ ∧ _ ∧ exec (gas+2) pc%L.skipZeros_20 (t.put .X20 (t.get .X2 + 1)) = _
  rw [pos, more (step%L.skipZeros_20 _), get_put, ite_eq_left rfl, show mask a = a from small_mask (by omega),
    more (step%L.skipZeros_24 _), get_put, ite_eq_left rfl, read_put, read_put, read]
  refine ⟨_, ((ready.put .X20 a).put .X27 a).put .X1 (CPU.widen (xs.headD 0)), ?_, ?_, rfl⟩
  · simp [get_put, get_compared, loaded, reg]
  · rw [get_put, ite_eq_left rfl]

private theorem lookFold : ∀ b : UInt8, ∀ hex : Bool,
    lookCase.eval (CPU.widen b) (tag hex) = (pc%L.checkNextDigit, CPU.widen (upper b)) := by
  decide +kernel

theorem look (h : Tape w n i (48 :: xs) out target s) (hex : Bool)
    (reg : s.get .X8 = tag hex) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ Tape w n i (48 :: xs) out target t ∧ t.get .X8 = tag hex ∧
      exec (gas + 26) pc%L.skipZeros s =
        exec g (if digit hex (xs.headD 0) then pc%L.skipZero else pc%L.lastZero) t := by
  obtain ⟨t, ready, tag', val, run⟩ := beginZero h hex reg (gas + 19)
  obtain ⟨g, u, spare, kept, same, byte, fold⟩ := branch lookCase_valid ready (gas + 14)
    (gas := gas+19) (Nat.le_refl _)
  rw [tag', val, lookFold] at fold byte
  have tag'' := (same .X8 (by decide)).trans tag'
  obtain ⟨k, v, room, done, keep, _, test⟩ := branch lookDigit_valid kept gas (gas := g) spare
  rw [tag'', byte, Prod.snd, look_spec] at test
  exact ⟨k, v, room, done, (keep .X8 (by decide)).trans tag'', run.trans (fold.trans test)⟩

def Stopped (w : Environment) (n : Nat) (xs out : List UInt8)
    (target hex : Bool) (reserve : Nat) (run : Outcome) : Prop :=
  let ds := xs.takeWhile (digit hex)
  let rest := xs.drop ds.length
  Reached w n rest (out ++ ds.map upper) target pc%L.scan (reserve + allowance rest) run

theorem read_digits (h : Tape w n i xs out target s) (hex : Bool)
    (reg : s.get .X8 = tag hex) (val : s.get .X1 = CPU.widen (xs.headD 0))
    (enough : reserve + allowance xs + 15 ≤ gas) :
    Stopped w n xs out target hex reserve (exec gas pc%L.radixDigit s) := by
  let ds := xs.takeWhile (digit hex)
  have length : ds.length ≤ xs.length := (List.takeWhile_prefix _).length_le
  obtain ⟨k, rfl⟩ : ∃ k, gas = k + 15 + ds.length * 22 :=
    ⟨gas-(15 + ds.length * 22), by unfold allowance at enough; omega⟩
  obtain ⟨j, g, t, ready, left, run⟩ := digits h hex reg val k
  refine ⟨j, g, t, ready, ?_, run⟩
  change reserve + allowance (xs.drop ds.length) ≤ g
  unfold allowance at *
  rw [List.length_drop]
  omega

private theorem nonzero (h : Tape w n i xs out target s) (hex : Bool)
    (reg : s.get .X8 = tag hex) (ne : xs.headD 0 ≠ 48)
    (enough : reserve + allowance xs + 19 ≤ gas) :
    Stopped w n xs out target hex reserve (exec gas pc%L.skipZeros s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 4
  have off : (!(compared (loaded s) .X1 48).equal) = true := by
    change (!((loaded s).get .X1 == 48)) = true
    rw [loaded_byte h, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact fun eq => ne (byte_eq.mp eq)
  rw [more (step%L.skipZeros _), more (step%L.skipZeros_4 _), get_put, ite_eq_left rfl, read_put]
  change Stopped _ _ _ _ _ _ _ (exec (k + 2) pc%L.skipZeros_8 (loaded s))
  rw [more (step%L.skipZeros_8 _), more (step%L.skipZeros_12 _), ite_eq_left off]
  exact read_digits (h.load.cmp .X1 48) hex ((loaded_reg s .X8).trans reg)
    (loaded_byte h) (by omega)

private theorem lastZero (h : Tape w n i (48 :: xs) out target s) (hex : Bool)
    (reg : s.get .X8 = tag hex) (last : ¬digit hex (xs.headD 0) = true)
    (enough : reserve + allowance xs + 24 ≤ gas) :
    Stopped w n (48 :: xs) out target hex reserve (exec gas pc%L.lastZero s) := by
  obtain ⟨k, rfl⟩ := splitGas gas 9
  rw [more (step%L.lastZero _), more (step%L.lastZero_4 _)]
  obtain ⟨t, ready, tag', val, run⟩ := nextDigit (h.put .X1 48) hex
    (by rw [get_put, ite_eq_right (by decide), reg])
    (by rw [get_put, ite_eq_left rfl]; rfl) k
  have keep : (48 :: xs).takeWhile (digit hex) = [48] := by
    rw [List.takeWhile_cons, ite_eq_left (digit_zero hex)]
    cases xs with
    | nil => rfl
    | cons => rw [List.headD_cons] at last; rw [List.takeWhile_cons, ite_eq_right last]
  have drop : xs.takeWhile (digit hex) = [] := by
    rw [List.takeWhile_cons, ite_eq_left (digit_zero hex)] at keep
    exact (List.cons.inj keep).2
  rw [run]
  have rest := read_digits ready hex tag' val (reserve := reserve) (gas := k) (by omega)
  unfold Stopped at rest ⊢
  simp only [keep, drop, List.length_nil, List.drop_zero, List.map_nil, List.append_nil] at rest ⊢
  exact rest

theorem skip (h : Tape w n i xs out target s) (hex : Bool)
    (reg : s.get .X8 = tag hex) (enough : reserve + allowance xs + 19 ≤ gas) :
    Stopped w n (zeros hex xs) out target hex reserve (exec gas pc%L.skipZeros s) := by
  induction xs generalizing i s gas with
  | nil => exact nonzero h hex reg (by decide) enough
  | cons b xs ih =>
    by_cases zero : b = 48
    · subst b
      unfold allowance at enough
      rw [List.length_cons] at enough
      obtain ⟨k, rfl⟩ := splitGas gas 26
      obtain ⟨g, t, spare, kept, tag', run⟩ := look h hex reg k
      rw [run, zeros_next]
      split
      · obtain ⟨a, rfl⟩ := splitGas g 2
        rw [more (step%L.skipZero _), more (step%L.skipZero_4 _)]
        exact ih kept.advance (by rw [get_put, ite_eq_right (by decide), tag'])
          (by unfold allowance; omega)
      · rename_i last
        exact lastZero kept hex tag' last (by unfold allowance; omega)
    · rw [zeros_first hex zero]
      exact nonzero h hex reg zero enough

end Radix
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
