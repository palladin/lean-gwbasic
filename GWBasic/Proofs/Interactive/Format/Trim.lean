import GWBasic.Proofs.Interactive.Format.Digit

/-! Drop trailing zeroes in place. X21 points just past the retained
digits on exit. A nonzero leading digit guarantees a nonempty result. -/

namespace GWBasic.Proofs.Interactive.Entry

both_images_in Scan.Extended
namespace Format

open GWBasic.AArch64
open Kraken.AArch64 (XReg)
open Spec.MBF
open_packed

variable {p : Precision} {x : Magnitude} {s t : CPU.State} {gas reserve : Nat}

open Display (Printable digit)
variable {n k i : Nat} {cs : List Char}

verify_pc L.stripTrailing .. L.testExponent

abbrev trimRegs : List XReg := [.X0,.X21,.X27]

theorem trim_sub (cs : List Char) : (trimmed cs).Sublist cs := by
  have sub := (List.dropWhile_sublist (l := cs.reverse) (· == '0')).reverse
  rw [List.reverse_reverse] at sub
  exact sub

theorem snocInduction {P : List Char → Prop} (cs : List Char) (nil : P [])
    (snoc : ∀ xs x, P xs → P (xs ++ [x])) : P cs := by
  suffices all : ∀ ds : List Char, P ds.reverse by simpa using all cs.reverse
  intro ds
  induction ds with
  | nil => exact nil
  | cons c ds ih => rw [List.reverse_cons]; exact snoc _ _ ih

theorem trimmed_end (cs : List Char) (c : Char) :
    trimmed (cs ++ [c]) = if c = '0' then trimmed cs else cs ++ [c] := by
  by_cases eq : c = '0' <;> simp [trimmed, eq]

theorem trimmed_nonempty (h : ∃ c ∈ cs, c ≠ '0') : trimmed cs ≠ [] := by
  induction cs using snocInduction with
  | nil => simp at h
  | snoc cs c ih =>
    rw [trimmed_end]
    split
    · subst c
      apply ih
      obtain ⟨b, hb, ne⟩ := h
      exact ⟨b, by simpa [ne] using hb, ne⟩
    · simp

private theorem checkZero {c : Char} (d : c.isDigit = true) :
    CPU.widen c.toNat.toUInt8 = 48 ↔ c = '0' := by
  have := char_range d
  rw [← BitVec.toNat_inj, Reader.wide, ← Char.toNat_inj]
  change c.toNat % 256 = 48 ↔ c.toNat = 48
  omega

private theorem pop (pos : s.get .X21 = .ofNat 64 (i+k+1))
    (start : s.get .X20 = .ofNat 64 i) (fit : i+k < 65536) (gas : Nat) :
    ∃ t, segment (gas+3) pc%L.stripTrailing s = segment gas (if k = 0 then pc%L.testExponent else pc%L.stripTrailing_12) t ∧
      Frame s t trimRegs ∧ t.get .X21 = .ofNat 64 (i+k) := by
  have prev : s.get .X21 - 1 = .ofNat 64 (i+k) := by
    rw [pos, BitVec.ofNat_add (i+k) 1]; exact BitVec.add_sub_cancel _ _
  have eq : BitVec.ofNat 64 (i+k) = .ofNat 64 i ↔ k = 0 := by
    rw [Store.ofNat_eq (by omega) (by omega)]; omega
  scan_segment L.stripTrailing .. L.stripTrailing_8
  simp only [get_put, compared_eq, prev, start, ite_true, show XReg.X21 ≠ .X20 by decide,
    ite_false, BitVec.shiftLeft_zero, beq_iff_eq, eq]
  exact ⟨_, rfl, (Frame.refl.put (by decide)).cmp, by simp [get_compared, get_put]⟩

private theorem checkLast {c : Char} (d : c.isDigit = true)
    (pos : s.get .X21 = .ofNat 64 i) (fit : i < 65536)
    (b : s.read (.ofNat 64 i) = c.toNat.toUInt8) (gas : Nat) :
    ∃ t, segment (gas+4) pc%L.stripTrailing_12 s = segment gas (if c = '0' then pc%L.stripTrailing else pc%L.testExponent) t ∧
      Frame s t [.X0,.X27] := by
  scan_segment L.stripTrailing_12 .. L.stripTrailing_24
  simp only [get_put, read_put, compared_eq, pos, small_mask fit, b, ite_true, beq_iff_eq, checkZero d]
  exact ⟨_, rfl, ((Frame.refl.put (by decide)).put (by decide)).cmp⟩

private theorem restore (pos : s.get .X21 = .ofNat 64 i) (gas : Nat) :
    ∃ t, segment (gas+1) pc%L.testExponent s = segment gas pc%L.testExponent_4 t ∧
      Frame s t trimRegs ∧ t.get .X21 = .ofNat 64 (i+1) := by
  rw [internal (step%L.testExponent _)]
  refine ⟨_, rfl, Frame.refl.put (by decide), ?_⟩
  rw [get_put, ite_eq_left rfl, pos, BitVec.ofNat_add i 1]
  rfl

theorem trim (digits : Digits cs) (nz : ∃ c ∈ cs, c ≠ '0')
    (pos : s.get .X21 = .ofNat 64 (i+cs.length))
    (start : s.get .X20 = .ofNat 64 i) (fit : i+cs.length ≤ 65536)
    (buf : bytesAt s i (glyphs cs)) (gas : Nat) :
    ∃ g t, gas ≤ g ∧ segment (gas+1+7*cs.length) pc%L.stripTrailing s = segment g pc%L.testExponent_4 t ∧
      Frame s t trimRegs ∧ t.get .X21 = .ofNat 64 (i+(trimmed cs).length) := by
  induction cs using snocInduction generalizing s with
  | nil => simp at nz
  | snoc cs c ih =>
    rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at pos fit
    rw [List.length_append, List.length_singleton, Nat.mul_succ, ← Nat.add_assoc, trimmed_end]
    obtain ⟨a, pre, fa, prev⟩ := pop pos start (by omega) (gas+1+7*cs.length+4)
    by_cases empty : cs.length = 0
    · have eq := List.length_eq_zero_iff.mp empty
      subst cs
      simp at nz
      rw [ite_eq_left empty] at pre
      obtain ⟨t, done, ft, last⟩ := restore prev (gas+4)
      refine ⟨gas+4, t, by omega, pre.trans done, fa.trans ft, ?_⟩
      simp [nz, last]
    rw [ite_eq_right empty] at pre
    rw [glyphs_append, bytesAt.append, glyphs_length] at buf
    have mem := buf.2.same fa.mem
    have d := digits c (by simp)
    obtain ⟨b, step, fb⟩ := checkLast d prev (by omega)
      (bytesAt.cons.mp mem).1 (gas+1+7*cs.length)
    have fr := fa.trans (fb.weaken (by decide))
    have endAt := (fb.reg .X21 (by decide)).trans prev
    by_cases eq : c = '0'
    · rw [ite_eq_left eq] at step ⊢
      obtain ⟨v, hv, ne⟩ := nz
      have inside : v ∈ cs := by simpa [eq, ne] using hv
      obtain ⟨g, t, fuel, done, ft, last⟩ := ih (digits.sub (by simp))
        ⟨v, inside, ne⟩ endAt ((fr.reg _ (by decide)).trans start) (by omega) (buf.1.same fr.mem)
      exact ⟨g, t, fuel, pre.trans (step.trans done), fr.trans ft, last⟩
    · rw [ite_eq_right eq] at step ⊢
      obtain ⟨t, done, ft, last⟩ := restore endAt (gas+7*cs.length)
      rw [show gas+7*cs.length+1 = gas+1+7*cs.length by omega] at done
      rw [List.length_append, List.length_singleton, ← Nat.add_assoc]
      exact ⟨gas+7*cs.length, t, by omega, pre.trans (step.trans done), fr.trans ft, last⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
