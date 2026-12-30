import GWBasic.Proofs.Interactive.Format.Fraction

/-! Emit digits to the left of the decimal point. If X20 has
already reached X21 the loop continues with zeroes. -/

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

variable {a : Nat} {b : UInt8} {bs : List UInt8} {rs : List XReg}

variable {power : Int} {listing whole : Bool}

verify_pc L.fixedWhole .. L.fixedWhole_20
verify_pc L.fixedPad_12 .. L.fixedPad_20

def wholePart (cs : List Char) (k : Nat) := cs.take k ++ zeros (k-cs.length)
def firstDigit (cs : List Char) : UInt8 := (cs.headD '0').toNat.toUInt8

theorem wholePart_succ (cs : List Char) (k : Nat) :
    glyphs (wholePart cs (k+1)) = firstDigit cs :: glyphs (wholePart cs.tail k) := by
  cases cs <;> simp [wholePart, zeros, firstDigit, glyphs, List.replicate_succ]

abbrev wholeRegs : List XReg := [.X0,.X16,.X19,.X20,.X27]

private theorem next (src : Input i cs s) (pos : s.get .X19 = .ofNat 64 a)
    (lt : a < 65472) (gas : Nat) :
    ∃ g t j, gas ≤ g ∧ segment (gas+9) pc%L.fixedWhole s = segment g pc%L.fixedPad_12 t ∧
      Wrote s t a [firstDigit cs] copyRegs ∧ Input j cs.tail t := by
  scan_segment L.fixedWhole .. L.fixedWhole_8
  let r := compared (s.put .X0 48) .X20 ((s.put .X0 48).get .X21 <<< 0)
  have init : Frame s r [.X0] := (Frame.refl.put (by decide)).cmp
  cases cs with
  | nil =>
    rw [ite_eq_left (by simp [compared_eq, get_put, src.limit])]
    obtain ⟨t, put, wr⟩ := emit9120 (b := firstDigit []) ((init.reg _ (by decide)).trans pos)
      (by omega) (by unfold r; rw [get_compared, get_put, ite_eq_left rfl]; rfl) (gas+3)
    exact ⟨gas+3, t, i, by omega, put, (wr.weaken (by decide)).before (init.weaken (by decide)),
      (src.frame init).written wr (by simp; omega)⟩
  | cons c cs =>
    rw [ite_eq_right (by simp [compared_eq, get_put, src.limit])]
    let u := ((r.put .X27 (.ofNat 64 i)).put .X0 (CPU.widen c.toNat.toUInt8)).put .X20 (.ofNat 64 (i+1))
    have fr : Frame s u [.X0,.X20,.X27] := by
      unfold u r; keep_registers
    have read : segment (gas+6) pc%L.fixedWhole_12 r = segment (gas+3) pc%L.fixedPad u := by
      have fit := src.hi
      rw [List.length_cons] at fit
      scan_segment L.fixedWhole_12 .. L.fixedWhole_20
      have byte : r.read (.ofNat 64 i) = c.toNat.toUInt8 := by
        rw [CPU.State.read, init.mem]; exact src.byte
      simp [u, get_put, read_put, init.reg .X20 (by decide), src.start,
        small_mask (by omega : i < 65536), byte, BitVec.ofNat_add]
    obtain ⟨t, put, wr⟩ := emit9120 (b := firstDigit (c :: cs)) ((fr.reg _ (by decide)).trans pos)
      (by omega) (by simp [u, get_put, byte_widen, firstDigit]) gas
    have w : Wrote s t a [firstDigit (c :: cs)] copyRegs :=
      (wr.weaken (by decide)).before (fr.weaken (by decide))
    refine ⟨gas, t, i+1, Nat.le_refl _, read.trans put, w, src.tail w (by simp; omega) ?_⟩
    rw [wr.reg _ (by decide)]
    simp [u, get_put]

private theorem countDown (count : s.get .X16 = bias (k+1)) (bound : k ≤ 16) (gas : Nat) :
    ∃ t, segment (gas+3) pc%L.fixedPad_12 s = segment gas (if k = 0 then pc%L.fixedPad_24 else pc%L.fixedWhole) t ∧
      Frame s t [.X16] ∧ t.get .X16 = bias k := by
  have pred : s.get .X16 - 1 = bias k := by rw [count, bias_sub]; simp
  have test : bias k = 128#64 ↔ k = 0 := by
    change bias k = 128 ↔ _
    rw [bias_zero (by omega) (by omega)]; simp
  scan_segment L.fixedPad_12 .. L.fixedPad_20
  rw [pred]
  by_cases eq : k = 0
  · rw [ite_eq_right (by simp [compared_eq, get_put, eq]; rfl), ite_eq_left eq]
    exact ⟨_, rfl, (Frame.refl.put (by decide)).cmp, by simp [get_put, get_compared]⟩
  · rw [ite_eq_left (by simp [compared_eq, get_put, test, eq]), ite_eq_right eq]
    exact ⟨_, rfl, (Frame.refl.put (by decide)).cmp, by simp [get_put, get_compared]⟩

theorem wholeLoop (src : Input i cs s) (pos : s.get .X19 = .ofNat 64 a)
    (count : s.get .X16 = bias k) (lo : 0 < k) (bound : k ≤ 16) (fit : a+k ≤ 65472)
    (gas : Nat) :
    ∃ g t j, gas ≤ g ∧ segment (gas+12*k) pc%L.fixedWhole s = segment g pc%L.fixedPad_24 t ∧
      Wrote s t a (glyphs (wholePart cs k)) wholeRegs ∧ Input j (cs.drop k) t ∧
      t.get .X16 = bias 0 := by
  induction k generalizing s i cs a gas with
  | zero => omega
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, wholePart_succ]
    obtain ⟨l, u, j, fuel, run, w, rest⟩ := next src pos (by omega) (gas+12*k+3)
    obtain ⟨l', rfl⟩ := splitGas l 3
    change s.get .X16 = bias (k+1) at count
    obtain ⟨v, endRun, fr, val⟩ := countDown ((w.reg _ (by decide)).trans count) (by omega) l'
    have one : Wrote s v a [firstDigit cs] wholeRegs :=
      (w.weaken (by decide)).after (fr.weaken (by decide)) (fr.reg _ (by decide))
    by_cases zero : k = 0
    · subst k
      rw [ite_eq_left rfl] at endRun
      have empty : glyphs (wholePart cs.tail 0) = [] := by simp [wholePart, zeros, glyphs]
      rw [empty, List.drop_one]
      exact ⟨l', v, j, by omega, run.trans endRun, one, rest.frame fr, val⟩
    · rw [ite_eq_right zero] at endRun
      obtain ⟨m, off⟩ : ∃ m, l' = m+12*k := ⟨l'-12*k, by omega⟩
      obtain ⟨g, t, j', enough, done, wr, input, exp⟩ := ih (rest.frame fr) one.endAt val
        (by omega) (by omega) (by simp; omega) m
      rw [← off] at done
      rw [← List.drop_one, List.drop_drop, Nat.add_comm 1] at input
      exact ⟨g, t, j', by omega, run.trans (endRun.trans done), one.join wr, input, exp⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
