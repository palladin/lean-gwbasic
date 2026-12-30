import GWBasic.Proofs.Interactive.Format.Raw
import GWBasic.Proofs.Interactive.Store.Region

/-! One iteration of the backwards decimal writer, including the
last-digit carry correction. -/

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

verify_pc L.formatDigit .. L.formatDigit_40

abbrev digitRegs : List XReg := [.X17,.X19,.X20,.X22,.X27]

private theorem splitDigit (val : s.get .X17 = .ofNat 64 n) (lt : n < 2^64)
    (ten : s.get .X0 = 10) (gas : Nat) :
    ∃ t, segment (gas+4) pc%L.formatDigit s = segment gas pc%L.formatDigit_16 t ∧ Frame s t [.X17,.X19,.X22] ∧
      t.get .X17 = .ofNat 64 (n/10) ∧ t.get .X22 = .ofNat 64 (n%10+48) := by
  have div : s.get .X17 / s.get .X0 = .ofNat 64 (n/10) := by
    rw [val, ten]; exact Display.divNat lt (by decide : 10 < 2^64)
  have rem : s.get .X17 - BitVec.ofNat 64 (n/10) * s.get .X0 = .ofNat 64 (n%10) := by
    rw [val, ten]; exact Display.modNat lt (by decide : 10 < 2^64)
  scan_segment L.formatDigit .. L.formatDigit_12
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · keep_registers
  all_goals simp [get_put, div, rem, BitVec.ofNat_add]

theorem writeDigit {a : Nat} (val : s.get .X17 = .ofNat 64 n) (lt : n < 2^64)
    (ten : s.get .X0 = 10) (pos : s.get .X20 = .ofNat 64 (i+1))
    (endAt : s.get .X8 = .ofNat 64 a) (le : a ≤ i) (fit : i < 65536) (gas : Nat) :
    ∃ t, segment (gas+9) pc%L.formatDigit s = segment gas (if i = a then pc%L.formatDigit_36 else pc%L.formatDigit) t ∧
      Writes s t i [digit (n%10)] digitRegs ∧
      t.get .X17 = .ofNat 64 (n/10) ∧ t.get .X22 = .ofNat 64 (n%10+48) ∧
      t.get .X20 = .ofNat 64 i ∧ t.get .X27 = .ofNat 64 i := by
  obtain ⟨u, run, fr, q, d⟩ := splitDigit val lt ten (gas+5)
  have prev : u.get .X20 - 1 = .ofNat 64 i := by
    rw [fr.reg _ (by decide), pos, BitVec.ofNat_add i 1]
    exact BitVec.add_sub_cancel _ _
  have low : CPU.byte (u.get .X22) = digit (n%10) := by
    rw [d]; exact Store.lowByte (by omega)
  let r := (u.put .X20 (.ofNat 64 i)).put .X27 (.ofNat 64 i)
  let v := r.write (.ofNat 64 i) (digit (n%10))
  have wr : Writes s v i [digit (n%10)] digitRegs :=
    (Writes.byte _).before (((fr.weaken (by decide)).put (by decide)).put (by decide))
  have cmp : v.get .X20 = v.get .X8 ↔ i = a := by
    rw [wr.reg .X8 (by decide), endAt, show v.get .X20 = .ofNat 64 i by simp [v, r, get_put, get_write]]
    exact Store.ofNat_eq (by omega) (by omega)
  refine ⟨compared v .X20 (v.get .X8), ?_, wr.after Frame.refl.cmp, ?_, ?_, ?_, ?_⟩
  · rw [run]
    scan_segment L.formatDigit_16 .. L.formatDigit_24
    simp only [get_put, prev, small_mask fit, low, ite_true, show XReg.X20 ≠ .X22 by decide,
      show XReg.X27 ≠ .X22 by decide, ite_false]
    change segment (gas+2) pc%L.formatDigit_28 v = _
    scan_segment L.formatDigit_28 .. L.formatDigit_32
    by_cases eq : i = a <;> simp [compared_eq, cmp, eq]
  all_goals simp [v, r, get_compared, get_write, get_put, q, d]

private theorem replace {a b : UInt8} {u : CPU.State}
    (first : Writes s t i [a] digitRegs) (again : Writes t u i [b] digitRegs) :
    Writes s u i [b] digitRegs := by
  refine ⟨?_, fun r hr => (again.reg r hr).trans (first.reg r hr)⟩
  rw [again.mem, first.mem]
  apply Std.ExtHashMap.ext_getElem?
  intro k
  simp [fill, Std.ExtHashMap.getElem?_insert]
  split <;> simp_all

private theorem carry (h : Sized 0 n) (q : s.get .X17 = .ofNat 64 (n/10))
    (d : s.get .X22 = .ofNat 64 (n%10+48)) (pos : s.get .X27 = .ofNat 64 i) (gas : Nat) :
    ∃ t, segment (gas+2) pc%L.formatDigit_36 s = segment gas pc%L.stripTrailing t ∧
      Writes s t i [digit (n%10+n/10)] digitRegs ∧ t.get .X20 = s.get .X20 := by
  have small := (raw_one h).2
  have low : CPU.byte (s.get .X22 + s.get .X17) = digit (n%10+n/10) := by
    rw [d, q, ← BitVec.ofNat_add, show n%10+48+n/10 = n%10+n/10+48 by omega]
    exact Store.lowByte (by omega)
  scan_segment L.formatDigit_36 .. L.formatDigit_40
  simp only [get_put, ite_true, show XReg.X22 ≠ .X27 by decide, ite_false, pos, BitVec.shiftLeft_zero, low]
  refine ⟨_, rfl, ?_, ?_⟩
  · apply Writes.before (Writes.byte _)
    keep_registers
  simp [get_write, get_put]

theorem generate (h : Sized k n) (val : s.get .X17 = .ofNat 64 n) (lt : n < 2^64)
    (ten : s.get .X0 = 10) (pos : s.get .X20 = .ofNat 64 (i+k+1))
    (endAt : s.get .X8 = .ofNat 64 i) (fit : i+k < 65536) (gas : Nat) :
    ∃ t, segment (gas+2+9*(k+1)) pc%L.formatDigit s = segment gas pc%L.stripTrailing t ∧
      Writes s t i (glyphs (raw k n)) digitRegs ∧ t.get .X20 = .ofNat 64 i := by
  induction k generalizing n s with
  | zero =>
    obtain ⟨a, run, fr, q, d, head, address⟩ :=
      writeDigit val lt ten pos endAt (Nat.le_refl _) fit (gas+2)
    rw [ite_eq_left rfl] at run
    obtain ⟨t, done, wr, kept⟩ := carry h q d address gas
    rw [(raw_one h).1, glyphs, List.map_cons, List.map_nil, (decimalChar (raw_one h).2).2]
    exact ⟨t, run.trans done, replace fr wr, kept.trans head⟩
  | succ k ih =>
    obtain ⟨a, run, fr, q, _, head, _⟩ :=
      writeDigit val lt ten pos endAt (by omega) fit (gas+2+9*(k+1))
    rw [ite_eq_right (by omega)] at run
    rw [← Nat.add_assoc] at head
    obtain ⟨t, done, wr, kept⟩ := ih h.next q (by omega)
      ((fr.reg _ (by decide)).trans ten) head ((fr.reg _ (by decide)).trans endAt) (by omega)
    rw [raw_end h, glyphs_append, show glyphs [(n%10).digitChar] = [digit (n%10)] by
      simp [glyphs, (decimalChar (Nat.mod_lt n (by decide : 0 < 10))).2]]
    have len : (glyphs (raw k (n/10))).length = k+1 := by rw [glyphs_length, (raw_spec h.next).2]
    rw [show gas+2+9*(k+1+1) = gas+2+9*(k+1)+9 by omega]
    exact ⟨t, run.trans done, Writes.snoc (by rw [len]; exact fr) wr (by rw [len]; omega), kept⟩

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
