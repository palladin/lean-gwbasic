import GWBasic.Proofs.Interactive.Format.Scale
import GWBasic.Proofs.Interactive.Display.Check

/-! The scale result has exactly k+1 decimal digits except at the
carry boundary. There, dividing by ten removes a trailing zero,
which will be discarded by the formatter in either case. -/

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

def glyphs (cs : List Char) := cs.map (fun c => c.toNat.toUInt8)
def Digits (cs : List Char) := ∀ c ∈ cs, c.isDigit = true

theorem glyphs_length (cs : List Char) : (glyphs cs).length = cs.length := List.length_map _

theorem glyphs_append (xs ys : List Char) :
    glyphs (xs ++ ys) = glyphs xs ++ glyphs ys := List.map_append

theorem char_range {c : Char} (h : c.isDigit = true) : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
  simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt32.le_iff_toNat_le] at h
  exact h

theorem Digits.sub {ds} (h : Digits cs) (sub : ds ⊆ cs) : Digits ds :=
  fun c m => h c (sub m)

theorem Digits.append {ds} (hx : Digits cs) (hy : Digits ds) : Digits (cs ++ ds) :=
  fun c m => (List.mem_append.mp m).elim (hx c) (hy c)

theorem Digits.printable (h : Digits cs) : Printable (glyphs cs) := by
  intro b mem
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp mem
  have := char_range (h c hc)
  change 32 ≤ c.toNat % 256 ∧ c.toNat % 256 ≤ 126
  omega

theorem Digits.encoded (h : Digits cs) :
    Entry.encoded (String.ofList cs) = glyphs cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have le := char_range (h c (by simp))
    rw [show c :: cs = [c] ++ cs from rfl, String.ofList_append, Entry.encoded_append,
      ih (h.sub (by simp)), glyphs_append, show String.ofList [c] = String.singleton c from rfl,
      Display.singleton (by omega)]
    rfl

theorem decimalChar (lt : n < 10) :
    n.digitChar.isDigit = true ∧ n.digitChar.toNat.toUInt8 = digit n := by
  have check : ∀ i : Fin 10, i.val.digitChar.isDigit = true ∧
      i.val.digitChar.toNat.toUInt8 = digit i.val := by decide +kernel
  exact check ⟨n, lt⟩

def raw (k n : Nat) := (toString (if n = 10^(k+1) then n/10 else n)).toList

def Sized (k n : Nat) : Prop := 10^k ≤ n ∧ n ≤ 10^(k+1)

theorem Sized.next (h : Sized (k+1) n) : Sized k (n/10) := by
  simp only [Sized, Nat.pow_succ] at h ⊢
  omega

theorem raw_one (h : Sized 0 n) :
    raw 0 n = [(n%10 + n/10).digitChar] ∧ n%10+n/10 < 10 := by
  have check : ∀ i : Fin 11, 0 < i.val →
      raw 0 i.val = [(i.val%10 + i.val/10).digitChar] ∧ i.val%10 + i.val/10 < 10 := by
    decide +kernel
  simp [Sized] at h
  exact check ⟨_, by omega⟩ h.1

theorem raw_end (h : Sized (k+1) n) :
    raw (k+1) n = raw k (n/10) ++ [(n%10).digitChar] := by
  have hi := h.2
  have lo := h.1
  have pos := Nat.pow_pos (n := k) (by decide : 0 < 10)
  unfold raw
  rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits, String.toList_ofList,
    String.toList_ofList]
  by_cases eq : n = 10^(k+1+1)
  · subst n
    rw [ite_eq_left rfl, Nat.pow_succ 10 (k+1), Nat.mul_div_cancel _ (by decide),
      ite_eq_left rfl, Nat.mul_mod_left, Nat.toDigits_of_base_le (by decide)
        (by rw [Nat.pow_succ]; omega), Nat.pow_succ, Nat.mul_mod_left]
  · have ne : n / 10 ≠ 10^(k+1) := by rw [Nat.pow_succ 10 (k+1)] at hi eq; omega
    rw [ite_eq_right eq, ite_eq_right ne, Nat.toDigits_of_base_le (by decide)
      (by rw [Nat.pow_succ] at lo; omega : 10 ≤ n)]

theorem raw_spec (h : Sized k n) : Digits (raw k n) ∧ (raw k n).length = k+1 := by
  induction k generalizing n with
  | zero =>
    rw [(raw_one h).1]
    simp [Digits, (decimalChar (raw_one h).2).1]
  | succ k ih =>
    obtain ⟨d, len⟩ := ih h.next
    rw [raw_end h, List.length_append, len, List.length_singleton]
    exact ⟨d.append (by simp [Digits, (decimalChar (Nat.mod_lt n (by decide : 0 < 10))).1]), rfl⟩

theorem raw_nonzero (h : Sized k n) : ∃ c ∈ raw k n, c ≠ '0' := by
  induction k generalizing n with
  | zero =>
    have check : ∀ i : Fin 11, 0 < i.val → ∃ c ∈ raw 0 i.val, c ≠ '0' := by decide +kernel
    simp [Sized] at h
    exact check ⟨_, by omega⟩ h.1
  | succ k ih =>
    obtain ⟨c, mem, ne⟩ := ih h.next
    rw [raw_end h]
    exact ⟨c, List.mem_append_left _ mem, ne⟩

def trimmed (cs : List Char) := (cs.reverse.dropWhile (· == '0')).reverse

theorem trim_raw (h : Sized k n) :
    zeros (k+1 - (toString n).toList.length) ++ trimmed (toString n).toList =
      trimmed (raw k n) := by
  by_cases eq : n = 10^(k+1)
  · subst n
    have width : Display.Width (10^(k+1)) (k+1) :=
      ⟨.inr (Nat.le_refl _), by
        rw [Nat.pow_succ 10 (k+1)]
        have := Nat.pow_pos (n := k+1) (by decide : 0 < 10)
        omega⟩
    rw [String.length_toList, width.count, Nat.sub_eq_zero_of_le (by omega)]
    simp only [zeros, List.replicate_zero, List.nil_append, trimmed, raw, ite_true]
    have eq : (toString (10^(k+1))).toList = (toString (10^(k+1)/10)).toList ++ ['0'] := by
      have pos := Nat.pow_pos (n := k) (by decide : 0 < 10)
      rw [Nat.toString_eq_ofList_toDigits, Nat.toString_eq_ofList_toDigits, String.toList_ofList,
        String.toList_ofList, Nat.toDigits_of_base_le (by decide) (by rw [Nat.pow_succ]; omega),
        Nat.pow_succ, Nat.mul_mod_left]
      rfl
    rw [eq, List.reverse_append]
    simp
  · have size := (raw_spec h).2
    rw [raw, ite_eq_right eq] at size ⊢
    rw [size, Nat.sub_self]
    rfl

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
