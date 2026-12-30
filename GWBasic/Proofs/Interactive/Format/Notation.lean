import GWBasic.Proofs.Interactive.Format.Text

/-! Byte counts and the PRINT integer-row flag for both layouts. -/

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

theorem ordinary (h : useExp p power cs = false) :
    power < (p.digits : Int) ∧ (cs.length : Int) - power ≤ (p.digits : Int)+1 := by
  simp [useExp] at h
  omega

theorem zeros_length (n : Nat) : (zeros n).length = n := List.length_replicate

theorem fixed_text (d : Digits cs) (ne : cs ≠ []) (len : cs.length ≤ 16)
    (hi : power ≤ 16) (lo : (cs.length : Int) - power ≤ 16) :
    Text (fixed cs power) (decide ((cs.length : Int) ≤ power)) 17 := by
  have pos := List.length_pos_iff.mpr ne
  rw [fixed]
  split
  · rw [decide_eq_false (by omega)]
    exact text_point (cs := []) (ds := zeros power.natAbs ++ cs)
      (by simp [Digits]) ((zeros_digits _).append d) (by simp [zeros_length]; omega)
  · split
    · rw [decide_eq_true (by omega)]
      exact text_digits (d.append (zeros_digits _)) (by simp [ne])
        (by rw [List.length_append, zeros_length]; omega)
    · rw [decide_eq_false (by omega)]
      exact text_point (d.sub (List.take_sublist _ _).subset)
        (d.sub (List.drop_sublist _ _).subset) (by rw [List.length_take, List.length_drop]; omega)

def marker (p : Precision) := if p == .single then "E" else "D"
def signText (power : Int) := if power < 0 then "-" else "+"
def twoDigits (n : Nat) := (if n < 10 then "0" else "") ++ toString n
def exponentText (p : Precision) (power : Int) :=
  marker p ++ signText power ++ twoDigits power.natAbs

theorem twoDigits_bytes (lt : n < 100) :
    encoded (twoDigits n) = [digit (n/10), digit (n%10)] := by
  by_cases small : n < 10
  · have width : Display.Width n 0 := ⟨.inl rfl, small⟩
    rw [twoDigits, ite_eq_left small, encoded_append, width.bytes, Display.padded, Display.padded,
      Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small, Nat.pow_zero, Nat.div_one]
    rfl
  · have width : Display.Width n 1 := ⟨.inr (by change 10 ≤ n; omega), lt⟩
    rw [twoDigits, ite_eq_right small, encoded_append, width.bytes, Display.padded, Display.padded,
      Display.padded, Nat.pow_zero, Nat.div_one]
    rfl

theorem exponent_bytes (p : Precision) (power : Int) (lt : power.natAbs < 100) :
    encoded (exponentText p power) = [if p == .single then 69 else 68,
      if power < 0 then 45 else 43, digit (power.natAbs/10), digit (power.natAbs%10)] := by
  rw [exponentText, encoded_append, encoded_append, twoDigits_bytes lt, marker, signText]
  cases p <;> split <;> split <;> first | rfl | contradiction

theorem scientific_eq (p : Precision) (power : Int) (cs : List Char) :
    scientific p cs power = fixed cs 1 ++ exponentText p power := by
  simp [scientific, exponentText, marker, signText, twoDigits, String.append_assoc]

theorem scientific_text (p : Precision) (d : Digits cs) (ne : cs ≠ []) (len : cs.length ≤ 16)
    (lt : power.natAbs < 100) : Text (scientific p cs power) false 21 := by
  have body := fixed_text (power := 1) d ne len (by decide) (by omega)
  rw [scientific_eq]
  constructor
  · rw [encoded_append, exponent_bytes p power lt]
    apply body.print.append
    intro b mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · split <;> decide
    · split <;> decide
    · change 32 ≤ (power.natAbs/10+48)%256 ∧ (power.natAbs/10+48)%256 ≤ 126
      omega
    · change 32 ≤ (power.natAbs%10+48)%256 ∧ (power.natAbs%10+48)%256 ≤ 126
      omega
  · rw [encoded_append, exponent_bytes p power lt, List.length_append]; simp
  · rw [encoded_append, exponent_bytes p power lt, List.length_append]
    have := body.bound
    simp only [List.length_cons, List.length_nil]
    omega
  · have bad : (marker p).toList.all Char.isDigit = false := by cases p <;> rfl
    simp [exponentText, bad]

theorem suffix_size (p : Precision) (listing whole : Bool) :
    Printable (encoded (suffix p listing whole)) ∧ (encoded (suffix p listing whole)).length ≤ 1 := by
  unfold Printable
  cases p <;> cases listing <;> cases whole <;> decide +kernel

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
