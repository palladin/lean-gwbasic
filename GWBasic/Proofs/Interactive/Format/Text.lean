import GWBasic.Proofs.Interactive.Format.Copy

/-! Relate the two text layouts to MBF.render. The integer-row flag
belongs to the PRINT device, where no type suffix is requested. -/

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

def bit (b : Bool) : Word := if b then 1 else 0

def suffix (p : Precision) (listing whole : Bool) : String :=
  if !listing then "" else if p == .single then (if whole then "!" else "") else "#"

def useExp (p : Precision) (power : Int) (cs : List Char) : Bool :=
  power ≥ p.digits || (cs.length : Int) - power > p.digits + 1

def layout (p : Precision) (power : Int) (listing : Bool) (cs : List Char) : String :=
  if useExp p power cs then scientific p cs power
  else fixed cs (power+1) ++ suffix p listing (decide ((cs.length : Int) ≤ power+1))

private theorem tagged (p : Precision) (power : Int) (listing : Bool) (cs : List Char) :
    (if (p == .single && (cs.length : Int) > power + 1) then fixed cs (power+1)
     else fixed cs (power+1) ++ (if !listing then "" else if p == .single then "!" else "#")) =
     fixed cs (power+1) ++ suffix p listing (decide ((cs.length : Int) ≤ power+1)) := by
  by_cases le : (cs.length : Int) ≤ power+1
  · have ne : ¬(cs.length : Int) > power+1 := by omega
    cases p <;> cases listing <;> simp [suffix, le, ne]
  · have gt : (cs.length : Int) > power+1 := by omega
    cases p <;> cases listing <;> simp [suffix, le, gt]

theorem render_nonzero {bits : Nat} (h : (unpack p bits).m ≠ 0)
    (d : Decimal p (decimalDigits p (unpack p bits)).1 (decimalDigits p (unpack p bits)).2 s) :
    let (a, b) := decimalDigits p (unpack p bits)
    render p bits listing = layout p b listing (significant p a) := by
  let a := (decimalDigits p (unpack p bits)).1
  let b := (decimalDigits p (unpack p bits)).2
  have count := digitCount p
  have size : Sized (p.digits-1) a := ⟨d.digits.1, by
    rw [show p.digits-1+1 = p.digits by omega]; exact d.digits.2⟩
  have trimmedEq := trim_raw size
  rw [show p.digits-1+1 = p.digits by omega] at trimmedEq
  rw [render]
  simp only [show ((unpack p bits).m == 0) = false by simp [h], Bool.false_eq_true, ite_false]
  change (let digits := zeros (p.digits - (toString a).toList.length) ++ trimmed (toString a).toList
          if useExp p b digits then scientific p digits b
          else if (p == .single && (digits.length : Int) > b + 1) then fixed digits (b+1)
          else fixed digits (b+1) ++ (if !listing then "" else if p == .single then "!" else "#")) = _
  rw [trimmedEq, layout, significant]
  dsimp only [a, b]
  split
  · rfl
  · exact tagged _ _ _ _

theorem render_zero {bits : Nat} (h : (unpack p bits).m = 0) :
    render p bits listing = "0" ++ suffix p listing true := by
  rw [render]
  cases p <;> cases listing <;> simp [h, suffix]

structure Text (str : String) (whole : Bool) (limit : Nat) : Prop where
  print : Printable (encoded str)
  nonempty : 0 < (encoded str).length
  bound : (encoded str).length ≤ limit
  flag : str.toList.all Char.isDigit = whole

theorem zeros_digits (n : Nat) : Digits (zeros n) := by
  intro c hc
  have eq := List.eq_of_mem_replicate hc
  subst c
  decide

theorem point_bytes (d : Digits cs) :
    encoded (String.ofList ('.' :: cs)) = 46 :: glyphs cs := by
  rw [show '.' :: cs = ['.'] ++ cs from rfl, String.ofList_append, encoded_append, d.encoded]
  rfl

theorem text_digits (d : Digits cs) (ne : cs ≠ []) (le : cs.length ≤ n) :
    Text (String.ofList cs) true n := by
  constructor
  · rw [d.encoded]; exact d.printable
  · rw [d.encoded, glyphs_length]; exact List.length_pos_iff.mpr ne
  · rw [d.encoded, glyphs_length]; exact le
  · rw [String.toList_ofList, List.all_eq_true]; exact d

theorem text_point {ds : List Char} (before : Digits cs) (after : Digits ds)
    (le : cs.length+1+ds.length ≤ n) :
    Text (String.ofList (cs ++ '.' :: ds)) false n := by
  have eq : encoded (String.ofList (cs ++ '.' :: ds)) = glyphs cs ++ 46 :: glyphs ds := by
    rw [String.ofList_append, encoded_append, before.encoded, point_bytes after]
  constructor
  · rw [eq]
    exact before.printable.append (Display.Printable.append
      (xs := [46]) (by unfold Printable; decide) after.printable)
  · rw [eq, List.length_append, List.length_cons]; omega
  · rw [eq, List.length_append, List.length_cons, glyphs_length, glyphs_length]; omega
  · rw [String.toList_ofList, List.all_append, List.all_cons, show '.'.isDigit = false from rfl]
    simp

end Format
end_images

end GWBasic.Proofs.Interactive.Entry
