import GWBasic.Proofs.Interactive.Decimal.Start

/-! Character and byte views of the same decimal literal. The source
counts significant digits after trimming both ends. The machine
obtains the same count from X5 minus X6. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan

both_images
namespace Decimal

open GWBasic.AArch64 GWBasic.Core
open Kraken.AArch64 (XReg)
open Reader (chars digit)
open Spec.Tokenizer (coefficient)

variable {w : Environment} {n i gas : Nat} {xs out ds : List UInt8}
  {target : Bool} {s t : CPU.State} {b : UInt8} {p : Part}

open Spec.Tokenizer (digits decimal suffix Suffix)
variable {whole input rest : List UInt8}

def fractional (p : Part) (ds : List UInt8) := if p.isSome then ds.length else 0
def auto (p : Part) (ds : List UInt8) : Spec.MBF.Precision :=
  if significant p ds > 7 then .double else .single

def value (p : Part) (ds : List UInt8) (ending : Suffix) : Spec.Value × Bool :=
  let n := coefficient (chars (raw p ds))
  if !p.isSome && !ending.exp && ending.force.isNone && n < 32768 then
    (.integer n.toInt16, false)
  else
    Spec.MBF.decimal (ending.force.getD (auto p ds)) n (ending.power - fractional p ds)

def literal (p : Part) (ds xs : List UInt8) : Spec.Code × List Char × Bool :=
  let (ending, after) := suffix (chars xs)
  let (v, overflow) := value p ds ending
  ([.numeric v], after, overflow)

theorem chars_spaces (xs : List UInt8) :
    (chars xs).dropWhile (· == ' ') = chars (afterSpaces xs) := by
  unfold chars afterSpaces
  rw [List.dropWhile_map]
  have eq : ((fun c => c == ' ') ∘ (fun b : UInt8 => Char.ofNat b.toNat)) =
      (fun b => b == 32) := by
    funext b
    exact char_is b 32
  rw [eq]

theorem chars_strip (xs : List UInt8) :
    (chars xs).dropWhile (· == '0') = chars (strip xs) := by
  unfold chars strip
  rw [List.dropWhile_map]
  have eq : ((fun c => c == '0') ∘ (fun b : UInt8 => Char.ofNat b.toNat)) =
      (fun b => b == 48) := by
    funext b
    exact char_is b 48
  rw [eq]

theorem chars_length (xs : List UInt8) : (chars xs).length = xs.length := List.length_map _
theorem chars_reverse (xs : List UInt8) : (chars xs).reverse = chars xs.reverse :=
  (List.map_reverse ..).symm
theorem chars_append (xs ys : List UInt8) : chars xs ++ chars ys = chars (xs ++ ys) :=
  (List.map_append ..).symm

theorem reference_source (src : digits (chars input) = (chars whole, chars rest))
    (ok : ∀ b ∈ whole, digit b) (ne : whole ≠ []) :
    decimal true (chars input) = (Reader.tokens (reference whole), chars rest, false) := by
  have some : (chars whole).isEmpty = false := by cases whole <;> simp_all [chars]
  unfold decimal
  rw [src]
  simp only [some, Bool.not_false, Bool.and_self, ite_true, reference_spec ok]
  rfl

theorem point_source (src : digits (chars input) = (chars whole, chars rest))
    (dot : (afterSpaces rest) = 46 :: xs)
    (frac : digits (chars xs) = (chars ds, chars tail)) :
    decimal false (chars input) = literal (some whole) ds tail := by
  have eq : chars (afterSpaces rest) = '.' :: chars xs := by rw [dot]; rfl
  unfold decimal
  rw [src]
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, chars_spaces, eq]
  simp only [frac, chars_reverse, chars_strip, chars_append, chars_length]
  unfold literal value auto significant count raw fractional
  simp only [Option.isSome_some, Option.getD_some, ite_true, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ite_false]
  rfl

theorem whole_source (src : digits (chars input) = (chars whole, chars rest))
    (no : (afterSpaces rest).headD 0 ≠ 46) :
    decimal false (chars input) = literal none whole rest := by
  have no_dot (tail : List Char) : chars (afterSpaces rest) ≠ '.' :: tail := by
    intro eq
    cases he : afterSpaces rest with
    | nil => rw [he] at eq; contradiction
    | cons b tail =>
      rw [he] at eq
      have h : Char.ofNat b.toNat = '.' := (List.cons.inj eq).1
      have code := Reader.char_code b
      rw [h] at code
      apply no
      rw [he]
      exact UInt8.toNat_inj.mp code.symm
  unfold decimal
  rw [src]
  simp only [Bool.false_and, Bool.false_eq_true, ite_false, chars_spaces]
  simp only [List.reverse_nil, List.dropWhile_nil, List.append_nil, chars_strip, chars_length]
  unfold literal value auto significant count raw fractional
  simp only [Option.isSome_none, Option.getD_none, Bool.false_eq_true, ite_false,
    List.nil_append, Bool.not_false, Bool.true_and]
  split <;> rfl

end Decimal
end_images

end GWBasic.Proofs.Interactive.Entry.Scan
