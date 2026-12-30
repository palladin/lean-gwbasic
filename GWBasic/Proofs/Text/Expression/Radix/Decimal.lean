import GWBasic.Proofs.Text.Expression.Radix.DecimalEnd

/-! A leading ASCII digit is part of an uncompressed reference, not
an MBF payload. Recover the exact characters returned by the scanner. -/

namespace GWBasic.Proofs.Text.Expression.Radix

open Interactive
open Interactive.Entry.Store (Text Printable)
open Interactive.Entry.Flow (splitArgs packed head size)
open Interactive.Entry.Flow.Expression.Radix (Base decode range small)
open Statement (Fragment Cursor)
open Spec (Code Token spaces)
open Record (unpack)
open Screen (Aligned)
open Control (Tail Tokens)

variable {r : Fragment} {xs ys : Code} {cs : List Char} {c : Char} {base : Base} {n : Nat}

open Spec.Tokenizer
open Interactive.Entry.Store (printable_byte)

private theorem initial {k : Nat} {target : Bool} {a : Char}
    (ok : Text (a::cs)) (digit : c.isDigit)
    (start : .char c :: xs = Record.pack (k+1) target (a::cs)) : a.isDigit := by
  have small : c.toNat ≤ 126 := Nat.le_trans (Char.isDigit_iff_toNat.mp digit).2 (by decide)
  have eq : unpack (Record.pack (k+1) target (a::cs)) = .char c :: unpack xs := by
    rw [←start];simp [unpack,Record.unpackToken,Record.expandByte,small]
  rw [Record.pack_inverse _ _ ok] at eq
  rcases (Measure.boundary (k+1) target (a::cs)).head _ _ rfl _ _ eq with rfl|rfl|rfl|rfl
  · rfl
  · contradiction
  · exact digit
  · have table : ∀ b : UInt8, (Char.ofNat b.toNat).toUpper.isDigit = (Char.ofNat b.toNat).isDigit :=
      by decide +kernel
    specialize table a.toNat.toUInt8
    rw [printable_byte (ok a (by simp)),Char.ofNat_toNat] at table
    exact table.symm.trans digit

theorem decimal (digit : c.isDigit) (h : Aligned (.char c :: xs)) :
    ∃ cs ys, Span .decimal (c::cs) ys ∧ xs = seq cs ys := by
  obtain ⟨k,target,cs,ok,start⟩ := h
  cases k with
  | zero => contradiction
  | succ k =>
    cases cs with
    | nil => contradiction
    | cons a cs =>
      have d := initial ok digit start
      have alpha : a.isAlpha = false := by
        have rev : ∀ b : UInt8, (Char.ofNat b.toNat).isDigit → (Char.ofNat b.toNat).isAlpha = false :=
          by decide +kernel
        specialize rev a.toNat.toUInt8
        rw [printable_byte (ok a (by simp)),Char.ofNat_toNat] at rev
        exact rev d
      have rest := (Interactive.Entry.Store.chunk_ok ok target).2
      have endDigits := (digitsEnd (a::cs)).1
      rw [Record.pack] at start
      simp only [chunk,d,Bool.true_or,↓reduceIte,Record.unit,alpha,Bool.false_eq_true] at start rest
      have start' := start
      dsimp only [Spec.Tokenizer.decimal,Id.run,pure,Pure.pure] at start rest
      generalize scanned : digits (a::cs) = z at start rest endDigits
      obtain ⟨ds,ys⟩ := z
      dsimp only at start rest endDigits
      split at start
      · rename_i yes
        rw [ite_eq_left yes] at rest
        generalize nextMode _ _ _ _ _ = mode at start
        obtain ⟨valid,dsOk⟩ := characters (coefficient ds)
        cases found : (toString (coefficient ds)).toList with
        | nil =>
          have notEmpty : (toString (coefficient ds)).toList ≠ [] := by
            rw [Nat.toString_eq_ofList_toDigits,String.toList_ofList]
            exact Nat.toDigits_ne_nil
          contradiction
        | cons d more =>
          rw [found,List.map_cons,List.cons_append] at start
          rw [found] at valid dsOk
          obtain ⟨equal,eq⟩ := List.cons.inj start
          obtain rfl := Token.char.inj equal
          exact ⟨more,_,⟨valid,dsOk,⟨k,mode,ys,rest,rfl⟩,decimalEnd k mode rest endDigits⟩,eq⟩
      · rename_i no
        have off : target = false := by
          cases target
          · rfl
          rw [digits,ite_eq_left d] at scanned
          have e := (Prod.mk.inj scanned).1
          rw [←e] at no;contradiction
        rw [off] at start'
        obtain ⟨v,hv⟩ := Number.decimalToken (a::cs)
        rw [hv] at start'
        cases start'

end GWBasic.Proofs.Text.Expression.Radix
