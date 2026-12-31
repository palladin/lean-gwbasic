import GWBasic.Proofs.Text.Expression.Radix.Span

namespace GWBasic.Proofs.Text.Expression.Radix

open Interactive
open Interactive.Entry.Store (Text Printable printable_byte)
open Interactive.Entry.Flow (head)
open Interactive.Entry.Flow.Expression.Radix (Base small)
open Spec (Code Token spaces)
open Record (unpack)
open Screen (Aligned)
open Spec.Tokenizer

variable {xs ys : Code} {cs : List Char} {c : Char} {n : Nat}

/-! Line-reference mode keeps decimal digits as characters. Scanning
normalizes the digit run, including blanks between digits. -/

def NoDigit (cs : List Char) :=
  ∀ c ds, cs.dropWhile (· == ' ') = c::ds → c.isDigit = false

theorem digitsEnd (cs : List Char) : NoDigit (digits cs).2 ∧ ((digits cs).1 = [] → NoDigit cs) := by
  induction cs with
  | nil => exact ⟨fun _ _ => nofun,fun _ _ _ => nofun⟩
  | cons c cs ih =>
    rw [digits]
    generalize digits cs = z at *
    obtain ⟨ds,ys⟩ := z
    dsimp only at *
    split
    · exact ⟨ih.1,nofun⟩
    rename_i no
    split
    · rename_i blank
      rw [beq_iff_eq] at blank
      subst c
      have same : NoDigit (' '::cs) ↔ NoDigit cs := by simp [NoDigit]
      split
      · rename_i empty
        have h := same.mpr (ih.2 (List.isEmpty_iff.mp empty))
        exact ⟨h,fun _ => h⟩
      · exact ⟨ih.1,fun e => same.mpr (ih.2 e)⟩
    · rename_i ne
      have h : NoDigit (c::cs) := by
        intro d ds eq
        simp only [List.dropWhile_cons,ne] at eq
        obtain rfl := (List.cons.inj eq).1
        exact Bool.eq_false_iff.mpr no
      exact ⟨h,fun _ => h⟩

private theorem next (k : Nat) (target : Bool) (ok : Text cs) (endDigits : NoDigit cs)
    (x : Char) (xs : Code)
    (eq : unpack (spaces (Record.pack k target cs)) = .char x :: xs) : x.isDigit = false := by
  induction k generalizing target cs with
  | zero => contradiction
  | succ k ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      by_cases blank : c = ' '
      · subst c
        have start : Record.pack (k+1) target (' '::cs) =
            .char ' ' :: Record.pack k target cs := by cases target <;>rfl
        rw [start] at eq
        exact ih target ok.tail (by simpa [NoDigit] using endDigits) (by simpa [spaces] using eq)
      have digit := endDigits c cs (by simp [blank])
      have edge := (Measure.boundary (k+1) target (c::cs)).head c cs rfl
      rw [←Record.pack_inverse _ _ ok] at edge
      have clean : spaces (Record.pack (k+1) target (c::cs)) = Record.pack (k+1) target (c::cs) := by
        cases e : Record.pack (k+1) target (c::cs) with
        | nil => rfl
        | cons a ts =>
          by_cases h : a = .char ' '
          · subst a
            rw [e] at edge
            rcases edge ' ' (unpack ts) rfl with rfl|e|e|e
            · contradiction
            · contradiction
            · exact False.elim (blank e.symm)
            · have table : ∀ b : UInt8, ' ' = (Char.ofNat b.toNat).toUpper → ' ' = Char.ofNat b.toNat :=
                by decide +kernel
              specialize table c.toNat.toUInt8
              rw [printable_byte (ok c (by simp)),Char.ofNat_toNat] at table
              exact False.elim (blank (table e).symm)
          · simp [spaces,h]
      rw [clean] at eq
      rcases edge _ _ eq with rfl|rfl|rfl|rfl
      · contradiction
      · rfl
      · exact digit
      · have table : ∀ b : UInt8, (Char.ofNat b.toNat).toUpper.isDigit = (Char.ofNat b.toNat).isDigit :=
          by decide +kernel
        specialize table c.toNat.toUInt8
        rw [printable_byte (ok c (by simp)),Char.ofNat_toNat] at table
        exact table.trans digit

theorem decimalEnd (k : Nat) (target : Bool) (ok : Text cs) (endDigits : NoDigit cs)
    (x : Char) (xs : Code) (eq : unpack (final .decimal (Record.pack k target cs)) = .char x :: xs) :
    Spec.Parser.digit Base.decimal.radix (.char x) = none := by
  have stop := next k target ok endDigits x xs eq
  simp only [Spec.Parser.digit,stop,Base.radix,Bool.false_eq_true,↓reduceIte]
  have tooHigh : ¬ x.toNat - 65 + 10 < 10 := by omega
  split <;> simp [guard,tooHigh]

theorem characters (n : Nat) :
    Text (toString n).toList ∧
    ∀ c ∈ (toString n).toList, (Spec.Parser.digit Base.decimal.radix (.char c)).isSome := by
  rw [Nat.toString_eq_ofList_toDigits, String.toList_ofList]
  constructor <;> intro c mem <;> have h := Nat.isDigit_of_mem_toDigits (by decide) (by decide) mem
  · have bounds : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := Char.isDigit_iff_toNat.mp h
    unfold Printable;omega
  · have bounds : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := Char.isDigit_iff_toNat.mp h
    have le : c.toNat - 48 < 10 := by omega
    simp [Spec.Parser.digit,Base.radix,h,guard,le]

/-! A leading ASCII digit is part of an uncompressed reference, not
an MBF payload. Recover the exact characters returned by the scanner. -/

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
