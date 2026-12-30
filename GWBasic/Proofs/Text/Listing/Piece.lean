import GWBasic.Proofs.Text.Listing.Spacing
import GWBasic.Proofs.Text.Listing.Shape

/-! Detokenize one tag. The source distinguishes keyword tokens from
the text names stored as character lists. The printer sees one tag in
both cases, so both space rules are expressed in terms of the next tag. -/

namespace GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing

open Core AArch64
open Kraken.AArch64 (XReg)
open Spec (Code Token Keyword)
open Flow (packed size head address size_cons head_cons)
open Text.Control (Tokens)
open Text.Record (unpack unpackToken)
open Store.Extended (CodeOK tag printable_byte)

variable {m t : CPU.State} {stop gas reserve : Nat} {xs ys : Code} {x : Token}

open Flow (Shape ContextMode)
open Text.Listing (put After)
open Text.Record (expandByte)

def literal (c : Char) (xs : Code) :=
  if c == ':' && (unpack xs).head? == some (.keyword .otherwise) then "" else String.singleton c

def piece (t : Token) (xs : Code) : String :=
  match t with
  | .char c =>
    if c.toNat ≤ 126 then literal c xs else
    let name := Spec.expand (expandByte c)
    name ++ suffix name (head xs)
  | .keyword k => k.spelling ++ extra (head xs)
  | .numeric v => v.magnitudeText true
  | .hex => "&H"
  | .octal => "&O"

theorem separation (ok : Tokens xs) (upper : Flow.Lexical.notLower (unpack xs)) :
    separated (head xs) = (unpack xs).head?.any Spec.needsSpace := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [head_cons]
    cases x with
    | numeric v => cases v <;> rfl
    | keyword k => cases k <;> rfl
    | hex | octal => rfl
    | char c =>
      have test : ∀ b : UInt8, 32 ≤ b.toNat → (b.toNat ≤ 126 ∨ Text.Statement.marker b) →
          let w := expandByte (Char.ofNat b.toNat)
          (w.head?.any (fun t => match t with | .char a => a.isLower | _ => false)) = false →
          separated b = w.head?.any Spec.needsSpace := by decide +kernel
      have char := ok.ok c (by simp)
      specialize test c.toNat.toUInt8
      rw [printable_byte char,Char.ofNat_toNat] at test
      obtain ⟨a,as,eq,_⟩ := Text.Statement.expanded_head ok.ok
      change expandByte c = a :: as at eq
      change Flow.Lexical.notLower (expandByte c ++ unpack xs) at upper
      change separated c.toNat.toUInt8 = (expandByte c ++ unpack xs).head?.any _
      rw [eq,List.cons_append] at upper ⊢
      specialize test char.1 (ok.known c (by simp))
      dsimp only at test
      rw [eq] at test
      apply test
      cases a with
      | char => exact upper
      | _ => rfl

theorem isRadix (ok : Tokens xs) :
    radix (head xs) = (unpack xs).head?.any (fun t => t == .hex || t == .octal) := by
  cases xs with
  | nil => rfl
  | cons t xs =>
    rw [head_cons]
    cases t with
    | numeric v => cases v <;> rfl
    | keyword k => cases k <;> rfl
    | hex | octal => rfl
    | char c =>
      have test : ∀ b : UInt8, 32 ≤ b.toNat →
          radix b = (expandByte (Char.ofNat b.toNat)).head?.any (fun t => t == .hex || t == .octal) :=
        by decide +kernel
      have char := ok.ok c (by simp)
      specialize test c.toNat.toUInt8
      rw [printable_byte char,Char.ofNat_toNat] at test
      obtain ⟨a,as,eq,_⟩ := Text.Statement.expanded_head ok.ok
      change expandByte c = a :: as at eq
      change radix c.toNat.toUInt8 = (expandByte c ++ unpack xs).head?.any _
      rw [test char.1,eq];rfl

theorem spacing (ok : Tokens xs) (upper : Flow.Lexical.notLower (unpack xs)) (name : String) :
    suffix name (head xs) =
      if (Text.Listing.layout xs).head?.any (Spec.Tokenizer.separate name) then " " else "" := by
  rw [suffix,extra,separation ok upper,isRadix ok,Text.Listing.first ok]
  cases (unpack xs).head? with
  | none => simp
  | some t =>
    cases h : bare name <;> unfold bare at h <;> cases t <;>
      simp only [Option.any_some, Spec.Tokenizer.separate, h] <;> rfl

theorem plainWord {cs : Code}
    (ok : ∀ t ∈ cs, (match t with | .char c => c != ':' | _ => false) = true) (tail : Code) :
    Spec.expand (cs ++ tail) = Spec.expand cs ++ Spec.expand tail := by
  induction cs with
  | nil => simp [Spec.expand]
  | cons t ts ih =>
    have char := ok t (by simp)
    specialize ih (fun a ha => ok a (List.mem_cons_of_mem _ ha))
    cases t with
    | char c =>
      have ne : c ≠ ':' := by simpa using char
      rw [List.cons_append,Spec.expand,Spec.expand.eq_def (.char c :: ts),ih]
      simp [ne,String.append_assoc]
    | _ => contradiction

theorem expand {mode : ContextMode} (ok : Tokens (x :: xs))
    (shape : Shape mode (unpack (x :: xs))) (after : After (x :: xs)) :
    Spec.expand (Text.Listing.layout (x :: xs)) = piece x xs ++ Spec.expand (Text.Listing.layout xs) := by
  change Spec.expand (put x (Text.Listing.layout xs)) = _
  cases x with
  | keyword k =>
    have upper : Flow.Lexical.notLower (unpack xs) := shape.1.2
    rw [put.eq_def,Spec.expand,piece,extra,Text.Listing.first ok.tail,separation ok.tail upper]
  | char c =>
    by_cases small : c.toNat ≤ 126
    · rw [put,ite_eq_left small, Spec.expand, piece,ite_eq_left small,literal,Text.Listing.first ok.tail]
    have valid := ok.ok c (by simp)
    have mark := (ok.known c (by simp)).resolve_left small
    have test : ∀ b : UInt8, Text.Statement.marker b →
        ∀ t ∈ expandByte (Char.ofNat b.toNat), (match t with
          | .char d => d != ':'
          | _ => false) = true := by decide +kernel
    specialize test c.toNat.toUInt8 mark
    rw [printable_byte valid,Char.ofNat_toNat] at test
    have upper := after.1 (Nat.lt_of_not_ge small)
    simp only [put,piece,small,↓reduceIte,spacing ok.tail upper]
    split
    · rw [plainWord test,Spec.expand.eq_def (.char ' ' :: _)]
      simp [String.append_assoc]
    · rw [plainWord test,String.append_empty]
  | _ => rw [put.eq_def,Spec.expand];rfl


end GWBasic.Proofs.Interactive.Entry.Scan.Extended.Listing
