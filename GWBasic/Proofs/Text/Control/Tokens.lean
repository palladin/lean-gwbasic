import GWBasic.Proofs.Text.Statement.EndLine
import GWBasic.Proofs.Interactive.Control.LineNumber

/-! When a statement reads a line reference, packed text words are
neither digits nor spaces. Expanding one cannot add a leading digit. -/

namespace GWBasic.Proofs.Text.Control

open Interactive
open Interactive.Entry.Store.Extended (CodeOK tag_ok printable_byte)
open Interactive.Entry (afterSpaces leading)
open Interactive.Entry.Flow (packed head size digitValue)
open Interactive.Entry.Reader (digit)
open Record (unpack expandByte)
open Statement (Valid)
open Spec (Code Token spaces)

variable {xs ys : Code} {t : Token}

structure Tokens (xs : Code) : Prop where
  ok : CodeOK xs
  known : Valid xs

theorem Tokens.sub (a : Tokens xs) (le : ys ⊆ xs) : Tokens ys :=
  ⟨a.ok.sub le,a.known.sub le⟩

theorem Tokens.tail (a : Tokens (t::xs)) : Tokens xs :=
  a.sub (List.subset_cons_of_subset _ (List.Subset.refl _))

theorem Tokens.rest (a : Tokens xs) : Tokens (spaces xs) :=
  a.sub (List.dropWhile_subset _)

theorem Tokens.ascii (a : Tokens xs) : Interactive.Entry.Store.CodeOK (unpack xs) := by
  intro c hc
  obtain ⟨token,m,inside⟩ := List.mem_flatMap.mp hc
  cases token with
  | char d =>
    have all : ∀ b : UInt8, 32 ≤ b.toNat → (b.toNat ≤ 126 ∨ Statement.marker b) →
        ∀ x ∈ expandByte (Char.ofNat b.toNat), (match x with
          | .char y => decide (32 ≤ y.toNat ∧ y.toNat ≤ 126)
          | _ => false) = true := by decide +kernel
    have valid := a.ok d m
    specialize all d.toNat.toUInt8
    rw [printable_byte valid,Char.ofNat_toNat] at all
    unfold Interactive.Entry.Store.Printable
    exact of_decide_eq_true (all valid.1 (a.known d m) (.char c) inside)
  | _ => contradiction

theorem Tokens.bytes (a : Tokens xs) : afterSpaces (packed xs) = packed (spaces xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x = .char ' '
    · subst x; exact ih a.tail
    have ne := mt (tag_ok a.ok).2.2.mp h
    rw [← Statement.first_token x xs] at ne
    rw [spaces,List.dropWhile_cons,ite_eq_right (by simpa using h)]
    unfold afterSpaces packed
    cases eq : (x::xs).flatMap tokenBytes with
    | nil => rfl
    | cons b bs =>
      rw [eq,List.headD_cons] at ne
      simp [ne]

theorem Tokens.length (a : Tokens xs) : leading (packed xs) + size (spaces xs) = size xs := by
  have eq := Statement.length (packed xs)
  rw [a.bytes] at eq
  exact eq

theorem Tokens.source (a : Tokens xs) : spaces (unpack xs) = unpack (spaces xs) := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    by_cases h : t = .char ' '
    · subst t;exact ih a.tail
    obtain ⟨y,ys,eq,_,blank,_⟩ := Statement.expanded_head a.ok
    change spaces (Record.unpackToken t ++ unpack xs) = _
    rw [eq,List.cons_append,spaces,List.dropWhile_cons,ite_eq_right (by simpa using mt blank.mp h),
      spaces,List.dropWhile_cons,ite_eq_right (by simpa using h)]
    exact congrArg (· ++ unpack xs) eq.symm

theorem Tokens.digit_iff (a : Tokens xs) : Interactive.Entry.Reader.digit (head (unpack xs)) ↔
    Interactive.Entry.Reader.digit (head xs) := by
  cases xs with
  | nil => rfl
  | cons t xs =>
    obtain ⟨y,ys,eq,_⟩ := Statement.expanded_head a.ok
    change Interactive.Entry.Reader.digit (head (Record.unpackToken t ++ unpack xs)) ↔ _
    rw [eq,List.cons_append,Interactive.Entry.Flow.head_cons,Interactive.Entry.Flow.head_cons]
    cases t with
    | char c =>
      have all : ∀ b : UInt8,
          Interactive.Entry.Reader.digit
            (Interactive.Entry.Store.tag ((expandByte (Char.ofNat b.toNat)).headD (.char ' '))) ↔
          Interactive.Entry.Reader.digit b := by decide +kernel
      specialize all c.toNat.toUInt8
      rw [Statement.char_code a.ok] at all
      change expandByte c = y :: ys at eq
      rw [eq] at all
      exact all
    | _ =>
      have same := (List.cons.inj eq).1
      rw [same]

theorem Tokens.number (a : Tokens xs) (d : digit (head xs)) :
    ∃ c ys, xs = .char c :: ys ∧ unpack xs = .char c :: unpack ys ∧
      digitValue (unpack xs) = digitValue xs := by
  cases xs with
  | nil => contradiction
  | cons t xs =>
    rw [Interactive.Entry.Flow.head_cons] at d
    cases t with
    | char c =>
      have eq := printable_byte (a.ok c (by simp))
      change digit c.toNat.toUInt8 at d
      unfold digit at d
      rw [eq] at d
      have expanded : unpack (.char c :: xs) = .char c :: unpack xs := by
        change expandByte c ++ _ = _
        rw [expandByte,ite_eq_left (by omega)];rfl
      refine ⟨c,xs,rfl,expanded,?_⟩
      rw [expanded,digitValue,digitValue,Interactive.Entry.Flow.head_cons,Interactive.Entry.Flow.head_cons]
    | keyword k =>
      have hi := Interactive.Entry.Flow.high_keyword k
      change digit (keywordByte k) at d
      unfold digit at d; omega
    | numeric v => cases v <;> simp [digit,Interactive.Entry.Store.tag,tokenBytes,Spec.Value.kind] at d
    | _ => contradiction

end GWBasic.Proofs.Text.Control
