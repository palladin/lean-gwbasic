import GWBasic.Proofs.Text.Screen.Names
import GWBasic.Proofs.Text.Statement.Reserved
import GWBasic.Proofs.Text.Control.Tokens

/-! A reserved word occupies one packed byte. Ordinary uppercase
letters stay literal. This is also the distinction used by DEFDBL
before it consumes just the first letter of an identifier. -/

namespace GWBasic.Proofs.Text.Expression

open Interactive
open Control (Tokens)
open Statement (marker nameOf spelling)
open Screen (named Aligned)
open Spec (Code Token wordChar textKeywords)
open Record (expandByte unpack)

variable {c : Char} {xs : Code}

theorem marker_name (valid : Tokens (.char c :: xs)) (align : Aligned (.char c :: xs))
    (big : 126 < c.toNat) :
    named (.char c :: xs) = (nameOf c.toNat.toUInt8,(Interactive.Entry.Flow.splitArgs (unpack xs)).1) ∧
      textKeywords.contains (nameOf c.toNat.toUInt8) := by
  have table : ∀ b : UInt8, marker b →
      expandByte (Char.ofNat b.toNat) = spelling (nameOf b) ∧
      (∀ d ∈ (nameOf b).toList, wordChar d) ∧ textKeywords.contains (nameOf b) := by decide +kernel
  obtain ⟨eq,letters,used⟩ := table c.toNat.toUInt8
    ((valid.known c (by simp)).resolve_left (by omega))
  rw [Statement.char_code valid.ok] at eq
  obtain ⟨k,target,cs,ok,h⟩ := align
  have sep := Statement.packed_names k target ok [] c xs h.symm big
  refine ⟨?_,used⟩
  change Spec.identifier (Interactive.Entry.Flow.splitArgs (expandByte c ++ unpack xs)).1 = _
  rw [eq,spelling,Screen.readSpelling letters sep,String.ofList_toList]

theorem ordinary (align : Aligned (.char c :: xs)) (small : c.toNat ≤ 126) :
    ¬textKeywords.contains (named (.char c :: xs)).1 = true := by
  have table : ∀ name ∈ textKeywords, name.toList.head?.any Char.isAlpha ∧
      (wordByte (spelling name)).any (fun b => decide (126 < b.toNat)) := by decide +kernel
  intro used
  obtain ⟨alpha,code⟩ := table _ (List.contains_iff_mem.mp used)
  cases eq : wordByte (spelling (named (.char c :: xs)).1) with
  | none => rw [eq] at code;contradiction
  | some b =>
    rw [eq,Option.any_some,decide_eq_true_eq] at code
    obtain ⟨ys,e⟩ := Screen.compressed align alpha eq rfl
    have same := congrArg Char.toNat (Token.char.inj (List.cons.inj e).1)
    rw [Interactive.Entry.Reader.char_code] at same
    omega

end GWBasic.Proofs.Text.Expression
