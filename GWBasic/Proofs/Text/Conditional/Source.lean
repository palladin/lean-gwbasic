import GWBasic.Proofs.Text.Frames.Skip
import GWBasic.Proofs.Text.Expression.Call
import GWBasic.Proofs.Interactive.Control.Nesting

/-! Keyword tokens are disjoint from every extended text keyword. Each selected arm starts on a scanner boundary. -/

namespace GWBasic.Proofs.Text.Conditional

open Core AArch64 Interactive
open Interactive.Entry (encoded)
open Interactive.Entry.Flow (packed space_free Shape)
open Statement (Fragment body)
open Record (unpack)
open Spec (Code spaces Token Keyword Value)
open Control (Tail Tokens)
open Expression (Input)
open Screen (Aligned)
open Interactive.Entry.Store.Extended (tag tag_ok)

variable {t : CPU.State} {xs : Code} {b : UInt8} {r : Fragment} {x : Token} {c : Char}
  {key : Keyword}

theorem tagKeyword (a : Tokens (x::xs)) : tag x = keywordByte key ↔ x = .keyword key := by
  cases x with
  | keyword k => exact ⟨fun h => congrArg Token.keyword (keywordByte_injective h),
      fun h => congrArg keywordByte (Token.keyword.inj h)⟩
  | char c =>
    have no : ¬ Statement.marker (keywordByte key) := by cases key <;> decide +kernel
    refine iff_of_false ?_ nofun
    intro eq
    change c.toNat.toUInt8 = keywordByte key at eq
    rcases a.known c (by simp) with small | used
    · have high := Interactive.Entry.Flow.high_keyword key
      rw [←eq,Interactive.Entry.Store.Extended.printable_byte (a.ok c (by simp))] at high
      omega
    · exact no (eq ▸ used)
  | numeric v =>
    have high := Interactive.Entry.Flow.high_keyword key
    cases v <;> refine iff_of_false ?_ nofun <;> intro eq <;> rw [←eq] at high <;>
      simp [tag,tokenBytes,Value.kind] at high
  | hex | octal =>
    have high := Interactive.Entry.Flow.high_keyword key
    refine iff_of_false ?_ nofun
    intro eq
    rw [←eq] at high
    contradiction

theorem alignedAfter (suf : List.IsSuffix (.keyword key::xs) r.encoded.body)
    (rem : key ≠ .rem := by decide)
  (dat : key ≠ .data := by decide) : Aligned xs := by
  obtain ⟨pre,eq⟩ := suf.trans r.suffix
  refine Expression.KeywordEnd.following rem dat (cs:=Interactive.Entry.Reader.chars r.origin.text)
    (k:=r.origin.text.length) (target:=false) ?_ pre eq.symm
  intro d hd
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hd
  rw [Interactive.Entry.Store.Printable,Interactive.Entry.Reader.char_code]
  exact r.origin.legal.printable b hb

theorem afterKey (suf : List.IsSuffix (.keyword key::xs) r.encoded.body)
    (ok : Tokens (.keyword key::xs)) (rem : key ≠ .rem := by decide)
    (dat : key ≠ .data := by decide) : Input r (spaces xs) := by
  have align := alignedAfter suf rem dat
  have shape : Shape .code (unpack xs) := by
    obtain ⟨k,target,ds,valid,rfl⟩ := align
    rw [Record.pack_inverse _ _ valid]
    exact (Interactive.Entry.Flow.Lexical.loop _ _ _ Spec.textKeywords).shape
  have tail : Tail r xs := ⟨ok.tail,(List.suffix_cons _ _).trans suf,shape⟩
  exact ⟨tail.spaced,align.spaces,space_free _⟩

theorem noSpace (h : Input r xs) : (packed xs).headD 0 ≠ 32 := by
  cases xs with
  | nil => decide
  | cons t xs =>
    rw [packed,Statement.first_token]
    exact fun eq => h.trimmed _ (congrArg (· :: xs) ((tag_ok h.ok).2.2.mp eq))

end GWBasic.Proofs.Text.Conditional
