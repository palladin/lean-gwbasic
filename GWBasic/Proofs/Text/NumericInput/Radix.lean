import GWBasic.Proofs.Text.NumericInput.Reading
import GWBasic.Proofs.Text.Expression.Radix.Based
import GWBasic.Proofs.Text.Expression.Radix.Boundary
import GWBasic.Proofs.Text.Expression.Radix.Advance

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Core
open Entry (Frame)
open Entry.Flow.Input (passId passKeep atomRegs noneBad literal separator literal_over)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path)
open Control.Path (exec more nextRegs)
open Entry.Flow.Expression.Radix (Base Acc decode)
open Expression.Radix (seq Span)

variable {xs ys : Code} {x : Token} {c : Char} {v : Value} {s t : CPU.State} {b : UInt8}
  {last n : Nat} {dst next : Int64} {neg : Bool} {cs : List Char} {base : Base} {digit : Nat}

/-! A scanned radix prefix fixes the extent of its digit run. The next token can be a compressed word, so the proof checks the expanded source at the same boundary. -/

theorem delimiter (tokens : Tokens xs) :
    head xs = 0 ∨ head xs = 44 ↔ separator (unpack xs) := by
  rw [←tokens.symbol 0,←tokens.symbol 44,Entry.Flow.head_zero tokens.ascii,
    Entry.Flow.head_char (b:=44) tokens.ascii (by decide) (by decide)]
  rfl

theorem stopped (h : Normalized xs) (span : Span base cs xs)
    (radix : base ≠ .decimal) (fit : n < 65536) :
    literal base n (unpack xs) = some (.integer n.toInt16,unpack xs) := by
  have final := span.last
  rw [Expression.Radix.final,ite_eq_right radix] at final
  have done : Spec.Parser.unsigned base.radix n (unpack xs) = (n,unpack xs) := by
    cases eq : unpack xs with
    | nil => rfl
    | cons x ys =>
      have free : x ≠ .char ' ' := by
        intro e
        subst x
        have clean := h.source
        rw [eq] at clean
        exact Entry.Flow.space_free _ _ clean
      have empty : Spec.Parser.digit base.radix x = none := by
        cases x with
        | char c => exact final c ys eq
        | _ => rfl
      rw [Spec.Parser.unsigned,empty] <;> first | rfl | exact free
  simp [literal,done,Nat.not_le.mpr fit]

theorem oneDigit (span : Span base (c::cs) xs)
    (yes : Spec.Parser.digit base.radix (.char c) = some digit) :
    literal base n (unpack (seq (c::cs) xs)) =
      literal base (n*base.radix+digit) (unpack (seq cs xs)) := by
  simp only [literal,span.seq_eq]
  rw [Spec.Parser.unsigned,yes] <;> first | rfl | simpa using span.properties.2.1

theorem Normalized.afterDigits (h : Normalized (x::seq cs xs)) (span : Span base cs xs) :
    Normalized xs :=
  ⟨span.tokens h.tokens.tail,span.aligned,
    (fun m => h.compact (.tail _ (List.mem_append.mpr (.inr m)))),
    Nat.le_trans (Entry.Flow.size_le ((List.suffix_append _ _).trans (List.suffix_cons _ _))) h.bound⟩

/-! The reply loop tests for a comma or end of line before decoding a digit. An invalid digit or a value above 65535 jumps to the retry code. -/

section
open Entry.Flow.Input.Extended.Digit (decodeDigit)
open Entry.Flow.Input.Extended.Sum (accumulate)
open Entry.Flow.Input.Extended.Digit hiding more exec
open Entry.Test (Checks)

private def ends : List Entry.Test.Case :=
  [⟨.eq,0,textpc%L.basedEnd⟩,⟨.eq,44,textpc%L.basedEnd⟩]

private theorem checks : Checks Control.Path.exec .X1 textpc%L.fieldDigit_20 textpc%L.fieldDigit_4 ends := by
  text_chain L.fieldDigit_4 to L.fieldDigit_20

theorem nextDigit (tokens : Tokens xs) (clean : spaces xs = xs)
    (cur : Cursor last (b::packed xs) s) :
    ∃ t, Path 11 textpc%L.fieldDigit s
      (if head xs = 0 ∨ head xs = 44 then textpc%L.basedEnd else textpc%L.fieldDigit_20) t ∧
      Frame s t nextRegs ∧ Cursor last (packed xs) t := by
  obtain ⟨a,step,fa,atA⟩ := advanceTokens (dst:=textpc%L.fieldDigit_4) tokens clean cur
    (textstep%L.fieldDigit s)
  obtain ⟨t,ft,run⟩ := Path.test checks a
  have eq : ∀ b : UInt8, Entry.Test.select textpc%L.fieldDigit_20 (CPU.widen b) ends =
      (if b = 0 ∨ b = 44 then textpc%L.basedEnd else textpc%L.fieldDigit_20) := by decide +kernel
  rw [atA.head,eq] at run
  exact ⟨t,step.add run,fa.trans (ft.weaken (by decide)),atA.keep ft⟩

theorem decodeByte (ch : s.get .X1 = CPU.widen b)
    (width : s.get .X8 = .ofNat 64 base.radix) :
    ∃ t, Path 9 textpc%L.fieldDigit_20 s
      (if (decode base b).isSome then textpc%L.fieldAccumulate_8 else textpc%L.redoInput) t ∧
      Frame s t [.X20] ∧ ∀ d, decode base b = some d → t.get .X20 = .ofNat 64 d := by
  obtain ⟨g,t,_,step,fr,value⟩ := decodeDigit ch width 0
  exact ⟨t,Path.segment step (by omega) (by split <;> decide +kernel),fr,value⟩

theorem addDigit (acc : Acc base n s) (which : base ≠ .decimal) (fit : n < 65536)
    (val : s.get .X20 = .ofNat 64 digit) (small : digit < base.radix) :
    ∃ t, Path 5 textpc%L.fieldAccumulate_8 s
      (if n*base.radix+digit < 65536 then textpc%L.fieldDigit else textpc%L.redoInput) t ∧
      Frame s t [.X0,.X17] ∧ Acc base (n*base.radix+digit) t := by
  obtain ⟨g,t,_,step,fr,out⟩ := accumulate acc which fit val small 0
  exact ⟨t,Path.segment step (by omega) (by split <;> decide +kernel),fr,out⟩

end

/-! Hexadecimal and octal replies use the entire digit run. Extra text, even after a valid prefix, makes the whole reply invalid. -/

open Entry.Scan.Extended.Flow.Expression.Radix (word)

private theorem lastDigit (h : Normalized xs) (span : Span base [] xs)
    (cur : Cursor last (b::packed xs) s) (acc : Acc base n s) (which : base ≠ .decimal)
    (fit : n < 65536) (pass : passId s) (pos : s.get .X5 = 0) :
    Reading (410 + cost xs) last textpc%L.fieldDigit s (literal base n (unpack xs)) := by
  obtain ⟨a,step,fa,atA⟩ := nextDigit h.tokens h.skip cur
  have ready := acc.keep fa
  rw [stopped h span which fit]
  by_cases sep : head xs = 0 ∨ head xs = 44
  · rw [ite_eq_left sep] at step
    obtain ⟨g,f,_,path,ff,val⟩ := word ready fit 0
    have finish := Path.segment (n:=9) path (by omega)
    have fr : Frame s f atomRegs := (fa.weaken (by decide)).trans (ff.weaken (by decide))
    obtain ⟨t,run,ft,held⟩ := endAtom (neg:=false) (passKeep pass fr) val
      ((fr.reg _ (by decide)).trans pos)
    exact .done (by omega) ((step.add finish).add run) ((fr.weaken (by decide)).trans
      (ft.weaken (by decide))) rfl h (keep (keep atA ff) ft) held
  rw [ite_eq_right sep] at step
  obtain ⟨t,path,ft,_⟩ := decodeByte (b:=head xs) atA.head (ready.ready which)
  have no := span.stop h.tokens
  rw [Expression.Radix.final,ite_eq_right which] at no
  rw [no,ite_eq_right (by decide)] at path
  refine .bad ((step.add path).extend (by omega))
    ((fa.weaken (by decide)).trans (ft.weaken (by decide))) ?_
  intro v rest eq
  cases eq
  exact mt (delimiter h.tokens).mpr sep

theorem digits (h : Normalized xs) (span : Span base cs xs)
    (tokens : Tokens (seq cs xs)) (cur : Cursor last (b::packed (seq cs xs)) s)
    (acc : Acc base n s) (which : base ≠ .decimal)
    (fit : n < 65536) (pass : passId s) (pos : s.get .X5 = 0) :
    Reading (410 + cost (seq cs xs)) last textpc%L.fieldDigit s
      (literal base n (unpack (seq cs xs))) := by
  induction cs generalizing s n b with
  | nil => exact lastDigit h span cur acc which fit pass pos
  | cons c cs ih =>
    obtain ⟨d,test,dec,small⟩ := span.first
    obtain ⟨a,step,fa,atA⟩ := nextDigit tokens span.noSpace cur
    have bounds := Entry.Flow.Expression.Radix.range dec
    have no : ¬ (head (seq (c::cs) xs) = 0 ∨ head (seq (c::cs) xs) = 44) := by
      rintro (eq|eq) <;> rw [eq] at bounds <;> contradiction
    rw [ite_eq_right no] at step
    obtain ⟨q,read,fq,decoded⟩ := decodeByte (b:=head (seq (c::cs) xs)) atA.head ((acc.keep fa).ready which)
    simp only [dec,Option.isSome_some,ite_true] at read
    obtain ⟨t,add,ft,next⟩ := addDigit ((acc.keep fa).keep fq) which fit (decoded d dec) small
    have fr : Frame s t atomRegs := ((fa.weaken (by decide)).trans
      (fq.weaken (by decide))).trans (ft.weaken (by decide))
    rw [oneDigit span test]
    by_cases ok : n*base.radix+d < 65536
    · rw [ite_eq_left ok] at add
      have ptr : Cursor last (c.toNat.toUInt8::packed (seq cs xs)) t := keep (keep atA fq) ft
      have pay : 32 + cost (seq cs xs) ≤ cost (seq (c::cs) xs) := cost_tail (.char c) _
      exact (ih span.tail (Tokens.tail (t:=.char c) tokens) ptr next ok (passKeep pass fr)
        ((fr.reg _ (by decide)).trans pos)).before ((step.add read).add add) fr (by omega)
    rw [ite_eq_right ok] at add
    rw [literal_over _ (Nat.le_of_not_gt ok)]
    exact .bad (((step.add read).add add).extend (by omega)) (fr.weaken (by decide)) noneBad

end GWBasic.Proofs.Text.NumericInput
