import GWBasic.Proofs.Text.NumericInput.Digit

/-! Hexadecimal and octal replies use the entire digit run. Extra text, even after a valid prefix, makes the whole reply invalid. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Entry.Flow.Expression.Radix (Base Acc decode)
open Entry.Flow.Input (literal separator literal_over)
open Expression.Radix (seq Span prefixed)
variable {cs : List Char} {base : Base} {digit : Nat}
open Entry.Flow.Input.Extended.Digit (decodeDigit)
open Entry.Flow.Input.Extended.Sum (accumulate)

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
