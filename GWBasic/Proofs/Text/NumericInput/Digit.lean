import GWBasic.Proofs.Text.NumericInput.RadixSource
import GWBasic.Proofs.Text.Expression.Radix.Advance

/-! The reply loop tests for a comma or end of line before decoding a digit. An invalid digit or a value above 65535 jumps to the retry code. -/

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

end GWBasic.Proofs.Text.NumericInput
