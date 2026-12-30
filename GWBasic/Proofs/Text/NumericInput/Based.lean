import GWBasic.Proofs.Text.NumericInput.Radix

/-! The radix prefix sets the accumulator to base 8 or 16. The scanner proof tells the field reader exactly how many digits it must consume. -/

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

open Entry.Flow.Input (atom)
open Expression.Temps (Init)

verify_text L.inputRadix .. L.inputRadix_12

private theorem selectBase (cur : Cursor last (packed (x::xs)) s)
    (init : Init s) (tag : prefixed base x) :
    ∃ t, Path 4 textpc%L.inputRadix s textpc%L.fieldDigit t ∧
      Frame s t [.X8] ∧ Acc base 0 t := by
  let a := compared (s.put .X8 8) .X1 12
  have fa : Frame s a [.X8] := (Frame.refl.put (by decide)).cmp
  have test := steps% L.inputRadix .. L.inputRadix_8 from s
  rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rw [ite_eq_right (by simp only [compared_eq,get_put,reduceCtorEq,ite_false,cur.head,packed,Statement.first_token];decide)] at test
    let d := a.put .X8 16
    have fd : Frame s d [.X8] := fa.put (by decide)
    exact ⟨d,extendStep test (textstep%L.inputRadix_12 a),fd,fun _ => by simp [d,get_put];rfl,
      (fd.reg _ (by decide)).trans init.width,(fd.reg _ (by decide)).trans init.sign,
      (fd.reg _ (by decide)).trans init.mantissa⟩
  · rw [ite_eq_left (by simp only [compared_eq,get_put,reduceCtorEq,ite_false,cur.head,packed,Statement.first_token];decide)] at test
    exact ⟨a,test.extend (by decide),fa,fun _ => by simp [a,get_compared,get_put];rfl,
      (fa.reg _ (by decide)).trans init.width,(fa.reg _ (by decide)).trans init.sign,
      (fa.reg _ (by decide)).trans init.mantissa⟩

theorem based (h : Normalized (x::xs)) (cur : Cursor last (packed (x::xs)) s)
    (init : Init s) (pass : passId s) (pos : s.get .X5 = 0) (tag : prefixed base x) :
    Reading (450 + cost (x::xs)) last textpc%L.inputRadix s (atom false (unpack (x::xs))) := by
  obtain ⟨cs,ys,span,rfl⟩ := Expression.Radix.based tag h.aligned
  obtain ⟨t,path,fr,acc⟩ := selectBase cur init tag
  have eq : atom false (unpack (x::seq cs ys)) = literal base 0 (unpack (seq cs ys)) := by
    rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
  have which : base ≠ .decimal := by rcases tag with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have ptr : Cursor last (head (x::seq cs ys)::packed (seq cs ys)) t := by
    rcases tag with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact keep cur fr
  rw [eq]
  exact (digits (h.afterDigits span) span h.tokens.tail ptr acc which (by decide) (passKeep pass fr)
    ((fr.reg _ (by decide)).trans pos)).before path fr (by have := cost_tail x (seq cs ys);omega)

end GWBasic.Proofs.Text.NumericInput
