import GWBasic.Proofs.Text.Expression.Radix.Boundary
import GWBasic.Proofs.Text.Expression.Radix.Based
import GWBasic.Proofs.Text.Expression.Radix.Decimal

/-! The two source readers agree on how to accumulate digits. The limit
is 32768 for decimal and 65536 for an unsigned hexadecimal or octal word. -/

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

open Spec.Parser (digit unsigned)
open Spec.Expression (basedDigits)
open Interactive.Entry.Flow.Expression.Radix (skipSpaces)

theorem Span.asDecimal (s : Span .decimal cs xs) (valid : Tokens xs) (n : Nat) :
    unsigned 10 n (args (seq cs xs)) = (value .decimal n cs,args (spaces xs)) := by
  induction cs generalizing n with
  | nil =>
    change unsigned 10 n (args xs) = (n,args (spaces xs))
    have skip := skipSpaces .decimal n (args xs)
    rw [Base.radix,←trimmed valid] at skip
    rw [←skip]
    cases eq : args (spaces xs) with
    | nil => rfl
    | cons t ts =>
      have free : t ≠ .char ' ' := by
        intro e
        subst t
        rw [trimmed valid] at eq
        exact Interactive.Entry.Flow.space_free _ _ eq
      rw [Spec.Parser.unsigned]
      · rw [show digit 10 t = none from s.noDigit eq]
      · exact fun h => free h
  | cons c cs ih =>
    obtain ⟨d,test,_⟩ := s.first
    rw [s.split.1,Spec.Parser.unsigned]
    · rw [value,test]
      change digit 10 (.char c) = some d at test
      rw [test]
      exact ih s.tail _
    · simpa using s.properties.2.1

theorem Span.asBased (s : Span base cs xs) (ne : base ≠ .decimal) (valid : Tokens xs) (n : Nat) :
    basedDigits base.radix n (args (seq cs xs)) = (value base n cs,args (spaces xs)) := by
  induction cs generalizing n with
  | nil =>
    change basedDigits base.radix n (args xs) = (n,args (spaces xs))
    rw [trimmed valid]
    cases eq : args xs with
    | nil => rfl
    | cons t ts =>
      have endAt : args (final base xs) = t::ts := by rw [final,ite_eq_right ne,eq]
      rw [Spec.Expression.basedDigits,s.noDigit endAt]
  | cons c cs ih =>
    obtain ⟨d,test,_⟩ := s.first
    rw [s.split.1,Spec.Expression.basedDigits,test,value,test]
    exact ih s.tail _

def result (base : Base) (v : Nat) (xs : Code) : Spec.Action (Spec.Datum × Code) :=
  if v < base.limit then pure (.num (.integer v.toInt16),args (spaces xs))
  else throw (.basic .overflow)

variable {w : Spec.Workspace} {t : Token}

theorem Span.tagged (s : Span base cs xs) (tag : prefixed base t) (valid : Tokens xs) (n : Nat) :
    Spec.Expression.primary w (n+1) (args (t :: seq cs xs)) =
      result base (value base 0 cs) xs := by
  have ne : base ≠ .decimal := by rcases tag with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  have body : Spec.Expression.based base.radix (args (seq cs xs)) = result base (value base 0 cs) xs := by
    have limit : base.limit = 65536 := by cases base <;> first | contradiction | rfl
    simp only [Spec.Expression.based,s.asBased ne valid,result,limit]
    split <;> split <;> first | rfl | omega
  rcases tag with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    rw [show args (_ :: seq cs xs) = _ :: args (seq cs xs) by rfl, Spec.Expression.primary] <;> exact body

theorem Span.plain (s : Span .decimal (c::cs) xs) (valid : Tokens xs) (n : Nat) :
    Spec.Expression.primary w (n+1) (args (seq (c::cs) xs)) =
      result .decimal (value .decimal 0 (c::cs)) xs := by
  have d := s.digits c (by simp)
  have table : ∀ b : UInt8, let x := Char.ofNat b.toNat
      (digit 10 (.char x)).isSome → x.isDigit ∧ x.isAlpha = false ∧ x ≠ '+' ∧ x ≠ '-' ∧ x ≠ '(' :=
    by decide +kernel
  specialize table c.toNat.toUInt8
  rw [Interactive.Entry.Store.printable_byte (s.printable c (by simp)),Char.ofNat_toNat] at table
  obtain ⟨num,a,plus,minus,par⟩ := table d
  have quote := s.properties.2.2.2.2
  have read := s.asDecimal valid 0
  rw [s.split.1] at read ⊢
  rw [Spec.Expression.primary]
  · simp only [a,num,Bool.false_eq_true,↓reduceIte,Spec.Parser.primary,read,result,Base.limit]
    by_cases small : value .decimal 0 (c::cs) < 32768 <;> simp only [small,↓reduceIte] <;> rfl
  all_goals simp [plus,minus,par,quote]

end GWBasic.Proofs.Text.Expression.Radix
