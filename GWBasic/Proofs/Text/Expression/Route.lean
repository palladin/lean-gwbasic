import GWBasic.Proofs.Text.Expression.Number
import GWBasic.Proofs.Text.Expression.Select

/-! Inspect the byte tag in the secondary dispatch table after the
text-specific primary tests have succeeded. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor delimiter)
open Control (Tail Tokens SourceAt Correction)
open Spec (Code Token spaces)
open Record (unpack)

variable {r : Fragment} {xs ys : Code} {P : Invariant} {last : Nat}

open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Packed (Holds)
open Spec (Datum)
open Screen (Aligned)

open Interactive.Entry.Flow (split_cons space_free size)

variable {a n need : Nat} {c : Char}

namespace Number

open Interactive.Entry.Store (Text)
open Spec (NumericType Value)
open Interactive.Entry (leading afterSpaces)
open Control.Reference (keep)
open Temps (At Count Kept Init)

variable {v : Value}

open Control.Path (exec more)
open Interactive.Entry hiding exec more
open Interactive.Entry.Flow (head_cons)
open Interactive.Entry.Reader (digit)

verify_text L.numericPrimary .. L.numericPrimary_68

private def tests : List Test.Case :=
  [⟨.eq,11,textpc%L.based⟩,⟨.eq,12,textpc%L.based⟩,⟨.eq,28,textpc%L.loadNumber⟩,⟨.eq,29,textpc%L.singleToken⟩,⟨.eq,31,textpc%L.doubleToken⟩,
   ⟨.eq,34,textpc%L.typeMismatch⟩,⟨.eq,46,textpc%L.barePoint⟩,⟨.lt,48,textpc%L.variable⟩,⟨.lt,58,textpc%L.integerDigit⟩]

private theorem branches : Test.Checks exec .X1 textpc%L.variable textpc%L.numericPrimary tests := by
  text_chain L.numericPrimary to L.variable


def route (b : UInt8) : Int64 :=
  if b = 11 ∨ b = 12 then textpc%L.based else
  if b = 28 then entry .integer else
  if b = 29 then entry .single else
  if b = 31 then entry .double else
  if b = 46 then textpc%L.barePoint else
  if digit b then textpc%L.integerDigit else textpc%L.variable

private theorem target : ∀ b : UInt8, Primary.kind b = .number →
    Test.select textpc%L.variable (CPU.widen b) tests = route b := by decide +kernel

theorem dispatch {b : UInt8} (h : At n textpc%L.numericPrimary s m) (ch : s.get .X1 = CPU.widen b)
    (test : Primary.kind b = .number) (gas : Nat) :
    ∃ k t u, gas ≤ k ∧ Frame s t [] ∧ At n (route b) t u ∧ CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+18) (.running none m) = Console.cycle .terminal k (.running none u) := by
  obtain ⟨t,fr,path⟩ := Path.test branches s
  rw [ch,target b test] at path
  obtain ⟨k,u,le,atT,upper,eq⟩ := h.walk path gas
  exact ⟨k,t,u,le,fr,atT,upper,eq⟩

theorem numeric (v : Value) (xs : Code) : route (head (.numeric v::xs)) = entry v.kind := by
  cases v <;> rfl

theorem other (valid : Tokens xs) (present : ¬delimiter (head xs)) :
    (∃ v ts, xs = .numeric v :: ts) ∨ (head xs = 11 ∨ head xs = 12 ∨ 32 ≤ (head xs).toNat) := by
  cases xs with
  | nil => exact False.elim (present (.inl rfl))
  | cons x xs =>
    cases x with
    | numeric v => exact .inl ⟨v,xs,rfl⟩
    | octal => exact .inr (.inl rfl)
    | hex => exact .inr (.inr (.inl rfl))
    | keyword k => cases k <;> exact .inr (.inr (.inr (by rw [head_cons];decide)))
    | char c =>
      have byte := Interactive.Entry.Store.Extended.printable_byte (valid.ok c (by simp))
      right;right;right
      rw [head_cons]
      change 32 ≤ c.toNat.toUInt8.toNat
      rw [byte];exact (valid.ok c (by simp)).1
end Number


end GWBasic.Proofs.Text.Expression
