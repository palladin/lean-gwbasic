import GWBasic.Proofs.Text.Expression.Builtin.Val.Enter
import GWBasic.Proofs.Text.Expression.Builtin.Val.Sign

/-! Relate the filtered byte sequence, optional decimal sign and radix choice to the independent VAL definition. -/

namespace GWBasic.Proofs.Text.Expression.Builtin.Val

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas compared get_compared compared_eq compared_ge get_write)
open Interactive.Entry.Packed (Holds signWord)
open Kraken.AArch64 (MachineState MachineData XReg)
open Temps (At)
open Spec (Value)
open Interactive.Entry.Reader (chars char_code digit)
open Spec.Expression (valBlank)

variable {s t r : CPU.State} {pc dst : Int64} {gas cost need n j k p : Nat}
  {m u : MachineState} {rs : List XReg} {d e : MachineData} {i : Word}
  {v : Value} {x : String} {bs out tail : List UInt8} {b : UInt8} {neg : Bool}


abbrev clean (x : String) := (Variables.chars x).filter takeByte

theorem noSpace (x : String) : 32 ∉ digits (clean x) := by
  intro mem
  have res := List.mem_of_mem_drop mem
  exact (takeByte_iff _ |>.mp (List.mem_filter.mp res).2).1 rfl

theorem unsignedSign (bs : List UInt8) (eq : firstIndex bs = 0) : minus bs = false := by
  unfold firstIndex at eq
  split at eq
  · contradiction
  · rename_i h
    exact Bool.eq_false_iff.mpr (fun bad => h (.inl (beq_iff_eq.mp bad)))

theorem parsedText (h : StringAt d i x) :
    Spec.Expression.val x = parse (minus (clean x)) (firstIndex (clean x)) (digits (clean x)) := by
  unfold Spec.Expression.val
  rw [←filtered h]
  rw [show (Variables.chars x).filter takeByte = clean x from rfl]
  cases input : clean x with
  | nil => rfl
  | cons b bs =>
    rw [show chars (b::bs) = Char.ofNat b.toNat :: chars bs from rfl]
    by_cases amp : b = 38
    · subst b;rfl
    by_cases sub : b = 45
    · subst b;rfl
    by_cases plus : b = 43
    · subst b;rfl
    have ne (q : UInt8) (e : b ≠ q) : Char.ofNat b.toNat ≠ Char.ofNat q.toNat := by
      intro eq
      have := congrArg Char.toNat eq
      rw [char_code,char_code] at this
      exact e (UInt8.toNat_inj.mp this)
    have h₁ : Char.ofNat b.toNat ≠ '&' := ne 38 amp
    have h₂ : Char.ofNat b.toNat ≠ '-' := ne 45 sub
    have h₃ : Char.ofNat b.toNat ≠ '+' := ne 43 plus
    have off : firstIndex (b::bs) = 0 := by
      rw [firstIndex,ite_eq_right (fun h => h.elim sub plus)]
    rw [parse,digits,off,List.drop_zero,ite_eq_right (fun h => amp h.2),unsignedSign _ off]
    dsimp only
    split
    · rename_i eq;exact False.elim (h₁ (List.cons.inj eq).1)
    have step : (match Char.ofNat b.toNat :: chars bs with
      | '-' :: t => (true,t)
      | '+' :: t => (false,t)
      | _ => (false,Char.ofNat b.toNat :: chars bs)) = (false, Char.ofNat b.toNat :: chars bs) := by
      split
      · rename_i eq;exact False.elim (h₂ (List.cons.inj eq).1)
      · rename_i eq;exact False.elim (h₃ (List.cons.inj eq).1)
      · rfl
    let result (arg : Bool × List Char) : Spec.Action Value := do
      let some c := arg.2.head? | return .integer 0
      unless c.isDigit || c == '.' do return .integer 0
      let ([.numeric v], _, warning) := Spec.Tokenizer.decimal false arg.2 | return .integer 0
      if warning then
        Spec.Action.write "Overflow\r\n"
        Spec.Action.setColumn 0
      return if arg.1 then v.negate else v
    exact congrArg result step

end GWBasic.Proofs.Text.Expression.Builtin.Val
