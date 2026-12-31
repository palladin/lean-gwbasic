import GWBasic.Proofs.Text.Expression.Nested
import GWBasic.Proofs.Text.Expression.OpenGroup

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Interactive.Entry (Frame splitGas leading)
open Kraken.AArch64 (MachineState)
open Interactive.Entry.Flow (packed head)
open Statement (Fragment delimiter)
open Control (Correction)
open Spec (Code spaces Datum)
open Temps (Init)
open Spec.Session (perform)
open Spec.Expression (parse primary)

variable {w shadow : Spec.Workspace} {env : Runtime} {dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState} {gas : Nat} {r : Fragment}
  {xs ys : Code} {P : Invariant} {last : Nat} {a n : Nat} {c : Char} {v : Datum} {fuel : Nat}
  {pending : Spec.Pending} {k : Success} {st : Stack} {b : UInt8}

namespace Unary

/-! Composition of the recursive parse at precedence eight and the
machine stack operation for both unary signs. -/

def signed (b : UInt8) (v : Datum × Code) : Spec.Action (Datum × Code) :=
  pure (Stack.signed b v.1,v.2)

theorem signSource (w : Spec.Workspace) (fuel : Nat) (xs : Code) (sign : c = '+' ∨ c = '-') :
    primary w (fuel+1) (.char c::xs) =
      (parse w fuel 8 xs >>= signed c.toNat.toUInt8) := by
  rcases sign with rfl|rfl <;> rw [primary] <;> congr 1 <;> funext a <;>
    rcases a with ⟨v,xs⟩ <;> cases v <;> rfl

theorem signNext (used : Consumed (.char c::xs) (spaces xs)) (sign : b = 43 ∨ b = 45)
    (cont : Next P w shadow r loc lines last dst st (.char c::xs) pending k) :
    Parsed P w shadow r loc lines last dst (st.push b) (spaces xs) 8 pending
      (fun e t a => perform .terminal t loc e (signed b a) k) := by
  intro env ys n s m v gas consumed done top val enough
  rw [budget_push] at enough
  obtain ⟨left,rfl⟩ := splitGas gas 422
  obtain ⟨g,t,u,le,h,out,x⟩ := Stack.sign top val sign done.noPower left
  rw [x]
  exact cont (used.trans consumed) h out (by omega)

theorem sign (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n (.char c::xs) textpc%L.pushOperator s m)
    (init : Init s) (tag : c = '+' ∨ c = '-') (depth : 4 * (args (.char c::xs)).length ≤ fuel)
    (enough : budget st (.char c::xs) ≤ gas)
    (cont : Next P w shadow r loc lines last dst st (.char c::xs) pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (primary w (fuel+1) (args (.char c::xs))) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have sign : c.toNat.toUInt8 = 43 ∨ c.toNat.toUInt8 = 45 := by rcases tag with rfl|rfl <;> decide
  obtain ⟨input,used,start⟩ := h.input.punct (by rcases tag with rfl|rfl <;> decide)
  have tail := h.input.toTail.toTokens.tail
  have pay := budget_punct used tail st c.toNat.toUInt8
  obtain ⟨g,rfl⟩ := splitGas gas (11+leading (packed xs)*5)
  obtain ⟨t,u,top,starting,x⟩ := Stack.pushed (b := c.toNat.toUInt8) h init Frame.refl
    h.machine (.refl _) h.cursor.head input used g
  rw [←Nat.add_assoc,x,start,signSource w fuel _ tag,parse_trim w fuel 8 tail input,Action.bind]
  exact sub pending _ top starting (.sign st _ sign) (by have := used.shorter;omega)
    (by omega) (signNext used sign cont)

/-! All three prefix operators share the same assembly entry. -/

theorem prefixOp (repair : Correction P) (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n xs (start (head xs)) s m)
    (init : Init s) (present : ¬delimiter (head xs)) (test : start (head xs) ≠ textpc%L.unary_48)
    (depth : 4 * (args xs).length ≤ fuel) (enough : budget st xs ≤ gas)
    (cont : Next P w shadow r loc lines last dst st xs pending k) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env
      (primary w (fuel+1) (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  have tags : head xs = 43 ∨ head xs = 45 ∨ head xs = 40 := by
    apply Classical.byContradiction
    intro no
    apply test
    unfold delimiter at present
    rw [start,ite_eq_right present,ite_eq_right no]
  rcases tags with plus|minus|bracket
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '+'::ys := Control.Path.symbol h.input.toTail.toTokens plus
    exact sign sub pending k h init (Or.inl rfl) depth enough cont
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '-'::ys := Control.Path.symbol h.input.toTail.toTokens minus
    exact sign sub pending k h init (Or.inr rfl) depth enough cont
  · obtain ⟨ys,rfl⟩ : ∃ ys, xs = .char '('::ys := Control.Path.symbol h.input.toTail.toTokens bracket
    exact Group.parenthesis repair sub pending k h init depth enough cont

end Unary
end GWBasic.Proofs.Text.Expression
