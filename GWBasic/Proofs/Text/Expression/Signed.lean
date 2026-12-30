import GWBasic.Proofs.Text.Expression.Nested

/-! Composition of the recursive parse at precedence eight and the
machine stack operation for both unary signs. -/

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


open Temps (At Count Kept Init)
open Spec.Session (perform lift)
open Interactive.Entry (leading)
open Control.Reference (keep)

variable {v : Datum} {fuel : Nat} {pending : Spec.Pending} {k : Success}

variable {st : Stack} {b : UInt8} {prec : Nat}
open Spec.Expression (parse primary)

namespace Unary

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

end Unary

end GWBasic.Proofs.Text.Expression
