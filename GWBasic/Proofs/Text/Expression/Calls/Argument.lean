import GWBasic.Proofs.Text.Expression.Calls.Leave

/-! Run any nested expression through its real BL argument and RET X28. On errors the parser already accounts for the complete diagnostic. -/

namespace GWBasic.Proofs.Text.Expression

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d : MachineData} {onBar : Bool} {gas : Nat}

open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces)
open Statement (Fragment normalized handler body Cursor)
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

namespace Calls
open Interactive.Entry (Scratch get_write)
variable {next : Int64} {rs : List XReg}


def Result (P : Invariant) (w shadow : Spec.Workspace) (r : Fragment) (loc : Option Nat)
    (lines : List Spec.Line) (last : Nat) (next : Int64) (st : Stack) (xs : Code)
    (pending : Spec.Pending) (k : Success) : Prop :=
  ∀ {env ys n s m v gas}, Consumed xs ys →
    Top w env shadow r loc lines last next st n ys next s m →
    ValueAt st.floor n s m.data v → budget st ys + 596 ≤ gas →
    Matches (Related P) (k env (env.state w pending) (v,args ys))
      (Console.cycle .terminal gas (.running none m))

theorem argument (sub : Parse P fuel) (pending : Spec.Pending) (k : Success)
    (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (room : (st.push 0).room xs)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.argument (s.put .X30 next.toUInt64.toBitVec)))
    (depth : 4 * (args xs).length + 2 ≤ fuel) (enough : budget st xs + 719 ≤ gas)
    (cont : Result P w shadow r loc lines last next st xs pending k)
    (plain : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    Matches (Related P) (perform .terminal (env.state w pending) loc env (parse w fuel 0 (args xs)) k)
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨i,rfl⟩ := splitGas gas 9
  obtain ⟨t,u,top,init,eq⟩ := prepare h room bl i plain
  rw [eq]
  apply sub pending k top init (.argument st) depth (by rw [budget_push];omega)
  intro env' ys a s' m' v g used done parsed held bound
  rw [budget_push] at bound
  obtain ⟨j,rfl⟩ := splitGas g 54
  obtain ⟨l,y,b,le,last',value,back⟩ := leave parsed held done j
  rw [back]
  exact cont used last' value (by omega)

theorem room (before : st.room xs) (used : Consumed xs ys) : (st.push 0).room ys := by
  have := used.shorter
  simp only [Stack.room,Stack.push,List.length_append,List.length_singleton] at *
  omega

end GWBasic.Proofs.Text.Expression.Calls
