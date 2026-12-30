import GWBasic.Proofs.Text.Expression.Builtin.Str.Format
import GWBasic.Proofs.Text.Expression.StackMemory

/-! The decimal formatter can overwrite X6 and X28 while a built-in owns the saved registers. -/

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

namespace Builtin
open Screen (mark)
open Statement (spelling)
open Interactive.Entry.Flow (head_cons)
variable {next : Int64} {rs : List XReg} {zs tail : Code}

variable {f : Fn}

open Calls (Link Space Slot SavedSlots)
open Temps (skipCost)
open Control.Path (nextRegs)
variable {c : Context st dst f} {target : Int64}
variable {done : Action.Done Datum} {x : String} {i : Word}


namespace Str
open Interactive.Entry (Scratch encoded)


theorem waiting (h : Top w env shadow r loc lines last target c.stack n xs pc s m)
    (fr : Scratch 65408 s t fixed) (after : At (n+1) next t u) (kept : Kept n m.data u.data) :
    Waiting w env shadow r loc lines last c (n+1) xs next t u := by
  have := h.capacity
  have dep : 196608 + 256 + 128 * (args xs).length ≤ c.p := h.depth
  have offset := c.offset
  have low : Scratch 64000 s t Stack.statementRegs := fr.weaken (by decide) (by decide)
  refine ⟨h.ok,h.input,Stack.callerSource h.source low,
    Stack.callerActive h.active low after kept,?_,
    after.area.count, by omega,⟨?_,?_,Nat.le_succ_of_le h.stack.floor,?_,
    h.stack.native.keep kept⟩,h.room,by omega,h.saved.free (.kept kept) (.scratch low)⟩
  · have cur := h.cursor
    refine ⟨cur.fits,cur.size,low.low cur.data ?_,
      (fr.reg _ (by decide)).trans cur.ptr,(fr.reg _ (by decide)).trans cur.head⟩
    have := Stack.boundary h
    have := cur.size
    rw [List.length_append,List.length_singleton]
    omega
  · exact (fr.low h.stack.bytes (by have := Stack.limit h.room;omega)).same rfl
  · rw [get_put,ite_eq_left rfl];rfl
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,kept.string (Nat.lt_of_lt_of_le lt h.stack.floor) slot⟩

end Str

end Builtin

end GWBasic.Proofs.Text.Expression
