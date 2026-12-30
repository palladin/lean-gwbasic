import GWBasic.Proofs.Text.Expression.Calls.Frame
import GWBasic.Proofs.Text.Expression.Calls.LinkFrame

/-! A nested call can reserve local words after the caller has consumed a separator. -/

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


variable {p cost : Nat} {slots : List (Nat × Word)}

theorem descend (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (fr : Frame s t [.X30]) (after : At n next t u) (sp : Space u.data p) (k : Preserved st.sp m.data u.data)
    (le : p ≤ st.sp) (saved : SavedSlots u.data p slots) (cost : Nat)
    (depth : 196608 + 256 + 128 * (args xs).length ≤ p) :
    Top w env shadow r loc lines last dst (frame st p slots cost) n xs next t u := by
  refine ⟨h.ok,h.input,h.source.keep fr,k.active h.active fr after sp,keep h.cursor fr,after.area.count,
    h.capacity,⟨h.stack.bytes.same fr.mem,(fr.reg _ (by decide)).trans h.stack.top,h.stack.floor,?_,
    preserve (st := st) h.stack.native sp k le saved⟩,h.room,?_,depth,h.saved.frame fr k.fields⟩
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,k.string slot⟩
  · unfold CPU.returnPC;rw [fr.reg _ (by decide)];exact h.link

theorem ascend (h : Top w env shadow r loc lines last dst (frame st p slots cost) n xs pc s m)
    (fr : Frame s t [.X30]) (after : At n next t u) (sp : Space u.data st.sp)
    (k : Preserved st.sp m.data u.data) (le : p ≤ st.sp)
    (older : ∀ i value, (i,value) ∈ st.slots → st.sp ≤ i) :
    Top w env shadow r loc lines last dst st n xs next t u := by
  refine ⟨h.ok,h.input,h.source.keep fr,k.active h.active fr after sp,keep h.cursor fr,after.area.count,
    h.capacity,⟨h.stack.bytes.same fr.mem,(fr.reg _ (by decide)).trans h.stack.top,h.stack.floor,?_,
    k.frames ⟨sp.lower,sp.upper,sp.aligned,?_⟩⟩,h.room,?_,Nat.le_trans h.depth le,h.saved.frame fr k.fields⟩
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,k.string slot⟩
  · intro i v mem
    exact ⟨older i v mem,(h.stack.native.saved i v (List.mem_append_right _ mem)).2⟩
  · unfold CPU.returnPC;rw [fr.reg _ (by decide)];exact h.link

end GWBasic.Proofs.Text.Expression.Calls
