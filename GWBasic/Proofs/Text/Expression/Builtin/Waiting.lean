import GWBasic.Proofs.Text.Expression.Builtin.After

/-! A completed function can leave X6 and X28 clobbered. Both are still in the frame and are reloaded before the outer operator check. -/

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


structure Waiting (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (r : Fragment) (loc : Option Nat) (lines : List Spec.Line) (last : Nat)
    {st : Stack} {dst : Int64} {f : Fn} (c : Context st dst f) (n : Nat) (xs : Code)
    (pc : Int64) (s : CPU.State) (m : MachineState) : Prop where
  ok : CodeOK r.encoded.body
  input : Input r xs
  source : SourceAt w shadow r s loc lines last
  active : Active w env shadow loc lines pc s m c.p
  cursor : Cursor last (packed xs) s
  counter : Count m.data n
  capacity : n + (args xs).length ≤ 256
  stack : c.stack.Live n (s.put .X6 (.ofNat 64 (64000+st.bytes.length))) m.data
  room : st.room xs
  depth : 196608 + 256 + 128 * (args xs).length ≤ st.sp
  caller : c.stack.caller.Live env s m.data

namespace Waiting

theorem machine (h : Waiting w env shadow r loc lines last c n xs pc s m) : At n pc s m :=
  ⟨h.active.here.rep,Temps.Area.live h.active h.counter⟩

theorem space (h : Waiting w env shadow r loc lines last c n xs pc s m) : Space m.data c.p := by
  have ht := h.stack.native
  refine ⟨by rw [h.active.here.stack];rfl,ht.lower,ht.upper,ht.aligned,?_⟩
  intro i lo hi
  exact h.active.saved.persistent.mapped i (by unfold StableRange;omega)

theorem saved (h : Waiting w env shadow r loc lines last c n xs pc s m) :
    SavedSlots m.data c.p c.slots := by
  intro i v mem
  exact h.stack.native.saved _ _ (List.mem_append_left _ mem)

theorem ofTop (h : Top w env shadow r loc lines last target c.stack n xs pc s m)
    (fr : Frame s t rs) (after : At a next t u) (kept : Kept n m.data u.data)
    (count : n ≤ a) (one : a ≤ n+1)
    (curr : XReg.X9 ∉ rs := by decide) (limit : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide)
    (ptr : XReg.X4 ∉ rs := by decide) (val : XReg.X1 ∉ rs := by decide) :
    Waiting w env shadow r loc lines last c a xs next t u := by
  have := h.capacity
  have dep : 196608 + 256 + 128 * (args xs).length ≤ c.p := h.depth
  have offset := c.offset
  refine ⟨h.ok,h.input,h.source.keep fr base mode number,
    kept.active fr h.active after curr limit mode number base column, keep h.cursor fr ptr val,
    after.area.count, by omega,⟨h.stack.bytes.same fr.mem,?_,Nat.le_trans h.stack.floor count,?_,
    h.stack.native.keep kept⟩,h.room,by omega,h.saved.free (.kept kept) (.same fr.mem)⟩
  · rw [get_put,ite_eq_left rfl];rfl
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,kept.string (Nat.lt_of_lt_of_le lt h.stack.floor) slot⟩

theorem move (h : Waiting w env shadow r loc lines last c n xs pc s m)
    (fr : Frame s t []) (after : At n next t u) (k : CPU.PreservesUpper m.data u.data) :
    Waiting w env shadow r loc lines last c n xs next t u := by
  have keep := Kept.upper (n := n) k
  refine ⟨h.ok,h.input,h.source.keep fr,keep.active fr h.active after,h.cursor.keep fr,
    after.area.count,h.capacity,⟨h.stack.bytes.same fr.mem,?_,h.stack.floor,?_,
    h.stack.native.keep keep⟩,h.room,h.depth,h.caller.free (.kept keep) (.same fr.mem)⟩
  · rw [get_put,ite_eq_left rfl];rfl
  · intro i str mem
    obtain ⟨lt,slot⟩ := h.stack.saved i str mem
    exact ⟨lt,slot.keep k⟩

end Waiting

end Builtin

end GWBasic.Proofs.Text.Expression
