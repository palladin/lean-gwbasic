import GWBasic.Proofs.Text.Expression.Calls.Recover
import GWBasic.Proofs.Text.Expression.Calls.Prepare

/-! Carry saved register values through any nested evaluation. A smaller source suffix pays for the newly allocated call frame. -/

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


open Temps (Area)
variable {p cap : Nat} {slots : List (Nat × Word)} {cost : Nat} {e : MachineData}

def frame (st : Stack) (p : Nat) (slots : List (Nat × Word)) (cost : Nat) : Stack :=
  {st with sp := p, slots := slots ++ st.slots, credit := st.credit + cost}

theorem frame_budget (st : Stack) (p : Nat) (slots : List (Nat × Word)) (cost : Nat) (xs : Code) :
    budget (frame st p slots cost) xs = budget st xs + cost := by
  simp only [frame,budget];omega

/-- Only the slots named in the current frame must be preserved across recursive calls. -/
def SavedSlots (d : MachineData) (p : Nat) (slots : List (Nat × Word)) :=
  ∀ i value, (i,value) ∈ slots → p ≤ i ∧ i+8 ≤ 262144 ∧ Slot d i value

theorem SavedSlots.keep (h : SavedSlots d p slots) (lo : 196608 ≤ p) (k : CPU.PreservesUpper d e) :
    SavedSlots e p slots := by
  intro i v mem
  obtain ⟨le,hi,slot⟩ := h i v mem
  exact ⟨le,hi,slot.keep hi k⟩

theorem saved (h : Top w env shadow r loc lines last dst (frame st p slots cost) n xs pc s m) :
    SavedSlots m.data p slots := by
  intro i v mem
  exact h.stack.native.saved _ _ (List.mem_append_left _ mem)

theorem preserve (h : Stack.Native st.sp st.slots d) (sp : Space e p)
    (k : Preserved st.sp d e) (le : p ≤ st.sp) (saved : SavedSlots e p slots) :
    Stack.Native p (slots ++ st.slots) e := by
  refine ⟨sp.lower,sp.upper,sp.aligned,?_⟩
  intro i v mem
  rcases List.mem_append.mp mem with new | old
  · exact saved i v new
  obtain ⟨lo,hi,slot⟩ := (k.frames h).saved i v old
  exact ⟨Nat.le_trans le lo,hi,slot⟩

theorem enter (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (fr : Frame s t rs) (after : At n next t u) (sp : Space u.data p) (k : Preserved st.sp m.data u.data)
    (le : p ≤ st.sp) (fits : st.sp ≤ p + 128) (saved : SavedSlots u.data p slots) (cost : Nat)
    (input : Input r ys) (used : Consumed xs ys) (cur : Cursor last (packed ys) t)
    (curr : XReg.X9 ∉ rs := by decide) (limit : XReg.X11 ∉ rs := by decide)
    (mode : XReg.X24 ∉ rs := by decide) (number : XReg.X12 ∉ rs := by decide)
    (base : XReg.X10 ∉ rs := by decide) (column : XReg.X13 ∉ rs := by decide)
    (stk : XReg.X6 ∉ rs := by decide) (ret : XReg.X28 ∉ rs := by decide) (two : XReg.X2 ∉ rs := by decide) :
    Top w env shadow r loc lines last dst (frame st p slots cost) n ys next t u := by
  have := used.shorter
  have := h.capacity
  refine ⟨h.ok,input,h.source.keep fr base mode number,k.active h.active fr after sp curr limit mode number base column,
    cur,after.area.count,by omega,⟨h.stack.bytes.same fr.mem,(fr.reg _ stk).trans h.stack.top,h.stack.floor,?_,
    preserve (st := st) h.stack.native sp k le saved⟩,?_,?_,?_,h.saved.keep (fr.reg _ two) k.fields (.same fr.mem)⟩
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,k.string slot⟩
  · have := h.room
    simp only [Stack.room,frame] at *
    omega
  · unfold CPU.returnPC;rw [fr.reg _ ret];exact h.link
  · have := h.depth
    change 196608 + 256 + 128 * (args ys).length ≤ p
    omega

end GWBasic.Proofs.Text.Expression.Calls
