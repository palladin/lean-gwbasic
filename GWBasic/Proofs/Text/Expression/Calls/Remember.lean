import GWBasic.Proofs.Text.Expression.Calls.Frame
import GWBasic.Proofs.Text.Expression.Calls.Write

/-! Preserve one more local across a nested argument without adjusting SP. -/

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


open ImageIndex (opcode codeSize)

def localWord (st : Stack) (off : Nat) (x : Word) : Stack :=
  { st with slots := (st.sp + off,x) :: st.slots }

def Free (st : Stack) (off : Nat) : Prop :=
  ∀ i value, (i,value) ∈ st.slots → i+8 ≤ st.sp+off ∨ st.sp+off+8 ≤ i

theorem remember (h : Top w env shadow r loc lines last dst st n xs pc s m)
    (off : Nat) (reg : XReg) (free : Free st off) (fit : st.sp+off+8 ≤ 262144) (gas : Nat)
    (op : opcode pc = str (.reg reg) off := by rfl)
    (code : index pc < codeSize := by decide +kernel)
    (next : addressOK codeSize (pc+4) := by decide +kernel) :
    ∃ b, Top w env shadow r loc lines last dst (localWord st off (s.get reg)) n xs (pc+4) s b ∧
      Preserved (st.sp+off+8) m.data b.data ∧
      Console.cycle .terminal (gas+1) (.running none m) = Console.cycle .terminal gas (.running none b) := by
  obtain ⟨b,step,sp,kept,slot,old,eq⟩ :=
    saveWord h.machine (Space.live h) (.reg reg) off (Nat.le_refl _) fit gas op code next
  refine ⟨b,⟨h.ok,h.input,h.source,kept.active h.active (Frame.refl (rs := [])) step sp,h.cursor,
    step.area.count,h.capacity,⟨h.stack.bytes,h.stack.top,h.stack.floor,?_,
    ⟨sp.lower,sp.upper,sp.aligned,?_⟩⟩,h.room,h.link,h.depth,h.saved.keep rfl kept.fields (.same rfl)⟩,kept,eq⟩
  · intro j text mem
    obtain ⟨le,str⟩ := h.stack.saved j text mem
    exact ⟨le,kept.string str⟩
  · intro j val mem
    rcases List.mem_cons.mp mem with e|prev
    · cases e
      exact ⟨Nat.le_add_right _ _,fit,slot⟩
    obtain ⟨le,hi,x⟩ := h.stack.native.saved _ _ prev
    exact ⟨le,hi,old _ _ hi (free _ _ prev) x⟩

theorem retrieve {off : Nat} {x : Word}
    (h : Top w env shadow r loc lines last dst (localWord st off x) n xs pc s m) :
    Slot m.data (st.sp+off) x ∧ Top w env shadow r loc lines last dst st n xs pc s m := by
  have b := h.stack.native
  exact ⟨(b.saved (st.sp+off) x List.mem_cons_self).2.2,
    ⟨h.ok,h.input,h.source,h.active,h.cursor,h.counter,h.capacity,
    ⟨h.stack.bytes,h.stack.top,h.stack.floor,h.stack.saved,⟨b.lower,b.upper,b.aligned,
      fun i y mem => b.saved i y (List.mem_cons_of_mem _ mem)⟩⟩,h.room,h.link,h.depth,h.saved⟩⟩

end GWBasic.Proofs.Text.Expression.Calls
