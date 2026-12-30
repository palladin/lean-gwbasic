import GWBasic.Proofs.Text.Expression.Builtin.Val.Copy
import GWBasic.Proofs.Text.Expression.Calls.Store
import GWBasic.Proofs.Text.Expression.Calls.Write
import GWBasic.Proofs.Text.Expression.Calls.Recover

/-! Protect the current lookahead byte, expression cursor and BASIC line number in the function frame. -/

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


namespace Val
open Interactive.Entry (Scratch encoded)

variable {e : MachineData} {j p : Nat} {bs : List UInt8} {b : UInt8} {neg : Bool} {v : Spec.Value}


structure Saved (d : MachineData) (p : Nat) (s : CPU.State) : Prop where
  look : Slot d (p+40) (s.get .X1)
  cursor : Slot d (p+48) (s.get .X4)
  line : Slot d (p+56) (s.get .X12)

theorem Saved.keep (h : Saved d p s) (k : CPU.PreservesUpper d e)
    (lo : 196608 ≤ p) (hi : p+80 ≤ 262144) : Saved e p s :=
  ⟨h.look.keep (by omega) k,h.cursor.keep (by omega) k,h.line.keep (by omega) k⟩

theorem outside (c : Context st dst f) (j : Nat) (v : Word) (mem : (j,v) ∈ c.stack.slots) :
    j+8 ≤ c.p+40 ∨ c.p+80 ≤ j := by
  rcases List.mem_append.mp mem with localSlot|older
  · simp only [Context.slots,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at localSlot
    omega
  · exact .inr (c.offset ▸ c.older _ _ older)

theorem save (h : Top w env shadow r loc lines last target c.stack n xs textpc%L.parseValue_4 s m)
    (gas : Nat) :
    ∃ u, Top w env shadow r loc lines last target c.stack n xs textpc%L.parseValue_12 s u ∧
      Calls.Preserved st.sp m.data u.data ∧ Saved u.data c.p s ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have sp : Space m.data c.p := Space.live h
  have off := c.offset
  have hi := c.upper
  obtain ⟨a,ha,sa,ka,one,four,first,ea⟩ := Calls.store h.machine sp .X1 .X4 40
    (by omega : c.p+40+16 ≤ st.sp) hi (gas+1)
  obtain ⟨u,last',su,ku,line,second,eu⟩ := Calls.saveWord ha sa (.reg .X12) 56
    (by omega : c.p+56+8 ≤ st.sp) hi gas
  have k := ka.trans ku
  refine ⟨u,⟨h.ok,h.input,h.source,k.active h.active (Frame.refl (rs:=[])) last' su,h.cursor,
    last'.area.count,h.capacity,⟨h.stack.bytes,h.stack.top,h.stack.floor,?_,
    ⟨su.lower,su.upper,su.aligned,?_⟩⟩,h.room,h.link,h.depth,h.saved.keep rfl k.fields (.same rfl)⟩,k,
    ⟨second _ _ (by omega) (.inl (by omega)) one,second _ _ (by omega) (.inl (by omega)) four,line⟩,
    ea.trans eu⟩
  · intro j text mem
    obtain ⟨le,str⟩ := h.stack.saved j text mem
    exact ⟨le,k.string str⟩
  · intro j v mem
    have := outside c j v mem
    obtain ⟨lo,up,old⟩ := h.stack.native.saved _ _ mem
    exact ⟨lo,up,second _ _ up (by omega) (first _ _ up (by omega) old)⟩

end Val

end Builtin

end GWBasic.Proofs.Text.Expression
