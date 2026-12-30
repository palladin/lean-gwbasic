import GWBasic.Proofs.Text.Expression.Binary.Reload

/-! Restoring a pending expression recovers the earlier slot bounds and the saved value.
The right operand cannot overlap the saved string. -/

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

namespace Binary

open Spec (Op Relation)
open Spec.Expression (infix? Infix)
open Incoming (priority)
open Interactive.Entry.Store (tag)
open Interactive.Entry.Flow (head_cons size_cons)
variable {op : Infix} {zs tail : Code} {x y : Token}

open Interactive.Entry (Writes compared compared_eq get_compared get_write byte_widen)
open Control.Path (exec nextRegs)
open Control.Path renaming more → silent
open ImageIndex (opcode codeSize)
variable {i : Nat} {word : Word}

open Interactive.Entry.Packed (width clobbered)
open Interactive.Entry.Packed renaming bytes → byteCount
variable {left right : Datum} {value : Spec.Value}


structure Bounds (st : Stack) (left : Datum) (word : Word) (a : Nat) : Prop where
  floor : st.floor ≤ a
  previous : ∀ i str, (i,str) ∈ st.saved → i.toNat < st.floor
  slot : ∀ str, left = .str str → st.floor ≤ word.toNat ∧ word.toNat < a

theorem bounds (h : Top w env shadow r loc lines last dst st a xs pc s m)
    (val : ValueAt st.floor a s m.data left) : Bounds st left (s.get .X17) a :=
  ⟨h.stack.floor,fun i str mem => (h.stack.saved i str mem).1,val.slot⟩

theorem restore (h : Top w env shadow r loc lines last dst (save st left word a op) n xs
      textpc%L.sumReduce s m)
    (val : ValueAt a n s m.data right) (limits : Bounds st left word a) (gas : Nat) :
    ∃ g t u, gas ≤ g ∧ Top w env shadow r loc lines last dst st n xs textpc%L.sumReduce_52 t u ∧
      ValueAt st.floor a t u.data left ∧ Right a n t u.data right ∧ t.get .X8 = CPU.widen (byte op) ∧
      a ≤ n ∧ Console.cycle .terminal (gas+72) (.running none m) = Console.cycle .terminal g (.running none u) := by
  obtain ⟨b,step,fr,other⟩ := park val 8
  let i := 64000 + st.bytes.length
  have room := h.room
  rw [Stack.room,saved_bytes,List.length_append,saved_length] at room
  have fit : i+count left+3 ≤ 65536 := by unfold i;omega
  have top : b.get .X6 = .ofNat 64 (i+count left+3) := by
    rw [fr.reg _ (by decide),h.stack.top,saved_bytes,List.length_append,saved_length]
    simp [i,Nat.add_assoc]
  have frame := h.stack.bytes.same fr.mem
  rw [saved_bytes,bytesAt.append] at frame
  obtain ⟨stack,data⟩ := frame
  obtain ⟨buf,tag⟩ := bytesAt.append.mp data
  rw [(sizes left word).1] at tag
  obtain ⟨len,tail⟩ := bytesAt.cons.mp tag
  obtain ⟨c,load,fc,ptr,addr,code,oper⟩ := readTags top len (bytesAt.cons.mp tail).1 fit 0
  obtain ⟨d,atD,kd,x⟩ := h.machine.path (step.trans load) (gas+60)
  have strings : ∀ str, left = .str str → StringAt d.data word str ∧ st.floor ≤ word.toNat ∧ word.toNat < a := by
    intro str eq
    refine ⟨?_,limits.slot str eq⟩
    subst left
    exact (h.stack.saved word str List.mem_cons_self).2.keep kd
  obtain ⟨g,t,u,le,ft,atEnd,kt,lhs,y⟩ := reload atD code addr (by omega) (buf.same fc.mem) strings gas
  have after : Frame s c ([.X3,.X5,.X7,.X16] ++ restoreRegs) :=
    (fr.weaken (by decide)).trans (fc.weaken (by decide))
  have count : a ≤ n := h.stack.floor
  have out : Top w env shadow r loc lines last dst st n xs textpc%L.sumReduce_48 c d := by
    refine ⟨h.ok,h.input,h.source.keep after,(Kept.upper (n := n) kd).active after h.active atD,keep h.cursor after,
      atD.area.count,h.capacity,⟨stack.same fc.mem,ptr,Nat.le_trans limits.floor count,?_,
        h.stack.native.keep (Kept.upper (n := n) kd)⟩,
      by unfold Stack.room;omega,?_,h.depth,h.saved.frame after (.upper kd)⟩
    · intro j str mem
      have prior : (j,str) ∈ (save st left word a op).saved := by
        cases left with
        | num => exact mem
        | str => exact List.mem_cons_of_mem _ mem
      exact ⟨limits.previous j str mem,(h.stack.saved j str prior).2.keep kd⟩
    · unfold CPU.returnPC;rw [after.reg _ (by decide)];exact h.link
  exact ⟨g,t,u,le,out.move ft atEnd kt,lhs,(other.keep fc kd).keep ft kt,
    (ft.reg _ (by decide)).trans oper,count,x.trans y⟩

end Binary

end GWBasic.Proofs.Text.Expression
