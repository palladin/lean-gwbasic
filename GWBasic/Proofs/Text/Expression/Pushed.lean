import GWBasic.Proofs.Text.Expression.Push
import GWBasic.Proofs.Text.Expression.Consume

/-! Restore the complete direct or stored statement invariant after
the store, the stack increment and the advance to the next token. -/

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


open Interactive.Entry (Scratch get_write byte_widen)
open Control.Path (exec more nextRegs)
variable {st : Stack} {b : UInt8} {next : Int64}

namespace Stack

theorem pushed (h : Top w env shadow r loc lines last dst st n (.char c::xs) pc s m)
    (init : Init s) (op : Frame s t [.X1]) (ready : At n textpc%L.pushOperator t u)
    (upper : CPU.PreservesUpper m.data u.data) (val : t.get .X1 = CPU.widen b)
    (input : Input r (spaces xs)) (used : Consumed (.char c::xs) (spaces xs)) (gas : Nat) :
    ∃ z y, Top w env shadow r loc lines last dst (st.push b) n (spaces xs) textpc%L.unary z y ∧
      Init z ∧ Console.cycle .terminal (gas+11+leading (packed xs)*5) (.running none u) =
        Console.cycle .terminal gas (.running none y) := by
  let i := 64000 + st.bytes.length
  have fit : i < 65536 := by have := limit h.room;unfold i;omega
  obtain ⟨q,run,fr,top⟩ := writeOp ((op.reg _ (by decide)).trans h.stack.top) fit val
    (0+1+5+leading (packed xs)*5+2)
  let w' := s.write (.ofNat 64 i) b
  have fa : Frame w' q [.X1,.X6,.X27] := by
    have first : Frame w' (t.write (.ofNat 64 i) b) [.X1] :=
      ⟨by simp [CPU.State.write,w',op.mem],op.reg⟩
    exact (first.weaken (by decide)).trans (fr.weaken (by decide))
  have update : Preserved s w' :=
    ⟨fun buf hi => buf.write (by omega) fit (.inr (by unfold i;omega)),fun _ _ => rfl⟩
  have cur : Cursor last (c.toNat.toUInt8::packed xs) s := h.cursor
  have ptr : PointerAt last (c.toNat.toUInt8::packed xs) q := by
    refine ⟨cur.fits,cur.size,(update.low cur.data ?_).same fa.mem,(fa.reg _ (by decide)).trans cur.ptr⟩
    have := boundary h
    rw [List.length_append,List.length_singleton]
    have := cur.size;omega
  obtain ⟨z,fz,look,step⟩ := advance ptr h.input.toTail.toTokens.tail 0
  obtain ⟨y,after,kept,eq⟩ := ready.path (run.trans step) gas
  have all : Frame w' z [.X1,.X6,.X27,.X30,.X4] :=
    (fa.weaken (by decide)).trans (fz.weaken (by decide))
  have saved := update.trans (.frame all)
  have k := Kept.upper (n := n) (upper.trans kept)
  have cap := h.capacity
  have shorter := used.shorter
  refine ⟨z,y,⟨h.ok,input,source h.source saved,active h.active saved after k,look,after.area.count,
    by omega,⟨(h.stack.bytes.push fit b).same all.mem,?_,h.stack.floor,?_,h.stack.native.keep k⟩,?_,?_,
      by have := h.depth;change 196608 + 256 + 128 * (args (spaces xs)).length ≤ st.sp;omega,
      h.saved.keep (all.reg .X2 (by decide)) (.kept k) (.scratch saved)⟩,?_,?_⟩
  · rw [fz.reg _ (by decide),top]
    simp [Stack.push,Nat.add_assoc]
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,k.string (Nat.lt_of_lt_of_le lt h.stack.floor) slot⟩
  · have := h.room
    unfold room at *
    simp only [Stack.push,List.length_append,List.length_singleton];omega
  · unfold CPU.returnPC;rw [saved.reg _ (by decide)];exact h.link
  · exact ⟨(all.reg _ (by decide)).trans init.sign,(all.reg _ (by decide)).trans init.mantissa,
      (all.reg _ (by decide)).trans init.width,(all.reg _ (by decide)).trans init.exponent⟩
  · rw [show gas+11+leading (packed xs)*5 = gas+(0+1+5+leading (packed xs)*5+2+3) by omega]
    exact eq

end Stack

end GWBasic.Proofs.Text.Expression
