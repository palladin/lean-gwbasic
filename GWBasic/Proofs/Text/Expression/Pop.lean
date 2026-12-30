import GWBasic.Proofs.Text.Expression.Peek
import GWBasic.Proofs.Text.Expression.Indexed

/-! Pop one frame. A zero tag returns from a nested argument, and
other tags select an operator or conversion through X8. -/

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

theorem ValueAt.keep {i : Nat} {e : MachineData} {rs : List XReg}
    (h : ValueAt i n s d v) (fr : Frame s t rs) (upper : CPU.PreservesUpper d e)
    (same : ∀ r ∈ [XReg.X23,.X15,.X14,.X17], r ∉ rs := by decide) : ValueAt i n t e v := by
  refine ⟨h.result.keep fr upper same,fun str eq => ?_⟩
  rw [fr.reg _ (same _ (by decide))]
  exact h.slot str eq

namespace Stack

open Interactive.Entry (compared compared_ge compared_eq get_compared read_compared read_put)

theorem pop (h : Top w env shadow r loc lines last dst (st.push b) n xs textpc%L.popOperator s m)
    (val : ValueAt st.floor n s m.data v) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst st n xs
      (if b = 0 then textpc%L.returnNumber else textpc%L.popOperator_28) t u ∧
      ValueAt st.floor n t u.data v ∧ t.get .X8 = CPU.widen b ∧
      Console.cycle .terminal (gas+7) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have room := h.room
  simp only [Stack.room,Stack.push,List.length_append,List.length_singleton] at room
  have ptr : s.get .X6 = .ofNat 64 (64000+st.bytes.length+1) := by
    rw [h.stack.top];simp [Stack.push,Nat.add_assoc]
  obtain ⟨stored,byte⟩ := bytesAt.append.mp h.stack.bytes
  obtain ⟨t,run,fr,top,op⟩ := readOp ptr (by omega) (by omega) (bytesAt.cons.mp byte).1 0
  obtain ⟨q,atQ,kq,eq⟩ := h.machine.path run (gas+1)
  obtain ⟨u,last,ku,same⟩ := atQ.branch false .X8 "returnNumber" textpc%L.returnNumber gas
  have test : Control.ZeroBranch.take false (t.get .X8) = true ↔ b = 0 := by
    simp only [Control.ZeroBranch.take,Bool.false_eq_true,ite_false,op,beq_iff_eq]
    exact Interactive.Entry.Scan.byte_eq (v := 0)
  simp only [test] at last
  have upper := kq.trans ku
  have kept := Kept.upper (n := n) upper
  refine ⟨t,u,⟨h.ok,h.input,h.source.keep fr,kept.active fr h.active last,keep h.cursor fr,
    last.area.count,h.capacity,⟨stored.same fr.mem,top,h.stack.floor,?_,h.stack.native.keep kept⟩,
    by unfold Stack.room;omega,?_,h.depth,h.saved.frame fr (.upper upper)⟩,val.keep fr upper,op,eq.trans same⟩
  · intro j str mem
    obtain ⟨lt,slot⟩ := h.stack.saved j str mem
    exact ⟨lt,slot.keep upper⟩
  · unfold CPU.returnPC;rw [fr.reg _ (by decide)];exact h.link

end Stack

end GWBasic.Proofs.Text.Expression
