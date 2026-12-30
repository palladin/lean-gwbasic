import GWBasic.Proofs.Text.Expression.Builtin.Release
import GWBasic.Proofs.Text.Expression.Calls.Restore

/-! Consume the closing parenthesis and resume the expression with the complete outer frame and the returned value. -/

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


verify_text L.functionDone .. L.functionDone_8

theorem resume (h : Waiting w env shadow r loc lines last c n (.char ')' :: xs) textpc%L.functionDone_8 s m)
    (val : ValueAt st.floor n s m.data v) (gas : Nat) :
    ∃ t u, Top w env shadow r loc lines last dst st n (spaces xs) textpc%L.atomReady t u ∧
      ValueAt st.floor n t u.data v ∧
      Console.cycle .terminal (gas+4+skipCost xs) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨input,used,_⟩ := h.input.punct (by decide)
  have cur : Cursor last (41::packed xs) s := h.cursor
  obtain ⟨a,b,fa,atB,look,kb,first⟩ := h.machine.next h.input.toTail.toTokens.tail cur
    (dst := textpc%L.functionDone_12) (textstep%L.functionDone_8 _) (gas+4)
  have sp := h.space
  obtain ⟨t,u,ft,last',sp',kept,ptr,ret,two,exit⟩ :=
    release c atB (sp.keep kb) (h.saved.keep sp.lower kb) gas
  have fr : Frame s t (nextRegs ++ restoredRegs) :=
    (fa.weaken (by decide)).trans (ft.weaken (by decide))
  have k := (Calls.Preserved.upper kb).trans kept
  have := used.shorter
  have := h.capacity
  have := h.depth
  refine ⟨t,u,⟨h.ok,input,h.source.keep fr,k.active h.active fr last' sp',keep look ft,
    last'.area.count,by omega,Calls.restore (slots:=c.slots) (cost:=f.reserve)
      ⟨h.stack.bytes,h.stack.top,h.stack.floor,h.stack.saved,h.stack.native⟩ c.older sp' k fr.mem ptr,?_,ret,by omega,
    ⟨fun x eq => two.trans (c.caller x eq),
      fun b a eq => ⟨(h.caller.history b a eq).1,(h.caller.history b a eq).2.trans k.fields (.same fr.mem)⟩⟩⟩,
    k.valueAt val fr,first.trans exit⟩
  have := h.room
  unfold Stack.room at *
  omega

open Interactive.Entry (compared compared_eq)

theorem checkEnd (h : Waiting w env shadow r loc lines last c n xs textpc%L.functionDone s m)
    (val : ValueAt st.floor n s m.data v) (gas : Nat) :
    ∃ t u, Waiting w env shadow r loc lines last c n xs
      (if head xs = 41 then textpc%L.functionDone_8 else textpc%L.syntax) t u ∧
      ValueAt st.floor n t u.data v ∧
      Console.cycle .terminal (gas+2) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let t := compared s .X1 41
  obtain ⟨a,ha,ka,x⟩ := h.machine.step (textstep%L.functionDone s) (gas+1)
  obtain ⟨u,hu,ku,y⟩ := ha.step (textstep%L.functionDone_4 t) gas
  have eq : (!t.equal) = true ↔ head xs ≠ 41 := by
    simp only [t,compared_eq,h.cursor.head,Bool.not_eq_true',beq_eq_false_iff_ne,ne_eq]
    exact not_congr (Interactive.Entry.Scan.byte_eq (v := 41))
  simp only [eq,ite_not] at hu
  have fr : Frame s t [] := Frame.refl.cmp
  exact ⟨t,u,h.move fr hu (ka.trans ku),val.keep fr (ka.trans ku),x.trans y⟩

end Builtin

end GWBasic.Proofs.Text.Expression
