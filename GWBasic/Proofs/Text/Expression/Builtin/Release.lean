import GWBasic.Proofs.Text.Expression.Builtin.Waiting

/-! Reload X2 and X6, restore both links and release the entire 80-byte frame. -/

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


verify_text L.functionDone_24 .. L.functionDone_24

abbrev restoredRegs : List XReg := [.X2,.X6,.X28,.X30]

theorem release (c : Context st dst f) (h : At n textpc%L.functionDone_12 s m)
    (sp : Space m.data c.p) (saved : SavedSlots m.data c.p c.slots) (gas : Nat) :
    ∃ t u, Frame s t restoredRegs ∧ At n textpc%L.atomReady t u ∧ Space u.data st.sp ∧
      Calls.Preserved st.sp m.data u.data ∧ t.get .X6 = .ofNat 64 (64000+st.bytes.length) ∧
      CPU.returnPC t .X28 = dst ∧ t.get .X2 = c.two ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let op : Word := .ofNat 64 (64000+st.bytes.length)
  have offset := c.offset
  have two : Slot m.data c.p c.two := (saved _ _ (by simp [Context.slots])).2.2
  have six : Slot m.data (c.p+8) op := (saved _ _ (by simp [Context.slots,op])).2.2
  obtain ⟨b,hb,kb,eb⟩ := Calls.two h sp .X2 .X6 0 two six (gas+3)
  have sb := sp.keep kb
  have slots := saved.keep sp.lower kb
  have outer : Slot b.data (c.p+16) c.outer := (slots _ _ (by simp [Context.slots])).2.2
  have lr : Slot b.data (c.p+24) c.lr := (slots _ _ (by simp [Context.slots])).2.2
  obtain ⟨d,hd,kd,ed⟩ := Calls.links hb sb 16 outer lr c.link c.safe (gas+2)
  have sd := sb.keep kd
  let t := (((s.put .X2 c.two).put .X6 op).put .X28 c.outer).put .X30 c.lr
  have high : c.p+80 ≤ 262144 := by rw [offset];exact c.upper
  obtain ⟨e,he,se,ke,_,ee⟩ := Calls.adjust (cap := st.sp) hd sd (by have := sd.lower;omega) high
    (by have := sd.aligned;omega) (Calls.add sd 80 textpc%L.functionDone_20) (gas+1)
  obtain ⟨u,last',ku,eu⟩ := he.step (textstep%L.functionDone_24 t) gas
  have fr : Frame s t restoredRegs := by
    unfold t
    repeat' first | exact Frame.refl | apply Frame.put | decide
  rw [offset] at se
  refine ⟨t,u,fr,last',se.keep ku,((Calls.Preserved.upper (kb.trans kd)).trans ke).trans (.upper ku),
    ?_,?_,by simp [t,get_put],eb.trans (ed.trans (ee.trans eu))⟩
  · simp [t,get_put,op]
  · unfold CPU.returnPC
    simp only [t,get_put,reduceCtorEq,ite_false,ite_true]
    exact c.target

end Builtin

end GWBasic.Proofs.Text.Expression
