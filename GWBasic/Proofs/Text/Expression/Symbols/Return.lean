import GWBasic.Proofs.Text.Expression.Symbols.Bank
import GWBasic.Proofs.Text.Expression.Calls.Restore

/-! Restore both links, the expression stack and the caller's X2 on every successful lookup. -/

namespace GWBasic.Proofs.Text.Expression.Symbols

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens Correction)
open Interactive.Entry (Frame located get_put splitGas)
open Interactive.Entry.Flow (Shape packed head splitArgs split_spaces split_cons space_free size)
open Kraken.AArch64 (MachineData MachineState XReg)
open Statement (Fragment Cursor)
open Spec (Code Token spaces Datum Symbol NumericType wordChar)
open Spec.Session (perform)
open Record (unpack)
open Screen (Aligned)
open Temps (At Count Kept Init)

variable {w shadow : Spec.Workspace} {env : Runtime} {pc dst next target : Int64}
  {loc : Option Nat} {lines : List Spec.Line} {s t : CPU.State} {m u : MachineState}
  {d e : MachineData} {gas need n a i j p last fuel : Nat} {P : Invariant} {r : Fragment}
  {xs ys zs : Code} {c : Char} {cs ds : List Char} {b : UInt8} {letter : Fin 26}
  {st : Stack} {v : Datum} {pending : Spec.Pending} {k : Success} {rs : List XReg}
  {sym : Symbol} {ix : List Nat}

open Interactive.Entry (compared compared_ge compared_eq get_compared read_put)
open Control.Path (nextRegs)
variable {bs : List UInt8}

open Calls (Space Slot Link SavedSlots)
variable {ret : Int64} {dim : Bool}

open Interactive.Entry (leading)
variable {ctx : Context st dst ret}

open Temps (skipCost)
open Spec.Expression (indices closing)
variable {ptr : Nat} {done : Action.Done (List Nat × Code)}


verify_text L.nameResolved_12 .. L.nameResolved_12

abbrev restored : List XReg := [.X28,.X30,.X2,.X6]

theorem release (h : Top w env shadow r loc lines last target (ctx.stack ptr dim sym ix)
    n xs textpc%L.nameResolved s m) (gas : Nat) :
    ∃ t u, Frame s t restored ∧ Top w env shadow r loc lines last dst st n xs ret t u ∧
      t.get .X2 = ctx.two ∧
      Console.cycle .terminal (gas+4) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let op : Word := .ofNat 64 (64000+st.bytes.length)
  have offset := ctx.offset
  have sp : Space m.data ctx.p := Space.live h
  have outer : Slot m.data ctx.p ctx.outer := (slots h _ _ (by simp [Context.slots])).2.2
  have lr : Slot m.data (ctx.p+8) ctx.lr := (slots h _ _ (by simp [Context.slots])).2.2
  obtain ⟨b,hb,kb,eb⟩ := Calls.links h.machine sp 0 outer lr ctx.link ctx.safe (gas+3)
  have sb := sp.keep kb
  have saved := (slots h).keep sp.lower kb
  have two : Slot b.data (ctx.p+16) ctx.two := (saved _ _ (by simp [Context.slots])).2.2
  have six : Slot b.data (ctx.p+24) op := (saved _ _ (by simp [Context.slots,op])).2.2
  obtain ⟨d,hd,kd,ed⟩ := Calls.two hb sb .X2 .X6 16 two six (gas+2)
  have sd := sb.keep kd
  let t := (((s.put .X28 ctx.outer).put .X30 ctx.lr).put .X2 ctx.two).put .X6 op
  have high : ctx.p+96 ≤ 262144 := by rw [offset];exact ctx.upper
  obtain ⟨e,he,se,ke,_,ee⟩ := Calls.adjust (cap:=st.sp) hd sd (by have := sd.lower;omega) high
    (by have := sd.aligned;omega) (Calls.add sd 96 textpc%L.nameResolved_8) (gas+1)
  obtain ⟨u,last',ku,eu⟩ := he.step (textstep%L.nameResolved_12 t) gas
  have fr : Frame s t restored := by unfold t;keep_registers
  have retPC : CPU.returnPC t .X30 = ret := by
    unfold CPU.returnPC
    simp only [t,get_put,reduceCtorEq,ite_false,ite_true]
    exact ctx.returnTo
  rw [offset] at se
  rw [retPC] at last'
  have k := ((Calls.Preserved.upper (kb.trans kd)).trans ke).trans (.upper ku)
  have sp' := se.keep ku
  obtain ⟨_,base⟩ := Calls.retrieve (Calls.retrieve h).2
  have live : (ctx.base ptr dim sym).Live n (s.put .X6 op) m.data :=
    ⟨base.stack.bytes.same rfl,by rw [get_put,ite_eq_left rfl];rfl,
      base.stack.floor,base.stack.saved,base.stack.native⟩
  have top : t.get .X6 = op := by simp [t,get_put]
  have depth : 196608 + 256 + 128*(args xs).length ≤ ctx.p := h.depth
  refine ⟨t,u,fr,⟨h.ok,h.input,h.source.keep fr,k.active h.active fr last' sp',
    Control.Reference.keep h.cursor fr,last'.area.count,h.capacity,
    Calls.restore live ctx.older sp' k fr.mem top,h.room,?_,by omega,
    ⟨fun x eq => by rw [←ctx.caller x eq];simp [t,get_put],
      fun b a eq => ⟨(h.saved.history b a eq).1,(h.saved.history b a eq).2.trans k.fields (.same fr.mem)⟩⟩⟩,
    by simp [t,get_put],eb.trans (ed.trans (ee.trans eu))⟩
  unfold CPU.returnPC
  simp only [t,get_put,reduceCtorEq,ite_false,ite_true]
  exact ctx.target

end GWBasic.Proofs.Text.Expression.Symbols
