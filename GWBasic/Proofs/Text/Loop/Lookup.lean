import GWBasic.Proofs.Text.Frames.Pop
import GWBasic.Proofs.Text.Loop.Position
import GWBasic.Proofs.Text.Conditional.Source
import GWBasic.Proofs.Interactive.Loop.Fetch

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active SourceAt)
open Entry (Frame located)
open Entry.Flow (packed head size)
open Entry.Flow.Stack (base)
open Statement (Cursor Fragment)
open Control.Path (reach)
open Spec (Code Counter)
open Kraken.AArch64 (MachineState)

variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas : Nat} {pc dst : Int64} {r : Fragment}
  {xs : Code} {b : UInt8} {fs : List Spec.Frame} {c : Counter}

/-! Dropping a loop frame changes the stack depth byte. The cursor and its source buffer survive. -/

theorem pop (h : Active w env shadow loc lines pc s m) (stack : env.stack = .loop c::fs)
    (ptr : s.get .X8 = .ofNat 64 (base fs.length))
    (src : SourceAt w shadow r s loc lines stop) (suf : List.IsSuffix xs r.encoded.body)
    (cur : Cursor stop (packed xs) s)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.dropFrame
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Active w {env with stack:=fs} shadow loc lines dst t u ∧
      SourceAt w shadow r t loc lines stop ∧ Cursor stop (packed xs) t ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨_,site,_⟩ := Control.Stack.siteOf src
  have lo := (Control.Stack.buffer (env:=env) h.toLive site suf).1
  obtain ⟨t,u,out,wr,_,_,run⟩ := Control.Stack.pop h stack ptr bl gas ordinary
  refine ⟨t,u,out,?_,⟨cur.fits,cur.size,wr.preserve (by simp) cur.data ?_ ?_,
    (wr.reg _ (by decide)).trans cur.ptr,(wr.reg _ (by decide)).trans cur.head⟩,run⟩
  · cases src with
    | direct buf =>
      have := Statement.code_bound r.origin
      exact .direct (wr.preserve (by simp) buf (by simp;omega) (by simp))
    | stored p a b d =>
      exact .stored p ((wr.reg _ (by decide)).trans a) ((wr.reg _ (by decide)).trans b)
        ((wr.reg _ (by decide)).trans d)
  · have := cur.fits
    have := cur.size
    rw [List.length_append,List.length_singleton]
    omega
  · exact .inr (by rw [List.length_singleton];omega)

/-! Read a nonempty stack. A GOSUB tag blocks NEXT. A loop tag contains the address of the counter slot. -/

def tagPC (f : Spec.Frame) : Int64 :=
  match f with
  | .sub _ => textpc%L.noFor
  | .loop _ => textpc%L.seekLoop_28

theorem top {f : Spec.Frame} (h : Active w env shadow loc lines textpc%L.seekLoop s m)
    (stack : env.stack = f::fs) (gas : Nat) :
    ∃ t u, Frame s t [.X0,.X2,.X8,.X27,.X30] ∧ Active w env shadow loc lines (tagPC f) t u ∧
      t.get .X8 = .ofNat 64 (base fs.length) ∧
      t.get .X2 = CPU.widen (t.read (.ofNat 64 (base fs.length))) ∧
      Console.cycle .terminal (gas+12) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,y,fa,atA,ptr,eq⟩ := Control.Stack.seek.present h stack (gas+4)
  have st := atA.frames
  rw [stack] at st
  have fit : base fs.length < 65536 := by
    have := st.fits
    rw [List.length_cons] at this
    unfold Spec.frameLimit at this
    unfold base
    omega
  have byte : ∃ b, bytesAt a (base fs.length) [b] ∧
      (if b = 0 then textpc%L.noFor else textpc%L.seekLoop_28) = tagPC f := by
    cases st.cells with
    | cons cell _ =>
      cases cell with
      | sub data => exact ⟨_,data,rfl⟩
      | loop ne data => exact ⟨_,data,ite_eq_right ne⟩
  obtain ⟨b,slot,branch⟩ := byte
  obtain ⟨t,path,ft,tag⟩ := Entry.Flow.Loop.Extended.readTag ptr fit slot 0
  rw [branch] at path
  obtain ⟨u,last,run⟩ := reach atA ft path gas
  refine ⟨t,u,(fa.weaken (by decide)).trans (ft.weaken (by decide)),last,
    (ft.reg _ (by decide)).trans ptr,?_,eq.trans run⟩
  rw [(bytesAt.cons.mp (slot.same ft.mem)).1,tag]

theorem counter (h : Active w env shadow loc lines pc s m) (stack : env.stack = .loop c::fs) :
    base fs.length + 24 ≤ 496 ∧ Frames.Saved w shadow c.resume s (base fs.length) ∧
      Frames.CounterAt w shadow c s (base fs.length) (s.read (.ofNat 64 (base fs.length))) := by
  have st := h.frames
  rw [stack] at st
  have := st.fits
  rw [List.length_cons] at this
  unfold Spec.frameLimit at this
  cases st.cells with
  | cons cell _ =>
    cases cell with
    | loop _ slot saved data =>
      rw [(bytesAt.cons.mp slot).1]
      exact ⟨by unfold base;omega,saved,data⟩

end GWBasic.Proofs.Text.Loop
