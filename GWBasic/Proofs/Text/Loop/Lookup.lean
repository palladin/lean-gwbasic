import GWBasic.Proofs.Text.Loop.Pop

/-! Read a nonempty stack. A GOSUB tag blocks NEXT. A loop tag contains the address of the counter slot. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Active Live SourceAt Tokens)
open Entry (Frame get_put get_compared compared compared_eq compared_ge located splitGas)
open Entry.Flow (packed head size)
open Entry.Flow renaming address → positionOf
open Entry.Flow.Stack (base count tagOf Parameters word)
open Entry.Store.Extended (CodeOK)
open Statement (Cursor Fragment delimiter)
open Expression (Input)
open Control.Reference (keep)
open Control.Path (exec more reach)
open Record (unpack)
open Spec (Code Token spaces Value NumericType Counter)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat} {lines : List Spec.Line}
  {m u : MachineState} {s t : CPU.State} {stop gas n : Nat} {pc dst : Int64}
  {r : Fragment} {xs ys zs : Code} {i : Fin 26} {kind : NumericType} {b : UInt8}
  {fs : List Spec.Frame} {c : Counter} {P : Invariant}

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
