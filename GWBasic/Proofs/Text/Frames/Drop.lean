import GWBasic.Proofs.Text.Frames.Memory
import GWBasic.Proofs.Text.Control.SourceAt

/-! The top frame of a nonempty stack is readable. Decrementing the depth leaves its bytes intact. -/

namespace GWBasic.Proofs.Text.Control.Stack

open Core AArch64 Interactive
open Interactive.Entry (Frame located get_put splitGas encoded read_put compared compared_ge leading)
open Interactive.Entry.Flow (packed head size splitArgs begins)
open Interactive.Entry.Reader (digit)
open Statement (Cursor Changes Drop Fragment handler body normalized delimiter)
open Record (unpack)
open Spec (Code spaces)
open Kraken.AArch64 (MachineState XReg)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {loc : Option Nat} {lines : List Spec.Line} {gas stop need : Nat}
  {xs ys : Code} {pc dst : Int64} {P : Invariant}

open Interactive.Entry (Writes)
open Interactive.Entry.Flow.Stack (base count word savedBytes Retains)
open Interactive.Entry.Flow.Stack.Extended
open Statement (Rest)
variable {fs : List Spec.Frame} {i j n a cost : Nat} {b : UInt8} {bs : List UInt8}
  {rs : List XReg} {p : Spec.Cursor} {r : Fragment} {v : CPU.State}
variable {f : Spec.Frame} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)

theorem Lookup.present {bad ok : Int64} (site : Lookup pc bad ok)
    (h : Active w env shadow loc lines pc s m) (stack : env.stack = f::fs) (gas : Nat) :
    ∃ t u, Frame s t topRegs ∧ Active w env shadow loc lines ok t u ∧
      t.get .X8 = .ofNat 64 (base fs.length) ∧
      Console.cycle .terminal (gas+8) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  let a := s.put .X30 site.check.toUInt64.toBitVec
  have fr : Frame s a topRegs := Frame.refl.put (by decide)
  have link : CPU.returnPC a .X30 = site.check := by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]
  have frames := h.frames.same fr.mem
  rw [stack] at frames
  obtain ⟨t,path,ft,ptr⟩ := top (sizeValue frames) 2
  rw [List.length_cons,show 232+24*(fs.length+1) = base fs.length by unfold base;omega] at ptr
  have fits := frames.fits
  unfold Spec.frameLimit at fits
  rw [List.length_cons] at fits
  have ge : (compared t .X8 256).ge = true := by
    rw [compared_ge,ptr,decide_eq_true_eq,show (256 : Word) = 256#64 by rfl,
      Interactive.Entry.Store.ofNat_ge (x:=256) (y:=base fs.length) (by decide) (by unfold base;omega)]
    unfold base;omega
  rw [link,site.test 0 t,ge,ite_eq_right (by decide)] at path
  have keep : Frame s (compared t .X8 256) topRegs := (fr.trans ft).cmp
  obtain ⟨b,last,run⟩ := Path.reach h keep ((site.call 7 s).trans path) gas
  exact ⟨_,b,keep,last,ptr,run⟩

theorem pop (h : Active w env shadow loc lines pc s m) (stack : env.stack = f::fs)
    (ptr : s.get .X8 = .ofNat 64 (base fs.length))
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.dropFrame
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel) :
    ∃ t u, Active w {env with stack:=fs} shadow loc lines dst t u ∧
      Writes s t 877 [count fs.length] [.X0,.X27,.X30] ∧
      Frames.Cell w shadow t (base fs.length) f ∧ t.get .X8 = .ofNat 64 (base fs.length) ∧
      Console.cycle .terminal (gas+6) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  have frames := h.frames
  rw [stack] at frames
  have room : fs.length < Spec.frameLimit := frames.fits
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s a [.X30] := Frame.refl.put (by decide)
  obtain ⟨t,path,wr⟩ := popSize ((fr.reg _ (by decide)).trans ptr) room 0
  rw [show CPU.returnPC a .X30 = dst by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]] at path
  obtain ⟨b,step,first,high⟩ := Block.single h.here.rep ordinary bl
  obtain ⟨u,last,k,run⟩ := Block.silent first path gas
  have w' : Writes s t 877 [count fs.length] [.X0,.X27,.X30] :=
    (wr.weaken (by decide)).before (fr.weaken (by decide))
  have mem := Kept.write w' frames.fits (.inr ⟨rfl,rfl⟩)
  have live := mem.live (env:=env) h.toLive (w'.reg _ (by decide)) (w'.reg _ (by decide)) last (high.trans k)
  cases frames.cells.keep mem.frames with
  | cons head tail =>
    exact ⟨t,u,⟨live,h.origin.keep (w'.reg _ (by decide)) (w'.reg _ (by decide)) (w'.reg _ (by decide)),
      (w'.reg _ (by decide)).trans h.column,⟨Nat.le_of_lt room,w'.bytes (by simp),tail⟩⟩,
      w',head,(w'.reg _ (by decide)).trans ptr,(Statement.internal_cycle step _).trans run⟩


end GWBasic.Proofs.Text.Control.Stack
