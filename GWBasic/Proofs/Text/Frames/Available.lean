import GWBasic.Proofs.Text.Frames.Site
import GWBasic.Proofs.Interactive.Control.FrameWrite

/-! Check the actual stack byte before reserving another 24-byte frame. -/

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
open Interactive.Entry.Flow (mode)
open Interactive.Entry.Flow renaming address → positionOf
variable {row : Nat}

verify_text L.saveSub .. L.saveSub_20

abbrev availableRegs : List XReg := .X30 :: Interactive.Entry.Flow.Stack.accessRegs

theorem available (h : Active w env shadow loc lines pc s m)
    (bl : Block.atInstruction pc s = .ok (.internal,located textpc%L.availableFrame
      (s.put .X30 dst.toUInt64.toBitVec))) (gas : Nat)
    (ordinary : pc ≠ ImageIndex.pollPC := by decide +kernel)
    (cut : region.cut dst = true := by decide +kernel) :
    ∃ g t u, gas ≤ g ∧ Frame s t availableRegs ∧
      Active w env shadow loc lines (if env.stack.length ≥ Spec.frameLimit then textpc%L.memoryError else dst) t u ∧
      (env.stack.length < Spec.frameLimit → t.get .X8 = .ofNat 64 (base env.stack.length)) ∧
      CPU.PreservesUpper m.data u.data ∧
      Console.cycle .terminal (gas+8) (.running none m) = Console.cycle .terminal g (.running none u) := by
  let a := s.put .X30 dst.toUInt64.toBitVec
  have fr : Frame s a availableRegs := Frame.refl.put (by decide)
  have link : CPU.returnPC a .X30 = dst := by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]
  obtain ⟨b,step,first,high⟩ := Block.single h.here.rep ordinary bl
  obtain ⟨g,t,left,path,keep,ptr⟩ := checkRoom h.frames.fits (sizeValue (h.frames.same fr.mem)) gas
  rw [link] at path
  have last : region.cut (if env.stack.length ≥ Spec.frameLimit then textpc%L.memoryError else dst) = true := by
    split
    · decide +kernel
    · exact cut
  obtain ⟨u,rep,upper,_,run⟩ := Block.reaches first (path.trans (Block.exit last _ _))
  have ft := fr.trans (keep.weaken (by decide))
  exact ⟨g,t,u,left,ft,h.keep ft ((h.toLive.move fr first high).move keep rep upper),
    ptr,high.trans upper,(Statement.internal_cycle step _).trans run⟩

theorem subTag (ptr : s.get .X8 = .ofNat 64 i) (fit : i < 65536) :
    ∃ t, Path.exec 4 textpc%L.saveSub_4 s = Path.exec 0 textpc%L.pushFrame t ∧
      Writes s t i [0] [.X0,.X27,.X30] ∧ CPU.returnPC t .X30 = textpc%L.saveSub_20 := by
  rw [Path.more (textstep%L.saveSub_4 _),Path.more (textstep%L.saveSub_8 _),
    Path.more (textstep%L.saveSub_12 _),Path.more (textstep%L.saveSub_16 _)]
  simp only [get_put,ite_true,ptr,small_mask fit]
  refine ⟨_,rfl,?_,?_⟩
  · apply Writes.after _ (Frame.refl.put (by decide))
    apply Writes.before (Writes.byte 0)
    keep_registers
  · rw [CPU.returnPC,get_put,ite_eq_left rfl];rfl

end GWBasic.Proofs.Text.Control.Stack
