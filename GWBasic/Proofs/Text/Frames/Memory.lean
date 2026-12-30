import GWBasic.Proofs.Interactive.Control.FrameMemory
import GWBasic.Proofs.Interactive.Control.FrameRegion
import GWBasic.Proofs.Text.Control.StackTop

/-! A frame write leaves the program, type bytes, heap and pending source intact. -/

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

def Room (i a : Nat) (bs : List UInt8) : Prop :=
  base i ≤ a ∧ a+bs.length ≤ 496 ∨ a = 877 ∧ bs.length = 1

structure Kept (i : Nat) (s t : CPU.State) : Prop where
  frames : Frames.Keep s t (base i)
  vars : ∀ j, 912 ≤ j → j < 61440 → t.read (.ofNat 64 j) = s.read (.ofNat 64 j)
  work : Retains i s t

theorem Kept.same (mem : t.mem = s.mem) : Kept i s t :=
  ⟨fun buf _ => buf.same mem,fun _ _ _ => by rw [CPU.State.read,mem];rfl,Retains.same mem⟩

theorem Kept.trans (h : Kept i s t) (k : Kept i t v) : Kept i s v :=
  ⟨fun buf range => k.frames (h.frames buf range) range,
    fun j lo hi => (k.vars j lo hi).trans (h.vars j lo hi),Retains.trans h.work k.work⟩

theorem Kept.write (wr : Writes s t a bs rs) (fits : i ≤ Spec.frameLimit)
    (room : Room i a bs) : Kept i s t := by
  refine ⟨?_,?_,Retains.write wr fits room⟩
  · intro j bytes buf range
    unfold Room base at room
    unfold base at range
    unfold Spec.frameLimit at fits
    exact wr.preserve (by omega) buf (by omega) (by omega)
  · intro j lo hi
    have byte : bytesAt s j [s.read (.ofNat 64 j)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
    unfold Room at room
    exact (bytesAt.cons.mp (wr.preserve (by omega) byte (by simp;omega) (by omega))).1

theorem Kept.live (h : Kept i s t) (old : Live w env shadow pc s m)
    (cur : t.get .X9 = s.get .X9) (lim : t.get .X11 = s.get .X11)
    (rep : Block.Represents (located dst t) u) (k : CPU.PreservesUpper m.data u.data) :
    Live w env shadow dst t u := by
  have mapped : Zero.Mapped u.data 65944 := by
    unfold Zero.Mapped
    rw [k.memory _ _ (by decide) (by decide)]
    exact old.saved.persistent.scratch
  have vars : Variables env t u.data := old.saved.variables.keep h.vars
    (k.memory _ _ (by decide) (by decide)) (k.memory _ _ (by decide) (by decide))
  exact ⟨⟨old.saved.table,old.saved.cells,old.saved.fits,
    old.saved.persistent.keep (.upper k) mapped,vars⟩,Retains.work h.work old.stored cur lim,
    lim.trans old.limit,⟨rep,k.base.trans old.here.base,k.stack.trans old.here.stack,
    (k.memory _ _ (by decide) (by decide)).trans old.here.slot,
    ⟨fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩⟩⟩

theorem sizeValue (h : Frames.Represents w shadow fs s) :
    CPU.widen (s.read 877) = .ofNat 64 (24*fs.length) := by
  rw [show s.read 877 = count fs.length from h.size 0 (by simp),
    Interactive.Entry.Flow.Stack.widened h.fits]


end GWBasic.Proofs.Text.Control.Stack
