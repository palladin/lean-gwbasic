import GWBasic.Proofs.Text.Frames.Site

/-! Reading the current delimiter through X4 restores X1 without advancing the cursor. -/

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

verify_text L.readToken .. L.readToken_8

theorem token (small : stop < 65536) (length : bs.length ≤ stop)
    (buf : bytesAt s (stop-bs.length) (bs++[0])) (ptr : s.get .X4 = .ofNat 64 (stop-bs.length)) :
    ∃ t, (∀ gas, Path.exec (gas+3) textpc%L.readToken s = Path.exec gas (CPU.returnPC s .X30) t) ∧
      Frame s t [.X1,.X27] ∧ Cursor stop bs t := by
  let a := s.put .X27 (mask (s.get .X4))
  let t := a.put .X1 (CPU.widen (a.read (a.get .X27)))
  have fr : Frame s t [.X1,.X27] := by unfold t a;keep_registers
  have first : s.read (.ofNat 64 (stop-bs.length)) = bs.headD 0 := by
    cases bs <;> exact (bytesAt.cons.mp buf).1
  refine ⟨t,?_,fr,⟨small,length,buf.same fr.mem,(fr.reg _ (by decide)).trans ptr,?_⟩⟩
  · intro gas
    rw [Path.more (textstep%L.readToken _),Path.more (textstep%L.readToken_4 _),
      Path.more (textstep%L.readToken_8 _),fr.ret]
  · simp [t,a,read_put,get_put,ptr,small_mask (by omega : stop-bs.length < 65536),first]

theorem fetch (live : Live w env shadow textpc%L.readToken s m)
    (small : stop < 65536) (length : bs.length ≤ stop)
    (buf : bytesAt s (stop-bs.length) (bs++[0])) (ptr : s.get .X4 = .ofNat 64 (stop-bs.length))
    (lr : CPU.returnPC s .X30 = dst) (gas : Nat) :
    ∃ t u, Frame s t [.X1,.X27] ∧ Live w env shadow dst t u ∧ Cursor stop bs t ∧
      Console.cycle .terminal (gas+3) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨t,path,fr,cur⟩ := token small length buf ptr
  rw [lr] at path
  obtain ⟨u,last,k,run⟩ := Block.silent live.here.rep (path 0) gas
  exact ⟨t,u,fr,live.move fr last k,cur,run⟩


end GWBasic.Proofs.Text.Control.Stack
