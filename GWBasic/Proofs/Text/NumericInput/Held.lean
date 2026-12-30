import GWBasic.Proofs.Interactive.Input.Tokenize
import GWBasic.Proofs.Text.Answer.Numeric
import GWBasic.Proofs.Text.Frames.Memory

/-! The numeric answer scanner may overwrite the editor buffer and packed answer. The saved program, targets and suspended frames lie in the interval between them. -/

namespace GWBasic.Proofs.Text.NumericInput

open Core AArch64 Interactive
open Control (Active Live)
open Interactive.Entry (Frame located get_put splitGas)
open Kraken.AArch64 (MachineState XReg)
open ImageIndex (opcode codeSize)
open Entry.Flow.Input (Intact Keeps Filtering normalized normalLine noSpaces)
open Answer (Resumed Parked)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t v : CPU.State}
  {m u y : MachineState} {pc dst : Int64} {gas n i j reserve : Nat}
  {line bs : List UInt8}

structure Held (w : Spec.Workspace) (env : Runtime) (shadow : Spec.Workspace)
    (s : CPU.State) (dst : Int64) (t : CPU.State) (u : MachineState) : Prop where
  live : Live w env shadow dst t u
  intact : Intact s t
  zero : t.get .X13 = 0

theorem retained (h : Intact s t) : Control.Stack.Kept 0 s t := by
  refine ⟨?_,?_,?_⟩
  · intro j bytes buf room
    unfold Entry.Flow.Stack.base at room
    exact h.bytes buf (by omega) (by omega)
  · intro j lo hi
    have byte : bytesAt s j [s.read (.ofNat 64 j)] := bytesAt.cons.mpr ⟨rfl,bytesAt.nil⟩
    exact (bytesAt.cons.mp (h.bytes byte (by omega) (by simp;omega))).1
  · intro j bytes buf room
    unfold Entry.Flow.Stack.base at room
    exact h.bytes buf (by omega) (by omega)

theorem Held.advance (a : Held w env shadow s pc t u) (k : Intact t v)
    (zero : v.get .X13 = 0) (rep : Block.Represents (located dst v) y)
    (high : CPU.PreservesUpper u.data y.data) : Held w env shadow s dst v y :=
  ⟨(retained k).live (env:=env) a.live k.current k.limit rep high,a.intact.trans k,zero⟩

theorem Held.frames {fs} (a : Held w env shadow s pc t u)
    (h : Frames.Represents w shadow fs s) : Frames.Represents w shadow fs t :=
  h.preserve fun buf window => a.intact.bytes buf (by omega) (by omega)

end GWBasic.Proofs.Text.NumericInput
