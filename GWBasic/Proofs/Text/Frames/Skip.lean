import GWBasic.Proofs.Text.Frames.Payload

/-! Advance to the next token, preserving the target line and line of origin. -/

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
open Control.Path (exec more)
open Statement (Rest)
variable {fs : List Spec.Frame} {i j n a cost : Nat} {b : UInt8} {bs : List UInt8}
  {rs : List XReg} {p : Spec.Cursor} {r : Fragment} {v : CPU.State}
variable {f : Spec.Frame} {pending : Spec.Pending}
open Interactive.Entry (compared_eq)
open Interactive.Entry.Store.Extended (CodeOK)
open Interactive.Entry.Flow (mode)
open Interactive.Entry.Flow renaming address → positionOf
variable {row : Nat}
open Spec (Token)
open Interactive.Entry (get_compared)
open Interactive.Entry.Flow (head_cons Shape ContextMode)
open Interactive.Entry.Store.Extended (width tag tag_ok)
open Expression (extendStep)
open Expression renaming Path → Steps
variable {x : Token} {q : ContextMode} {c : Char}

abbrev scanRegs : List XReg := [.X30,.X4,.X27,.X1]

theorem skipToken (ok : CodeOK (x::xs)) (cur : Cursor stop (packed (x::xs)) s) (ret : Int64) :
    ∃ t, Steps 11 textpc%L.skipToken (s.put .X30 ret.toUInt64.toBitVec) ret t ∧
      Frame s t scanRegs ∧ Cursor stop (packed xs) t := by
  let a := s.put .X30 ret.toUInt64.toBitVec
  have call : Frame s a [.X30] := Frame.refl.put (by decide)
  have val : a.get .X1 = CPU.widen (head (x::xs)) := (call.reg _ (by decide)).trans cur.head
  rw [head_cons] at val
  obtain ⟨b,step,fr,ptr⟩ := payload val
  have len := cur.size
  have buf := cur.data
  have shape : packed (x::xs) = tokenBytes x ++ packed xs := List.flatMap_cons
  rw [shape,List.length_append] at len
  have pos : stop - (packed (x::xs)).length + (tokenBytes x).length = stop - (packed xs).length := by
    rw [shape,List.length_append];omega
  have eq : b.get .X4 = .ofNat 64 (stop-(packed xs).length) := by
    rw [ptr,call.reg _ (by decide),cur.ptr,← BitVec.ofNat_add]
    rw [(tag_ok ok).2.1] at pos
    exact congrArg (BitVec.ofNat 64) pos
  have data : bytesAt s (stop-(packed xs).length) (packed xs ++ [0]) := by
    rw [←pos]
    rw [shape,List.append_assoc] at buf
    rw [shape]
    exact (bytesAt.append.mp buf).2
  obtain ⟨t,path,ft,next⟩ := token cur.fits (by omega) (data.same (fr.mem.trans call.mem)) eq
  rw [show CPU.returnPC b .X30 = ret by
        unfold CPU.returnPC;rw [fr.reg _ (by decide)];simp [a,get_put]] at path
  exact ⟨t,step.add (show Steps 3 _ _ _ _ from ⟨3,by decide,path⟩),
    ((call.weaken (by decide)).trans (fr.weaken (by decide))).trans (ft.weaken (by decide)),next⟩

end GWBasic.Proofs.Text.Control.Stack
