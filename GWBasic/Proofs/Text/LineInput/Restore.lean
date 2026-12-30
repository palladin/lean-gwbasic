import GWBasic.Proofs.Text.LineInput.Checkpoint

/-! A successful answer resets the print column and restores the original cursor. Only then does afterStatement check for extra input after the target. -/

namespace GWBasic.Proofs.Text.LineInput

open Core AArch64 Interactive
open Control (Active Live SourceAt Tail Tokens)
open Interactive.Entry (Frame located get_put compared compared_eq compared_ge get_compared splitGas)
open Kraken.AArch64 (MachineData MachineState XReg)
open ImageIndex (opcode codeSize)
open Spec (Code Token spaces Datum)
open Statement (Fragment Cursor)
open Expression (Input)
open Expression.Temps (Count)

variable {w shadow : Spec.Workspace} {env : Runtime} {s t : CPU.State}
  {m u : MachineState} {d e : MachineData} {pc dst : Int64} {loc : Option Nat}
  {lines : List Spec.Line} {gas n i j a last : Nat} {b : UInt8} {p q : Word}
  {xs ys : Code} {r : Fragment} {P : Invariant} {pending : Spec.Pending}
  {bs : List UInt8} {reg : XReg}
open Interactive.Entry (Writes get_write read_put)
open Expression.Temps (At)
variable {line : List UInt8} {flag : UInt8} {v : CPU.State} {y : MachineState}
open ImageIndex (code poll linked)
open Expression.Symbols
open Interactive.Entry.Flow (packed head size splitArgs split_spaces space_free)
open Expression (args rest budget)
open Evaluation (Focus)
open Spec.Session (perform lift)
open Spec (Symbol Binding)
open Interactive.Entry.Store.Extended (CodeOK)
variable {sym : Symbol} {ix : List Nat} {row : Binding} {pos addr : Nat} {prompt : String}
open Entry.Flow.Assignment (regs)
open Entry (byte_widen)
open Entry.Flow.Stack (savedBytes)
open Entry.Flow renaming address → positionOf
open Answer (Resumed Parked)


verify_text L.lineReady_4 .. L.lineReady_16

theorem restore (h : Active w env shadow loc lines textpc%L.lineReady_4 s m)
    (ch : Checkpoint w shadow r loc lines last xs s) (pending : Spec.Pending) (enough : 2000039 ≤ gas) :
    Matches (Related P) (Evaluation.finish loc lines (rest xs) env (env.reset.state w pending) (args xs))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨k,rfl⟩ := splitGas gas 32
  let a := s.put .X13 0
  have fa : Frame s a [.X13] := Frame.refl.put (by decide)
  obtain ⟨b,step,rep,kept⟩ := Block.single h.here.rep (by change textpc%L.lineReady_4 ≠ ImageIndex.pollPC;decide +kernel) (textstep%L.lineReady_4 s)
  have reset : Active w env.reset shadow loc lines textpc%L.lineReady_8 a b :=
    ⟨h.toLive.move fa rep kept,h.origin.keep (fa.reg _ (by decide)) (fa.reg _ (by decide)) (fa.reg _ (by decide)),
     by simp [a,get_put,Runtime.reset,Runtime.move],h.frames.same fa.mem⟩
  let q := a.put .X8 888
  have fq : Frame a q [.X8] := Frame.refl.put (by decide)
  obtain ⟨c,hc,_,ec⟩ := reset.advance fq (textstep%L.lineReady_8 a) (k+30)
  obtain ⟨addr,site,mem⟩ := (ch.same (fq.mem.trans fa.mem)).atSite
  obtain ⟨g,t,u,le,_,src,next,cur,_,eq⟩ :=
    Control.Stack.restoreAt (env:=env.reset) hc.toLive hc.frames hc.column site ch.input.suffix (i:=888) mem
      (by simp [q,get_put]) (by decide) (dst:=textpc%L.lineReady_16) (textstep%L.lineReady_12 q) k
  obtain ⟨j,rfl⟩ := splitGas g 1
  obtain ⟨z,hz,_,ez⟩ := next.advance (rs:=[]) Frame.refl (textstep%L.lineReady_16 _) j
  rw [Statement.internal_cycle step (k+31),ec,eq,ez]
  exact Evaluation.finishStatement ch.ok ch.input.toTail ch.input.aligned src hz cur pending (by omega)

theorem updated (h : Active w env shadow loc lines pc s m) (ch : Checkpoint w shadow r loc lines last xs s)
    (chosen : Expression.Symbols.Selected env sym ix row j pos) (kind : sym.kind = none) (ok : LineOK line)
    (wr : Writes s t pos (Assignment.payload (.str (text line))) regs)
    (after : At n dst t u) (high : CPU.PreservesUpper m.data u.data) :
    Active w (Assignment.update env row j (.str (text line))) shadow loc lines dst t u ∧
      Checkpoint w shadow r loc lines last xs t := by
  have value := typed kind ok
  have len := value.length
  obtain ⟨lo,hi⟩ := Assignment.namedRange chosen h.saved.fits
  have keep : Frames.Keep s t 896 := by
    intro a bs buf whereAt
    unfold Heap.floor at lo
    exact wr.preserve (by omega) buf (by omega) (by omega)
  have st := Assignment.stored h.stored lo h.saved.table value wr hi
  have mem := Assignment.named chosen h.saved value wr after high
  have live : Live w (Assignment.update env row j (.str (text line))) shadow dst t u :=
    ⟨mem,st,(wr.reg _ (by decide)).trans h.limit,after.rep,after.area.base,high.stack.trans h.here.stack,
      (high.memory _ _ (by decide) (by decide)).trans h.here.slot,fun _ _ _ _ => rfl,fun _ _ _ _ _ => rfl⟩
  exact ⟨⟨live,h.origin.keep (wr.reg _ (by decide)) (wr.reg _ (by decide)) (wr.reg _ (by decide)),
    (wr.reg _ (by decide)).trans h.column,h.frames.preserve fun buf window => keep buf (by omega)⟩,ch.keep keep⟩

end GWBasic.Proofs.Text.LineInput
