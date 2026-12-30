import GWBasic.Proofs.Text.Frames.Drop

/-! RETURN removes one entry and tests its tag. Loop entries send control back to the search. -/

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

verify_text L.findSub_12 .. L.findSub_28

def isSub : Spec.Frame → Bool
  | .sub _ => true
  | .loop _ => false

private theorem tag (h : Frames.Cell w shadow s i f) :
    (CPU.widen (s.read (.ofNat 64 i)) == 0) = isSub f := by
  cases h with
  | sub tag _ => rw [(bytesAt.cons.mp tag).1];rfl
  | loop ne slot _ _ =>
    rw [(bytesAt.cons.mp slot).1,isSub,Bool.eq_false_iff,ne_eq,beq_iff_eq]
    exact mt (by exact (by decide +kernel : ∀ b : UInt8, CPU.widen b = 0 → b = 0) _) ne

theorem sameCell (h : Frames.Cell w shadow s (base i) f) (mem : t.mem = s.mem) :
    Frames.Cell w shadow t (base i) f := by
  have keep : Frames.Keep s t (base i+24) := fun buf _ => buf.same mem
  cases h with
  | sub tag saved => exact .sub (tag.same mem) (keep.saved saved (Nat.le_add_right _ _))
  | loop ne slot saved data =>
    exact .loop ne (slot.same mem) (keep.saved saved (Nat.le_add_right _ _)) (keep.counter data (Nat.le_add_right _ _))

theorem popSub (h : Active w env shadow loc lines textpc%L.findSub s m)
    (cur : Cursor stop bs s) (lo : 1024 ≤ stop-bs.length)
    (stack : env.stack = f::fs) (gas : Nat) :
    ∃ t u, Active w {env with stack:=fs} shadow loc lines
      (if isSub f then textpc%L.findSub_32 else textpc%L.findSub) t u ∧
      Cursor stop bs t ∧ Frames.Cell w shadow t (base fs.length) f ∧ t.get .X8 = .ofNat 64 (base fs.length) ∧
      Console.cycle .terminal (gas+18) (.running none m) = Console.cycle .terminal gas (.running none u) := by
  obtain ⟨a,x,fa,atA,ptr,ea⟩ := find.present h stack (gas+10)
  obtain ⟨v,y,atV,wr,cell,pos,ev⟩ := pop atA stack ptr (dst:=textpc%L.findSub_16)
    (textstep%L.findSub_12 a) (gas+4)
  have room : fs.length ≤ Spec.frameLimit := atV.frames.fits
  have fit : base fs.length < 65536 := by unfold Spec.frameLimit at room;unfold base;omega
  let t := compared ((v.put .X27 (.ofNat 64 (base fs.length))).put .X0
    (CPU.widen (v.read (.ofNat 64 (base fs.length))))) .X0 0
  have fr : Frame v t [.X27,.X0] := by unfold t;keep_registers
  have path : Path.exec 4 textpc%L.findSub_16 v =
      Path.exec 0 (if isSub f then textpc%L.findSub_32 else textpc%L.findSub) t := by
    rw [Path.more (textstep%L.findSub_16 _),Path.more (textstep%L.findSub_20 _),
      Path.more (textstep%L.findSub_24 _),Path.more (textstep%L.findSub_28 _)]
    simp only [compared_eq,get_put,ite_true,pos,small_mask fit,read_put,tag cell]
    cases f <;> rfl
  obtain ⟨u,last,run⟩ := Path.reach atV fr path gas
  have before := Reference.keep cur fa
  have cv : Cursor stop bs v :=
    ⟨cur.fits,cur.size,wr.preserve (by simp) before.data
      (by have := cur.fits;have := cur.size;rw [List.length_append,List.length_singleton];omega)
      (by simp;omega),(wr.reg _ (by decide)).trans before.ptr,(wr.reg _ (by decide)).trans before.head⟩
  exact ⟨t,u,last,Reference.keep cv fr,sameCell cell fr.mem,(fr.reg _ (by decide)).trans pos,
    ea.trans (ev.trans run)⟩


end GWBasic.Proofs.Text.Control.Stack
