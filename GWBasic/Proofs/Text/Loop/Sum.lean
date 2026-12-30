import GWBasic.Proofs.Text.Loop.Test
import GWBasic.Proofs.Text.Loop.Search

/-! Read the saved STEP, then load the current variable. A BASIC statement in the loop may have changed the counter since the last test. -/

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
open Entry.Packed (Holds width signWord)
open Entry.Flow.Loop (raw rawBound rawOrder heldMan heldExpo keepParams scalarRegs operandsRegs)
open Expression (Path extendStep)
variable {v value : Value} {j : Nat} {initial : Bool}
open Entry.Flow.Loop (addRegs parametersWrite ordinary add post)
open Entry.Scan.Extended (region)
open Entry.Scan.Extended.Arithmetic (Done)
open Entry.Arithmetic (Other)

verify_text L.increment .. L.increment_52

private theorem loadStep (params : Parameters c s j i kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+24 < 65536) :
    ∃ t, Path 64 textpc%L.increment s textpc%L.increment_20 t ∧
      Frame s t (.X15 :: scalarRegs) ∧ Holds t c.stride := by
  let a := (((s.put .X0 (.ofNat 64 (j+1))).put .X27 (.ofNat 64 (j+1))).put .X15
    (width kind)).put .X19 (.ofNat 64 (j+16))
  have fa : Frame s a [.X0,.X27,.X15,.X19] := by unfold a;keep_registers
  obtain ⟨t,path,ft,out⟩ := read (v:=c.stride) (s:=a) (j:=j+16)
    (by simp [a,get_put]) (by simp [a,get_put,params.stepKind]) (params.stride.same fa.mem)
    (by have := Entry.Packed.size_le c.stride.kind;omega) textpc%L.increment_20
  have one : s.get .X8+1 = .ofNat 64 (j+1) := by rw [ptr,BitVec.ofNat_add];rfl
  have after : s.get .X8+16 = .ofNat 64 (j+16) := by rw [ptr,BitVec.ofNat_add];rfl
  have w : CPU.widen (Entry.Packed.bytes kind).toUInt8 = width kind := by cases kind <;> rfl
  have first := steps% L.increment .. L.increment_16 from s
  simp only [get_put,ite_true,reduceCtorEq,ite_false,one,after,Entry.read_put,
    small_mask (by omega : j+1 < 65536),(bytesAt.cons.mp params.width).1,w] at first
  exact ⟨t,first.add path,(fa.weaken (by decide)).trans (ft.weaken (by decide)),out⟩

theorem prepare (params : Parameters c s j i kind)
    (counter : bytesAt s (slot i kind) (valueBytes (storageValue v))) (typed : v.kind = kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (ptr : s.get .X8 = .ofNat 64 j)
    (fit : j+24 < 65536) :
    ∃ t, Path 132 textpc%L.increment s textpc%L.sumTypes t ∧ Frame s t addRegs ∧ t.get .X6 = 63999 ∧
      ∀ budget, Done t (Entry.Scan.Extended.exec (budget+1778) textpc%L.sumTypes t) budget (Value.binary .plus v c.stride) := by
  obtain ⟨b,first,fb,val⟩ := loadStep params ptr fit
  let a := (((b.put .X3 (b.get .X23)).put .X5 (b.get .X15)).put .X7 (b.get .X14)).put .X16 (b.get .X17)
  let u := a.put .X19 (b.get .X2)
  have fu : Frame b u [.X3,.X5,.X7,.X16,.X19] := by unfold u a;keep_registers
  have moved : Other u c.stride := (Entry.Flow.Loop.move val).frame (Frame.refl.put (by decide) : Frame a u [.X19])
  obtain ⟨d,second,fd,held⟩ := read (v:=v) (j:=slot i kind) (s:=u)
    (by simp [u,get_put,fb.reg _ (by decide : XReg.X2 ∉ .X15 :: scalarRegs),dest])
    (by rw [fu.reg _ (by decide),val.width_eq,params.stepKind,typed])
    (counter.same (fu.mem.trans fb.mem))
    (by rw [typed];have := Entry.Flow.Assignment.slotBound i kind;omega) textpc%L.increment_44
  let t := (d.put .X8 43).put .X6 63999
  have ft : Frame d t [.X8,.X6] := by unfold t;keep_registers
  have all : Frame s t addRegs :=
    (((fb.weaken (by decide)).trans (fu.weaken (by decide))).trans (fd.weaken (by decide))).trans
      (ft.weaken (by decide))
  have mid := steps% L.increment_20 .. L.increment_40 from b
  simp only [get_put,ite_false,reduceCtorEq] at mid
  have last := steps% L.increment_44 .. L.increment_52 from d
  exact ⟨t,((first.add mid).add second).add last,all,by simp [t,get_put],
    fun _ => Entry.Scan.Extended.Arithmetic.reduce (held.frame ft) ((moved.frame fd).frame ft)
      (by simp [t,get_put];rfl) (Nat.le_refl _)⟩

end GWBasic.Proofs.Text.Loop
