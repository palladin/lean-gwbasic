import GWBasic.Proofs.Text.Loop.Sum
import GWBasic.Proofs.Text.Scalar.Store

/-! After writing the increment, the machine reloads the top frame from the stack depth byte. Both the initial and later tests read the value just stored. -/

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
open Entry.Flow.Loop.TestBranch (Phase resultPC)
open Entry.Flow.Loop (testRegs leave update)
open Entry.Flow.Assignment (name)
open Assignment (bank)
variable {pending : Spec.Pending}

verify_text L.incremented_12 .. L.incremented_36

abbrev refreshRegs : List XReg := .X6 :: Control.Stack.topRegs

theorem refresh (frames : Frames.Represents w shadow (.loop c::fs) s) :
    ∃ t, Path 7 textpc%L.incremented_32 s textpc%L.loopTest t ∧ Frame s t refreshRegs ∧
      t.get .X8 = .ofNat 64 (base fs.length) ∧ Phase t false := by
  let a := s.put .X30 (textpc%L.incremented_36 : Int64).toUInt64.toBitVec
  have fa : Frame s a Control.Stack.topRegs := Frame.refl.put (by decide)
  obtain ⟨b,step,fb,ptr⟩ := Control.Stack.top (Control.Stack.sizeValue (frames.same fa.mem)) 0
  rw [show CPU.returnPC a .X30 = textpc%L.incremented_36 by unfold CPU.returnPC a;rw [get_put,ite_eq_left rfl]] at step
  rw [List.length_cons,show 232+24*(fs.length+1) = base fs.length by unfold base;omega] at ptr
  have path := (Path.step (textstep%L.incremented_32 s)).add (Path.ofZero step)
  exact ⟨_,extendStep path (textstep%L.incremented_36 _),
    ((fa.trans fb).weaken (by decide)).put (by decide),by rw [get_put,ite_eq_right (by decide),ptr],
    by simp [Phase,get_put]⟩

theorem readBack (stored : Stored shadow s) (cells : w.vars = shadow.vars)
    (params : Parameters c s j i kind) (value : w.vars.read c.name = v)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (fmt : s.get .X15 = width kind)
    (ptr : s.get .X8 = .ofNat 64 j) (fit : j+24 ≤ 496) (mode : Phase s initial) :
    ∃ t, Path 176 textpc%L.loopTest s (resultPC initial (Spec.pastLimit v c.bound c.stride)) t ∧
      Frame s t testRegs := by
  have info := scalar stored cells params
  rw [value] at info
  exact test params info.2 info.1 dest fmt ptr (by omega) mode

theorem cursor (change : Scalar.Update s t i kind v) (src : SourceAt w shadow r s loc lines stop)
    (h : Active w env shadow loc lines pc s m) (suffix : List.IsSuffix xs r.encoded.body)
    (cur : Cursor stop (packed xs) s) : Cursor stop (packed xs) t := by
  obtain ⟨_,site,_⟩ := Control.Stack.siteOf src
  have low := (Control.Stack.buffer (env:=env) h.toLive site suffix).1
  have := cur.fits
  have := cur.size
  exact ⟨cur.fits,cur.size,change.preserve cur.data (by omega)
    (by rw [List.length_append,List.length_singleton];omega),
    (change.write.reg _ (by decide)).trans cur.ptr,(change.write.reg _ (by decide)).trans cur.head⟩

end GWBasic.Proofs.Text.Loop
