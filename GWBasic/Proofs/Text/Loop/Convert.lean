import GWBasic.Proofs.Text.Loop.Finish
import GWBasic.Proofs.Text.Scalar.Width
import GWBasic.Proofs.Text.Control.Failure

/-! The special return address 63999 means that addition has finished. Convert its result back to the counter's type, including integer overflow. -/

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
open Entry.Scan.Extended.Conversion (Calls exitPC callRegs Result)

private theorem calls : Calls textpc%L.incremented_16 textpc%L.incremented_20 textpc%L.incremented_24 :=
  ⟨fun _ _ => Entry.Scan.Extended.more (textstep%L.incremented_16 _),
   fun _ _ => Entry.Scan.Extended.more (textstep%L.incremented_20 _)⟩

abbrev convRegs : List XReg := .X8 :: callRegs

open Entry.Flow.Loop.TestBranch hiding more exec region in
theorem convert (mode : s.get .X6 = 63999) (dest : s.get .X2 = .ofNat 64 (slot i kind))
    (val : Holds s v) :
    ∃ t, Path 383 textpc%L.atomEnd s (exitPC (v.coerceTo kind) textpc%L.incremented_24) t ∧
      Frame s t convRegs ∧ Result t (v.coerceTo kind) := by
  obtain ⟨a,step,fa⟩ := special (.inr (.inr mode))
  let b := compared (a.put .X0 63999) .X6 ((a.put .X0 63999).get .X0)
  have fb : Frame s b [.X0] := (fa.put (by decide)).cmp
  have check := steps% L.incremented .. L.incremented_8 from a
  rw [ite_eq_right (by simp [compared_eq,get_put,fa.reg .X6 (by decide),mode,BitVec.shiftLeft_zero]),
    BitVec.shiftLeft_zero] at check
  obtain ⟨u,first,fu,code⟩ := Scalar.widthCall (dst:=textpc%L.incremented_16)
    ((fb.reg _ (by decide)).trans dest) (textstep%L.incremented_12 _)
  have before : Frame s u [.X0,.X30,.X8] := (fb.weaken (by decide)).trans (fu.weaken (by decide))
  obtain ⟨g,t,_,second,ft,answer⟩ := calls.run (val.frame before) code 0
  have path : Path 364 textpc%L.incremented_16 u (exitPC (v.coerceTo kind) textpc%L.incremented_24) t :=
    Path.segment second (by omega) (by cases v.coerceTo kind <;> simp only [exitPC] <;> decide +kernel)
  exact ⟨t,((step.add check).add first).add path,
    (before.weaken (by decide)).trans (ft.weaken (by decide)),answer⟩

theorem checked (ih : Seek P fs) (pending : Spec.Pending) (body : Code)
    (h : Active w env shadow loc lines textpc%L.atomEnd s m)
    (stack : env.stack = .loop c::fs) (src : SourceAt w shadow r s loc lines stop)
    (tail : After r xs ys) (cur : Cursor stop (packed xs) s) (params : Parameters c s (base fs.length) i kind)
    (mode : s.get .X6 = 63999) (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s v)
    (plain : v.coerceTo kind = .error .overflow ∨ ∃ z, v.coerceTo kind = .ok z)
    (enough : cost fs + 9000 ≤ gas) :
    Matches (Related P) (lift env (Spec.evaluate .terminal (env.state w pending) loc
      (v.coerceTo c.name.kind) (post ⟨loc,body,lines⟩ ys c fs)))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨t,⟨n,lim,path⟩,ft,res⟩ := convert mode dest val
  obtain ⟨g,rfl⟩ := splitGas gas (0+n)
  obtain ⟨u,last,eq⟩ := reach h ft (path 0) g
  rw [eq,show c.name.kind = kind by rw [params.name]]
  rcases plain with bad|⟨z,good⟩
  · rw [bad] at last ⊢
    exact Control.Active.fail Control.Repair.correction .overflow last pending
      (by unfold cost at enough;omega)
  rw [good] at res last ⊢
  rcases res with bad|actual
  · cases bad
  cases actual with
  | ordinary held _ =>
    have typed := coerced_kind (show outcome (v.coerceTo kind) = some z by rw [good];rfl)
    exact finish ih pending body last stack (src.keep ft) tail (keep cur ft)
      (keepParams params ft) ((ft.reg _ (by decide)).trans dest) held typed (by omega)

end GWBasic.Proofs.Text.Loop
