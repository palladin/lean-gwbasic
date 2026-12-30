import GWBasic.Proofs.Text.Loop.Recheck
import GWBasic.Proofs.Text.Loop.Leave
import GWBasic.Proofs.Text.Frames.Return

/-! Store the incremented value before testing the limit. Resume the saved loop body or finish this variable and process the remainder of NEXT. -/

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

theorem finish (ih : Seek P fs) (pending : Spec.Pending) (body : Code)
    (h : Active w env shadow loc lines textpc%L.incremented_24 s m)
    (stack : env.stack = .loop c::fs) (src : SourceAt w shadow r s loc lines stop)
    (tail : After r xs ys) (cur : Cursor stop (packed xs) s) (params : Parameters c s (base fs.length) i kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (held : Holds s v)
    (typed : v.kind = kind) (enough : cost fs + 8300 ≤ gas) :
    Matches (Related P) (lift env (post ⟨loc,body,lines⟩ ys c fs (env.state w pending) v))
      (Console.cycle .terminal gas (.running none m)) := by
  have room := (counter h stack).1
  have conv : outcome (v.coerceTo kind) = some v := by rw [←typed];cases v <;> rfl
  obtain ⟨j,rfl⟩ := splitGas gas 82
  obtain ⟨g,b,y,lo,change,atB,eq⟩ := Scalar.store h held conv dest (dst:=textpc%L.incremented_32)
    (textstep%L.incremented_24 _) (textstep%L.incremented_28 _) j
  have next := cursor change src h tail.suffix cur
  have site := change.source src
  have frames := atB.frames
  rw [stack] at frames
  obtain ⟨a,step,fa,ptr,mode⟩ := refresh frames
  have after := parametersWrite params room change.write typed
  have st : Stored (bank shadow i kind v) a := by
    have old := atB.stored
    exact ⟨old.capacity,(fa.reg _ (by decide)).trans old.current,by rw [fa.reg _ (by decide)];exact old.limit,
      old.listing.same fa.mem,old.idle.same fa.mem,old.typed,fun i k => (old.values i k).same fa.mem⟩
  have value : (bank w i kind v).vars.read c.name = v := by
    rw [show c.name = name i kind from params.name];simp [bank,Spec.Values.write,Spec.Values.read]
  obtain ⟨t,path,ft⟩ := readBack st atB.saved.cells (keepParams after fa) value
    ((fa.reg _ (by decide)).trans ((change.write.reg _ (by decide)).trans dest))
    (by rw [fa.reg _ (by decide),change.write.reg _ (by decide),held.width_eq,typed]) ptr room mode
  obtain ⟨n,lim,run⟩ := step.add path
  have f : Frame b t (.X6:: .X8::testRegs) := (fa.weaken (by decide)).trans (ft.weaken (by decide))
  obtain ⟨k,rfl⟩ := splitGas g (0+n)
  obtain ⟨u,last,same⟩ := reach atB f (run 0) k
  have addr := (ft.reg .X8 (by decide)).trans ptr
  have state : update (env.state w pending) c v = env.state (bank w i kind v) pending := by
    rw [update,Spec.store,show c.name = name i kind from params.name];rfl
  rw [eq,same,post,state]
  cases done : Spec.pastLimit v c.bound c.stride <;> rw [done] at last
  · rw [ite_eq_left (by decide),←stack]
    exact Control.Stack.resumeSaved last (counter last stack).2.1 addr (by omega) pending
      (by unfold cost at enough;omega)
  · rw [ite_eq_right (by decide)]
    exact exhausted ih pending body last stack (site.keep f) tail (keep next f) addr (by omega)

end GWBasic.Proofs.Text.Loop
