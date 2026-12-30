import GWBasic.Proofs.Text.Loop.LoadStart

/-! An initially exhausted FOR executes its matching NEXT. Otherwise the saved cursor resumes the body. -/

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
open Entry.Flow.Loop (arguments)
variable {body : Code}


theorem firstTest (pending : Spec.Pending)
    (h : Active w env shadow loc lines textpc%L.initCounter_28 s m)
    (stack : env.stack = .loop c::fs) (exit : c.exit = ⟨loc,body,lines⟩)
    (src : SourceAt w shadow r s loc lines stop) (tail : After r xs (arguments body))
    (cur : Cursor stop (packed xs) s) (params : Parameters c s (base fs.length) i kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (fmt : s.get .X15 = width kind)
    (ptr : s.get .X8 = .ofNat 64 (base fs.length)) (value : w.vars.read c.name = v)
    (enough : cost fs + 80200 ≤ gas) :
    Matches (Related P) (lift env (if Spec.pastLimit v c.bound c.stride then
        Spec.iterate .terminal (env.state w pending) c.exit
      else Spec.advance .terminal (env.state w pending) c.resume))
      (Console.cycle .terminal gas (.running none m)) := by
  have room := (counter h stack).1
  let a := s.put .X6 63997
  have fa : Frame s a [.X6] := Frame.refl.put (by decide)
  have st : Stored shadow a := Entry.transfer h.stored fa.mem (fa.reg _ (by decide))
    (by rw [fa.reg _ (by decide),←program_size];exact h.limit)
  obtain ⟨t,path,ft⟩ := readBack st h.saved.cells (keepParams params fa) value
    ((fa.reg _ (by decide)).trans dest) ((fa.reg _ (by decide)).trans fmt)
    ((fa.reg _ (by decide)).trans ptr) room (initial:=true) (by simp [Phase,a,get_put])
  have f : Frame s t (.X6::testRegs) := (fa.weaken (by decide)).trans (ft.weaken (by decide))
  obtain ⟨n,lim,run⟩ := (steps% L.initCounter_28 .. L.initCounter_32 from s).add path
  obtain ⟨k,rfl⟩ := splitGas gas (0+n)
  obtain ⟨u,last,same⟩ := reach h f (run 0) k
  have addr := (f.reg .X8 (by decide)).trans ptr
  rw [same]
  cases done : Spec.pastLimit v c.bound c.stride <;> rw [done] at last
  · rw [ite_eq_right (by decide)]
    exact Control.Stack.resumeSaved last (counter last stack).2.1 addr (by omega) pending
      (by unfold cost at enough;omega)
  rw [ite_eq_left rfl,exit,Spec.iterate,show (env.state w pending).stack = .loop c::fs from stack,
    Spec.iterate.loop,ite_eq_right (by simp [exit])]
  exact increment (search (matched increment) fs) pending body (arguments body) last stack
    (src.keep f) tail (keep cur f) addr ((f.reg _ (by decide)).trans dest)
    (keepParams params f) (by omega)

end GWBasic.Proofs.Text.Loop
