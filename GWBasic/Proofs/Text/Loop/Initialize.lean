import GWBasic.Proofs.Text.Loop.FirstTest

/-! The first assignment updates both the scalar bank and the spec before testing the loop bounds. -/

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


theorem initCounter (pending : Spec.Pending)
    (h : Active w env shadow loc lines textpc%L.initCounter s m)
    (stack : env.stack = .loop c::fs) (exit : c.exit = ⟨loc,body,lines⟩)
    (src : SourceAt w shadow r s loc lines stop) (tail : After r xs (arguments body))
    (cur : Cursor stop (packed xs) s) (params : Parameters c s (base fs.length) i kind)
    (dest : s.get .X2 = .ofNat 64 (slot i kind)) (ptr : s.get .X8 = .ofNat 64 (base fs.length))
    (start : bytesAt s 880 (valueBytes (storageValue v))) (typed : v.kind = kind)
    (enough : cost fs + 80400 ≤ gas) :
    Matches (Related P) (lift env (let st := Spec.store (env.state w pending) c.name v
      if Spec.pastLimit v c.bound c.stride then Spec.iterate .terminal st c.exit
      else Spec.advance .terminal st c.resume))
      (Console.cycle .terminal gas (.running none m)) := by
  have room := (counter h stack).1
  obtain ⟨a,⟨n,lim,path⟩,fa,val⟩ := loadStart params ptr room start typed
  obtain ⟨j,rfl⟩ := splitGas gas (0+n)
  obtain ⟨b,atA,eq⟩ := reach h fa (path 0) j
  have conv : outcome (v.coerceTo kind) = some v := by rw [←typed];cases v <;> rfl
  have pos := (fa.reg _ (by decide : XReg.X2 ∉ .X15::scalarRegs)).trans dest
  obtain ⟨k,rfl⟩ := splitGas j 82
  obtain ⟨g,t,u,low,change,last,run⟩ := Scalar.store atA val conv pos (dst:=textpc%L.initCounter_28)
    (textstep%L.initCounter_20 _) (textstep%L.initCounter_24 _) k
  have next := cursor change (src.keep fa) atA tail.suffix (keep cur fa)
  have value : (bank w i kind v).vars.read c.name = v := by
    rw [show c.name = name i kind from params.name];simp [bank,Spec.Values.write,Spec.Values.read]
  have store : Spec.store (env.state w pending) c.name v = env.state (bank w i kind v) pending := by
    rw [Spec.store,show c.name = name i kind from params.name];rfl
  rw [eq,run,store]
  exact firstTest pending last stack exit (change.source (src.keep fa)) tail next
    (parametersWrite (keepParams params fa) room change.write typed)
    ((change.write.reg _ (by decide)).trans pos)
    (by rw [change.write.reg _ (by decide),val.width_eq,typed])
    (by rw [change.write.reg _ (by decide),fa.reg _ (by decide),ptr]) value (by omega)

end GWBasic.Proofs.Text.Loop
