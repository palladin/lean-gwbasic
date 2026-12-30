import GWBasic.Proofs.Text.Loop.Convert

/-! Every NEXT matches, including nested searches and comma-separated lists. A floating-point carry prints the warning before the counter is tested. -/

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

theorem increment : Increment P := by
  intro fs ih w env shadow loc lines r stop xs s m gas c i kind pending body ys h stack src tail cur ptr dest params enough
  have room := (counter h stack).1
  obtain ⟨typed,buf⟩ := scalar h.stored h.saved.cells params
  obtain ⟨a,⟨j,lim,path⟩,fa,mode,result⟩ := prepare params buf typed dest ptr (by omega)
  obtain ⟨n,rfl⟩ := splitGas gas (0+j)
  obtain ⟨b,atA,first⟩ := reach h fa (path 0) n
  obtain ⟨k,rfl⟩ := splitGas n 1778
  specialize result k
  have plain := ordinary typed params.stepKind params.narrow
  have final : region.cut textpc%L.atomReady = true := by decide +kernel
  have site := src.keep fa
  have after := keep cur fa
  have key := keepParams params fa
  have addr := (fa.reg _ (by decide)).trans dest
  rw [first,add,Spec.applyOp,Value.combine]
  unfold Entry.Flow.Loop.counterValue
  dsimp only [Runtime.state]
  generalize Value.binary .plus (w.vars.read c.name) c.stride = sum at result plain ⊢
  cases result with
  | @ok g t v low ft val step =>
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region:=region) atA.here.rep (step.trans (Block.exit final g t))
    have active := atA.keep ft (atA.toLive.move ft rep kept)
    rw [same]
    exact checked ih pending body active stack (site.keep ft) tail (keep after ft)
      (keepParams key ft) ((ft.reg _ (by decide)).trans mode)
      ((ft.reg _ (by decide)).trans addr) val plain (by omega)
  | @warning g t v low ft col val step =>
    unfold Spec.emit Entry.Scan.Extended.exec at step
    rw [Block.exit final g t] at step
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region:=region) atA.here.rep step
    have active : Active w env.reset shadow loc lines textpc%L.atomEnd t u :=
      ⟨atA.toLive.move ft rep kept,
        atA.origin.keep (ft.reg _ (by decide)) (ft.reg _ (by decide)) (ft.reg _ (by decide)),
        col,atA.frames.same ft.mem⟩
    rw [same]
    exact Entry.output_match "Overflow\r\n".toUTF8.data.toList <|
      checked ih pending body active stack (site.keep ft) tail (keep after ft)
        (keepParams key ft) ((ft.reg _ (by decide)).trans mode)
        ((ft.reg _ (by decide)).trans addr) val plain (by omega)

end GWBasic.Proofs.Text.Loop
