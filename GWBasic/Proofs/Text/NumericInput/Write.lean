import GWBasic.Proofs.Text.NumericInput.Width
import GWBasic.Proofs.Text.Control.Failure
import GWBasic.Proofs.Text.Listing.Correction

/-! Evaluate the target conversion before writing a field. In the warning case the physical console writes exactly the bytes emitted by the specification before continuing. -/

namespace GWBasic.Proofs.Text.NumericInput

open AArch64 Interactive
open Control (Tokens)
open Entry.Flow (packed size head)
open Spec (Code Token spaces Value)
open Record (unpack)
open Screen (Aligned)
variable {xs ys zs : Code} {x : Token} {c : Char} {v : Value}
open Core
open Entry (Frame get_put get_compared compared compared_eq compared_ge located leading splitGas)
open Entry.Flow.Input (passId passKeep signed atomRegs fieldRegs Field Malformed noneBad)
open Entry.Packed (Holds)
open Statement (Cursor)
open Control.Reference (keep)
open Expression (Path extendStep)
open Control.Path (exec more nextRegs)
open Kraken.AArch64 (XReg)
variable {s t u : CPU.State} {b : UInt8} {gas last n k : Nat} {pc dst next : Int64}
  {neg : Bool} {rs : List XReg} {field : Field}
open Statement (Fragment Rest)
open Expression (Input args rest PointerAt)
open Entry.Flow.Assignment (name)
open Entry.Flow renaming address → positionOf
open Spec (NumericType Request Variable)
variable {r : Fragment} {i : Fin 26} {kind : NumericType} {tail ds : Code}
  {names : List Variable} {req : Request} {stop : Nat}
variable {w shadow : Spec.Workspace} {env : Runtime} {loc : Option Nat}
  {lines : List Spec.Line} {m u' : Kraken.AArch64.MachineState} {reg : XReg}
open Entry.Flow.Input (pairRegs)
open Entry.Flow.Input (lastSpec moreSpec missing)
open Control (Active Live SourceAt)
open Entry.Store.Extended (CodeOK)
open Spec.Session (lift)
variable {P : Invariant} {pairs : List (Variable × Value)}
open Entry.Packed (width)
open Entry.Scan.Extended.Conversion (inputSite deliveryRegs callRegs)
open Assignment (bank)
variable {input : Value} {budget : Nat}

open Entry.Scan.Extended (region)

theorem write (src : SourceAt w shadow r s req.resume.line req.resume.following last)
    (a : Active w env.reset shadow req.resume.line req.resume.following textpc%L.inputValue s m)
    (buf : Buffer last xs s) (addr : s.get .X3 = .ofNat 64 (positionOf last xs))
    (h : Normalized ys) (cur : Cursor stop (packed ys) s) (hi : 63240 ≤ stop)
    (mode : s.get .X6 = 63996) (dest : s.get .X2 = .ofNat 64 (slot i kind)) (val : Holds s input)
    (cont : Continue P env r req last stop budget xs ys pairs)
    (base : 2000000 ≤ budget) (enough : budget+497 ≤ gas) :
    Matches (Related P) (lift env (Spec.receive.commit .terminal req
      (state env w req) ((name i kind,input)::pairs))) (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨b,⟨k,le,step⟩,fb,fmt⟩ := widthPath mode dest
  obtain ⟨j,rfl⟩ := splitGas gas (0+k)
  obtain ⟨y,atB,eq⟩ := Control.Path.reach a fb (step 0) j
  obtain ⟨g,rfl⟩ := splitGas j 403
  obtain ⟨l,t,lo,out⟩ := inputSite.run (val.frame fb) fmt g
  have final : region.cut textpc%L.writeField = true := by decide +kernel
  rw [eq,Spec.receive.commit,Spec.evaluate,show (name i kind).kind = kind from rfl]
  generalize cv : input.coerceTo kind = result at out ⊢
  cases out with
  | ok ft held path =>
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region:=region) atB.here.rep (path.trans (Block.exit final l t))
    have active := atB.keep ft (atB.toLive.move ft rep kept)
    rw [same]
    exact store (input:=input) ((src.keep fb).keep ft) active (buf.same (ft.mem.trans fb.mem))
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),addr]) h (keep (keep cur fb) ft) hi
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),mode])
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),dest]) held (by rw [cv];rfl) cont (by omega)
  | error ft path =>
    have cut : region.cut textpc%L.overflow = true := by decide +kernel
    obtain ⟨u,rep,kept,_,same⟩ := Block.reaches (region:=region) atB.here.rep (path.trans (Block.exit cut l t))
    have active := atB.keep ft (atB.toLive.move ft rep kept)
    rw [same]
    exact active.fail Control.Repair.correction .overflow (.answer req) (by omega)
  | warning ft column held path =>
    unfold Spec.emit Entry.Scan.Extended.exec at path
    rw [Block.exit final l t] at path
    obtain ⟨u,rep,kept,_,same⟩ := Block.emits (region:=region) atB.here.rep path
    have active := overflowColumn (env:=env) atB ft column rep kept
    rw [same,Spec.Evaluation.deliver,Spec.emit,lift,Entry.map_output]
    apply Entry.output_match
    exact store (input:=input) ((src.keep fb).keep ft) active (buf.same (ft.mem.trans fb.mem))
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),addr]) h (keep (keep cur fb) ft) hi
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),mode])
      (by rw [ft.reg _ (by decide),fb.reg _ (by decide),dest]) held (by rw [cv];rfl) cont (by omega)

end GWBasic.Proofs.Text.NumericInput
