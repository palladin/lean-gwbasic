import GWBasic.Proofs.Text.Loop.Reservation
import GWBasic.Proofs.Text.Frames.Restore

/-! When the scan runs out of records, FOR without NEXT must name the original FOR line. -/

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
open Entry (Writes)
open Entry.Flow.Loop (Data At arguments room span markRegs)
open Entry.Flow.Loop renaming counter → makeCounter
open Control.Stack (siteOf)
open Spec (Header)
open Expression (Path extendStep)
variable {p exit : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}


verify_text L.unmatchedFor .. L.unmatchedFor_4

theorem unmatched (a : HeaderAt w shadow env p hdr s i kind)
    (h : Live w env shadow textpc%L.unmatchedFor s m)
    (column : s.get .X13 = .ofNat 64 env.column) (frames : Frames.Represents w shadow env.stack s 1)
    (pending : Spec.Pending) (enough : 242 ≤ gas) :
    Matches (Related P) (lift env (Spec.report .terminal (env.state w pending) p.line .forWithoutNext))
      (Console.cycle .terminal gas (.running none m)) := by
  obtain ⟨q,zs,endPos,row,ok,rest,site,mem⟩ := a.saved
  have fit := room a.room
  obtain ⟨j,rfl⟩ := splitGas gas 30
  obtain ⟨g,t,u,left,same,_,live,origin,col,_,_,eq⟩ :=
    Control.Stack.restoreLocation (env:=env) h column site rest.suffix mem a.ptr
      (by omega) (dst:=textpc%L.unmatchedFor_4) (textstep%L.unmatchedFor _) j
  have restored : Searching w env shadow p.line p.following textpc%L.unmatchedFor_4 t u :=
    ⟨live,origin,col,frames.same same⟩
  obtain ⟨k,rfl⟩ := splitGas g 1
  obtain ⟨_,last,run⟩ := restored.reach (rs:=[]) .refl (more (textstep%L.unmatchedFor_4 t) (gas:=0)) k
  rw [eq,run]
  exact Control.Stack.forWithoutNext.reportAt (d:=.forWithoutNext) (env.state w pending)
    (.inl (by decide)) last.toLive last.location env.bound last.column (by omega)

end GWBasic.Proofs.Text.Loop
