import GWBasic.Proofs.Text.Loop.Reservation
import GWBasic.Proofs.Text.Frames.Restore

/-! When the scan runs out of records, FOR without NEXT must name the original FOR line. -/

namespace GWBasic.Proofs.Text.Loop

open Core AArch64 Interactive
open Control (Live)
open Entry (splitGas)
open Statement (Cursor)
open Control.Path (more reach)
open Spec (Code NumericType Header)
open Spec.Session (lift)
open Kraken.AArch64 (MachineState XReg)
open Entry.Flow.Loop (room)

variable {w shadow : Spec.Workspace} {env : Runtime} {m u : MachineState} {s t : CPU.State}
  {gas : Nat} {dst : Int64} {zs : Code} {i : Fin 26} {kind : NumericType} {P : Invariant}
  {p : Spec.Cursor} {hdr : Header} {rs : List XReg} {pending : Spec.Pending}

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
